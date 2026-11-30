// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Stag Language Contributors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// In-Process Clang SanitizerCoverage Coverage-guided Feedback + Shared-Corpus Sync Engine
// Powers Engine #2 (Google Honggfuzz) and Engine #3 (AFL++) with:
//   - Live Clang 8-bit edge counters + AFL-style logarithmic hit-count bucketing
//   - Live trace-cmp / trace-const-cmp RedQueen-style operand capture (auto-dict!)
//   - Shared-corpus bidirectional synchronization with LLVM libFuzzer
//   - Crash / UBSan-trap / Watchdog-hang artifact capture into crashes/
#pragma once

#include "stag_fuzz_oracle.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <signal.h>
#endif

namespace stag::fuzz::sancov {

namespace fs = std::filesystem;

struct CounterRange {
    uint8_t *start;
    uint8_t *stop;
};

// Static SanCov state populated before main() by Clang's module constructors
inline constexpr size_t kMaxRanges = 64;
inline CounterRange gRanges[kMaxRanges];
inline size_t gNumRanges = 0;
inline size_t gTotalCounters = 0;

// Active input snapshot for crash / timeout artifact dumping
inline const uint8_t *gCurInputData = nullptr;
inline size_t gCurInputSize = 0;
inline std::string gArtifactPrefix;
inline std::atomic<uint64_t> gActiveStartMs{0};
inline std::atomic<bool> gInTarget{false};
inline std::atomic<bool> gWatchdogStop{false};

// Live CMP operand capture ring buffer (RedQueen Input-to-State CMP-Log + auto-dict!)
struct CmpToken {
    uint64_t lhs;
    uint64_t rhs;
    uint8_t bytes[8];
    uint8_t len;
};
inline constexpr size_t kCmpRingSize = 512;
inline CmpToken gCmpRing[kCmpRingSize];
inline std::atomic<uint32_t> gCmpRingWrite{0};

inline void captureCmpPair(uint64_t lhs, uint64_t rhs, uint8_t len) noexcept {
    if (lhs == rhs) return;
    if ((rhs == 0 || rhs == 1 || rhs == UINT64_MAX) && (lhs == 0 || lhs == 1 || lhs == UINT64_MAX)) {
        return;
    }
    const uint32_t idx = gCmpRingWrite.fetch_add(1, std::memory_order_relaxed) & (kCmpRingSize - 1);
    gCmpRing[idx].lhs = lhs;
    gCmpRing[idx].rhs = rhs;
    std::memcpy(gCmpRing[idx].bytes, &rhs, len);
    gCmpRing[idx].len = len;
}

inline void captureCmpToken(uint64_t val, uint8_t len) noexcept {
    captureCmpPair(0, val, len);
}

inline uint64_t steadyNowMs() noexcept {
    return static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
}

inline void writeArtifactAndDie(const char *kind, int exitCode) {
    if (gCurInputData && gCurInputSize > 0 && !gArtifactPrefix.empty()) {
        const uint64_t h = stag::fuzz::fnv1a64(
            std::string_view(reinterpret_cast<const char *>(gCurInputData), gCurInputSize));
        char fname[512];
        std::snprintf(fname, sizeof(fname), "%s%s-%016llx", gArtifactPrefix.c_str(), kind,
                      static_cast<unsigned long long>(h));
        std::ofstream ofs(fname, std::ios::binary);
        if (ofs) {
            ofs.write(reinterpret_cast<const char *>(gCurInputData),
                      static_cast<std::streamsize>(gCurInputSize));
        }
        std::fprintf(stderr, "ERROR: %s detected; artifact written to %s\n", kind, fname);
        std::fflush(stderr);
    }
    (void)__llvm_profile_write_file();
    std::_Exit(exitCode);
}

#ifdef _WIN32
inline LONG WINAPI crashHandler(EXCEPTION_POINTERS *ep) {
    const DWORD code = ep && ep->ExceptionRecord ? ep->ExceptionRecord->ExceptionCode : 0;
    const char *kind = (code == EXCEPTION_ILLEGAL_INSTRUCTION) ? "ubsan-trap" : "crash";
    writeArtifactAndDie(kind, 77);
    return EXCEPTION_EXECUTE_HANDLER;
}
#else
inline void posixCrashHandler(int sig) {
    writeArtifactAndDie(sig == SIGILL ? "ubsan-trap" : "crash", 77);
}
#endif

inline void installCrashHandlers() {
#ifdef _WIN32
    SetUnhandledExceptionFilter(crashHandler);
#else
    signal(SIGSEGV, posixCrashHandler);
    signal(SIGABRT, posixCrashHandler);
    signal(SIGILL, posixCrashHandler);
    signal(SIGFPE, posixCrashHandler);
#endif
}

// AFL-style 8-bit hit-count bucketing table (1, 2, 3, 4-7, 8-15, 16-31, 32-127, 128+)
inline uint8_t hitBucket(uint8_t c) noexcept {
    if (c == 0) return 0;
    if (c == 1) return 1;
    if (c == 2) return 2;
    if (c == 3) return 4;
    if (c < 8) return 8;
    if (c < 16) return 16;
    if (c < 32) return 32;
    if (c < 128) return 64;
    return 128;
}

class CoverageTracker {
public:
    void init() {
        virginBits_.assign(std::max<size_t>(1, gTotalCounters), 0);
        featureCount_ = 0;
    }

    void resetRunCounters() noexcept {
        for (size_t r = 0; r < gNumRanges; ++r) {
            std::memset(gRanges[r].start, 0,
                        static_cast<size_t>(gRanges[r].stop - gRanges[r].start));
        }
    }

    // Returns number of brand-new (edge, hit-bucket) features discovered by this run!
    uint32_t harvestNewFeatures() noexcept {
        uint32_t gained = 0;
        size_t base = 0;
        for (size_t r = 0; r < gNumRanges; ++r) {
            const uint8_t *p = gRanges[r].start;
            const size_t n = static_cast<size_t>(gRanges[r].stop - gRanges[r].start);
            for (size_t i = 0; i < n; ++i) {
                const uint8_t c = p[i];
                if (c == 0) continue;
                const uint8_t b = hitBucket(c);
                uint8_t &v = virginBits_[base + i];
                if ((v & b) == 0) {
                    v |= b;
                    ++gained;
                    ++featureCount_;
                }
            }
            base += n;
        }
        return gained;
    }

    [[nodiscard]] uint64_t totalFeatures() const noexcept { return featureCount_; }
    [[nodiscard]] size_t numEdges() const noexcept { return gTotalCounters; }

private:
    std::vector<uint8_t> virginBits_;
    uint64_t featureCount_ = 0;
};

struct CorpusItem {
    std::vector<uint8_t> data;
    uint64_t hash = 0;
    uint32_t energy = 4; // higher for newly discovered / small high-value inputs
};

struct WorkerArgs {
    fs::path corpusDir;
    fs::path dictFile;
    std::string artifactPrefix;
    uint64_t runs = 10000;
    uint64_t maxTimeSec = 0;
    uint32_t maxLen = 4096;
    uint32_t timeoutSec = 5;
    uint64_t seed = 1337;
    uint32_t reloadSec = 3;
    bool noCorpusWrite = false;
};

inline WorkerArgs parseWorkerArgs(int argc, char **argv) {
    WorkerArgs wa;
    for (int i = 1; i < argc; ++i) {
        std::string a(argv[i]);
        auto starts = [&](const char *p) { return a.rfind(p, 0) == 0; };
        if (starts("-runs=")) wa.runs = std::strtoull(a.c_str() + 6, nullptr, 10);
        else if (starts("-max_len=")) wa.maxLen = static_cast<uint32_t>(std::strtoul(a.c_str() + 9, nullptr, 10));
        else if (starts("-timeout=")) wa.timeoutSec = static_cast<uint32_t>(std::strtoul(a.c_str() + 9, nullptr, 10));
        else if (starts("-seed=")) wa.seed = std::strtoull(a.c_str() + 6, nullptr, 10);
        else if (starts("-reload=")) wa.reloadSec = static_cast<uint32_t>(std::strtoul(a.c_str() + 8, nullptr, 10));
        else if (starts("-max_total_time=")) wa.maxTimeSec = std::strtoull(a.c_str() + 16, nullptr, 10);
        else if (starts("-no_corpus_write=")) wa.noCorpusWrite = (std::strtoul(a.c_str() + 17, nullptr, 10) != 0);
        else if (starts("-dict=")) wa.dictFile = fs::path(a.substr(6));
        else if (starts("-artifact_prefix=")) wa.artifactPrefix = a.substr(17);
        else if (!a.empty() && a[0] != '-') wa.corpusDir = fs::path(a);
    }
    return wa;
}

inline std::vector<std::vector<uint8_t>> loadDictionary(const fs::path &dictFile) {
    std::vector<std::vector<uint8_t>> toks;
    if (dictFile.empty()) return toks;
    std::ifstream ifs(dictFile);
    std::string line;
    while (std::getline(ifs, line)) {
        if (line.empty() || line[0] == '#') continue;
        size_t q1 = line.find('"');
        size_t q2 = line.rfind('"');
        if (q1 == std::string::npos || q2 == std::string::npos || q2 <= q1) continue;
        std::vector<uint8_t> tok;
        for (size_t i = q1 + 1; i < q2; ++i) {
            if (line[i] == '\\' && i + 1 < q2) {
                ++i;
                if (line[i] == 'n') tok.push_back('\n');
                else if (line[i] == 't') tok.push_back('\t');
                else tok.push_back(static_cast<uint8_t>(line[i]));
            } else {
                tok.push_back(static_cast<uint8_t>(line[i]));
            }
        }
        if (!tok.empty() && tok.size() <= 64) toks.push_back(std::move(tok));
    }
    return toks;
}

inline void syncCorpusFromDisk(const fs::path &corpusDir, uint32_t maxLen,
                               std::vector<CorpusItem> &corpus,
                               std::unordered_set<uint64_t> &seenHashes,
                               size_t maxImport = 64) {
    static std::unordered_set<std::string> seenFileNames;
    if (corpusDir.empty()) return;
    std::error_code ec;
    if (!fs::exists(corpusDir, ec)) return;
    size_t imported = 0;
    size_t scanned = 0;
    for (const auto &ent : fs::directory_iterator(corpusDir, ec)) {
        if (++scanned > 2048) break; // bounded O(1) scan per sync!
        const std::string fname = ent.path().filename().string();
        if (!seenFileNames.insert(fname).second) continue; // skip already-seen files without disk I/O!
        if (!ent.is_regular_file()) continue;
        const auto sz = ent.file_size(ec);
        if (ec || sz == 0 || sz > maxLen) continue;
        std::ifstream ifs(ent.path(), std::ios::binary);
        if (!ifs) continue;
        std::vector<uint8_t> buf(static_cast<size_t>(sz));
        ifs.read(reinterpret_cast<char *>(buf.data()), static_cast<std::streamsize>(sz));
        const uint64_t h = stag::fuzz::fnv1a64(
            std::string_view(reinterpret_cast<const char *>(buf.data()), buf.size()));
        if (seenHashes.insert(h).second) {
            corpus.push_back(CorpusItem{std::move(buf), h, 6});
            if (++imported >= maxImport) break;
        }
    }
}

inline void saveToSharedCorpus(const fs::path &corpusDir, const char *engineTag,
                               const uint8_t *data, size_t size, uint64_t hash) {
    if (corpusDir.empty() || size == 0) return;
    char fname[128];
    std::snprintf(fname, sizeof(fname), "%s_%016llx", engineTag,
                  static_cast<unsigned long long>(hash));
    fs::path tmp = corpusDir / (std::string(fname) + ".tmp");
    fs::path dst = corpusDir / fname;
    std::error_code ec;
    if (fs::exists(dst, ec)) return;
    {
        std::ofstream ofs(tmp, std::ios::binary);
        if (!ofs) return;
        ofs.write(reinterpret_cast<const char *>(data), static_cast<std::streamsize>(size));
    }
    fs::rename(tmp, dst, ec);
    if (ec) fs::remove(tmp, ec);
}

inline std::thread startWatchdog(uint32_t timeoutSec) {
    gWatchdogStop.store(false, std::memory_order_relaxed);
    return std::thread([timeoutSec]() {
        const uint64_t limitMs = static_cast<uint64_t>(std::max<uint32_t>(1, timeoutSec)) * 1000ULL;
        while (!gWatchdogStop.load(std::memory_order_relaxed)) {
            std::this_thread::sleep_for(std::chrono::milliseconds(200));
            if (gInTarget.load(std::memory_order_acquire)) {
                const uint64_t started = gActiveStartMs.load(std::memory_order_relaxed);
                const uint64_t now = steadyNowMs();
                if (started > 0 && now > started && (now - started) >= limitMs) {
                    writeArtifactAndDie("timeout", 70);
                }
            }
        }
    });
}

} // namespace stag::fuzz::sancov

// Clang SanitizerCoverage runtime callbacks (linked directly into Honggfuzz & AFL++ workers!)
extern "C" {

void __sanitizer_cov_8bit_counters_init(uint8_t *start, uint8_t *stop) {
    using namespace stag::fuzz::sancov;
    if (start >= stop || gNumRanges >= kMaxRanges) return;
    gRanges[gNumRanges++] = CounterRange{start, stop};
    gTotalCounters += static_cast<size_t>(stop - start);
}

void __sanitizer_cov_trace_cmp1(uint8_t a, uint8_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(a, b, 1);
}
void __sanitizer_cov_trace_cmp2(uint16_t a, uint16_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(a, b, 2);
}
void __sanitizer_cov_trace_cmp4(uint32_t a, uint32_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(a, b, 4);
}
void __sanitizer_cov_trace_cmp8(uint64_t a, uint64_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(a, b, 8);
}
void __sanitizer_cov_trace_const_cmp1(uint8_t a, uint8_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(b, a, 1);
}
void __sanitizer_cov_trace_const_cmp2(uint16_t a, uint16_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(b, a, 2);
}
void __sanitizer_cov_trace_const_cmp4(uint32_t a, uint32_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(b, a, 4);
}
void __sanitizer_cov_trace_const_cmp8(uint64_t a, uint64_t b) {
    if (a != b) stag::fuzz::sancov::captureCmpPair(b, a, 8);
}
void __sanitizer_cov_trace_switch(uint64_t val, uint64_t *cases) {
    if (cases && cases[0] > 0) {
        const uint64_t n = std::min<uint64_t>(cases[0], 4);
        const uint8_t width = static_cast<uint8_t>(std::min<uint64_t>(8, std::max<uint64_t>(1, cases[1] / 8)));
        for (uint64_t i = 0; i < n; ++i) {
            stag::fuzz::sancov::captureCmpPair(val, cases[2 + i], width);
        }
    }
}
void __sanitizer_cov_trace_pc_indir(uintptr_t /*callee*/) {}

} // extern "C"
