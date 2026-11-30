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

// Engine #3: Official AFL++ (`AFLplusplus`) Mutator + Live Clang SanitizerCoverage Worker
// (`stag_fuzzer_aflpp.exe`)
// Uses official `third_party/aflpp/afl-mutations.h` (all 37 AFL++ Havoc / Exploration /
// Text-Mode / Arithmetic / Interesting-Value / Dictionary / ASCII-Num / Splice operators)
// coupled with live 8-bit SanitizerCoverage hit-count bucketing, RedQueen-style CMP
// auto-dictionary extraction (`afl.a_extras`), and shared-corpus sync with libFuzzer & Honggfuzz.

#include "stag_fuzz_oracle.hpp"
#include "stag_sancov_engine.hpp"

extern "C" {
#include "afl-fuzz.h"
u32 stag_afl_mutate(afl_state_t *afl, u8 *buf, u32 len, u32 steps, bool is_text,
                   bool is_exploration, u8 *splice_buf, u32 splice_len, u32 max_len);
}

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    initOracleFromEnv("AFL++");
    installCrashHandlers();

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    gArtifactPrefix = wa.artifactPrefix;

    // Initialize official AFL++ state + static dictionary (`afl.extras`) + dynamic CMP dict (`afl.a_extras`)
    afl_state_t afl{};
    rand_set_seed(&afl, wa.seed);
    afl.queue_cycle = 1;
    afl.run_over10m = 1;

    auto dictTokens = loadDictionary(wa.dictFile);
    std::vector<extra_data> extrasVec;
    extrasVec.reserve(dictTokens.size());
    for (auto &tok : dictTokens) {
        extrasVec.push_back(extra_data{tok.data(), static_cast<u32>(tok.size()), 0});
    }
    if (!extrasVec.empty()) {
        afl.extras = extrasVec.data();
        afl.extras_cnt = static_cast<u32>(extrasVec.size());
    }

    // Dynamic auto-dictionary storage fed live from Clang SanitizerCoverage trace-cmp!
    constexpr size_t kMaxAutoExtras = 256;
    uint8_t autoBufs[kMaxAutoExtras][8]{};
    extra_data autoExtras[kMaxAutoExtras]{};
    afl.a_extras = autoExtras;
    afl.a_extras_cnt = 0;

    CoverageTracker cov;
    cov.init();

    std::vector<CorpusItem> corpus;
    std::unordered_set<uint64_t> seenHashes;
    syncCorpusFromDisk(wa.corpusDir, wa.maxLen, corpus, seenHashes, 512);

    // Zero-corpus autonomous bootstrap if directory is empty
    if (corpus.empty()) {
        for (uint32_t i = 0; i < 8; ++i) {
            std::vector<uint8_t> seed(36);
            seed[0] = 0x01;
            for (size_t k = 1; k < seed.size(); ++k) {
                seed[k] = static_cast<uint8_t>(rand_below(&afl, 256));
            }
            const uint64_t h = fnv1a64(std::string_view(reinterpret_cast<const char *>(seed.data()),
                                                        seed.size()));
            seenHashes.insert(h);
            corpus.push_back(CorpusItem{std::move(seed), h, 8});
        }
    }

    std::vector<uint8_t> workBuf(std::max<size_t>(wa.maxLen, 4096) + 256);
    std::thread wd = startWatchdog(wa.timeoutSec);

    auto runOne = [&](const uint8_t *data, size_t size) -> uint32_t {
        gCurInputData = data;
        gCurInputSize = size;
        gActiveStartMs.store(steadyNowMs(), std::memory_order_relaxed);
        gInTarget.store(true, std::memory_order_release);
        cov.resetRunCounters();
        executeStrictCompilerOracle(data, size);
        gInTarget.store(false, std::memory_order_release);
        return cov.harvestNewFeatures();
    };

    for (size_t i = 0; i < std::min<size_t>(corpus.size(), 64); ++i) {
        (void)runOne(corpus[i].data.data(), corpus[i].data.size());
    }

    const auto startTp = std::chrono::steady_clock::now();
    auto lastSyncTp = startTp;
    auto lastPrintTp = startTp;
    uint32_t lastCmpRead = gCmpRingWrite.load(std::memory_order_relaxed);

    for (uint64_t iter = 1; iter <= wa.runs; ++iter) {
        if (wa.maxTimeSec > 0 && (iter & 63) == 0) {
            const double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - startTp).count();
            if (el >= static_cast<double>(wa.maxTimeSec)) break;
        }

        // Periodically advance AFL++ queue cycle & harvest live CMP operands into `afl.a_extras`!
        if ((iter & 31) == 0) {
            afl.queue_cycle = 1 + static_cast<u32>((iter >> 10) % 4);
            const uint32_t wIdx = gCmpRingWrite.load(std::memory_order_relaxed);
            while (lastCmpRead != wIdx) {
                const auto &ct = gCmpRing[lastCmpRead++ & (kCmpRingSize - 1)];
                if (ct.len > 0 && ct.len <= 8) {
                    const size_t slot = (afl.a_extras_cnt < kMaxAutoExtras)
                                            ? afl.a_extras_cnt++
                                            : rand_below(&afl, kMaxAutoExtras);
                    std::memcpy(autoBufs[slot], ct.bytes, ct.len);
                    autoExtras[slot].data = autoBufs[slot];
                    autoExtras[slot].len = ct.len;
                    autoExtras[slot].hit_cnt = 1;
                }
            }
            lastCmpRead = wIdx;
        }

        // Periodically sync newly discovered seeds from libFuzzer & Honggfuzz!
        if (wa.reloadSec > 0 && (iter & 255) == 0) {
            const auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::seconds>(now - lastSyncTp).count() >=
                wa.reloadSec) {
                syncCorpusFromDisk(wa.corpusDir, wa.maxLen, corpus, seenHashes, 64);
                lastSyncTp = now;
            }
        }

        const size_t nCorp = corpus.size();
        const size_t pIdx =
            (rand_below(&afl, 100) < 40 && nCorp > 8)
                ? (nCorp - 1 - rand_below(&afl, static_cast<u32>(std::min<size_t>(nCorp, 32))))
                : rand_below(&afl, static_cast<u32>(nCorp));
        const auto &parent = corpus[pIdx];
        const auto &donor = corpus[rand_below(&afl, static_cast<u32>(nCorp))];

        size_t curLen = std::min<size_t>(parent.data.size(), wa.maxLen);
        std::memcpy(workBuf.data(), parent.data.data(), curLen);

        const bool isStructSeed = (curLen > 0 && workBuf[0] == 0x01);
        u32 outLen = static_cast<u32>(curLen);

        if (isStructSeed && rand_below(&afl, 100) < 20) {
            // Materialize structured seed into real Stag text for AFL++ text-mode havoc!
            std::string txt = synthesizeStagProgram(workBuf.data(), curLen);
            outLen = static_cast<u32>(std::min<size_t>(txt.size(), wa.maxLen));
            std::memcpy(workBuf.data(), txt.data(), outLen);
        } else if (rand_below(&afl, 100) < 10) {
            // Autonomous zero-corpus synthesizer refresh
            outLen = 20 + rand_below(&afl, 44);
            workBuf[0] = 0x01;
            for (u32 k = 1; k < outLen; ++k) workBuf[k] = static_cast<uint8_t>(rand_below(&afl, 256));
        } else {
            // Invoke OFFICIAL AFL++ `afl_mutate` (Havoc + Exploration + Text-Mode + Splice + Dict)!
            const u32 steps = 1 + rand_below(&afl, 12);
            const bool isText = !isStructSeed && (rand_below(&afl, 100) < 75);
            const bool isExplore = (rand_below(&afl, 100) < 60);
            u8 *spliceBuf = (donor.data.size() > 1 && rand_below(&afl, 100) < 50)
                                ? const_cast<u8 *>(donor.data.data())
                                : nullptr;
            const u32 spliceLen = spliceBuf ? static_cast<u32>(donor.data.size()) : 0;

            outLen = stag_afl_mutate(&afl, workBuf.data(), static_cast<u32>(curLen), steps, isText,
                                    isExplore, spliceBuf, spliceLen, wa.maxLen);
            if (isStructSeed && outLen > 0 && rand_below(&afl, 100) < 80) {
                workBuf[0] = 0x01;
            }
        }

        if (outLen == 0) continue;

        const uint32_t gained = runOne(workBuf.data(), outLen);
        if (gained > 0) {
            const uint64_t h = fnv1a64(std::string_view(
                reinterpret_cast<const char *>(workBuf.data()), outLen));
            if (seenHashes.insert(h).second) {
                std::vector<uint8_t> saved(workBuf.data(), workBuf.data() + outLen);
                corpus.push_back(CorpusItem{std::move(saved), h, 10});
                if (!wa.noCorpusWrite && (corpus.size() <= 256 || gained >= 2)) {
                    saveToSharedCorpus(wa.corpusDir, "aflpp", workBuf.data(), outLen, h);
                }
            }
            const double el = std::max(0.001, std::chrono::duration<double>(
                                                  std::chrono::steady_clock::now() - startTp)
                                                  .count());
            std::fprintf(stderr, "#%llu\tNEW    ft: %llu corp: %zu exec/s: %llu\n",
                         static_cast<unsigned long long>(iter),
                         static_cast<unsigned long long>(cov.totalFeatures()), corpus.size(),
                         static_cast<unsigned long long>(static_cast<double>(iter) / el));
            std::fflush(stderr);
        } else if ((iter & 255) == 0) {
            const auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::milliseconds>(now - lastPrintTp).count() >= 500) {
                const double el = std::max(0.001, std::chrono::duration<double>(now - startTp).count());
                std::fprintf(stderr, "#%llu\tpulse  ft: %llu corp: %zu exec/s: %llu\n",
                             static_cast<unsigned long long>(iter),
                             static_cast<unsigned long long>(cov.totalFeatures()), corpus.size(),
                             static_cast<unsigned long long>(static_cast<double>(iter) / el));
                std::fflush(stderr);
                lastPrintTp = now;
            }
        }
    }

    gWatchdogStop.store(true, std::memory_order_relaxed);
    if (wd.joinable()) wd.join();
    (void)__llvm_profile_write_file();

    const double el = std::max(0.001, std::chrono::duration<double>(
                                          std::chrono::steady_clock::now() - startTp)
                                          .count());
    std::fprintf(stderr, "#%llu\tDONE   ft: %llu corp: %zu exec/s: %llu\n",
                 static_cast<unsigned long long>(wa.runs),
                 static_cast<unsigned long long>(cov.totalFeatures()), corpus.size(),
                 static_cast<unsigned long long>(static_cast<double>(wa.runs) / el));
    std::fflush(stderr);
    return 0;
}
