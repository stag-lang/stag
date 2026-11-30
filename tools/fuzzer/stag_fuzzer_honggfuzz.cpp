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

// Engine #2: Official Google Honggfuzz Mangler + Live Clang SanitizerCoverage Worker
// (`stag_fuzzer_honggfuzz.exe`)
// Uses official `third_party/honggfuzz/mangle.c` (`mangle_mangleContent`) coupled with
// live 8-bit SanitizerCoverage edge-bucketing, trace-cmp auto-dictionary extraction,
// and bidirectional shared-corpus synchronization with LLVM libFuzzer & AFL++.

#include "stag_fuzz_oracle.hpp"
#include "stag_sancov_engine.hpp"

extern "C" {
#include "afl-fuzz.h"
#include "mangle.h"
}

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

// Globals expected by third_party/honggfuzz/input.h
extern "C" {
uint8_t *queue_input = nullptr;
size_t queue_input_size = 0;
afl_state_t *afl_struct = nullptr;
}

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    initOracleFromEnv("HONGGFUZZ");
    installCrashHandlers();

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    gArtifactPrefix = wa.artifactPrefix;

    // Initialize official Google Honggfuzz mangler state
    afl_state_t aflState{};
    rand_set_seed(&aflState, wa.seed);
    afl_struct = &aflState;

    auto hfGlobalPtr = std::make_unique<honggfuzz_t>();
    honggfuzz_t &hfGlobal = *hfGlobalPtr;
    run_t hfRun{};
    struct _dynfile_t hfDyn{};
    hfRun.global = &hfGlobal;
    hfRun.dynfile = &hfDyn;
    hfGlobal.mutate.maxInputSz = std::max<size_t>(wa.maxLen, 256);
    hfGlobal.mutate.mutationsPerRun = 6;
    hfRun.mutationsPerRun = 6;
    hfGlobal.timing.lastCovUpdate = 6;
    hfGlobal.cfg.only_printable = false;

    // Load stag.dict into Honggfuzz's native dictionary!
    auto dictTokens = loadDictionary(wa.dictFile);
    for (const auto &tok : dictTokens) {
        if (hfGlobal.mutate.dictionaryCnt >= 1024) break;
        const size_t n = std::min<size_t>(tok.size(), sizeof(hfGlobal.mutate.dictionary[0].val));
        std::memcpy(hfGlobal.mutate.dictionary[hfGlobal.mutate.dictionaryCnt].val, tok.data(), n);
        hfGlobal.mutate.dictionary[hfGlobal.mutate.dictionaryCnt].len = n;
        ++hfGlobal.mutate.dictionaryCnt;
    }
    const size_t baseDictCnt = hfGlobal.mutate.dictionaryCnt;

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
                seed[k] = static_cast<uint8_t>(rand_below(&aflState, 256));
            }
            const uint64_t h = fnv1a64(std::string_view(reinterpret_cast<const char *>(seed.data()),
                                                        seed.size()));
            seenHashes.insert(h);
            corpus.push_back(CorpusItem{std::move(seed), h, 8});
        }
    }

    // Warm up coverage baseline on initial corpus seeds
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

        // Periodically harvest live CMP operands into Honggfuzz's dictionary!
        if ((iter & 31) == 0) {
            const uint32_t wIdx = gCmpRingWrite.load(std::memory_order_relaxed);
            while (lastCmpRead != wIdx && hfGlobal.mutate.dictionaryCnt < 1024) {
                const auto &ct = gCmpRing[lastCmpRead++ & (kCmpRingSize - 1)];
                if (ct.len > 0 && ct.len <= 8) {
                    const size_t slot = (hfGlobal.mutate.dictionaryCnt < 1024)
                                            ? hfGlobal.mutate.dictionaryCnt++
                                            : (baseDictCnt +
                                               rand_below(&aflState,
                                                          static_cast<u32>(1024 - baseDictCnt)));
                    std::memcpy(hfGlobal.mutate.dictionary[slot].val, ct.bytes, ct.len);
                    hfGlobal.mutate.dictionary[slot].len = ct.len;
                }
            }
            lastCmpRead = wIdx;
        }

        // Periodically sync new discoveries from libFuzzer & AFL++!
        if (wa.reloadSec > 0 && (iter & 255) == 0) {
            const auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::seconds>(now - lastSyncTp).count() >=
                wa.reloadSec) {
                syncCorpusFromDisk(wa.corpusDir, wa.maxLen, corpus, seenHashes, 64);
                lastSyncTp = now;
            }
        }

        // Pick parent seed (bias toward recent / high-energy seeds)
        const size_t nCorp = corpus.size();
        size_t pIdx = (rand_below(&aflState, 100) < 35 && nCorp > 8)
                          ? (nCorp - 1 - rand_below(&aflState, static_cast<u32>(std::min<size_t>(nCorp, 32))))
                          : rand_below(&aflState, static_cast<u32>(nCorp));
        const auto &parent = corpus[pIdx];

        // Pick a splice donor for Honggfuzz's mangle_Splice
        const auto &donor = corpus[rand_below(&aflState, static_cast<u32>(nCorp))];
        queue_input = const_cast<uint8_t *>(donor.data.data());
        queue_input_size = donor.data.size();

        // Copy parent and invoke OFFICIAL Google Honggfuzz `mangle_mangleContent`!
        size_t curLen = std::min<size_t>(parent.data.size(), wa.maxLen);
        std::memcpy(workBuf.data(), parent.data.data(), curLen);
        hfDyn.data = workBuf.data();
        hfDyn.size = curLen;

        // Alternate printable text mode vs full binary/structured mode
        const bool isStructSeed = (curLen > 0 && workBuf[0] == 0x01);
        hfGlobal.cfg.only_printable = !isStructSeed && (rand_below(&aflState, 100) < 65);

        if (isStructSeed && rand_below(&aflState, 100) < 18) {
            // Materialize structured seed into real Stag text for Honggfuzz text mangling!
            std::string txt = synthesizeStagProgram(workBuf.data(), curLen);
            curLen = std::min<size_t>(txt.size(), wa.maxLen);
            std::memcpy(workBuf.data(), txt.data(), curLen);
            hfDyn.size = curLen;
        } else if (rand_below(&aflState, 100) < 8) {
            // Birth fresh autonomous structured seed
            curLen = 20 + rand_below(&aflState, 44);
            workBuf[0] = 0x01;
            for (size_t k = 1; k < curLen; ++k) workBuf[k] = static_cast<uint8_t>(rand_below(&aflState, 256));
            hfDyn.size = curLen;
        } else {
            const uint32_t mutCnt = 1 + rand_below(&aflState, 8);
            mangle_mangleContent(&hfRun, mutCnt);
            if (isStructSeed && hfDyn.size > 0 && rand_below(&aflState, 100) < 80) {
                workBuf[0] = 0x01; // preserve structured mode magic prefix
            }
        }

        const size_t outLen = std::min<size_t>(hfDyn.size, wa.maxLen);
        if (outLen == 0) continue;

        const uint32_t gained = runOne(workBuf.data(), outLen);
        if (gained > 0) {
            const uint64_t h = fnv1a64(std::string_view(
                reinterpret_cast<const char *>(workBuf.data()), outLen));
            if (seenHashes.insert(h).second) {
                std::vector<uint8_t> saved(workBuf.data(), workBuf.data() + outLen);
                corpus.push_back(CorpusItem{std::move(saved), h, 10});
                if (!wa.noCorpusWrite && (corpus.size() <= 256 || gained >= 2)) {
                    saveToSharedCorpus(wa.corpusDir, "hf", workBuf.data(), outLen, h);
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
