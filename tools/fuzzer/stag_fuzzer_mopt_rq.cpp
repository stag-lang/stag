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

// Engine #4: Official AFL++ MOpt-Adaptive (USENIX '19 / AFL++ 2026) + RedQueen I2S CMP-Log Solver
// Combines:
//   - Official third-party `afl-fuzz-mopt-adaptive.c` adaptive contextual operator scheduling
//     (learns per-operator edge discovery efficiency in real time with explore/exploit arm bandit)
//   - Live NDSS '19 RedQueen Input-to-State (I2S) CMP-Log solver using Clang SanCov
//     `trace-cmp1/2/4/8`, `trace-const-cmp`, and `trace-switch` hooks (LE, BE, decimal & hex ASCII)
//   - Shared-corpus cooperation with all other 5 engines in the 6-engine ensemble.

#include "stag_sancov_engine.hpp"

extern "C" {
#include "afl-fuzz.h"
u32 stag_afl_mutate(afl_state_t *afl, u8 *buf, u32 len, u32 steps,
                   bool is_text, bool is_explore,
                   u8 *splice_buf, u32 splice_len, u32 max_len);
}

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

// 16 distinct mutation operators scheduled dynamically by official AFL++ MOpt-Adaptive
enum MoptOp : u32 {
    OP_BITFLIP = 0,
    OP_BYTEFLIP = 1,
    OP_ARITH8 = 2,
    OP_ARITH16_32 = 3,
    OP_INTERESTING = 4,
    OP_RAND_BYTE = 5,
    OP_BLK_DEL = 6,
    OP_BLK_CLONE = 7,
    OP_BLK_OVERWRITE = 8,
    OP_DICT_INSERT = 9,
    OP_DICT_OVERWRITE = 10,
    OP_SPLICE = 11,
    OP_ASCII_NUM = 12,
    OP_REDQUEEN_I2S = 13,
    OP_AFL_HAVOC = 14,
    OP_SYNTH_STRUCT = 15,
    NUM_MOPT_OPS = 16,
};

constexpr int8_t kInt8[] = {-128, -1, 0, 1, 16, 32, 64, 100, 127};
constexpr int16_t kInt16[] = {-32768, -129, 128, 255, 256, 512, 1000, 1024, 4096, 32767};
constexpr int32_t kInt32[] = {-2147483648, -32769, 32768, 65535, 65536, 2147483647};

// Try replacing `needle` with `repl` inside `buf[0..len)` (used by RedQueen I2S solver)
size_t applyI2sSub(uint8_t *buf, size_t len, size_t maxLen,
                   const uint8_t *needle, size_t nLen,
                   const uint8_t *repl, size_t rLen,
                   afl_state_t *afl) {
    if (nLen == 0 || nLen > len || rLen == 0) return 0;
    // Scan for matching occurrences
    std::vector<size_t> hits;
    for (size_t i = 0; i + nLen <= len && hits.size() < 8; ++i) {
        if (std::memcmp(buf + i, needle, nLen) == 0) {
            hits.push_back(i);
        }
    }
    if (hits.empty()) return 0;
    const size_t pos = hits[rand_below(afl, static_cast<u32>(hits.size()))];
    if (rLen == nLen) {
        std::memcpy(buf + pos, repl, rLen);
        return len;
    }
    const size_t newLen = len - nLen + rLen;
    if (newLen > maxLen) return 0;
    std::memmove(buf + pos + rLen, buf + pos + nLen, len - pos - nLen);
    std::memcpy(buf + pos, repl, rLen);
    return newLen;
}

// NDSS '19 RedQueen Input-to-State (I2S) solver using live Clang SanCov CMP-Log pairs!
size_t applyRedQueenI2S(uint8_t *buf, size_t len, size_t maxLen,
                        uint32_t cmpStart, uint32_t cmpEnd, afl_state_t *afl) {
    using namespace stag::fuzz::sancov;
    if (len == 0 || cmpEnd <= cmpStart) return len;
    const uint32_t avail = std::min<uint32_t>(cmpEnd - cmpStart, 64);
    const uint32_t tries = std::min<uint32_t>(avail, 12);

    for (uint32_t t = 0; t < tries; ++t) {
        const uint32_t slot = (cmpStart + rand_below(afl, avail)) & (kCmpRingSize - 1);
        const CmpToken ct = gCmpRing[slot];
        if (ct.len == 0 || ct.len > 8) continue;

        // 1. Raw little-endian binary I2S match (lhs -> rhs)
        if (ct.len >= 2) {
            uint8_t lhsLe[8], rhsLe[8];
            std::memcpy(lhsLe, &ct.lhs, ct.len);
            std::memcpy(rhsLe, &ct.rhs, ct.len);
            if (size_t nl = applyI2sSub(buf, len, maxLen, lhsLe, ct.len, rhsLe, ct.len, afl)) {
                return nl;
            }
            // Big-endian swap
            uint8_t lhsBe[8], rhsBe[8];
            for (uint8_t k = 0; k < ct.len; ++k) {
                lhsBe[k] = lhsLe[ct.len - 1 - k];
                rhsBe[k] = rhsLe[ct.len - 1 - k];
            }
            if (size_t nl = applyI2sSub(buf, len, maxLen, lhsBe, ct.len, rhsBe, ct.len, afl)) {
                return nl;
            }
        }

        // 2. Decimal ASCII I2S match (crucial for compiler source code numbers!)
        if (ct.lhs > 9 && ct.lhs < 1000000000ULL && ct.rhs < 1000000000ULL) {
            char lStr[32], rStr[32];
            const int lN = std::snprintf(lStr, sizeof(lStr), "%llu",
                                         static_cast<unsigned long long>(ct.lhs));
            const uint64_t targetVal =
                (rand_below(afl, 4) == 0) ? (ct.rhs + 1)
                : ((rand_below(afl, 4) == 0 && ct.rhs > 0) ? (ct.rhs - 1) : ct.rhs);
            const int rN = std::snprintf(rStr, sizeof(rStr), "%llu",
                                         static_cast<unsigned long long>(targetVal));
            if (lN > 0 && rN > 0) {
                if (size_t nl = applyI2sSub(buf, len, maxLen,
                                            reinterpret_cast<const uint8_t *>(lStr), lN,
                                            reinterpret_cast<const uint8_t *>(rStr), rN, afl)) {
                    return nl;
                }
            }
        }
    }

    // Fallback: inject a live CMP operand token at a random offset
    const uint32_t slot = (cmpStart + rand_below(afl, avail)) & (kCmpRingSize - 1);
    const CmpToken ct = gCmpRing[slot];
    if (ct.len > 0 && ct.len <= 8 && len + ct.len <= maxLen) {
        const size_t pos = rand_below(afl, static_cast<u32>(len));
        if (rand_below(afl, 2) == 0 && pos + ct.len <= len) {
            std::memcpy(buf + pos, ct.bytes, ct.len);
        } else {
            char numBuf[32];
            const int nLen = std::snprintf(numBuf, sizeof(numBuf), "%llu",
                                           static_cast<unsigned long long>(ct.rhs & 0xFFFF));
            if (nLen > 0 && len + static_cast<size_t>(nLen) <= maxLen) {
                std::memmove(buf + pos + nLen, buf + pos, len - pos);
                std::memcpy(buf + pos, numBuf, static_cast<size_t>(nLen));
                len += static_cast<size_t>(nLen);
            }
        }
    }
    return len;
}

size_t applySingleMoptOp(u32 op, uint8_t *buf, size_t len, size_t maxLen,
                         const std::vector<uint8_t> &donor,
                         const std::vector<std::vector<uint8_t>> &dict,
                         uint32_t cmpStart, uint32_t cmpEnd,
                         afl_state_t *afl) {
    if (len == 0) return len;
    switch (op) {
    case OP_BITFLIP: {
        const size_t pos = rand_below(afl, static_cast<u32>(len));
        buf[pos] ^= static_cast<uint8_t>(1u << rand_below(afl, 8));
        return len;
    }
    case OP_BYTEFLIP: {
        const size_t pos = rand_below(afl, static_cast<u32>(len));
        buf[pos] ^= 0xFFu;
        return len;
    }
    case OP_ARITH8: {
        const size_t pos = rand_below(afl, static_cast<u32>(len));
        const int delta = 1 + static_cast<int>(rand_below(afl, 35));
        buf[pos] = static_cast<uint8_t>(rand_below(afl, 2) ? (buf[pos] + delta) : (buf[pos] - delta));
        return len;
    }
    case OP_ARITH16_32: {
        if (len >= 4 && rand_below(afl, 2)) {
            const size_t pos = rand_below(afl, static_cast<u32>(len - 3));
            u32 v = afl_extract32(buf, static_cast<u32>(pos));
            const u32 d = 1 + rand_below(afl, 35);
            v = rand_below(afl, 2) ? (v + d) : (v - d);
            afl_insert32(buf, static_cast<u32>(pos), v);
        } else if (len >= 2) {
            const size_t pos = rand_below(afl, static_cast<u32>(len - 1));
            u16 v = afl_extract16(buf, static_cast<u32>(pos));
            const u16 d = static_cast<u16>(1 + rand_below(afl, 35));
            v = rand_below(afl, 2) ? static_cast<u16>(v + d) : static_cast<u16>(v - d);
            afl_insert16(buf, static_cast<u32>(pos), v);
        }
        return len;
    }
    case OP_INTERESTING: {
        const size_t pos = rand_below(afl, static_cast<u32>(len));
        const u32 pick = rand_below(afl, 3);
        if (pick == 0 || len < 2) {
            buf[pos] = static_cast<uint8_t>(kInt8[rand_below(afl, sizeof(kInt8))]);
        } else if (pick == 1 || len < 4) {
            const size_t p = std::min(pos, len - 2);
            afl_insert16(buf, static_cast<u32>(p),
                         static_cast<u16>(kInt16[rand_below(afl, sizeof(kInt16) / 2)]));
        } else {
            const size_t p = std::min(pos, len - 4);
            afl_insert32(buf, static_cast<u32>(p),
                         static_cast<u32>(kInt32[rand_below(afl, sizeof(kInt32) / 4)]));
        }
        return len;
    }
    case OP_RAND_BYTE: {
        const size_t pos = rand_below(afl, static_cast<u32>(len));
        buf[pos] = static_cast<uint8_t>(32 + rand_below(afl, 95));
        return len;
    }
    case OP_BLK_DEL: {
        if (len <= 2) return len;
        const size_t delLen = 1 + rand_below(afl, static_cast<u32>(std::min<size_t>(len - 1, 64)));
        const size_t pos = rand_below(afl, static_cast<u32>(len - delLen + 1));
        std::memmove(buf + pos, buf + pos + delLen, len - pos - delLen);
        return len - delLen;
    }
    case OP_BLK_CLONE: {
        if (len + 4 >= maxLen) return len;
        const size_t blkLen = 1 + rand_below(afl, static_cast<u32>(std::min<size_t>(len, std::min<size_t>(64, maxLen - len))));
        const size_t src = rand_below(afl, static_cast<u32>(len - blkLen + 1));
        const size_t dst = rand_below(afl, static_cast<u32>(len + 1));
        std::vector<uint8_t> tmp(buf + src, buf + src + blkLen);
        std::memmove(buf + dst + blkLen, buf + dst, len - dst);
        std::memcpy(buf + dst, tmp.data(), blkLen);
        return len + blkLen;
    }
    case OP_BLK_OVERWRITE: {
        if (len < 4) return len;
        const size_t blkLen = 1 + rand_below(afl, static_cast<u32>(std::min<size_t>(len / 2, 48)));
        const size_t src = rand_below(afl, static_cast<u32>(len - blkLen + 1));
        const size_t dst = rand_below(afl, static_cast<u32>(len - blkLen + 1));
        std::memmove(buf + dst, buf + src, blkLen);
        return len;
    }
    case OP_DICT_INSERT: {
        if (dict.empty()) return len;
        const auto &tok = dict[rand_below(afl, static_cast<u32>(dict.size()))];
        if (tok.empty() || len + tok.size() > maxLen) return len;
        const size_t pos = rand_below(afl, static_cast<u32>(len + 1));
        std::memmove(buf + pos + tok.size(), buf + pos, len - pos);
        std::memcpy(buf + pos, tok.data(), tok.size());
        return len + tok.size();
    }
    case OP_DICT_OVERWRITE: {
        if (dict.empty()) return len;
        const auto &tok = dict[rand_below(afl, static_cast<u32>(dict.size()))];
        if (tok.empty() || tok.size() > len) return len;
        const size_t pos = rand_below(afl, static_cast<u32>(len - tok.size() + 1));
        std::memcpy(buf + pos, tok.data(), tok.size());
        return len;
    }
    case OP_SPLICE: {
        if (donor.size() < 4 || len < 4) return len;
        const size_t p1 = rand_below(afl, static_cast<u32>(len));
        const size_t p2 = rand_below(afl, static_cast<u32>(donor.size()));
        const size_t tail = std::min<size_t>(donor.size() - p2, maxLen - p1);
        std::memcpy(buf + p1, donor.data() + p2, tail);
        return std::max<size_t>(1, p1 + tail);
    }
    case OP_ASCII_NUM: {
        // Locate an ASCII digit run and mutate to boundary numbers (0, 1, -1, 127, 256, 65536, 999999)
        size_t start = len;
        for (size_t tries = 0; tries < 8; ++tries) {
            size_t p = rand_below(afl, static_cast<u32>(len));
            if (buf[p] >= '0' && buf[p] <= '9') {
                while (p > 0 && buf[p - 1] >= '0' && buf[p - 1] <= '9') --p;
                start = p;
                break;
            }
        }
        if (start >= len) return len;
        size_t end = start;
        while (end < len && buf[end] >= '0' && buf[end] <= '9') ++end;
        static constexpr const char *kBounds[] = {
            "0", "1", "2", "7", "8", "15", "16", "31", "32", "63", "64",
            "127", "128", "255", "256", "1024", "65535", "2147483647", "999999999"
        };
        const char *rep = kBounds[rand_below(afl, sizeof(kBounds) / sizeof(kBounds[0]))];
        const size_t rLen = std::strlen(rep);
        const size_t oldLen = end - start;
        if (len - oldLen + rLen > maxLen) return len;
        std::memmove(buf + start + rLen, buf + end, len - end);
        std::memcpy(buf + start, rep, rLen);
        return len - oldLen + rLen;
    }
    case OP_REDQUEEN_I2S:
        return applyRedQueenI2S(buf, len, maxLen, cmpStart, cmpEnd, afl);
    case OP_AFL_HAVOC: {
        u8 *sp = donor.size() > 1 ? const_cast<u8 *>(donor.data()) : nullptr;
        return stag_afl_mutate(afl, buf, static_cast<u32>(len), 1 + rand_below(afl, 5),
                              buf[0] != 0x01, rand_below(afl, 2) != 0, sp,
                              static_cast<u32>(donor.size()), static_cast<u32>(maxLen));
    }
    case OP_SYNTH_STRUCT: {
        if (buf[0] == 0x01 && rand_below(afl, 3) == 0) {
            std::string txt = stag::fuzz::synthesizeStagProgram(buf, len);
            const size_t nl = std::min<size_t>(txt.size(), maxLen);
            std::memcpy(buf, txt.data(), nl);
            return nl;
        }
        const size_t nl = std::min<size_t>(20 + rand_below(afl, 44), maxLen);
        buf[0] = 0x01;
        for (size_t k = 1; k < nl; ++k) buf[k] = static_cast<uint8_t>(rand_below(afl, 256));
        return nl;
    }
    default:
        return len;
    }
}

} // namespace

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    initOracleFromEnv("MOPT_REDQUEEN");
    gArtifactPrefix = wa.artifactPrefix;
    installCrashHandlers();

    afl_state_t afl{};
    rand_set_seed(&afl, wa.seed ^ 0x4D4F505452515534ULL);
    mopt_adaptive_init(&afl);
    afl.mopt_adaptive.enabled = 1;

    // Static prior table emphasizing RedQueen I2S, Dict, ASCII-num, Splice, and AFL Havoc
    static constexpr u32 kStaticPrior[] = {
        OP_BITFLIP, OP_BYTEFLIP, OP_ARITH8, OP_ARITH16_32, OP_INTERESTING,
        OP_RAND_BYTE, OP_BLK_DEL, OP_BLK_CLONE, OP_BLK_OVERWRITE,
        OP_DICT_INSERT, OP_DICT_INSERT, OP_DICT_OVERWRITE,
        OP_SPLICE, OP_SPLICE, OP_ASCII_NUM, OP_ASCII_NUM,
        OP_REDQUEEN_I2S, OP_REDQUEEN_I2S, OP_REDQUEEN_I2S,
        OP_AFL_HAVOC, OP_AFL_HAVOC, OP_SYNTH_STRUCT
    };
    static constexpr u32 kPriorLen = sizeof(kStaticPrior) / sizeof(kStaticPrior[0]);

    auto dict = loadDictionary(wa.dictFile);
    std::vector<extra_data> extraArr;
    extraArr.reserve(dict.size());
    for (auto &t : dict) {
        extraArr.push_back(extra_data{t.data(), static_cast<u32>(t.size()), 0});
    }
    afl.extras = extraArr.empty() ? nullptr : extraArr.data();
    afl.extras_cnt = static_cast<u32>(extraArr.size());

    CoverageTracker cov;
    cov.init();
    std::vector<CorpusItem> corpus;
    std::unordered_set<uint64_t> seenHashes;
    syncCorpusFromDisk(wa.corpusDir, wa.maxLen, corpus, seenHashes);

    if (corpus.empty()) {
        for (uint32_t i = 0; i < 24; ++i) {
            std::vector<uint8_t> seed(40);
            seed[0] = 0x01;
            for (size_t k = 1; k < seed.size(); ++k) seed[k] = static_cast<uint8_t>(rand_below(&afl, 256));
            const uint64_t h = fnv1a64(std::string_view(reinterpret_cast<const char *>(seed.data()), seed.size()));
            if (seenHashes.insert(h).second) corpus.push_back(CorpusItem{std::move(seed), h, 8});
        }
    }

    auto wd = startWatchdog(wa.timeoutSec);
    const auto startTp = std::chrono::steady_clock::now();
    auto lastSyncTp = startTp;
    auto lastPrintTp = startTp;

    auto runOne = [&](const uint8_t *buf, size_t len) -> uint32_t {
        cov.resetRunCounters();
        gCurInputData = buf;
        gCurInputSize = len;
        gActiveStartMs.store(steadyNowMs(), std::memory_order_relaxed);
        gInTarget.store(true, std::memory_order_release);

        executeStrictCompilerOracle(buf, len);

        gInTarget.store(false, std::memory_order_release);
        return cov.harvestNewFeatures();
    };

    for (auto &item : corpus) {
        (void)runOne(item.data.data(), item.data.size());
    }

    std::fprintf(stderr, "#0\tINITED ft: %llu corp: %zu exec/s: 0\n",
                 static_cast<unsigned long long>(cov.totalFeatures()), corpus.size());
    std::fflush(stderr);

    std::vector<uint8_t> workBuf(wa.maxLen + 256);
    uint32_t lastCmpStart = 0;
    uint32_t lastCmpEnd = 0;

    uint64_t iter = 0;
    uint64_t stageFinds = 0;
    uint64_t stageExecs = 0;
    auto stageStartTp = startTp;

    while (iter < wa.runs) {
        if (wa.maxTimeSec > 0 && (iter & 63) == 0) {
            const double el = std::chrono::duration<double>(
                                  std::chrono::steady_clock::now() - startTp)
                                  .count();
            if (el >= static_cast<double>(wa.maxTimeSec)) break;
        }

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

        // Select contextual MOpt-Adaptive operator table (`mopt_ctx_index` + `mopt_choose_array`)
        const u32 ctxIdx = mopt_ctx_index(isStructSeed ? 2 : 1, (iter & 1) ? 1 : 0);
        afl.mopt_adaptive.cur_ctx = ctxIdx;
        mopt_round_reset(&afl);

        u32 lutLen = 0;
        const u32 *lut = mopt_choose_array(&afl, ctxIdx, kStaticPrior, kPriorLen, &lutLen);

        const u32 numOps = 1 + rand_below(&afl, 5);
        for (u32 s = 0; s < numOps && curLen > 0; ++s) {
            const u32 op = lut[rand_below(&afl, lutLen)] % NUM_MOPT_OPS;
            mopt_record_use(&afl, op);
            curLen = applySingleMoptOp(op, workBuf.data(), curLen, wa.maxLen, donor.data, dict,
                                       lastCmpStart, lastCmpEnd, &afl);
        }

        if (curLen == 0) continue;

        const uint32_t cmpBefore = gCmpRingWrite.load(std::memory_order_relaxed);
        const uint32_t gained = runOne(workBuf.data(), curLen);
        const uint32_t cmpAfter = gCmpRingWrite.load(std::memory_order_relaxed);
        if (cmpAfter > cmpBefore) {
            lastCmpStart = cmpBefore;
            lastCmpEnd = cmpAfter;
        }

        ++iter;
        ++stageExecs;
        mopt_commit_round(&afl, gained > 0 ? 1 : 0);

        if (gained > 0) {
            ++stageFinds;
            const uint64_t h = fnv1a64(std::string_view(
                reinterpret_cast<const char *>(workBuf.data()), curLen));
            if (seenHashes.insert(h).second) {
                std::vector<uint8_t> saved(workBuf.data(), workBuf.data() + curLen);
                corpus.push_back(CorpusItem{std::move(saved), h, 10});
                if (!wa.noCorpusWrite && (corpus.size() <= 256 || gained >= 2)) {
                    saveToSharedCorpus(wa.corpusDir, "mopt_rq", workBuf.data(), curLen, h);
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

        // Periodically rebuild MOpt-Adaptive LUTs and update explore/exploit policy arm!
        if (stageExecs >= 128) {
            const auto now = std::chrono::steady_clock::now();
            const u64 us = static_cast<u64>(std::max<int64_t>(
                1, std::chrono::duration_cast<std::chrono::microseconds>(now - stageStartTp).count()));
            mopt_stage_account(&afl, ctxIdx, stageFinds, us, stageExecs);
            struct mopt_ctx *c = &afl.mopt_adaptive.ctx[ctxIdx];
            mopt_rebuild_ctx(c, kStaticPrior, kPriorLen);
            c->last_rebuild_execs = iter;
            mopt_policy_update(c);
            stageFinds = 0;
            stageExecs = 0;
            stageStartTp = now;
        }
    }

    gWatchdogStop.store(true, std::memory_order_relaxed);
    if (wd.joinable()) wd.join();
    (void)__llvm_profile_write_file();

    const double el = std::max(0.001, std::chrono::duration<double>(
                                          std::chrono::steady_clock::now() - startTp)
                                          .count());
    std::fprintf(stderr, "#%llu\tDONE   ft: %llu corp: %zu exec/s: %llu\n",
                 static_cast<unsigned long long>(iter),
                 static_cast<unsigned long long>(cov.totalFeatures()), corpus.size(),
                 static_cast<unsigned long long>(static_cast<double>(iter) / el));
    std::fflush(stderr);
    return 0;
}
