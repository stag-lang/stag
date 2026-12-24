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

// Engine #5: AutoTokens Token-Level Structural Fuzzer (AFL++ AutoTokens Architecture)
// Uses Stag's exact Lexer to tokenize evolving corpus programs into token-ID streams,
// maintains a live cross-engine token vocabulary, and performs 10 structural token-level
// mutations (replace, insert, delete, swap, duplicate, cross-corpus token splice, delimiter
// wrap, keyword/operator swap, hint injection, block-style flip) with SanCov feedback.

#include "stag_sancov_engine.hpp"

extern "C" {
#include "afl-fuzz.h"
}

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

struct TokenVocab {
    std::unordered_map<std::string, uint32_t> strToId;
    std::vector<std::string> idToStr;

    uint32_t intern(const std::string &tok) {
        if (tok.empty() || tok.size() > 64) return 0;
        auto it = strToId.find(tok);
        if (it != strToId.end()) return it->second;
        if (idToStr.size() >= 8192) return 0;
        const uint32_t id = static_cast<uint32_t>(idToStr.size());
        idToStr.push_back(tok);
        strToId.emplace(tok, id);
        return id;
    }

    void seedStagKeywords() {
        static constexpr const char *kSeedToks[] = {
            "func", "const", "static", "var", "record", "choice", "trait", "attach",
            "extern", "packed", "union", "type", "pub", "in", "mut", "self", "Self",
            "if", "elif", "else", "then", "match", "case", "for", "while", "loop",
            "break", "continue", "return", "defer", "errdefer", "zone", "do", "pass",
            "use", "as", "and", "or", "not", "true", "false", "null", "unit",
            "sizeof", "alignof", "static_assert", "fields_of", "variants_of",
            "TARGET_OS", "TARGET_ARCH", "TARGET_PTR_BITS", "type_name", "field_count",
            "variant_count", "is_int", "is_record", "has_field", "has_method",
            "asm", "volatile", "test", "i8", "i16", "i32",
            "i64", "u8", "u16", "u32", "u64", "f32", "f64", "bool", "str", "char",
            ":=", ":", ";", ",", ".", "..", "..=", "->", "|>", "?", "??", "(", ")", "[", "]",
            "{", "}", "+", "-", "*", "/", "%", "&", "|", "^", "~", "!", "<<", ">>",
            "==", "!=", "<", "<=", ">", ">=", "=", "+=", "-=", "*=", "/=", "%=",
            "&=", "|=", "^=", "<<=", ">>=", "@parallel", "@noparallel", "@vectorize",
            "@novectorize", "@unroll", "@inline", "@noinline", "@hot", "@cold",
            "@pure", "@likely", "@unlikely", "@nonnull", "@bounds", "@disjoint",
            "@requires", "@ensures", "@invariant", "@decreases", "@trusted", "@critical",
            "\n", "    ", "0", "1", "2", "16", "-1"
        };
        for (const char *t : kSeedToks) (void)intern(t);
    }
};

std::vector<uint32_t> tokenizeProgram(const std::string &src, TokenVocab &vocab) {
    std::vector<uint32_t> ids;
    if (src.empty()) return ids;
    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    const stag::FileId fid = sm.addBuffer("<tok.stag>", src);
    stag::Lexer lex(fid, sm.getFile(fid)->content, diags);
    auto toks = lex.tokenize();
    ids.reserve(toks.size());
    for (const auto &tk : toks) {
        if (tk.kind == stag::TokenKind::Eof) break;
        if (tk.kind == stag::TokenKind::Newline) {
            ids.push_back(vocab.intern("\n"));
            continue;
        }
        if (!tk.text.empty()) {
            ids.push_back(vocab.intern(std::string(tk.text)));
        }
    }
    return ids;
}

bool needsSpaceBetween(const std::string &a, const std::string &b) {
    if (a.empty() || b.empty()) return false;
    if (a == "\n" || b == "\n" || a == "    ") return false;
    const char ca = a.back();
    const char cb = b.front();
    if (ca == '(' || ca == '[' || ca == '.' || cb == ')' || cb == ']' || cb == ',' || cb == ';') {
        return false;
    }
    if (ca == '@' && (std::isalnum(static_cast<unsigned char>(cb)) || cb == '_')) return false;
    return true;
}

std::string detokenize(const std::vector<uint32_t> &ids, const TokenVocab &vocab, size_t maxLen) {
    std::string out;
    out.reserve(std::min<size_t>(maxLen, ids.size() * 5 + 16));
    int indent = 0;
    bool atLineStart = true;
    std::string prev;
    for (uint32_t id : ids) {
        if (id >= vocab.idToStr.size()) continue;
        const std::string &tok = vocab.idToStr[id];
        if (tok == "\n") {
            if (prev == ":") ++indent;
            out.push_back('\n');
            atLineStart = true;
            prev = tok;
            if (out.size() >= maxLen) break;
            continue;
        }
        if ((tok == "}" || tok == "end" || tok == "else" || tok == "elif") && indent > 0) --indent;
        if (atLineStart) {
            for (int i = 0; i < std::min(indent, 8); ++i) out += "    ";
            atLineStart = false;
        } else if (needsSpaceBetween(prev, tok)) {
            out.push_back(' ');
        }
        if (out.size() + tok.size() > maxLen) break;
        out += tok;
        if (tok == "{") ++indent;
        prev = tok;
    }
    return out;
}

} // namespace

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    initOracleFromEnv("AUTOTOKENS");
    gArtifactPrefix = wa.artifactPrefix;
    installCrashHandlers();

    afl_state_t afl{};
    rand_set_seed(&afl, wa.seed ^ 0x4155544F544F4B35ULL);

    TokenVocab vocab;
    vocab.seedStagKeywords();
    auto dict = loadDictionary(wa.dictFile);
    for (const auto &t : dict) {
        std::string s(reinterpret_cast<const char *>(t.data()), t.size());
        (void)vocab.intern(s);
    }

    CoverageTracker cov;
    cov.init();
    std::vector<CorpusItem> corpus;
    std::vector<std::vector<uint32_t>> tokenStreams;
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

    auto materializeText = [](const CorpusItem &it) -> std::string {
        if (!it.data.empty() && it.data[0] == 0x01) {
            return synthesizeStagProgram(it.data.data(), it.data.size());
        }
        return std::string(reinterpret_cast<const char *>(it.data.data()), it.data.size());
    };

    auto ensureTokenStreams = [&]() {
        while (tokenStreams.size() < corpus.size()) {
            const auto &it = corpus[tokenStreams.size()];
            tokenStreams.push_back(tokenizeProgram(materializeText(it), vocab));
        }
    };
    ensureTokenStreams();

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

    static constexpr const char *kOpSwaps[] = {
        "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "==", "!=", "<=", ">=",
        "+=", "-=", "*=", "/=", "and", "or", "|>"
    };
    static constexpr const char *kHints[] = {
        "@parallel", "@noparallel", "@vectorize", "@novectorize", "@inline",
        "@noinline", "@hot", "@cold", "@pure", "@likely", "@unlikely"
    };

    uint64_t iter = 0;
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
                ensureTokenStreams();
                lastSyncTp = now;
            }
        }

        const size_t nCorp = tokenStreams.size();
        const size_t pIdx =
            (rand_below(&afl, 100) < 40 && nCorp > 8)
                ? (nCorp - 1 - rand_below(&afl, static_cast<u32>(std::min<size_t>(nCorp, 32))))
                : rand_below(&afl, static_cast<u32>(nCorp));
        std::vector<uint32_t> toks = tokenStreams[pIdx];
        if (toks.empty()) {
            std::vector<uint8_t> tmp(32);
            tmp[0] = 0x01;
            for (size_t k = 1; k < tmp.size(); ++k) tmp[k] = static_cast<uint8_t>(rand_below(&afl, 256));
            toks = tokenizeProgram(synthesizeStagProgram(tmp.data(), tmp.size()), vocab);
        }

        const uint32_t nMuts = 1 + rand_below(&afl, 6);
        const uint32_t vSz = static_cast<uint32_t>(vocab.idToStr.size());

        for (uint32_t m = 0; m < nMuts && !toks.empty() && toks.size() < 2048; ++m) {
            const uint32_t kind = rand_below(&afl, 10);
            switch (kind) {
            case 0: { // Token replace
                const size_t pos = rand_below(&afl, static_cast<u32>(toks.size()));
                toks[pos] = rand_below(&afl, vSz);
                break;
            }
            case 1: { // Token insert
                const size_t pos = rand_below(&afl, static_cast<u32>(toks.size() + 1));
                const uint32_t cnt = 1 + rand_below(&afl, 4);
                for (uint32_t k = 0; k < cnt; ++k) {
                    toks.insert(toks.begin() + static_cast<ptrdiff_t>(pos), rand_below(&afl, vSz));
                }
                break;
            }
            case 2: { // Token range delete
                if (toks.size() > 4) {
                    const size_t delN = 1 + rand_below(&afl, static_cast<u32>(std::min<size_t>(toks.size() - 2, 12)));
                    const size_t pos = rand_below(&afl, static_cast<u32>(toks.size() - delN + 1));
                    toks.erase(toks.begin() + static_cast<ptrdiff_t>(pos),
                               toks.begin() + static_cast<ptrdiff_t>(pos + delN));
                }
                break;
            }
            case 3: { // Token swap
                const size_t a = rand_below(&afl, static_cast<u32>(toks.size()));
                const size_t b = rand_below(&afl, static_cast<u32>(toks.size()));
                std::swap(toks[a], toks[b]);
                break;
            }
            case 4: { // Token slice duplicate (stress nesting / duplicate declarations)
                const size_t slLen = 1 + rand_below(&afl, static_cast<u32>(std::min<size_t>(toks.size(), 16)));
                const size_t src = rand_below(&afl, static_cast<u32>(toks.size() - slLen + 1));
                const size_t dst = rand_below(&afl, static_cast<u32>(toks.size() + 1));
                std::vector<uint32_t> slice(toks.begin() + static_cast<ptrdiff_t>(src),
                                            toks.begin() + static_cast<ptrdiff_t>(src + slLen));
                toks.insert(toks.begin() + static_cast<ptrdiff_t>(dst), slice.begin(), slice.end());
                break;
            }
            case 5: { // Cross-corpus token splice!
                const auto &donor = tokenStreams[rand_below(&afl, static_cast<u32>(nCorp))];
                if (donor.size() >= 4) {
                    const size_t dLen = 2 + rand_below(&afl, static_cast<u32>(std::min<size_t>(donor.size() - 1, 32)));
                    const size_t dPos = rand_below(&afl, static_cast<u32>(donor.size() - dLen + 1));
                    const size_t dst = rand_below(&afl, static_cast<u32>(toks.size() + 1));
                    toks.insert(toks.begin() + static_cast<ptrdiff_t>(dst),
                                donor.begin() + static_cast<ptrdiff_t>(dPos),
                                donor.begin() + static_cast<ptrdiff_t>(dPos + dLen));
                }
                break;
            }
            case 6: { // Delimiter-balanced wrap: `( ... )`, `{ ... }`, `do { ... }`
                const size_t wLen = 1 + rand_below(&afl, static_cast<u32>(std::min<size_t>(toks.size(), 12)));
                const size_t pos = rand_below(&afl, static_cast<u32>(toks.size() - wLen + 1));
                const u32 style = rand_below(&afl, 3);
                const uint32_t openId = vocab.intern(style == 0 ? "(" : (style == 1 ? "{" : "["));
                const uint32_t closeId = vocab.intern(style == 0 ? ")" : (style == 1 ? "}" : "]"));
                toks.insert(toks.begin() + static_cast<ptrdiff_t>(pos + wLen), closeId);
                toks.insert(toks.begin() + static_cast<ptrdiff_t>(pos), openId);
                if (style == 1 && rand_below(&afl, 2) == 0) {
                    toks.insert(toks.begin() + static_cast<ptrdiff_t>(pos), vocab.intern("do"));
                }
                break;
            }
            case 7: { // Operator substitution
                const size_t pos = rand_below(&afl, static_cast<u32>(toks.size()));
                const char *op = kOpSwaps[rand_below(&afl, sizeof(kOpSwaps) / sizeof(kOpSwaps[0]))];
                toks[pos] = vocab.intern(op);
                break;
            }
            case 8: { // Hint injection
                const size_t pos = rand_below(&afl, static_cast<u32>(toks.size() + 1));
                const char *h = kHints[rand_below(&afl, sizeof(kHints) / sizeof(kHints[0]))];
                toks.insert(toks.begin() + static_cast<ptrdiff_t>(pos), vocab.intern(h));
                break;
            }
            default: { // Semicolon / `end` / newline toggle
                const size_t pos = rand_below(&afl, static_cast<u32>(toks.size() + 1));
                const u32 k = rand_below(&afl, 3);
                toks.insert(toks.begin() + static_cast<ptrdiff_t>(pos),
                            vocab.intern(k == 0 ? ";" : (k == 1 ? "end" : "\n")));
                break;
            }
            }
        }

        std::string outSrc = detokenize(toks, vocab, wa.maxLen);
        if (outSrc.empty()) continue;

        const uint32_t gained =
            runOne(reinterpret_cast<const uint8_t *>(outSrc.data()), outSrc.size());
        ++iter;

        if (gained > 0) {
            const uint64_t h = fnv1a64(outSrc);
            if (seenHashes.insert(h).second) {
                std::vector<uint8_t> saved(outSrc.begin(), outSrc.end());
                corpus.push_back(CorpusItem{std::move(saved), h, 10});
                tokenStreams.push_back(std::move(toks));
                if (!wa.noCorpusWrite && (corpus.size() <= 256 || gained >= 2)) {
                    saveToSharedCorpus(wa.corpusDir, "autotok",
                                       reinterpret_cast<const uint8_t *>(outSrc.data()),
                                       outSrc.size(), h);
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
                 static_cast<unsigned long long>(iter),
                 static_cast<unsigned long long>(cov.totalFeatures()), corpus.size(),
                 static_cast<unsigned long long>(static_cast<double>(iter) / el));
    std::fflush(stderr);
    return 0;
}
