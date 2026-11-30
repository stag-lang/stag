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

// Engine #6: Official HexHive Gramatron (ISSTA '21) PDA Grammar Fuzzer + Superion AST-Subtree Splicer
// Combines:
//   - Official third-party Gramatron C engine (`gramfuzz-helpers.c`, `gramfuzz-mutators.c`,
//     `gramfuzz-rng.c`, `gramfuzz-util.c`) running PDA automaton generation, random grammar
//     re-walks (`performRandomMutation`), state-matched walk splicing (`performSpliceOne`),
//     and recursive rule pumping (`get_dupes` + `doMult`) over an in-memory Stag CFG PDA!
//   - Live Superion-style AST-Subtree Splicer that parses real Stag corpus programs via Stag's
//     own Lexer & Parser, harvests exact AST declaration & statement spans into a live pool,
//     and performs valid cross-file AST subtree splicing & recombination!

#include "stag_sancov_engine.hpp"

extern "C" {
#include "afl-fuzz.h"
#include "gramfuzz.h"
#include "gramfuzz-rng.h"
}

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

// Globals `global_afl`, `init_state`, `curr_state`, `final_state`, `numstates`
// are defined directly inside official third-party `gramfuzz-util.c`.

namespace {

// Safe cleanup matching Gramatron's malloc layout (avoiding upstream freeArray bug)
void destroyWalk(Array *arr) {
    if (!arr) return;
    if (arr->start) std::free(arr->start);
    std::free(arr);
}

void destroyCandidate(Candidate *c) {
    if (!c) return;
    if (c->statemap) {
        for (int s = 0; s < numstates; ++s) {
            if (c->statemap[s].nums) utarray_free(c->statemap[s].nums);
        }
        std::free(c->statemap);
    }
    destroyWalk(c->walk);
    std::free(c);
}

std::string renderWalk(const Array *walk, size_t maxLen) {
    if (!walk || walk->used == 0) return {};
    std::string out;
    out.reserve(std::min<size_t>(maxLen, walk->inputlen + 16));
    for (size_t i = 0; i < walk->used; ++i) {
        const terminal &t = walk->start[i];
        if (!t.symbol || t.symbol_len == 0) continue;
        if (out.size() + t.symbol_len > maxLen) break;
        out.append(t.symbol, t.symbol_len);
    }
    return out;
}

// Build a rich in-memory Pushdown Automaton (PDA) for Stag's grammar consumed by official Gramatron!
struct StagPdaBuilder {
    struct Edge {
        int dest;
        std::string term;
    };
    std::vector<std::vector<Edge>> states;
    std::vector<state> cStates;
    std::vector<std::vector<trigger>> cTriggers;

    int addState() {
        states.emplace_back();
        return static_cast<int>(states.size() - 1);
    }
    void addEdge(int from, int to, const char *term) {
        states[from].push_back(Edge{to, term});
    }

    state *finalize(int startId, int endId) {
        init_state = startId;
        curr_state = startId;
        final_state = endId;
        numstates = static_cast<int>(states.size());
        cStates.resize(states.size());
        cTriggers.resize(states.size());
        for (size_t s = 0; s < states.size(); ++s) {
            cTriggers[s].resize(states[s].size());
            for (size_t e = 0; e < states[s].size(); ++e) {
                cTriggers[s][e].id = nullptr;
                cTriggers[s][e].dest = states[s][e].dest;
                cTriggers[s][e].term = const_cast<char *>(states[s][e].term.c_str());
                cTriggers[s][e].term_len = states[s][e].term.size();
            }
            cStates[s].state_name = static_cast<int>(s);
            cStates[s].trigger_len = static_cast<int>(cTriggers[s].size());
            cStates[s].ptr = cTriggers[s].empty() ? nullptr : cTriggers[s].data();
        }
        return cStates.data();
    }
};

void buildStagGrammarPda(StagPdaBuilder &b, state *&outPda) {
    // States:
    //   S_START -> S_DECL_LOOP -> S_MAIN_HDR -> S_STMT_LOOP -> S_MAIN_RET -> S_FINAL
    const int sStart = b.addState();
    const int sDeclLoop = b.addState();
    const int sMainHdr = b.addState();
    const int sStmtLoop = b.addState();
    const int sExprLhs = b.addState();
    const int sExprOp = b.addState();
    const int sExprRhs = b.addState();
    const int sMainRet = b.addState();
    const int sFinal = b.addState();

    // Optional header / const / static / extern declarations
    b.addEdge(sStart, sDeclLoop, "const G_N: i64 = 8\n");
    b.addEdge(sStart, sDeclLoop, "static var G_S: i64 = 3\n");
    b.addEdge(sStart, sDeclLoop, "record Pt { x: i64; y: i64 }\n");
    b.addEdge(sStart, sDeclLoop, "choice Res { Ok(i64); Err(i32) }\n");
    b.addEdge(sStart, sDeclLoop, "extern record CS { a: i32; b: f32 }\nextern \"C\" func c_id(s: CS) -> CS = s\n");

    // Recursive top-level declaration loop (Gramatron `doMult` pumps this!)
    b.addEdge(sDeclLoop, sDeclLoop, "const func cf(n: i64) -> i64 { if n <= 1 { return 1 }; return n + cf(n - 1) }\n");
    b.addEdge(sDeclLoop, sDeclLoop, "@inline\nfunc helper(a: i64, b: i64 = 5) -> i64 = a * 2 + b\n");
    b.addEdge(sDeclLoop, sDeclLoop, "@pure\nfunc k_map(dst: []mut i64, src: []i64) { @parallel for i in 0..dst.len { dst[i] = src[i] + i } }\n");
    b.addEdge(sDeclLoop, sDeclLoop, "trait Score { func val(in self) -> i64 }\nattach i64 : Score { func val(in self) -> i64 = *self + 1 }\n");
    b.addEdge(sDeclLoop, sDeclLoop, "func gen_id[T](x: T) -> T = x\n");
    b.addEdge(sDeclLoop, sDeclLoop, "extern packed record CP9 { t: u8; v: i64 }\nextern \"C\" func c_p9(p: CP9) -> CP9 = p\n");
    b.addEdge(sDeclLoop, sMainHdr, "func main() -> i32 {\n    var acc: i64 = 7\n");
    b.addEdge(sDeclLoop, sMainHdr, "func main() -> i32 {\n    var acc: i64 = 1\n    var arr: [4]i64 = [1, 2, 3, 4]\n");

    b.addEdge(sMainHdr, sStmtLoop, "    defer acc += 1\n");
    b.addEdge(sMainHdr, sStmtLoop, "    tup := (acc, (acc + 2, true))\n    (a0, (a1, a2)) := tup\n");
    b.addEdge(sMainHdr, sStmtLoop, "    ");

    // Recursive statement loop inside main()
    b.addEdge(sStmtLoop, sExprLhs, "    acc += ");
    b.addEdge(sStmtLoop, sExprLhs, "    acc ^= ");
    b.addEdge(sStmtLoop, sStmtLoop, "    @parallel for i in 0..8 { acc += 0 }\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    zone z { p := z.alloc[i64](8); for i in 0..8 { p[i] = i + acc }; acc += p[2] }\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    acc += match { case acc > 10: 1; case acc < 0: -1; else: 0 }\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    @lp: while acc < 20 { acc += 3; if acc > 15 { break @lp } }\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    f := |x: i64| -> i64: x * 2 + acc\n    acc += f(4)\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    acc += if @likely(acc > 0) then 2 else -2\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    lv := @bk: loop { break @bk (acc & 15) }\n    acc += lv\n");
    b.addEdge(sStmtLoop, sStmtLoop, "    acc += do { tmp := acc * 3; tmp >> 1 }\n");
    b.addEdge(sStmtLoop, sMainRet, "    return (acc & 127) as i32\n}\n");

    // Expression sub-automaton
    b.addEdge(sExprLhs, sExprOp, "acc");
    b.addEdge(sExprLhs, sExprOp, "(acc & 63)");
    b.addEdge(sExprLhs, sExprOp, "(sizeof(i64) as i64)");
    b.addEdge(sExprLhs, sExprOp, "(~acc)");
    b.addEdge(sExprLhs, sExprOp, "(- -acc)");

    b.addEdge(sExprOp, sExprRhs, " + ");
    b.addEdge(sExprOp, sExprRhs, " - ");
    b.addEdge(sExprOp, sExprRhs, " * ");
    b.addEdge(sExprOp, sExprRhs, " ^ ");
    b.addEdge(sExprOp, sExprRhs, " | ");

    b.addEdge(sExprRhs, sExprOp, "3");
    b.addEdge(sExprRhs, sStmtLoop, "1\n");
    b.addEdge(sExprRhs, sStmtLoop, "(acc >> 1)\n");
    b.addEdge(sExprRhs, sStmtLoop, "(if acc > 0 then 5 else 2)\n");

    b.addEdge(sMainRet, sFinal, "");
    outPda = b.finalize(sStart, sFinal);
}

// Live Superion-style AST-Subtree Fragment Pool extracted using Stag's own Parser!
struct AstSubtreePool {
    std::vector<std::string> topDecls;
    std::vector<std::string> stmts;

    void harvestFromSource(const std::string &src) {
        if (src.empty() || src.size() > 8192) return;
        stag::SourceManager sm;
        stag::DiagnosticEngine diags;
        const stag::FileId fid = sm.addBuffer("<ast.stag>", src);
        stag::Lexer lex(fid, sm.getFile(fid)->content, diags);
        auto toks = lex.tokenize();
        if (diags.hasErrors()) return;
        stag::Parser parser(std::move(toks), diags);
        stag::ast::Program prog = parser.parseProgram();
        if (diags.hasErrors()) return;

        auto pushSpan = [&](std::vector<std::string> &dst, stag::Span sp, size_t maxCap) {
            if (dst.size() >= maxCap) return;
            if (sp.begin < sp.end && sp.end <= src.size() && (sp.end - sp.begin) <= 1024) {
                dst.emplace_back(src.substr(sp.begin, sp.end - sp.begin));
            }
        };

        for (const auto &r : prog.records) pushSpan(topDecls, r.span, 256);
        for (const auto &c : prog.choices) pushSpan(topDecls, c.span, 256);
        for (const auto &t : prog.traits) pushSpan(topDecls, t.span, 256);
        for (const auto &k : prog.constants) pushSpan(topDecls, k.span, 256);
        for (const auto &fn : prog.functions) {
            if (fn.name != "main") pushSpan(topDecls, fn.span, 256);
            if (fn.body) {
                if (const auto *blk = std::get_if<std::unique_ptr<stag::ast::BlockExpr>>(&fn.body->node);
                    blk && *blk) {
                    for (const auto &st : (*blk)->stmts) {
                        if (st) pushSpan(stmts, st->span, 512);
                    }
                }
            }
        }
    }

    std::string spliceIntoProgram(const std::string &baseSrc, afl_state_t *afl, size_t maxLen) const {
        if (baseSrc.empty() || (topDecls.empty() && stmts.empty())) return baseSrc;
        std::string out = baseSrc;
        if (!topDecls.empty() && rand_below(afl, 2) == 0) {
            const auto &decl = topDecls[rand_below(afl, static_cast<u32>(topDecls.size()))];
            const size_t mainPos = out.find("func main");
            if (mainPos != std::string::npos && out.size() + decl.size() + 2 <= maxLen) {
                out.insert(mainPos, decl + "\n");
            }
        }
        if (!stmts.empty() && rand_below(afl, 100) < 75) {
            const auto &st = stmts[rand_below(afl, static_cast<u32>(stmts.size()))];
            const size_t retPos = out.rfind("return ");
            if (retPos != std::string::npos && out.size() + st.size() + 8 <= maxLen) {
                out.insert(retPos, st + "\n    ");
            }
        }
        return out;
    }
};

} // namespace

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    initOracleFromEnv("GRAMATRON_AST");
    gArtifactPrefix = wa.artifactPrefix;
    installCrashHandlers();

    afl_state_t afl{};
    rand_set_seed(&afl, wa.seed ^ 0x4752414D41545236ULL);
    global_afl = &afl;

    StagPdaBuilder pdaBuilder;
    state *pda = nullptr;
    buildStagGrammarPda(pdaBuilder, pda);

    CoverageTracker cov;
    cov.init();
    std::vector<CorpusItem> corpus;
    std::unordered_set<uint64_t> seenHashes;
    syncCorpusFromDisk(wa.corpusDir, wa.maxLen, corpus, seenHashes);

    // Maintain a bounded pool of live official Gramatron PDA walk Candidates!
    std::vector<Candidate *> walkPool;
    walkPool.reserve(128);
    for (int i = 0; i < 24; ++i) {
        Array *w = gen_input(pda, nullptr);
        if (w && w->used > 0) {
            walkPool.push_back(gen_candidate(w));
        } else {
            destroyWalk(w);
        }
    }

    AstSubtreePool astPool;
    auto harvestItem = [&](const CorpusItem &it) {
        if (!it.data.empty() && it.data[0] == 0x01) {
            astPool.harvestFromSource(synthesizeStagProgram(it.data.data(), it.data.size()));
        } else {
            astPool.harvestFromSource(std::string(reinterpret_cast<const char *>(it.data.data()), it.data.size()));
        }
    };
    for (const auto &it : corpus) harvestItem(it);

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
    for (Candidate *c : walkPool) {
        std::string txt = renderWalk(c->walk, wa.maxLen);
        if (!txt.empty()) {
            (void)runOne(reinterpret_cast<const uint8_t *>(txt.data()), txt.size());
            astPool.harvestFromSource(txt);
        }
    }

    std::fprintf(stderr, "#0\tINITED ft: %llu corp: %zu exec/s: 0\n",
                 static_cast<unsigned long long>(cov.totalFeatures()), corpus.size());
    std::fflush(stderr);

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
                const size_t prevSz = corpus.size();
                syncCorpusFromDisk(wa.corpusDir, wa.maxLen, corpus, seenHashes, 64);
                for (size_t i = prevSz; i < corpus.size(); ++i) harvestItem(corpus[i]);
                lastSyncTp = now;
            }
        }

        const u32 mode = rand_below(&afl, 100);
        std::string outSrc;
        Array *newWalk = nullptr;

        if (mode < 25 && !walkPool.empty()) {
            // 1. Official Gramatron Random PDA Re-Walk Mutation (`performRandomMutation`)
            Candidate *c = walkPool[rand_below(&afl, static_cast<u32>(walkPool.size()))];
            newWalk = performRandomMutation(pda, c->walk);
            outSrc = renderWalk(newWalk, wa.maxLen);
        } else if (mode < 50 && walkPool.size() >= 2) {
            // 2. Official Gramatron State-Matched PDA Splice (`performSpliceOne`)
            Candidate *c1 = walkPool[rand_below(&afl, static_cast<u32>(walkPool.size()))];
            Candidate *c2 = walkPool[rand_below(&afl, static_cast<u32>(walkPool.size()))];
            newWalk = performSpliceOne(c1->walk, c1->statemap, c2->walk);
            outSrc = renderWalk(newWalk, wa.maxLen);
        } else if (mode < 68 && !walkPool.empty()) {
            // 3. Official Gramatron Recursive Production Pumping (`get_dupes` + `doMult`)
            Candidate *c = walkPool[rand_below(&afl, static_cast<u32>(walkPool.size()))];
            int recurLen = 0;
            UT_array **recur = get_dupes(c->walk, &recurLen);
            if (recur && recurLen > 0) {
                newWalk = doMult(c->walk, recur, recurLen);
                std::free(recur);
                outSrc = renderWalk(newWalk, wa.maxLen);
            } else {
                if (recur) std::free(recur);
                newWalk = gen_input(pda, nullptr);
                outSrc = renderWalk(newWalk, wa.maxLen);
            }
        } else if (mode < 92 && !corpus.empty()) {
            // 4. Superion-style Live AST-Subtree Splicing across corpus files!
            const auto &parent = corpus[rand_below(&afl, static_cast<u32>(corpus.size()))];
            std::string base = (!parent.data.empty() && parent.data[0] == 0x01)
                                   ? synthesizeStagProgram(parent.data.data(), parent.data.size())
                                   : std::string(reinterpret_cast<const char *>(parent.data.data()),
                                                 parent.data.size());
            outSrc = astPool.spliceIntoProgram(base, &afl, wa.maxLen);
        } else {
            // 5. Fresh Gramatron PDA derivation (`gen_input`)
            newWalk = gen_input(pda, nullptr);
            outSrc = renderWalk(newWalk, wa.maxLen);
        }

        if (outSrc.empty()) {
            destroyWalk(newWalk);
            continue;
        }

        const uint32_t gained =
            runOne(reinterpret_cast<const uint8_t *>(outSrc.data()), outSrc.size());
        ++iter;

        if (gained > 0) {
            if (newWalk && walkPool.size() < 128 && newWalk->used > 0 && newWalk->used < 512) {
                walkPool.push_back(gen_candidate(newWalk));
                newWalk = nullptr; // ownership transferred to walkPool
            }
            astPool.harvestFromSource(outSrc);
            const uint64_t h = fnv1a64(outSrc);
            if (seenHashes.insert(h).second) {
                std::vector<uint8_t> saved(outSrc.begin(), outSrc.end());
                corpus.push_back(CorpusItem{std::move(saved), h, 10});
                if (!wa.noCorpusWrite && (corpus.size() <= 256 || gained >= 2)) {
                    saveToSharedCorpus(wa.corpusDir, "gramatron",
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
        destroyWalk(newWalk);
    }

    for (Candidate *c : walkPool) destroyCandidate(c);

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
