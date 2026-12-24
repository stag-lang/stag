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

#include "stag/HintAnalysis.hpp"

#include <queue>
#include <string>
#include <unordered_set>
#include <vector>

namespace stag {

namespace {

const char *hintSourceName(hir::HintSource src) noexcept {
    switch (src) {
    case hir::HintSource::None: return "none";
    case hir::HintSource::Auto: return "auto";
    case hir::HintSource::Manual: return "manual";
    }
    return "none";
}

const char *effectNameForHint(hir::MemoryEffectKind e) noexcept {
    switch (e) {
    case hir::MemoryEffectKind::Pure: return "Pure";
    case hir::MemoryEffectKind::ReadOnly: return "ReadOnly";
    case hir::MemoryEffectKind::ArgMemRead: return "ArgMemRead";
    case hir::MemoryEffectKind::ArgMemReadWrite: return "ArgMemReadWrite";
    case hir::MemoryEffectKind::GlobalEffect: return "GlobalEffect";
    }
    return "GlobalEffect";
}

struct ExprStats {
    uint32_t nodes = 0;
    bool hasLoop = false;
};

ExprStats computeExprStats(const hir::Expr &e) {
    ExprStats s;
    auto walk = [&](const hir::Expr &cur, auto &&self) -> void {
        ++s.nodes;
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                    s.hasLoop = true;
                    if (n.condition) self(*n.condition, self);
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    for (const auto &st : n.stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            if (b->init) self(*b->init, self);
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (es->expr) self(*es->expr, self);
                        } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                            if (df->action) self(*df->action, self);
                        }
                    }
                    if (n.tail) self(*n.tail, self);
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    if (n.condition) self(*n.condition, self);
                    if (n.thenBranch) self(*n.thenBranch, self);
                    if (n.elseBranch) self(*n.elseBranch, self);
                } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                    for (const auto &arm : n.arms) {
                        if (arm.condition) self(*arm.condition, self);
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                    if (n.subject) self(*n.subject, self);
                    for (const auto &arm : n.arms) {
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    if (n.lhs) self(*n.lhs, self);
                    if (n.rhs) self(*n.rhs, self);
                } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                    if (n.target) self(*n.target, self);
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                     std::is_same_v<T, hir::AddrOfExpr> ||
                                     std::is_same_v<T, hir::DerefExpr>) {
                    if (n.operand) self(*n.operand, self);
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                     std::is_same_v<T, hir::TupleIndexExpr> ||
                                     std::is_same_v<T, hir::SlicePropExpr>) {
                    if (n.base) self(*n.base, self);
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.index) self(*n.index, self);
                } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.start) self(*n.start, self);
                    if (n.end) self(*n.end, self);
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    if (n.expr) self(*n.expr, self);
                } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                    if (n.callee) self(*n.callee, self);
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                    for (const auto &[_, v] : n.fieldInits) {
                        if (v) self(*v, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                    if (n.tuplePayload) self(*n.tuplePayload, self);
                    for (const auto &[_, v] : n.fieldInits) {
                        if (v) self(*v, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr> ||
                                     std::is_same_v<T, hir::TupleLitExpr>) {
                    for (const auto &el : n.elements) {
                        if (el) self(*el, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::BreakExpr> ||
                                     std::is_same_v<T, hir::ReturnExpr>) {
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                    s.hasLoop = true;
                    if (n.indexExpr) self(*n.indexExpr, self);
                    for (const auto &arm : n.arms) {
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                    if (n.target) self(*n.target, self);
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.offset) self(*n.offset, self);
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                    if (n.arg0) self(*n.arg0, self);
                    if (n.arg1) self(*n.arg1, self);
                }
            },
            cur.node);
    };
    walk(e, walk);
    return s;
}

bool exprUnconditionallyTraps(const hir::Expr *e, const std::vector<bool> &fnTraps) noexcept {
    if (!e) return false;
    return std::visit(
        [&](const auto &n) -> bool {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                return n.kind == hir::IntrinsicKind::Trap;
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                return n.callee < fnTraps.size() && fnTraps[n.callee];
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (const auto &st : n.stmts) {
                    if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        if (exprUnconditionallyTraps(es->expr.get(), fnTraps)) return true;
                    } else if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                        if (exprUnconditionallyTraps(b->init.get(), fnTraps)) return true;
                    }
                }
                return exprUnconditionallyTraps(n.tail.get(), fnTraps);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                return exprUnconditionallyTraps(n.thenBranch.get(), fnTraps) &&
                       exprUnconditionallyTraps(n.elseBranch.get(), fnTraps);
            } else {
                return false;
            }
        },
        e->node);
}

bool exprIsEarlyExit(const hir::Expr *e) noexcept {
    if (!e) return false;
    return std::visit(
        [&](const auto &n) -> bool {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                          std::is_same_v<T, hir::BreakExpr>) {
                return true;
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                return n.kind == hir::IntrinsicKind::Trap;
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (const auto &st : n.stmts) {
                    if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        if (exprIsEarlyExit(es->expr.get())) return true;
                    }
                }
                return exprIsEarlyExit(n.tail.get());
            } else {
                return false;
            }
        },
        e->node);
}

bool isNullEqCondition(const hir::Expr *cond) noexcept {
    if (!cond) return false;
    const auto *bin = std::get_if<hir::BinaryExpr>(&cond->node);
    if (!bin || bin->op != ast::BinaryOp::Eq || !bin->lhs || !bin->rhs) return false;
    return std::holds_alternative<hir::NullConst>(bin->lhs->node) ||
           std::holds_alternative<hir::NullConst>(bin->rhs->node);
}

} // namespace

void HintAnalyzer::analyze(hir::Program &program) {
    program.hintReport.clear();
    const size_t nFns = program.functions.size();
    if (nFns == 0) return;

    std::vector<ExprStats> fnStats(nFns);
    std::vector<std::unordered_set<hir::FnId>> callGraph(nFns);
    std::vector<bool> calledInLoop(nFns, false);

    // 1. Collect per-function HIR stats, call graph edges, and loop call sites
    for (size_t fi = 0; fi < nFns; ++fi) {
        const auto &fn = program.functions[fi];
        if (fn.isExtern || !fn.hasBody || !fn.body) continue;
        fnStats[fi] = computeExprStats(*fn.body);

        auto scanCalls = [&](const hir::Expr &e, bool inLoop, auto &&self) -> void {
            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        if (n.callee < nFns) {
                            callGraph[fi].insert(n.callee);
                            if (inLoop) calledInLoop[n.callee] = true;
                        }
                        for (const auto &a : n.args) {
                            if (a) self(*a, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        if (n.condition) self(*n.condition, true, self);
                        if (n.body) self(*n.body, true, self);
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : n.stmts) {
                            if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->init) self(*b->init, inLoop, self);
                            } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) self(*es->expr, inLoop, self);
                            } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action) self(*df->action, inLoop, self);
                            }
                        }
                        if (n.tail) self(*n.tail, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.condition) self(*n.condition, inLoop, self);
                        if (n.thenBranch) self(*n.thenBranch, inLoop, self);
                        if (n.elseBranch) self(*n.elseBranch, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : n.arms) {
                            if (arm.condition) self(*arm.condition, inLoop, self);
                            if (arm.body) self(*arm.body, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject) self(*n.subject, inLoop, self);
                        for (const auto &arm : n.arms) {
                            if (arm.body) self(*arm.body, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        if (n.lhs) self(*n.lhs, inLoop, self);
                        if (n.rhs) self(*n.rhs, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (n.target) self(*n.target, inLoop, self);
                        if (n.value) self(*n.value, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                         std::is_same_v<T, hir::AddrOfExpr> ||
                                         std::is_same_v<T, hir::DerefExpr>) {
                        if (n.operand) self(*n.operand, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                         std::is_same_v<T, hir::TupleIndexExpr> ||
                                         std::is_same_v<T, hir::SlicePropExpr>) {
                        if (n.base) self(*n.base, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        if (n.base) self(*n.base, inLoop, self);
                        if (n.index) self(*n.index, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        if (n.base) self(*n.base, inLoop, self);
                        if (n.start) self(*n.start, inLoop, self);
                        if (n.end) self(*n.end, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        if (n.expr) self(*n.expr, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        if (n.callee) self(*n.callee, inLoop, self);
                        for (const auto &a : n.args) {
                            if (a) self(*a, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        if (n.tuplePayload) self(*n.tuplePayload, inLoop, self);
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr> ||
                                         std::is_same_v<T, hir::TupleLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                        if (n.value) self(*n.value, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr> ||
                                         std::is_same_v<T, hir::ReturnExpr>) {
                        if (n.value) self(*n.value, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        if (n.base) self(*n.base, inLoop, self);
                        if (n.offset) self(*n.offset, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        for (const auto &a : n.args) {
                            if (a) self(*a, inLoop, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        if (n.body) self(*n.body, inLoop, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        if (n.arg0) self(*n.arg0, inLoop, self);
                        if (n.arg1) self(*n.arg1, inLoop, self);
                    }
                },
                e.node);
        };
        scanCalls(*fn.body, false, scanCalls);
    }

    // Detect direct & mutual recursion via reachability
    std::vector<bool> isRecursive(nFns, false);
    for (size_t fi = 0; fi < nFns; ++fi) {
        std::vector<bool> vis(nFns, false);
        std::queue<hir::FnId> q;
        for (hir::FnId c : callGraph[fi]) {
            if (!vis[c]) {
                vis[c] = true;
                q.push(c);
            }
        }
        while (!q.empty()) {
            const hir::FnId cur = q.front();
            q.pop();
            if (cur == fi) {
                isRecursive[fi] = true;
                break;
            }
            for (hir::FnId nxt : callGraph[cur]) {
                if (!vis[nxt]) {
                    vis[nxt] = true;
                    q.push(nxt);
                }
            }
        }
    }

    // Fixed-point unconditional-trap detection
    std::vector<bool> fnAlwaysTraps(nFns, false);
    bool trapChanged = true;
    for (int iter = 0; iter < 8 && trapChanged; ++iter) {
        trapChanged = false;
        for (size_t fi = 0; fi < nFns; ++fi) {
            if (fnAlwaysTraps[fi]) continue;
            const auto &fn = program.functions[fi];
            if (fn.isExtern || !fn.hasBody || !fn.body) continue;
            if (exprUnconditionallyTraps(fn.body.get(), fnAlwaysTraps)) {
                fnAlwaysTraps[fi] = true;
                trapChanged = true;
            }
        }
    }

    // 2. Function-level validation & automatic hint inference
    for (size_t fi = 0; fi < nFns; ++fi) {
        auto &fn = program.functions[fi];
        if (fn.isExtern || !fn.hasBody || !fn.body) continue;
        auto &h = fn.hints;
        if (h.criticalHint) {
            program.hintReport.push_back(
                {fn.name, "func", "@critical", hir::HintSource::Manual,
                 "exact unoptimized emission (all auto-hints disabled)"});
            continue;
        }
        const bool isMain = (fn.id == program.mainFn);

        // Inline hints
        if (h.inlineSource == hir::HintSource::Manual &&
            h.inlineHint == hir::InlineHintKind::Inline) {
            if (isRecursive[fi]) {
                diags_.warning("W6001",
                               "hint '@inline' on recursive function '" + fn.name +
                                   "' cannot be fully inlined; hint applied as requested",
                               h.inlineSpan);
            } else if (fnStats[fi].nodes > 120) {
                diags_.warning("W6001",
                               "hint '@inline' on large function '" + fn.name + "' (" +
                                   std::to_string(fnStats[fi].nodes) +
                                   " HIR nodes) may increase code size; hint applied as requested",
                               h.inlineSpan);
            }
            program.hintReport.push_back(
                {fn.name, "func", "@inline", hir::HintSource::Manual, "user hint"});
        } else if (h.inlineSource == hir::HintSource::Manual &&
                   h.inlineHint == hir::InlineHintKind::NoInline) {
            program.hintReport.push_back(
                {fn.name, "func", "@noinline", hir::HintSource::Manual, "user hint"});
        } else if (h.inlineSource == hir::HintSource::None && !isMain && !isRecursive[fi] &&
                   !fnStats[fi].hasLoop && fnStats[fi].nodes <= 24) {
            h.inlineHint = hir::InlineHintKind::Inline;
            h.inlineSource = hir::HintSource::Auto;
            program.hintReport.push_back(
                {fn.name, "func", "@inline", hir::HintSource::Auto,
                 "small leaf function (" + std::to_string(fnStats[fi].nodes) + " HIR nodes)"});
        }

        // Hot / Cold hints
        if (h.tempSource == hir::HintSource::Manual && h.tempHint == hir::TempHintKind::Cold) {
            if (calledInLoop[fi]) {
                diags_.warning("W6002",
                               "hint '@cold' on function '" + fn.name +
                                   "' which is called inside a loop may degrade performance; hint "
                                   "applied as requested",
                               h.tempSpan);
            }
            program.hintReport.push_back(
                {fn.name, "func", "@cold", hir::HintSource::Manual, "user hint"});
        } else if (h.tempSource == hir::HintSource::Manual &&
                   h.tempHint == hir::TempHintKind::Hot) {
            if (fnAlwaysTraps[fi]) {
                diags_.warning("W6002",
                               "hint '@hot' on function '" + fn.name +
                                   "' which unconditionally traps is likely inverted; hint applied "
                                   "as requested",
                               h.tempSpan);
            }
            program.hintReport.push_back(
                {fn.name, "func", "@hot", hir::HintSource::Manual, "user hint"});
        } else if (h.tempSource == hir::HintSource::None) {
            if (fnAlwaysTraps[fi]) {
                h.tempHint = hir::TempHintKind::Cold;
                h.tempSource = hir::HintSource::Auto;
                program.hintReport.push_back(
                    {fn.name, "func", "@cold", hir::HintSource::Auto, "unconditionally traps"});
            } else if (calledInLoop[fi] && !isMain) {
                h.tempHint = hir::TempHintKind::Hot;
                h.tempSource = hir::HintSource::Auto;
                program.hintReport.push_back(
                    {fn.name, "func", "@hot", hir::HintSource::Auto, "called inside loop body"});
            }
        }

        // Pure hints
        const bool hasMemSum = fi < program.fnMemorySummaries.size();
        if (h.pureSource == hir::HintSource::Manual && h.pureHint) {
            if (hasMemSum) {
                const auto eff = program.fnMemorySummaries[fi].effect;
                if (eff == hir::MemoryEffectKind::GlobalEffect ||
                    eff == hir::MemoryEffectKind::ArgMemReadWrite) {
                    diags_.warning("W6004",
                                   "hint '@pure' on function '" + fn.name +
                                       "' contradicts inferred memory effect (" +
                                       effectNameForHint(eff) + "); hint applied as requested",
                                   h.pureSpan);
                }
            }
            program.hintReport.push_back(
                {fn.name, "func", "@pure", hir::HintSource::Manual, "user hint"});
        } else if (h.pureSource == hir::HintSource::None && hasMemSum &&
                   program.fnMemorySummaries[fi].effect == hir::MemoryEffectKind::Pure &&
                   !program.fnMemorySummaries[fi].canTrap) {
            h.pureHint = true;
            h.pureSource = hir::HintSource::Auto;
            program.hintReport.push_back(
                {fn.name, "func", "@pure", hir::HintSource::Auto,
                 "SZSM-proved pure and trap-free"});
        }

        // 3. Walk function body for branch (`IfExpr`) and loop (`LoopExpr`) hints
        auto walkBody = [&](hir::Expr &e, auto &&self) -> void {
            std::visit(
                [&](auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        const bool thenTraps =
                            exprUnconditionallyTraps(n.thenBranch.get(), fnAlwaysTraps);
                        const bool elseTraps =
                            exprUnconditionallyTraps(n.elseBranch.get(), fnAlwaysTraps);
                        const bool nullGuard =
                            isNullEqCondition(n.condition.get()) &&
                            exprIsEarlyExit(n.thenBranch.get()) && !elseTraps;

                        if (n.hints.source == hir::HintSource::Manual) {
                            if (n.hints.kind == hir::BranchHintKind::Likely && thenTraps &&
                                !elseTraps) {
                                diags_.warning("W6003",
                                               "hint '@likely' on a branch that unconditionally "
                                               "traps is likely inverted; hint applied as requested",
                                               n.hints.span);
                            } else if (n.hints.kind == hir::BranchHintKind::Unlikely && elseTraps &&
                                       !thenTraps) {
                                diags_.warning("W6003",
                                               "hint '@unlikely' on the non-trapping branch while "
                                               "'else' unconditionally traps is likely inverted; "
                                               "hint applied as requested",
                                               n.hints.span);
                            }
                            program.hintReport.push_back(
                                {fn.name, "branch",
                                 n.hints.kind == hir::BranchHintKind::Likely ? "@likely"
                                                                             : "@unlikely",
                                 hir::HintSource::Manual, "user hint"});
                        } else if (n.hints.source == hir::HintSource::None) {
                            if ((thenTraps || nullGuard) && !elseTraps) {
                                n.hints.kind = hir::BranchHintKind::Unlikely;
                                n.hints.source = hir::HintSource::Auto;
                                program.hintReport.push_back(
                                    {fn.name, "branch", "@unlikely", hir::HintSource::Auto,
                                     thenTraps ? "then-branch unconditionally traps"
                                               : "null-pointer early-exit guard"});
                            } else if (elseTraps && !thenTraps) {
                                n.hints.kind = hir::BranchHintKind::Likely;
                                n.hints.source = hir::HintSource::Auto;
                                program.hintReport.push_back(
                                    {fn.name, "branch", "@likely", hir::HintSource::Auto,
                                     "else-branch unconditionally traps"});
                            }
                        }
                        if (n.condition) self(*n.condition, self);
                        if (n.thenBranch) self(*n.thenBranch, self);
                        if (n.elseBranch) self(*n.elseBranch, self);
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        const std::string targetName = "loop #" + std::to_string(n.id);
                        const ExprStats bodyStats =
                            n.body ? computeExprStats(*n.body) : ExprStats{};
                        const bool isSafePar =
                            n.parCert.has_value() &&
                            (n.parCert->kind == hir::ParallelKind::Independent ||
                             n.parCert->kind == hir::ParallelKind::Reduction);
                        const bool isCounted =
                            n.parCert.has_value() &&
                            n.parCert->counterVar != hir::kInvalidLocalId;

                        // Vectorization hint
                        if (n.hints.vecSource == hir::HintSource::Manual &&
                            n.hints.vecHint == hir::VecHintKind::Vectorize) {
                            if (!isSafePar) {
                                const std::string why =
                                    (n.parCert.has_value() && !n.parCert->witnessReason.empty())
                                        ? n.parCert->witnessReason
                                        : "loop independence not proved";
                                diags_.warning("W6005",
                                               "hint '@vectorize' on " + targetName +
                                                   " may be ineffective (" + why +
                                                   "); hint applied as requested",
                                               n.hints.vecSpan);
                            }
                            program.hintReport.push_back(
                                {fn.name, targetName, "@vectorize", hir::HintSource::Manual,
                                 "user hint"});
                        } else if (n.hints.vecSource == hir::HintSource::Manual &&
                                   n.hints.vecHint == hir::VecHintKind::NoVectorize) {
                            program.hintReport.push_back(
                                {fn.name, targetName, "@novectorize", hir::HintSource::Manual,
                                 "user hint"});
                        } else if (n.hints.vecSource == hir::HintSource::None &&
                                   !bodyStats.hasLoop && isSafePar &&
                                   (!n.parCert->constTripCount.has_value() ||
                                    *n.parCert->constTripCount >= 4)) {
                            n.hints.vecHint = hir::VecHintKind::Vectorize;
                            n.hints.vecSource = hir::HintSource::Auto;
                            program.hintReport.push_back(
                                {fn.name, targetName, "@vectorize", hir::HintSource::Auto,
                                 "innermost Bernstein-proved independent/reduction loop"});
                        }

                        // Unroll hint
                        if (n.hints.unrollSource == hir::HintSource::Manual) {
                            if (n.hints.unrollHint == hir::UnrollHintKind::Count &&
                                (n.hints.unrollCount <= 1 || n.hints.unrollCount > 64)) {
                                diags_.warning("W6006",
                                               "hint '@unroll(" +
                                                   std::to_string(n.hints.unrollCount) +
                                                   ")' on " + targetName +
                                                   " uses an unusual unroll factor (expected "
                                                   "2..64); hint applied as requested",
                                               n.hints.unrollSpan);
                            } else if (n.hints.unrollHint != hir::UnrollHintKind::Disable &&
                                       !isCounted) {
                                diags_.warning("W6006",
                                               "hint '@unroll' on non-counted " + targetName +
                                                   " may not unroll cleanly; hint applied as "
                                                   "requested",
                                               n.hints.unrollSpan);
                            } else if (n.hints.unrollHint == hir::UnrollHintKind::Full &&
                                       bodyStats.nodes > 80) {
                                diags_.warning("W6006",
                                               "hint '@unroll' on large " + targetName + " (" +
                                                   std::to_string(bodyStats.nodes) +
                                                   " HIR nodes) may cause code bloat; hint applied "
                                                   "as requested",
                                               n.hints.unrollSpan);
                            }
                            std::string uStr = "@nounroll";
                            if (n.hints.unrollHint == hir::UnrollHintKind::Full) {
                                uStr = "@unroll";
                            } else if (n.hints.unrollHint == hir::UnrollHintKind::Count) {
                                uStr = "@unroll(" + std::to_string(n.hints.unrollCount) + ")";
                            }
                            program.hintReport.push_back(
                                {fn.name, targetName, uStr, hir::HintSource::Manual, "user hint"});
                        } else if (n.hints.unrollSource == hir::HintSource::None &&
                                   !bodyStats.hasLoop && isCounted &&
                                   n.parCert->constTripCount.has_value() &&
                                   bodyStats.nodes <= 32) {
                            const int64_t tc = *n.parCert->constTripCount;
                            if (tc >= 2 && tc <= 8) {
                                n.hints.unrollHint = hir::UnrollHintKind::Full;
                                n.hints.unrollSource = hir::HintSource::Auto;
                                program.hintReport.push_back(
                                    {fn.name, targetName, "@unroll", hir::HintSource::Auto,
                                     "small constant-trip loop (" + std::to_string(tc) +
                                         " trips)"});
                            } else if (tc >= 9 && tc <= 16) {
                                n.hints.unrollHint = hir::UnrollHintKind::Count;
                                n.hints.unrollCount = 4;
                                n.hints.unrollSource = hir::HintSource::Auto;
                                program.hintReport.push_back(
                                    {fn.name, targetName, "@unroll(4)", hir::HintSource::Auto,
                                     "bounded constant-trip loop (" + std::to_string(tc) +
                                         " trips)"});
                            }
                        }

                        // Parallel hint validation
                        if (n.hints.parSource == hir::HintSource::Manual) {
                            if (n.hints.parHint == hir::ParHintKind::Parallel) {
                                if (!isSafePar) {
                                    const std::string why =
                                        (n.parCert.has_value() &&
                                         !n.parCert->witnessReason.empty())
                                            ? n.parCert->witnessReason
                                            : "cannot prove absence of loop-carried races";
                                    diags_.warning("W6007",
                                                   "hint '@parallel' on " + targetName +
                                                       " cannot be proved race-free (" + why +
                                                       "); kept sequential for safety",
                                                   n.hints.parSpan);
                                }
                                program.hintReport.push_back(
                                    {fn.name, targetName, "@parallel", hir::HintSource::Manual,
                                     isSafePar ? "proved safe" : "rejected (unsafe)"});
                            } else if (n.hints.parHint == hir::ParHintKind::NoParallel) {
                                program.hintReport.push_back(
                                    {fn.name, targetName, "@noparallel", hir::HintSource::Manual,
                                     "forced sequential"});
                            }
                        }

                        if (n.condition) self(*n.condition, self);
                        if (n.body) self(*n.body, self);
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        if (n.isCritical) {
                            program.hintReport.push_back(
                                {fn.name, "block", "@critical", hir::HintSource::Manual,
                                 "exact unoptimized block (inner auto-hints disabled)"});
                            return;
                        }
                        for (auto &st : n.stmts) {
                            if (auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->init) self(*b->init, self);
                            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) self(*es->expr, self);
                            } else if (auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action) self(*df->action, self);
                            }
                        }
                        if (n.tail) self(*n.tail, self);
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (auto &arm : n.arms) {
                            if (arm.condition) self(*arm.condition, self);
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject) self(*n.subject, self);
                        for (auto &arm : n.arms) {
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        if (n.body) self(*n.body, self);
                    }
                },
                e.node);
        };
        walkBody(*fn.body, walkBody);
    }
}

void dumpHintReport(const hir::Program &program, std::ostream &os) {
    os << "=== Stag Optimization Hint Report (v" << STAG_VERSION_STRING << ") ===\n";
    uint32_t autoCnt = 0;
    uint32_t manualCnt = 0;
    for (const auto &entry : program.hintReport) {
        if (entry.source == hir::HintSource::Auto) ++autoCnt;
        else if (entry.source == hir::HintSource::Manual) ++manualCnt;
        os << "  " << entry.fnName << " [" << entry.target << "]: " << entry.hint << " ("
           << hintSourceName(entry.source) << ")";
        if (!entry.detail.empty()) {
            os << " - " << entry.detail;
        }
        os << "\n";
    }
    os << "Summary: " << program.hintReport.size() << " hint(s) (" << autoCnt << " auto, "
       << manualCnt << " manual)\n";
}

} // namespace stag
