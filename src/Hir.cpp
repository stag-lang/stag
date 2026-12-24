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

#include "stag/Hir.hpp"

namespace stag::hir {

namespace {

void indent(std::ostream &os, int level) {
    for (int i = 0; i < level; ++i) {
        os << "  ";
    }
}

void dumpExpr(const Expr &expr, const Program &prog, const Function &fn, std::ostream &os,
              int level) {
    if (level > 256) {
        indent(os, 64);
        os << "<max-depth>\n";
        return;
    }
    const auto &tr = prog.types;
    std::visit(
        [&](const auto &node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, IntConst>) {
                indent(os, level);
                if (tr.isSignedInt(expr.type)) {
                    os << "IntConst " << static_cast<int64_t>(node.bits);
                } else {
                    os << "IntConst " << node.bits;
                }
                os << " : " << tr.format(expr.type) << "\n";
            } else if constexpr (std::is_same_v<T, FloatConst>) {
                indent(os, level);
                os << "FloatConst " << node.value << " : " << tr.format(expr.type) << "\n";
            } else if constexpr (std::is_same_v<T, BoolConst>) {
                indent(os, level);
                os << "BoolConst " << (node.value ? "true" : "false") << " : bool\n";
            } else if constexpr (std::is_same_v<T, UnitConst>) {
                indent(os, level);
                os << "UnitConst () : unit\n";
            } else if constexpr (std::is_same_v<T, NullConst>) {
                indent(os, level);
                os << "NullConst : " << tr.format(expr.type) << "\n";
            } else if constexpr (std::is_same_v<T, StrConst>) {
                indent(os, level);
                os << "StrConst \"" << node.value << "\" : str\n";
            } else if constexpr (std::is_same_v<T, LocalRef>) {
                indent(os, level);
                os << "LocalRef %" << node.local << " (" << fn.locals[node.local].name << ")"
                   << (node.isMove ? " [move]" : "") << " : " << tr.format(expr.type) << "\n";
            } else if constexpr (std::is_same_v<T, GlobalRef>) {
                indent(os, level);
                os << "GlobalRef @" << prog.externGlobals[node.global].name << " : "
                   << tr.format(expr.type) << "\n";
            } else if constexpr (std::is_same_v<T, FnRef>) {
                indent(os, level);
                os << "FnRef @" << prog.functions[node.fn].name << " : " << tr.format(expr.type)
                   << "\n";
            } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                indent(os, level);
                os << "Unary " << ast::unaryOpName(node.op) << " : " << tr.format(expr.type)
                   << "\n";
                if (node.operand) dumpExpr(*node.operand, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, AddrOfExpr>) {
                indent(os, level);
                os << "AddrOf : " << tr.format(expr.type) << "\n";
                if (node.operand) dumpExpr(*node.operand, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, DerefExpr>) {
                indent(os, level);
                os << "Deref : " << tr.format(expr.type) << "\n";
                if (node.operand) dumpExpr(*node.operand, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, FieldAccessExpr>) {
                const auto &rec = tr.getRecord(node.recordId);
                indent(os, level);
                os << "FieldAccess " << (node.autoDeref ? "(auto-deref) ." : ".")
                   << rec.fields[node.fieldIndex].name << " : " << tr.format(expr.type) << "\n";
                if (node.base) dumpExpr(*node.base, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, TupleLitExpr>) {
                indent(os, level);
                os << "TupleLit : " << tr.format(expr.type) << "\n";
                for (const auto &el : node.elements) {
                    if (el) dumpExpr(*el, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, TupleIndexExpr>) {
                indent(os, level);
                os << "TupleIndex " << (node.autoDeref ? "(auto-deref) ." : ".") << node.index
                   << " : " << tr.format(expr.type) << "\n";
                if (node.base) dumpExpr(*node.base, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, SlicePropExpr>) {
                indent(os, level);
                os << (node.isPtr ? "SlicePtr : " : "SliceLen : ") << tr.format(expr.type) << "\n";
                if (node.base) dumpExpr(*node.base, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, IndexExpr>) {
                indent(os, level);
                os << "Index" << (node.autoDeref ? " (auto-deref)" : "") << " : "
                   << tr.format(expr.type) << "\n";
                if (node.base) dumpExpr(*node.base, prog, fn, os, level + 1);
                if (node.index) dumpExpr(*node.index, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, SliceExpr>) {
                indent(os, level);
                os << "Slice : " << tr.format(expr.type) << "\n";
                if (node.base) dumpExpr(*node.base, prog, fn, os, level + 1);
                if (node.start) dumpExpr(*node.start, prog, fn, os, level + 1);
                if (node.end) dumpExpr(*node.end, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, RecordLitExpr>) {
                const auto &rec = tr.getRecord(node.recordId);
                indent(os, level);
                os << "RecordLit " << rec.name << " : " << tr.format(expr.type) << "\n";
                for (const auto &[fIdx, fVal] : node.fieldInits) {
                    indent(os, level + 1);
                    os << rec.fields[fIdx].name << ":\n";
                    if (fVal) dumpExpr(*fVal, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, ChoiceLitExpr>) {
                const auto &ch = tr.getChoice(node.choiceId);
                indent(os, level);
                os << "ChoiceLit " << ch.name << "::" << ch.variants[node.variantIndex].name
                   << " : " << tr.format(expr.type) << "\n";
                if (node.tuplePayload) dumpExpr(*node.tuplePayload, prog, fn, os, level + 1);
                for (const auto &[fIdx, fVal] : node.fieldInits) {
                    indent(os, level + 1);
                    os << ch.variants[node.variantIndex].fields[fIdx].name << ":\n";
                    if (fVal) dumpExpr(*fVal, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, ArrayLitExpr>) {
                indent(os, level);
                os << "ArrayLit : " << tr.format(expr.type) << "\n";
                for (const auto &el : node.elements) {
                    if (el) dumpExpr(*el, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, ArrayRepeatExpr>) {
                indent(os, level);
                os << "ArrayRepeat [; " << node.count << "] : " << tr.format(expr.type) << "\n";
                if (node.value) dumpExpr(*node.value, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                indent(os, level);
                os << "Binary " << ast::binaryOpName(node.op) << " : " << tr.format(expr.type)
                   << "\n";
                if (node.lhs) dumpExpr(*node.lhs, prog, fn, os, level + 1);
                if (node.rhs) dumpExpr(*node.rhs, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, AssignExpr>) {
                indent(os, level);
                os << "Assign " << ast::assignOpName(node.op) << " : " << tr.format(expr.type)
                   << "\n";
                if (node.target) dumpExpr(*node.target, prog, fn, os, level + 1);
                if (node.value) dumpExpr(*node.value, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, CastExpr>) {
                indent(os, level);
                os << "Cast -> " << tr.format(node.targetType) << "\n";
                if (node.expr) dumpExpr(*node.expr, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, CallExpr>) {
                indent(os, level);
                os << "Call @" << prog.functions[node.callee].name << " : " << tr.format(expr.type)
                   << "\n";
                for (const auto &arg : node.args) {
                    if (arg) dumpExpr(*arg, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, IndirectCallExpr>) {
                indent(os, level);
                os << (node.isExtern ? "IndirectCall (extern) : " : "IndirectCall : ")
                   << tr.format(expr.type) << "\n";
                if (node.callee) dumpExpr(*node.callee, prog, fn, os, level + 1);
                for (const auto &arg : node.args) {
                    if (arg) dumpExpr(*arg, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, BlockExpr>) {
                indent(os, level);
                os << "Block : " << tr.format(expr.type) << "\n";
                for (const auto &stmt : node.stmts) {
                    if (const auto *b = std::get_if<BindingStmt>(&stmt.node)) {
                        const auto &loc = fn.locals[b->local];
                        indent(os, level + 1);
                        os << (loc.isMutable ? "Var %" : "Bind %") << b->local << " (" << loc.name
                           << ") : " << tr.format(loc.type) << "\n";
                        if (b->init) dumpExpr(*b->init, prog, fn, os, level + 2);
                    } else if (const auto *e = std::get_if<ExprStmt>(&stmt.node)) {
                        indent(os, level + 1);
                        os << "ExprStmt\n";
                        if (e->expr) dumpExpr(*e->expr, prog, fn, os, level + 2);
                    } else if (const auto *d = std::get_if<DeferStmt>(&stmt.node)) {
                        indent(os, level + 1);
                        os << (d->isErrDefer ? "ErrDefer" : "Defer");
                        if (d->errBindLocal.has_value()) os << " %" << *d->errBindLocal;
                        os << "\n";
                        if (d->action) dumpExpr(*d->action, prog, fn, os, level + 2);
                    }
                }
                if (node.tail) {
                    indent(os, level + 1);
                    os << "Tail\n";
                    dumpExpr(*node.tail, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, IfExpr>) {
                indent(os, level);
                os << "If : " << tr.format(expr.type) << "\n";
                if (node.condition) dumpExpr(*node.condition, prog, fn, os, level + 1);
                if (node.thenBranch) dumpExpr(*node.thenBranch, prog, fn, os, level + 1);
                if (node.elseBranch) {
                    indent(os, level + 1);
                    os << "Else\n";
                    dumpExpr(*node.elseBranch, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, WhenExpr>) {
                indent(os, level);
                os << "When : " << tr.format(expr.type) << "\n";
                for (const auto &arm : node.arms) {
                    indent(os, level + 1);
                    os << (arm.isElse ? "ElseArm\n" : "Arm\n");
                    if (arm.condition) dumpExpr(*arm.condition, prog, fn, os, level + 2);
                    if (arm.body) dumpExpr(*arm.body, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, WhenMatchExpr>) {
                indent(os, level);
                os << "WhenMatch : " << tr.format(expr.type) << "\n";
                if (node.subject) dumpExpr(*node.subject, prog, fn, os, level + 1);
                for (const auto &arm : node.arms) {
                    indent(os, level + 1);
                    os << "MatchArm\n";
                    if (arm.body) dumpExpr(*arm.body, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, LoopExpr>) {
                indent(os, level);
                os << (node.condition ? "LoopWhile #" : "Loop #") << node.id << " : "
                   << tr.format(expr.type) << "\n";
                if (node.condition) dumpExpr(*node.condition, prog, fn, os, level + 1);
                if (node.body) dumpExpr(*node.body, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, BreakExpr>) {
                indent(os, level);
                os << "Break #" << node.target << " : never\n";
                if (node.value) dumpExpr(*node.value, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, ContinueExpr>) {
                indent(os, level);
                os << "Continue #" << node.target << " : never\n";
            } else if constexpr (std::is_same_v<T, ReturnExpr>) {
                indent(os, level);
                os << (node.isMustTail ? "Return (musttail) : never\n" : "Return : never\n");
                if (node.value) dumpExpr(*node.value, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, DispatchExpr>) {
                indent(os, level);
                os << "Dispatch #" << node.id << " (" << node.arms.size() << " arms) : "
                   << tr.format(expr.type) << "\n";
                if (node.indexExpr) dumpExpr(*node.indexExpr, prog, fn, os, level + 1);
                for (const auto &arm : node.arms) {
                    indent(os, level + 1);
                    os << "Arm @" << arm.label << "\n";
                    if (arm.body) dumpExpr(*arm.body, prog, fn, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, JumpExpr>) {
                indent(os, level);
                os << (node.isAddr ? "JumpAddr #" : "Jump #") << node.targetDispatch
                   << " : never\n";
                if (node.target) dumpExpr(*node.target, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, DispatchAddrExpr>) {
                indent(os, level);
                os << "DispatchAddr #" << node.targetDispatch << " arm=" << node.armIndex
                   << " : " << tr.format(expr.type) << "\n";
            } else if constexpr (std::is_same_v<T, AsmExpr>) {
                indent(os, level);
                os << "Asm \"" << node.asmTemplate << "\" [" << node.constraints << "] : "
                   << tr.format(expr.type) << "\n";
                for (const auto &in : node.inputs) {
                    if (in) dumpExpr(*in, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, PtrOffsetExpr>) {
                indent(os, level);
                os << "PtrOffset : " << tr.format(expr.type) << "\n";
                if (node.base) dumpExpr(*node.base, prog, fn, os, level + 1);
                if (node.offset) dumpExpr(*node.offset, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, IntrinsicExpr>) {
                indent(os, level);
                auto intrinsicKindName = [](IntrinsicKind k) -> const char * {
                    switch (k) {
                        case IntrinsicKind::SliceFromRaw: return "slice_from_raw";
                        case IntrinsicKind::StrFromRaw: return "str_from_raw";
                        case IntrinsicKind::PtrRead: return "ptr_read";
                        case IntrinsicKind::PtrWrite: return "ptr_write";
                        case IntrinsicKind::DropInPlace: return "drop_in_place";
                        case IntrinsicKind::Forget: return "forget";
                        case IntrinsicKind::MemCopy: return "mem_copy";
                        case IntrinsicKind::MemMove: return "mem_move";
                        case IntrinsicKind::MemSet: return "mem_set";
                        case IntrinsicKind::Trap: return "trap";
                        case IntrinsicKind::MathSqrt: return "math_sqrt";
                        case IntrinsicKind::MathAbs: return "math_abs";
                        case IntrinsicKind::MathFloor: return "math_floor";
                        case IntrinsicKind::MathCeil: return "math_ceil";
                        case IntrinsicKind::MathRound: return "math_round";
                        case IntrinsicKind::MathTrunc: return "math_trunc";
                        case IntrinsicKind::MathFma: return "math_fma";
                        case IntrinsicKind::MathMin: return "math_min";
                        case IntrinsicKind::MathMax: return "math_max";
                        case IntrinsicKind::MathSin: return "math_sin";
                        case IntrinsicKind::MathCos: return "math_cos";
                        case IntrinsicKind::MathExp: return "math_exp";
                        case IntrinsicKind::MathLog: return "math_log";
                        case IntrinsicKind::MathLog10: return "math_log10";
                        case IntrinsicKind::MathPow: return "math_pow";
                        default: return "lowlevel_intrinsic";
                    }
                    return "unknown";
                };
                os << "Intrinsic " << intrinsicKindName(node.kind) << " : "
                   << tr.format(expr.type) << "\n";
                for (const auto &a : node.args) {
                    if (a) dumpExpr(*a, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, ZoneExpr>) {
                indent(os, level);
                os << "Zone #" << node.id << " " << node.name << " : " << tr.format(expr.type)
                   << "\n";
                if (node.body) dumpExpr(*node.body, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, ZoneOpExpr>) {
                indent(os, level);
                os << "ZoneOp #" << node.zoneId << " kind=" << static_cast<int>(node.kind) << " : "
                   << tr.format(expr.type) << "\n";
                if (node.arg0) dumpExpr(*node.arg0, prog, fn, os, level + 1);
                if (node.arg1) dumpExpr(*node.arg1, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, ContractPredExpr>) {
                indent(os, level);
                os << "ContractPred kind=" << static_cast<int>(node.kind) << " : "
                   << tr.format(expr.type) << "\n";
                for (const auto &a : node.args) {
                    if (a) dumpExpr(*a, prog, fn, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, ProofAssertExpr>) {
                indent(os, level);
                os << "ProofAssert : " << tr.format(expr.type) << "\n";
                if (node.condition) dumpExpr(*node.condition, prog, fn, os, level + 1);
            } else if constexpr (std::is_same_v<T, ForallExpr>) {
                indent(os, level);
                os << "Forall local#" << node.varLocal << (node.inclusive ? " ..=" : " ..")
                   << " : " << tr.format(expr.type) << "\n";
                if (node.start) dumpExpr(*node.start, prog, fn, os, level + 1);
                if (node.end) dumpExpr(*node.end, prog, fn, os, level + 1);
                if (node.body) dumpExpr(*node.body, prog, fn, os, level + 1);
            }
        },
        expr.node);
}

} // namespace

bool Program::needsDrop(TypeId tid, uint32_t depth) const noexcept {
    if (depth > 64 || types.isError(tid)) {
        return false;
    }
    if (dropImplFns.find(tid) != dropImplFns.end()) {
        return true;
    }
    const TypeEntry &e = types.get(tid);
    if (e.kind == TypeKind::Record) {
        const RecordDef &rec = types.getRecord(e.recordId);
        if (rec.isUnion || rec.isOpaque || rec.hasCycle) {
            return false;
        }
        for (const auto &f : rec.fields) {
            if (needsDrop(f.type, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (e.kind == TypeKind::Choice) {
        const ChoiceDef &ch = types.getChoice(e.choiceId);
        if (ch.hasCycle) {
            return false;
        }
        for (const auto &v : ch.variants) {
            if (v.kind == VariantKind::Tuple) {
                if (needsDrop(v.tuplePayloadType, depth + 1)) {
                    return true;
                }
            } else if (v.kind == VariantKind::Record) {
                for (const auto &f : v.fields) {
                    if (needsDrop(f.type, depth + 1)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }
    if (e.kind == TypeKind::Array) {
        return e.arrayInfo.length > 0 && needsDrop(e.arrayInfo.element, depth + 1);
    }
    if (e.kind == TypeKind::Tuple) {
        for (TypeId el : e.tupleInfo.elements) {
            if (needsDrop(el, depth + 1)) {
                return true;
            }
        }
        return false;
    }
    return false;
}

void dumpHir(const Program &program, std::ostream &os) {
    const auto &tr = program.types;
    os << "HIR Program\n";
    for (const auto &rec : tr.records()) {
        indent(os, 1);
        os << "Record " << rec.name << " [id=" << rec.id << "] {\n";
        for (const auto &f : rec.fields) {
            indent(os, 2);
            os << f.name << ": " << tr.format(f.type) << "\n";
        }
        indent(os, 1);
        os << "}\n";
    }
    for (const auto &ch : tr.choices()) {
        indent(os, 1);
        os << "Choice " << ch.name << " [id=" << ch.id << "] {\n";
        for (const auto &v : ch.variants) {
            indent(os, 2);
            os << v.name << "\n";
        }
        indent(os, 1);
        os << "}\n";
    }
    for (const auto &g : program.externGlobals) {
        indent(os, 1);
        if (g.isExtern) {
            os << (g.isMutable ? "ExternMut @" : "ExternLet @") << g.name;
        } else {
            os << (g.isMutable ? "StaticMut @" : "Static @") << g.name;
        }
        os << " [id=" << g.id << "] : " << tr.format(g.type) << "\n";
    }
    for (const auto &fn : program.functions) {
        indent(os, 1);
        if (fn.isExtern) {
            os << "ExternFn @";
        } else if (fn.isConst) {
            os << "ConstFn @";
        } else {
            os << "Fn @";
        }
        os << fn.name << " [id=" << fn.id << "](";
        for (size_t i = 0; i < fn.paramTypes.size(); ++i) {
            if (i > 0) os << ", ";
            os << tr.format(fn.paramTypes[i]);
        }
        os << ") -> " << tr.format(fn.returnType) << "\n";
        if (fn.body) {
            dumpExpr(*fn.body, program, fn, os, 2);
        }
    }
}

} // namespace stag::hir
