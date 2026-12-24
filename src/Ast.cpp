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

#include "stag/Ast.hpp"

namespace stag::ast {

namespace {

void indent(std::ostream &os, int level) {
    for (int i = 0; i < level; ++i) {
        os << "  ";
    }
}

void dumpExpr(const Expr &expr, std::ostream &os, int level);
void dumpBlock(const BlockExpr &block, std::ostream &os, int level);

void dumpStmt(const Stmt &stmt, std::ostream &os, int level) {
    if (level > 256) {
        indent(os, level);
        os << "<max depth>\n";
        return;
    }
    if (const auto *b = std::get_if<BindingStmt>(&stmt.node)) {
        indent(os, level);
        os << (b->isMutable ? "VarStmt " : "BindStmt ") << b->name;
        if (b->typeAnn) {
            os << " : " << formatTypeExpr(*b->typeAnn);
        }
        os << "\n";
        if (b->init) {
            dumpExpr(*b->init, os, level + 1);
        }
    } else if (const auto *td = std::get_if<TupleDestructStmt>(&stmt.node)) {
        indent(os, level);
        os << "TupleDestruct (" << td->items.size() << ")\n";
        if (td->init) {
            dumpExpr(*td->init, os, level + 1);
        }
    } else if (const auto *e = std::get_if<ExprStmt>(&stmt.node)) {
        indent(os, level);
        os << "ExprStmt" << (e->hasSemicolon ? " (;)" : "") << "\n";
        if (e->expr) {
            dumpExpr(*e->expr, os, level + 1);
        }
    } else if (const auto *d = std::get_if<DeferStmt>(&stmt.node)) {
        indent(os, level);
        os << (d->condition ? "DeferIf\n" : "Defer\n");
        if (d->condition) {
            dumpExpr(*d->condition, os, level + 1);
        }
        if (d->body) {
            dumpExpr(*d->body, os, level + 1);
        }
    } else if (const auto *ed = std::get_if<ErrDeferStmt>(&stmt.node)) {
        indent(os, level);
        os << "ErrDefer";
        if (ed->errBindName.has_value()) os << " |" << *ed->errBindName << "|";
        os << "\n";
        if (ed->body) {
            dumpExpr(*ed->body, os, level + 1);
        }
    } else if (const auto *sa = std::get_if<StaticAssertStmt>(&stmt.node)) {
        indent(os, level);
        os << "StaticAssert";
        if (!sa->message.empty()) os << " \"" << sa->message << "\"";
        os << "\n";
        if (sa->condition) {
            dumpExpr(*sa->condition, os, level + 1);
        }
    }
}

void dumpBlock(const BlockExpr &block, std::ostream &os, int level) {
    indent(os, level);
    os << "Block";
    if (block.isTrusted) os << " @trusted";
    if (block.isCritical) os << " @critical";
    os << "\n";
    for (const auto &stmt : block.stmts) {
        if (stmt) {
            dumpStmt(*stmt, os, level + 1);
        }
    }
    const bool isEmptyPassTail =
        block.stmts.empty() && block.tail && std::holds_alternative<UnitLitExpr>(block.tail->node);
    if (block.tail && !isEmptyPassTail) {
        indent(os, level + 1);
        os << "Tail\n";
        dumpExpr(*block.tail, os, level + 2);
    }
}

void dumpExpr(const Expr &expr, std::ostream &os, int level) {
    if (level > 256) {
        indent(os, level);
        os << "<max depth>\n";
        return;
    }
    std::visit(
        [&](const auto &node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, IntLitExpr>) {
                indent(os, level);
                os << "IntLit " << node.value;
                if (node.suffix != LiteralSuffix::None) {
                    os << literalSuffixName(node.suffix);
                }
                os << "\n";
            } else if constexpr (std::is_same_v<T, FloatLitExpr>) {
                indent(os, level);
                os << "FloatLit " << node.value;
                if (node.suffix != LiteralSuffix::None) {
                    os << literalSuffixName(node.suffix);
                }
                os << "\n";
            } else if constexpr (std::is_same_v<T, BoolLitExpr>) {
                indent(os, level);
                os << "BoolLit " << (node.value ? "true" : "false") << "\n";
            } else if constexpr (std::is_same_v<T, UnitLitExpr>) {
                indent(os, level);
                os << "UnitLit ()\n";
            } else if constexpr (std::is_same_v<T, NullLitExpr>) {
                indent(os, level);
                os << "NullLit\n";
            } else if constexpr (std::is_same_v<T, StringLitExpr>) {
                indent(os, level);
                os << "StringLit \"" << node.value << "\"\n";
            } else if constexpr (std::is_same_v<T, FStringExpr>) {
                indent(os, level);
                os << "FString (" << node.parts.size() << " parts)\n";
                for (const auto &p : node.parts) {
                    if (p.isExpr && p.expr) {
                        dumpExpr(*p.expr, os, level + 1);
                    } else {
                        indent(os, level + 1);
                        os << "Lit \"" << p.literal << "\"\n";
                    }
                }
            } else if constexpr (std::is_same_v<T, IdentExpr>) {
                indent(os, level);
                os << "Ident " << node.name << "\n";
            } else if constexpr (std::is_same_v<T, PathExpr>) {
                indent(os, level);
                os << "Path ";
                for (size_t i = 0; i < node.segments.size(); ++i) {
                    if (i > 0) os << "::";
                    os << node.segments[i];
                }
                os << "\n";
            } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                indent(os, level);
                os << "Unary " << unaryOpName(node.op) << "\n";
                if (node.operand) dumpExpr(*node.operand, os, level + 1);
            } else if constexpr (std::is_same_v<T, AddrOfExpr>) {
                indent(os, level);
                os << (node.isMutable ? "AddrOfMut &mut\n" : "AddrOf &\n");
                if (node.operand) dumpExpr(*node.operand, os, level + 1);
            } else if constexpr (std::is_same_v<T, DerefExpr>) {
                indent(os, level);
                os << "Deref .^\n";
                if (node.operand) dumpExpr(*node.operand, os, level + 1);
            } else if constexpr (std::is_same_v<T, TryExpr>) {
                indent(os, level);
                os << "Try ?\n";
                if (node.operand) dumpExpr(*node.operand, os, level + 1);
            } else if constexpr (std::is_same_v<T, CoalesceExpr>) {
                indent(os, level);
                os << "Coalesce ??\n";
                if (node.lhs) dumpExpr(*node.lhs, os, level + 1);
                if (node.rhs) dumpExpr(*node.rhs, os, level + 1);
            } else if constexpr (std::is_same_v<T, OrElseExpr>) {
                indent(os, level);
                os << "OrElse";
                if (node.errBindName.has_value()) os << " |" << *node.errBindName << "|";
                os << "\n";
                if (node.lhs) dumpExpr(*node.lhs, os, level + 1);
                if (node.handler) dumpExpr(*node.handler, os, level + 1);
            } else if constexpr (std::is_same_v<T, ReflectFieldExpr>) {
                indent(os, level);
                os << "ReflectField .(" << node.fieldVarName << ")\n";
                if (node.base) dumpExpr(*node.base, os, level + 1);
            } else if constexpr (std::is_same_v<T, ConstForExpr>) {
                indent(os, level);
                os << "ConstFor " << node.varName << " in "
                   << (node.kind == ReflectKind::FieldsOf ? "fields_of[" : "variants_of[")
                   << (node.targetType ? formatTypeExpr(*node.targetType) : "?") << "]\n";
                if (node.body) dumpBlock(*node.body, os, level + 1);
            } else if constexpr (std::is_same_v<T, FieldAccessExpr>) {
                indent(os, level);
                os << "Field ." << node.field << "\n";
                if (node.base) dumpExpr(*node.base, os, level + 1);
            } else if constexpr (std::is_same_v<T, MethodCallExpr>) {
                indent(os, level);
                os << "MethodCall ." << node.method << "\n";
                if (node.receiver) dumpExpr(*node.receiver, os, level + 1);
                for (const auto &arg : node.args) {
                    if (arg) dumpExpr(*arg, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, IndexExpr>) {
                indent(os, level);
                os << "Index []\n";
                if (node.base) dumpExpr(*node.base, os, level + 1);
                if (node.index) dumpExpr(*node.index, os, level + 1);
            } else if constexpr (std::is_same_v<T, SliceExpr>) {
                indent(os, level);
                os << (node.inclusive ? "Slice [..=]\n" : "Slice [..]\n");
                if (node.base) dumpExpr(*node.base, os, level + 1);
                if (node.start) dumpExpr(*node.start, os, level + 1);
                if (node.end) dumpExpr(*node.end, os, level + 1);
            } else if constexpr (std::is_same_v<T, RangeExpr>) {
                indent(os, level);
                os << (node.inclusive ? "RangeInclusive\n" : "Range\n");
                if (node.start) dumpExpr(*node.start, os, level + 1);
                if (node.end) dumpExpr(*node.end, os, level + 1);
            } else if constexpr (std::is_same_v<T, ClosureExpr>) {
                indent(os, level);
                os << "Closure |";
                for (size_t i = 0; i < node.params.size(); ++i) {
                    if (i > 0) os << ", ";
                    if (node.params[i].isMutable) os << "stag ";
                    os << node.params[i].name;
                    if (node.params[i].type) os << ": " << formatTypeExpr(*node.params[i].type);
                }
                os << "|";
                if (node.returnType) os << " -> " << formatTypeExpr(*node.returnType);
                os << "\n";
                if (node.body) dumpExpr(*node.body, os, level + 1);
            } else if constexpr (std::is_same_v<T, RecordLitExpr>) {
                indent(os, level);
                os << "RecordLit ";
                for (size_t i = 0; i < node.path.size(); ++i) {
                    if (i > 0) os << "::";
                    os << node.path[i];
                }
                os << "\n";
                for (const auto &f : node.fields) {
                    indent(os, level + 1);
                    os << f.name << ":\n";
                    if (f.value) dumpExpr(*f.value, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, TupleLitExpr>) {
                indent(os, level);
                os << "TupleLit (" << node.elements.size() << ")\n";
                for (const auto &e : node.elements) {
                    if (e) dumpExpr(*e, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, TupleIndexExpr>) {
                indent(os, level);
                os << "TupleIndex ." << node.index << "\n";
                if (node.base) dumpExpr(*node.base, os, level + 1);
            } else if constexpr (std::is_same_v<T, ArrayLitExpr>) {
                indent(os, level);
                os << "ArrayLit [" << node.elements.size() << "]\n";
                for (const auto &e : node.elements) {
                    if (e) dumpExpr(*e, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, ArrayRepeatExpr>) {
                indent(os, level);
                os << "ArrayRepeat\n";
                if (node.value) dumpExpr(*node.value, os, level + 1);
                if (node.countExpr) dumpExpr(*node.countExpr, os, level + 1);
            } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                indent(os, level);
                os << "Binary " << binaryOpName(node.op) << "\n";
                if (node.lhs) dumpExpr(*node.lhs, os, level + 1);
                if (node.rhs) dumpExpr(*node.rhs, os, level + 1);
            } else if constexpr (std::is_same_v<T, AssignExpr>) {
                indent(os, level);
                os << "Assign " << assignOpName(node.op) << "\n";
                if (node.target) dumpExpr(*node.target, os, level + 1);
                if (node.value) dumpExpr(*node.value, os, level + 1);
            } else if constexpr (std::is_same_v<T, PipeExpr>) {
                indent(os, level);
                os << "Pipe |>\n";
                if (node.lhs) dumpExpr(*node.lhs, os, level + 1);
                if (node.rhs) dumpExpr(*node.rhs, os, level + 1);
            } else if constexpr (std::is_same_v<T, CastExpr>) {
                indent(os, level);
                os << "Cast as " << (node.targetType ? formatTypeExpr(*node.targetType) : "?")
                   << "\n";
                if (node.expr) dumpExpr(*node.expr, os, level + 1);
            } else if constexpr (std::is_same_v<T, CallExpr>) {
                indent(os, level);
                os << "Call ";
                for (size_t i = 0; i < node.path.size(); ++i) {
                    if (i > 0) os << "::";
                    os << node.path[i];
                }
                os << "\n";
                for (const auto &arg : node.args) {
                    if (arg) dumpExpr(*arg, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, IndirectCallExpr>) {
                indent(os, level);
                os << "IndirectCall\n";
                if (node.callee) dumpExpr(*node.callee, os, level + 1);
                for (const auto &arg : node.args) {
                    if (arg) dumpExpr(*arg, os, level + 1);
                }
            } else if constexpr (std::is_same_v<T, SizeofExpr>) {
                indent(os, level);
                os << (node.isAlignof ? "Alignof " : "Sizeof ")
                   << (node.targetType ? formatTypeExpr(*node.targetType) : "?") << "\n";
            } else if constexpr (std::is_same_v<T, std::unique_ptr<BlockExpr>>) {
                if (node) dumpBlock(*node, os, level);
            } else if constexpr (std::is_same_v<T, IfExpr>) {
                indent(os, level);
                os << "If\n";
                if (node.condition) dumpExpr(*node.condition, os, level + 1);
                if (node.thenBranch) dumpBlock(*node.thenBranch, os, level + 1);
                if (node.elseBranch) {
                    indent(os, level + 1);
                    os << "Else\n";
                    dumpExpr(*node.elseBranch, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, WhenExpr>) {
                indent(os, level);
                os << "When\n";
                for (const auto &arm : node.arms) {
                    indent(os, level + 1);
                    os << (arm.isElse ? "ElseArm\n" : "Arm\n");
                    if (arm.condition) dumpExpr(*arm.condition, os, level + 2);
                    if (arm.body) dumpExpr(*arm.body, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, WhenMatchExpr>) {
                indent(os, level);
                os << "WhenMatch\n";
                if (node.subject) dumpExpr(*node.subject, os, level + 1);
                for (const auto &arm : node.arms) {
                    indent(os, level + 1);
                    os << "MatchArm\n";
                    if (arm.body) dumpExpr(*arm.body, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, LoopExpr>) {
                indent(os, level);
                os << (node.condition ? "LoopWhile" : "Loop");
                if (node.label.has_value()) {
                    os << " @" << *node.label;
                }
                os << "\n";
                if (node.condition) dumpExpr(*node.condition, os, level + 1);
                if (node.body) dumpBlock(*node.body, os, level + 1);
            } else if constexpr (std::is_same_v<T, ForExpr>) {
                indent(os, level);
                os << "For " << (node.isMutable ? "stag " : "") << node.varName;
                if (node.label.has_value()) {
                    os << " @" << *node.label;
                }
                os << "\n";
                if (node.iterable) dumpExpr(*node.iterable, os, level + 1);
                if (node.body) dumpBlock(*node.body, os, level + 1);
            } else if constexpr (std::is_same_v<T, ZoneExpr>) {
                indent(os, level);
                os << "Zone " << node.name << "\n";
                if (node.body) dumpBlock(*node.body, os, level + 1);
            } else if constexpr (std::is_same_v<T, BreakExpr>) {
                indent(os, level);
                os << "Break";
                if (node.label.has_value()) {
                    os << " @" << *node.label;
                }
                os << "\n";
                if (node.value) dumpExpr(*node.value, os, level + 1);
            } else if constexpr (std::is_same_v<T, ContinueExpr>) {
                indent(os, level);
                os << "Continue";
                if (node.label.has_value()) {
                    os << " @" << *node.label;
                }
                os << "\n";
            } else if constexpr (std::is_same_v<T, ReturnExpr>) {
                indent(os, level);
                os << "Return\n";
                if (node.value) dumpExpr(*node.value, os, level + 1);
            } else if constexpr (std::is_same_v<T, AsmExpr>) {
                indent(os, level);
                os << "Asm";
                if (node.isVolatile) os << " volatile";
                if (node.hasIntel) os << " intel";
                if (node.hasAtt) os << " att";
                if (node.isAlignStack) os << " alignstack";
                os << "\n";
                for (const auto &tpl : node.templates) {
                    indent(os, level + 1);
                    os << "Template \"" << tpl << "\"\n";
                }
                for (const auto &o : node.outputs) {
                    indent(os, level + 1);
                    os << "Out(\"" << o.constraint << "\") -> "
                       << (o.type ? formatTypeExpr(*o.type) : "?") << "\n";
                }
                for (const auto &in : node.inputs) {
                    indent(os, level + 1);
                    os << "In(\"" << in.constraint << "\")\n";
                    if (in.value) dumpExpr(*in.value, os, level + 2);
                }
                for (const auto &io : node.inouts) {
                    indent(os, level + 1);
                    os << "InOut(\"" << io.constraint << "\")\n";
                    if (io.value) dumpExpr(*io.value, os, level + 2);
                }
                for (const auto &c : node.clobbers) {
                    indent(os, level + 1);
                    os << "Clobber(\"" << c.name << "\")\n";
                }
            } else if constexpr (std::is_same_v<T, DispatchExpr>) {
                indent(os, level);
                os << "Dispatch (" << node.targets.size() << " targets)\n";
                if (node.indexExpr) dumpExpr(*node.indexExpr, os, level + 1);
                for (const auto &arm : node.arms) {
                    indent(os, level + 1);
                    os << "Arm @" << arm.label << "\n";
                    if (arm.body) dumpBlock(*arm.body, os, level + 2);
                }
            } else if constexpr (std::is_same_v<T, JumpExpr>) {
                indent(os, level);
                os << (node.isAddr ? "JumpAddr\n" : "Jump\n");
                if (node.target) dumpExpr(*node.target, os, level + 1);
            } else if constexpr (std::is_same_v<T, ProofAssertExpr>) {
                indent(os, level);
                os << "ProofAssert\n";
                if (node.condition) dumpExpr(*node.condition, os, level + 1);
            } else if constexpr (std::is_same_v<T, ForallExpr>) {
                indent(os, level);
                os << "Forall " << node.varName << (node.inclusive ? " ..=\n" : " ..\n");
                if (node.start) dumpExpr(*node.start, os, level + 1);
                if (node.end) dumpExpr(*node.end, os, level + 1);
                if (node.body) dumpExpr(*node.body, os, level + 1);
            } else if constexpr (std::is_same_v<T, DispatchAddrExpr>) {
                indent(os, level);
                os << "DispatchAddr @" << node.label << "\n";
            }
        },
        expr.node);
}

} // namespace

std::string_view unaryOpName(UnaryOp op) noexcept {
    switch (op) {
    case UnaryOp::Neg: return "-";
    case UnaryOp::Pos: return "+";
    case UnaryOp::Not: return "!";
    case UnaryOp::BitNot: return "~";
    }
    return "?";
}

std::string_view binaryOpName(BinaryOp op) noexcept {
    switch (op) {
    case BinaryOp::Add: return "+";
    case BinaryOp::Sub: return "-";
    case BinaryOp::Mul: return "*";
    case BinaryOp::Div: return "/";
    case BinaryOp::Rem: return "%";
    case BinaryOp::BitAnd: return "&";
    case BinaryOp::BitOr: return "|";
    case BinaryOp::BitXor: return "^";
    case BinaryOp::Shl: return "<<";
    case BinaryOp::Shr: return ">>";
    case BinaryOp::LogAnd: return "&&";
    case BinaryOp::LogOr: return "||";
    case BinaryOp::Eq: return "==";
    case BinaryOp::Ne: return "!=";
    case BinaryOp::Lt: return "<";
    case BinaryOp::Le: return "<=";
    case BinaryOp::Gt: return ">";
    case BinaryOp::Ge: return ">=";
    }
    return "?";
}

std::string_view assignOpName(AssignOp op) noexcept {
    switch (op) {
    case AssignOp::Assign: return "=";
    case AssignOp::AddAssign: return "+=";
    case AssignOp::SubAssign: return "-=";
    case AssignOp::MulAssign: return "*=";
    case AssignOp::DivAssign: return "/=";
    case AssignOp::RemAssign: return "%=";
    case AssignOp::BitAndAssign: return "&=";
    case AssignOp::BitOrAssign: return "|=";
    case AssignOp::BitXorAssign: return "^=";
    case AssignOp::ShlAssign: return "<<=";
    case AssignOp::ShrAssign: return ">>=";
    }
    return "?";
}

std::string formatTypeExpr(const TypeExpr &ty) {
    return std::visit(
        [](const auto &n) -> std::string {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, NamedTypeExpr>) {
                std::string s = n.moduleAlias.has_value() ? (*n.moduleAlias + "." + n.name) : n.name;
                if (!n.typeArgs.empty()) {
                    s += "[";
                    for (size_t i = 0; i < n.typeArgs.size(); ++i) {
                        if (i > 0) s += ", ";
                        s += n.typeArgs[i] ? formatTypeExpr(*n.typeArgs[i]) : "?";
                    }
                    s += "]";
                }
                return s;
            } else if constexpr (std::is_same_v<T, PtrTypeExpr>) {
                return std::string(n.isMutable ? "*mut " : "*") +
                       (n.pointee ? formatTypeExpr(*n.pointee) : "?");
            } else if constexpr (std::is_same_v<T, SliceTypeExpr>) {
                return std::string(n.isMutable ? "[]mut " : "[]") +
                       (n.element ? formatTypeExpr(*n.element) : "?");
            } else if constexpr (std::is_same_v<T, ArrayTypeExpr>) {
                std::string lenStr = "<expr>";
                if (n.lengthExpr) {
                    if (const auto *il = std::get_if<IntLitExpr>(&n.lengthExpr->node)) {
                        lenStr = std::to_string(il->value);
                    } else if (const auto *id = std::get_if<IdentExpr>(&n.lengthExpr->node)) {
                        lenStr = id->name;
                    }
                }
                return "[" + lenStr + "]" + (n.element ? formatTypeExpr(*n.element) : "?");
            } else if constexpr (std::is_same_v<T, VectorTypeExpr>) {
                std::string lenStr = "<expr>";
                if (n.lengthExpr) {
                    if (const auto *il = std::get_if<IntLitExpr>(&n.lengthExpr->node)) {
                        lenStr = std::to_string(il->value);
                    } else if (const auto *id = std::get_if<IdentExpr>(&n.lengthExpr->node)) {
                        lenStr = id->name;
                    }
                }
                return "vec[" + lenStr + "]" + (n.element ? formatTypeExpr(*n.element) : "?");
            } else if constexpr (std::is_same_v<T, FnPtrTypeExpr>) {
                std::string s;
                if (n.isExtern) {
                    if (n.callingConv == CallingConv::C || n.callingConv == CallingConv::Stag) {
                        s = "extern func(";
                    } else {
                        s = "extern \"" + std::string(callingConvName(n.callingConv)) + "\" func(";
                    }
                } else {
                    s = "func(";
                }
                for (size_t i = 0; i < n.paramTypes.size(); ++i) {
                    if (i > 0) s += ", ";
                    s += n.paramTypes[i] ? formatTypeExpr(*n.paramTypes[i]) : "?";
                }
                if (n.isVariadic) {
                    if (!n.paramTypes.empty()) s += ", ";
                    s += "...";
                }
                s += ")";
                if (n.returnType) {
                    s += " -> " + formatTypeExpr(*n.returnType);
                }
                return s;
            } else if constexpr (std::is_same_v<T, TupleTypeExpr>) {
                std::string s = "(";
                for (size_t i = 0; i < n.elements.size(); ++i) {
                    if (i > 0) s += ", ";
                    s += n.elements[i] ? formatTypeExpr(*n.elements[i]) : "?";
                }
                if (n.elements.size() == 1) s += ",";
                s += ")";
                return s;
            } else if constexpr (std::is_same_v<T, ErrorUnionTypeExpr>) {
                std::string s;
                for (size_t i = 0; i < n.members.size(); ++i) {
                    if (i > 0) s += " | ";
                    s += n.members[i] ? formatTypeExpr(*n.members[i]) : "?";
                }
                return s;
            }
        },
        ty.node);
}

void dumpAst(const Program &program, std::ostream &os) {
    os << "Program\n";
    for (const auto &imp : program.imports) {
        indent(os, 1);
        os << "Use ";
        if (imp.isCImport) {
            os << "c " << (imp.cIsSystemHeader ? "<" : "\"") << imp.cHeaderPath
               << (imp.cIsSystemHeader ? ">" : "\"");
        } else {
            for (size_t i = 0; i < imp.path.size(); ++i) {
                if (i > 0) os << "::";
                os << imp.path[i];
            }
        }
        if (imp.alias.has_value()) {
            os << " as " << *imp.alias;
        }
        if (!imp.items.empty()) {
            os << "::{";
            for (size_t i = 0; i < imp.items.size(); ++i) {
                if (i > 0) os << ", ";
                os << imp.items[i].name;
            }
            os << "}";
        }
        os << "\n";
    }
    for (const auto &c : program.constants) {
        indent(os, 1);
        os << (c.isPub ? "PubConst " : "Const ") << c.name << " : "
           << (c.type ? formatTypeExpr(*c.type) : "?") << "\n";
        if (c.value) dumpExpr(*c.value, os, 2);
    }
    for (const auto &st : program.statics) {
        indent(os, 1);
        if (st.isPub) os << "Pub";
        os << (st.isMutable ? "StaticMut " : "Static ") << st.name << " : "
           << (st.type ? formatTypeExpr(*st.type) : "?") << "\n";
        if (st.value) dumpExpr(*st.value, os, 2);
    }
    for (const auto &g : program.externGlobals) {
        indent(os, 1);
        if (g.isPub) os << "Pub";
        os << (g.isMutable ? "ExternMut " : "ExternLet ") << g.name << " : "
           << (g.type ? formatTypeExpr(*g.type) : "?") << "\n";
    }
    for (const auto &rec : program.records) {
        indent(os, 1);
        if (rec.isPub) os << "Pub";
        if (rec.isExtern) os << "Extern";
        if (rec.isPacked) os << "Packed";
        os << (rec.isUnion ? "Union " : "Record ") << rec.name;
        if (rec.isOpaque) {
            os << " (opaque)\n";
            continue;
        }
        os << " {\n";
        for (const auto &f : rec.fields) {
            indent(os, 2);
            os << f.name << ": " << (f.type ? formatTypeExpr(*f.type) : "?") << "\n";
        }
        indent(os, 1);
        os << "}\n";
    }
    for (const auto &ch : program.choices) {
        indent(os, 1);
        os << (ch.isPub ? "PubChoice " : "Choice ") << ch.name << " {\n";
        for (const auto &v : ch.variants) {
            indent(os, 2);
            os << v.name;
            if (v.kind == VariantKind::Tuple) {
                os << "(" << (v.tuplePayloadType ? formatTypeExpr(*v.tuplePayloadType) : "?")
                   << ")";
            } else if (v.kind == VariantKind::Record) {
                os << " { ... }";
            }
            os << "\n";
        }
        indent(os, 1);
        os << "}\n";
    }
    for (const auto &tr : program.traits) {
        indent(os, 1);
        os << (tr.isPub ? "PubTrait " : "Trait ") << tr.name;
        if (!tr.supertraits.empty()) {
            os << " : ";
            for (size_t i = 0; i < tr.supertraits.size(); ++i) {
                if (i > 0) os << " + ";
                if (tr.supertraits[i].moduleAlias.has_value()) {
                    os << *tr.supertraits[i].moduleAlias << "::";
                }
                os << tr.supertraits[i].name;
            }
        }
        os << " {\n";
        for (const auto &at : tr.assocTypes) {
            indent(os, 2);
            os << "AssocType " << at.name;
            if (at.defaultType) os << " = " << formatTypeExpr(*at.defaultType);
            os << "\n";
        }
        for (const auto &m : tr.methods) {
            indent(os, 2);
            os << (m.isConst ? "ConstTraitMethod " : "TraitMethod ") << m.name
               << (m.body ? " (default)" : " (required)") << "\n";
        }
        indent(os, 1);
        os << "}\n";
    }
    for (const auto &onBlk : program.onBlocks) {
        indent(os, 1);
        os << "On " << onBlk.targetType;
        if (onBlk.forTrait.has_value()) {
            os << " for ";
            if (onBlk.forTrait->moduleAlias.has_value()) {
                os << *onBlk.forTrait->moduleAlias << "::";
            }
            os << onBlk.forTrait->name;
        }
        os << " {\n";
        for (const auto &at : onBlk.assocTypes) {
            indent(os, 2);
            os << "AssocType " << at.name << " = "
               << (at.defaultType ? formatTypeExpr(*at.defaultType) : "?") << "\n";
        }
        for (const auto &m : onBlk.methods) {
            indent(os, 2);
            os << (m.isPub ? "PubMethod " : "Method ") << m.name << "\n";
            if (m.body) dumpExpr(*m.body, os, 3);
        }
        indent(os, 1);
        os << "}\n";
    }
    for (const auto &fn : program.functions) {
        indent(os, 1);
        if (fn.isPub) os << "Pub";
        os << (fn.isExtern ? "ExternFn " : "Fn ") << fn.name << "(";
        for (size_t i = 0; i < fn.params.size(); ++i) {
            if (i > 0) os << ", ";
            if (fn.params[i].isMutable) os << "var ";
            os << fn.params[i].name << ": "
               << (fn.params[i].type ? formatTypeExpr(*fn.params[i].type) : "?");
        }
        os << ") -> " << (fn.returnType ? formatTypeExpr(*fn.returnType) : "unit") << "\n";
        if (fn.body) {
            dumpExpr(*fn.body, os, 2);
        }
    }
    for (const auto &t : program.tests) {
        indent(os, 1);
        os << "Test \"" << t.name << "\"\n";
    }
}

} // namespace stag::ast
