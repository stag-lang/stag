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

#include "stag/Formatter.hpp"
#include "stag/Lexer.hpp"
#include "stag/Parser.hpp"

#include <algorithm>
#include <charconv>
#include <cmath>
#include <iomanip>
#include <sstream>
#include <utility>

namespace stag {

namespace {

std::string escapeString(std::string_view s, bool escapeBraces) {
    std::string out;
    out.reserve(s.size() + 8);
    static constexpr char kHex[] = "0123456789abcdef";
    for (const char c : s) {
        const unsigned char uc = static_cast<unsigned char>(c);
        switch (c) {
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        case '\\': out += "\\\\"; break;
        case '"': out += "\\\""; break;
        case '\0': out += "\\0"; break;
        case '{':
            if (escapeBraces) out += "{{";
            else out.push_back('{');
            break;
        case '}':
            if (escapeBraces) out += "}}";
            else out.push_back('}');
            break;
        default:
            if (uc < 0x20 || uc == 0x7F) {
                out += "\\x";
                out.push_back(kHex[(uc >> 4) & 0xF]);
                out.push_back(kHex[uc & 0xF]);
            } else {
                out.push_back(c);
            }
            break;
        }
    }
    return out;
}

std::string formatFloatLiteral(double value, LiteralSuffix suffix) {
    std::string s;
    if (!std::isfinite(value)) {
        // Preserve overflowed floating-point literals (e.g. `1e309`) as valid float syntax
        // instead of emitting bare `inf`/`nan` identifiers.
        s = std::signbit(value) ? "-1e309" : "1e309";
    } else {
        char buf[64];
        auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), value);
        if (ec == std::errc{}) {
            s.assign(buf, ptr);
        } else {
            std::ostringstream os;
            os << std::setprecision(17) << value;
            s = os.str();
        }
    }
    if (s.find('.') == std::string::npos && s.find('e') == std::string::npos &&
        s.find('E') == std::string::npos) {
        s += ".0";
    }
    if (suffix != LiteralSuffix::None) {
        s += literalSuffixName(suffix);
    }
    return s;
}

int exprPrecedence(const ast::Expr &expr) noexcept {
    if (std::holds_alternative<ast::AssignExpr>(expr.node)) return 1;
    if (std::holds_alternative<ast::PipeExpr>(expr.node)) return 2;
    if (std::holds_alternative<ast::RangeExpr>(expr.node)) return 3;
    if (const auto *b = std::get_if<ast::BinaryExpr>(&expr.node)) {
        switch (b->op) {
        case ast::BinaryOp::LogOr: return 4;
        case ast::BinaryOp::LogAnd: return 5;
        case ast::BinaryOp::Eq:
        case ast::BinaryOp::Ne:
        case ast::BinaryOp::Lt:
        case ast::BinaryOp::Le:
        case ast::BinaryOp::Gt:
        case ast::BinaryOp::Ge: return 6;
        case ast::BinaryOp::BitOr: return 7;
        case ast::BinaryOp::BitXor: return 8;
        case ast::BinaryOp::BitAnd: return 9;
        case ast::BinaryOp::Shl:
        case ast::BinaryOp::Shr: return 10;
        case ast::BinaryOp::Add:
        case ast::BinaryOp::Sub: return 11;
        case ast::BinaryOp::Mul:
        case ast::BinaryOp::Div:
        case ast::BinaryOp::Rem: return 12;
        }
    }
    if (std::holds_alternative<ast::CastExpr>(expr.node)) return 13;
    if (std::holds_alternative<ast::UnaryExpr>(expr.node) ||
        std::holds_alternative<ast::AddrOfExpr>(expr.node) ||
        std::holds_alternative<ast::DerefExpr>(expr.node)) {
        return 14;
    }
    if (std::holds_alternative<ast::FieldAccessExpr>(expr.node) ||
        std::holds_alternative<ast::TupleIndexExpr>(expr.node) ||
        std::holds_alternative<ast::MethodCallExpr>(expr.node) ||
        std::holds_alternative<ast::IndexExpr>(expr.node) ||
        std::holds_alternative<ast::SliceExpr>(expr.node) ||
        std::holds_alternative<ast::IndirectCallExpr>(expr.node) ||
        std::holds_alternative<ast::TryExpr>(expr.node)) {
        return 15;
    }
    if (std::holds_alternative<ast::IfExpr>(expr.node) ||
        std::holds_alternative<ast::WhenExpr>(expr.node) ||
        std::holds_alternative<ast::WhenMatchExpr>(expr.node) ||
        std::holds_alternative<ast::LoopExpr>(expr.node) ||
        std::holds_alternative<ast::ForExpr>(expr.node) ||
        std::holds_alternative<ast::ZoneExpr>(expr.node) ||
        std::holds_alternative<ast::DispatchExpr>(expr.node) ||
        std::holds_alternative<ast::JumpExpr>(expr.node) ||
        std::holds_alternative<ast::ClosureExpr>(expr.node) ||
        std::holds_alternative<ast::ReturnExpr>(expr.node) ||
        std::holds_alternative<ast::BreakExpr>(expr.node) ||
        std::holds_alternative<ast::ContinueExpr>(expr.node) ||
        std::holds_alternative<std::unique_ptr<ast::BlockExpr>>(expr.node)) {
        return 0;
    }
    return 16;
}

bool isSimpleSingleExprBlock(const ast::BlockExpr &blk) noexcept {
    return !blk.isTrusted && !blk.isCritical && blk.stmts.empty() && blk.tail != nullptr &&
           !std::holds_alternative<ast::WhenExpr>(blk.tail->node) &&
           !std::holds_alternative<ast::WhenMatchExpr>(blk.tail->node) &&
           !std::holds_alternative<ast::LoopExpr>(blk.tail->node) &&
           !std::holds_alternative<ast::ForExpr>(blk.tail->node) &&
           !std::holds_alternative<ast::ZoneExpr>(blk.tail->node) &&
           !std::holds_alternative<ast::DispatchExpr>(blk.tail->node) &&
           !std::holds_alternative<std::unique_ptr<ast::BlockExpr>>(blk.tail->node);
}

bool exprNeedsMultiLine(const ast::Expr &expr) noexcept {
    if (std::holds_alternative<ast::WhenExpr>(expr.node) ||
        std::holds_alternative<ast::WhenMatchExpr>(expr.node) ||
        std::holds_alternative<ast::LoopExpr>(expr.node) ||
        std::holds_alternative<ast::ForExpr>(expr.node) ||
        std::holds_alternative<ast::ZoneExpr>(expr.node) ||
        std::holds_alternative<ast::DispatchExpr>(expr.node)) {
        return true;
    }
    if (const auto *blkPtr = std::get_if<std::unique_ptr<ast::BlockExpr>>(&expr.node)) {
        if (*blkPtr && ((*blkPtr)->isTrusted || (*blkPtr)->isCritical || !(*blkPtr)->stmts.empty() ||
                        ((*blkPtr)->tail && exprNeedsMultiLine(*(*blkPtr)->tail)))) {
            return true;
        }
    }
    if (const auto *ifE = std::get_if<ast::IfExpr>(&expr.node)) {
        if (ifE->thenBranch && !isSimpleSingleExprBlock(*ifE->thenBranch)) return true;
        if (ifE->elseBranch) {
            if (const auto *eb = std::get_if<std::unique_ptr<ast::BlockExpr>>(&ifE->elseBranch->node)) {
                if (*eb && !isSimpleSingleExprBlock(**eb)) return true;
            } else if (exprNeedsMultiLine(*ifE->elseBranch)) {
                return true;
            }
        }
    }
    return false;
}

class PrettyPrinter {
public:
    PrettyPrinter(const ast::Program &program, const std::vector<Comment> &comments,
                  const FormatOptions &options)
        : program_(program), comments_(comments), options_(options) {}

    std::string run() {
        // Identify inline OnDecls that belong inside their owning RecordDecl / ChoiceDecl.
        std::vector<bool> onIsInlined(program_.onBlocks.size(), false);
        for (size_t i = 0; i < program_.onBlocks.size(); ++i) {
            if (program_.onBlocks[i].wasInline) {
                onIsInlined[i] = true;
            }
        }

        enum class TopKind : uint8_t {
            Import,
            Const,
            Static,
            ExternGlobal,
            Record,
            Choice,
            Trait,
            On,
            Fn,
            Test,
        };
        struct TopItem {
            uint32_t offset;
            TopKind kind;
            size_t index;
        };
        std::vector<TopItem> items;
        for (size_t i = 0; i < program_.imports.size(); ++i)
            items.push_back({program_.imports[i].span.begin, TopKind::Import, i});
        for (size_t i = 0; i < program_.constants.size(); ++i)
            items.push_back({program_.constants[i].span.begin, TopKind::Const, i});
        for (size_t i = 0; i < program_.statics.size(); ++i)
            items.push_back({program_.statics[i].span.begin, TopKind::Static, i});
        for (size_t i = 0; i < program_.externGlobals.size(); ++i)
            items.push_back({program_.externGlobals[i].span.begin, TopKind::ExternGlobal, i});
        for (size_t i = 0; i < program_.records.size(); ++i)
            items.push_back({program_.records[i].span.begin, TopKind::Record, i});
        for (size_t i = 0; i < program_.choices.size(); ++i)
            items.push_back({program_.choices[i].span.begin, TopKind::Choice, i});
        for (size_t i = 0; i < program_.traits.size(); ++i)
            items.push_back({program_.traits[i].span.begin, TopKind::Trait, i});
        for (size_t i = 0; i < program_.onBlocks.size(); ++i) {
            if (!onIsInlined[i]) {
                items.push_back({program_.onBlocks[i].span.begin, TopKind::On, i});
            }
        }
        for (size_t i = 0; i < program_.functions.size(); ++i)
            items.push_back({program_.functions[i].span.begin, TopKind::Fn, i});
        for (size_t i = 0; i < program_.tests.size(); ++i)
            items.push_back({program_.tests[i].span.begin, TopKind::Test, i});

        std::stable_sort(items.begin(), items.end(),
                         [](const TopItem &a, const TopItem &b) { return a.offset < b.offset; });

        std::optional<TopKind> prevKind;
        bool prevWasExternFn = false;

        for (size_t idx = 0; idx < items.size(); ++idx) {
            const auto &it = items[idx];
            const bool isExternFn =
                (it.kind == TopKind::Fn && program_.functions[it.index].isExtern);
            const bool groupTight =
                prevKind.has_value() &&
                ((it.kind == TopKind::Import && *prevKind == TopKind::Import) ||
                 (it.kind == TopKind::Const && *prevKind == TopKind::Const) ||
                 (it.kind == TopKind::Static && *prevKind == TopKind::Static) ||
                 (it.kind == TopKind::ExternGlobal && *prevKind == TopKind::ExternGlobal) ||
                 (isExternFn && prevWasExternFn));

            if (idx > 0 && !groupTight) {
                emitBlankLine();
            }

            emitCommentsBefore(it.offset, 0);

            switch (it.kind) {
            case TopKind::Import:
                emitImport(program_.imports[it.index]);
                break;
            case TopKind::Const:
                emitConst(program_.constants[it.index]);
                break;
            case TopKind::Static:
                emitStatic(program_.statics[it.index]);
                break;
            case TopKind::ExternGlobal:
                emitExternGlobal(program_.externGlobals[it.index]);
                break;
            case TopKind::Record:
                emitRecord(program_.records[it.index]);
                break;
            case TopKind::Choice:
                emitChoice(program_.choices[it.index]);
                break;
            case TopKind::Trait:
                emitTrait(program_.traits[it.index]);
                break;
            case TopKind::On:
                emitAttach(program_.onBlocks[it.index]);
                break;
            case TopKind::Fn:
                emitFn(program_.functions[it.index], 0);
                break;
            case TopKind::Test:
                emitTest(program_.tests[it.index]);
                break;
            }

            prevKind = it.kind;
            prevWasExternFn = isExternFn;
        }

        // Flush any remaining comments at EOF
        while (commentIdx_ < comments_.size()) {
            emitIndent(0);
            out_ += comments_[commentIdx_].text;
            out_.push_back('\n');
            ++commentIdx_;
        }

        // Guarantee single trailing newline if non-empty
        while (out_.size() >= 2 && out_[out_.size() - 1] == '\n' && out_[out_.size() - 2] == '\n') {
            out_.pop_back();
        }
        return out_;
    }

private:
    static constexpr int kMaxFormatDepth = 256;

    // Legacy indent/end emission branches are retained intact in PrettyPrinter, but disabled
    // in Stag 0.2.0+: the formatter always emits official brace-delimited `{ ... }` blocks
    // (automatically migrating legacy indentation and `end` input to braces).
    bool useBraces() const noexcept { return true; }
    bool useEnd() const noexcept { return false; }
    bool requireSemi() const noexcept { return options_.semicolons == SemicolonPolicy::Required; }
    bool forbidSemi() const noexcept { return options_.semicolons == SemicolonPolicy::Forbidden; }

    void emitStmtEnd(bool forceSemi = false) {
        if (requireSemi() || (forceSemi && !forbidSemi())) {
            out_.push_back(';');
        }
        out_.push_back('\n');
    }

    void emitBlockOpen() {
        if (useBraces()) {
            out_ += " {\n";
        } else {
            out_ += ":\n";
        }
    }

    void emitBlockClose(int indent) {
        if (useBraces()) {
            emitIndent(indent);
            out_ += "}\n";
        } else if (useEnd()) {
            emitIndent(indent);
            out_ += "end\n";
        }
    }

    void emitIndent(int level) {
        if (level <= 0) return;
        if (options_.indentStyle == IndentStylePolicy::Tabs) {
            out_.append(static_cast<size_t>(level), '\t');
        } else {
            const int spaces = level * options_.indentWidth;
            out_.append(static_cast<size_t>(spaces), ' ');
        }
    }

    void emitBlankLine() {
        if (!out_.empty() && out_.back() == '\n') {
            if (out_.size() < 2 || out_[out_.size() - 2] != '\n') {
                out_.push_back('\n');
            }
        }
    }

    void emitCommentsBefore(uint32_t offset, int indent) {
        while (commentIdx_ < comments_.size() && comments_[commentIdx_].startOffset < offset) {
            emitIndent(indent);
            out_ += comments_[commentIdx_].text;
            out_.push_back('\n');
            ++commentIdx_;
        }
    }

    std::string fmtTraitRef(const ast::TraitRef &tr) const {
        if (tr.moduleAlias.has_value()) {
            return *tr.moduleAlias + "." + tr.name;
        }
        return tr.name;
    }

    std::string fmtGenericParams(const std::vector<ast::GenericParam> &params) const {
        if (params.empty()) return "";
        std::string s = "[";
        for (size_t i = 0; i < params.size(); ++i) {
            if (i > 0) s += ", ";
            s += params[i].name;
            if (!params[i].bounds.empty()) {
                s += ": ";
                for (size_t b = 0; b < params[i].bounds.size(); ++b) {
                    if (b > 0) s += " + ";
                    s += fmtTraitRef(params[i].bounds[b]);
                }
            }
        }
        s += "]";
        return s;
    }

    std::string fmtTypeArgs(const std::vector<ast::TypeExprPtr> &args) const {
        if (args.empty()) return "";
        std::string s = "[";
        for (size_t i = 0; i < args.size(); ++i) {
            if (i > 0) s += ", ";
            s += args[i] ? fmtType(*args[i]) : "?";
        }
        s += "]";
        return s;
    }

    std::string fmtType(const ast::TypeExpr &ty, int depth = 0) const {
        if (depth > kMaxFormatDepth) return "?";
        return std::visit(
            [&](const auto &n) -> std::string {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, ast::NamedTypeExpr>) {
                    std::string s;
                    if (n.moduleAlias.has_value()) {
                        s += *n.moduleAlias + ".";
                    }
                    s += n.name;
                    s += fmtTypeArgs(n.typeArgs);
                    return s;
                } else if constexpr (std::is_same_v<T, ast::PtrTypeExpr>) {
                    return std::string(n.isMutable ? "*mut " : "*") +
                           (n.pointee ? fmtType(*n.pointee, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::SliceTypeExpr>) {
                    return std::string(n.isMutable ? "[]mut " : "[]") +
                           (n.element ? fmtType(*n.element, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::ArrayTypeExpr>) {
                    std::string lenStr = n.lengthExpr ? fmtExprInline(*n.lengthExpr, 0) : "0";
                    return "[" + lenStr + "]" + (n.element ? fmtType(*n.element, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::VectorTypeExpr>) {
                    std::string lanesStr = n.lengthExpr ? fmtExprInline(*n.lengthExpr, 0) : "0";
                    return "vec[" + lanesStr + "]" +
                           (n.element ? fmtType(*n.element, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::TupleTypeExpr>) {
                    std::string s = "(";
                    for (size_t i = 0; i < n.elements.size(); ++i) {
                        if (i > 0) s += ", ";
                        s += n.elements[i] ? fmtType(*n.elements[i], depth + 1) : "?";
                    }
                    s += ")";
                    return s;
                } else if constexpr (std::is_same_v<T, ast::FnPtrTypeExpr>) {
                    std::string s;
                    if (n.isExtern) {
                        if (n.callingConv == CallingConv::C || n.callingConv == CallingConv::Stag) {
                            s = "extern func(";
                        } else {
                            s = "extern \"" + std::string(callingConvName(n.callingConv)) +
                                "\" func(";
                        }
                    } else {
                        s = "func(";
                    }
                    for (size_t i = 0; i < n.paramTypes.size(); ++i) {
                        if (i > 0) s += ", ";
                        s += n.paramTypes[i] ? fmtType(*n.paramTypes[i], depth + 1) : "?";
                    }
                    if (n.isVariadic) {
                        if (!n.paramTypes.empty()) s += ", ";
                        s += "...";
                    }
                    s += ")";
                    if (n.returnType) {
                        s += " -> " + fmtType(*n.returnType, depth + 1);
                    }
                    return s;
                }
            },
            ty.node);
    }

    std::string fmtPath(const std::vector<std::string> &segs,
                        const std::vector<std::vector<ast::TypeExprPtr>> &typeArgs) const {
        std::string s;
        for (size_t i = 0; i < segs.size(); ++i) {
            if (i > 0) s.push_back('.');
            s += segs[i];
            if (i < typeArgs.size() && !typeArgs[i].empty()) {
                s += fmtTypeArgs(typeArgs[i]);
            }
        }
        return s;
    }

    void emitImport(const ast::ImportDecl &imp) {
        out_ += "use ";
        if (imp.isCImport) {
            out_ += "c ";
            if (imp.cIsSystemHeader) {
                out_.push_back('<');
                out_ += imp.cHeaderPath;
                out_.push_back('>');
            } else {
                out_.push_back('"');
                for (char ch : imp.cHeaderPath) {
                    if (ch == '"' || ch == '\\') out_.push_back('\\');
                    out_.push_back(ch);
                }
                out_.push_back('"');
            }
        } else {
            for (size_t i = 0; i < imp.path.size(); ++i) {
                if (i > 0) out_.push_back('.');
                out_ += imp.path[i];
            }
        }
        if (!imp.items.empty()) {
            out_ += " (";
            for (size_t i = 0; i < imp.items.size(); ++i) {
                if (i > 0) out_ += ", ";
                out_ += imp.items[i].name;
            }
            out_ += ")";
        } else if (imp.alias.has_value()) {
            out_ += " as " + *imp.alias;
        }
        emitStmtEnd();
    }

    void emitConst(const ast::ConstDecl &c) {
        if (c.isPub) out_ += "pub ";
        out_ += "const " + c.name + ": " + (c.type ? fmtType(*c.type) : "?") + " = ";
        if (c.value) out_ += fmtExprInline(*c.value, 0);
        emitStmtEnd();
    }

    void emitStatic(const ast::StaticDecl &st) {
        if (st.isPub) out_ += "pub ";
        out_ += st.isMutable ? "static var " : "static ";
        out_ += st.name + ": " + (st.type ? fmtType(*st.type) : "?") + " = ";
        if (st.value) out_ += fmtExprInline(*st.value, 0);
        emitStmtEnd();
    }

    void emitExternGlobal(const ast::ExternGlobalDecl &eg) {
        if (eg.isPub) out_ += "pub ";
        out_ += eg.isMutable ? "extern var " : "extern const ";
        out_ += eg.name + ": " + (eg.type ? fmtType(*eg.type) : "?");
        emitStmtEnd();
    }

    std::vector<const ast::FnDecl *> findInlineMethods(const std::string &typeName,
                                                       Span ownerSpan) const {
        std::vector<const ast::FnDecl *> result;
        for (const auto &on : program_.onBlocks) {
            if (on.wasInline && on.targetType == typeName &&
                on.span.begin >= ownerSpan.begin && on.span.end <= ownerSpan.end) {
                for (const auto &m : on.methods) {
                    result.push_back(&m);
                }
            }
        }
        return result;
    }

    void emitRecord(const ast::RecordDecl &rec) {
        if (rec.isPub) out_ += "pub ";
        if (rec.isExtern) out_ += "extern ";
        if (rec.isPacked) out_ += "packed ";
        out_ += rec.isUnion ? "union " : "record ";
        out_ += rec.name + fmtGenericParams(rec.typeParams);

        auto inlineMethods = findInlineMethods(rec.name, rec.span);
        if (rec.isOpaque || (rec.fields.empty() && inlineMethods.empty())) {
            out_.push_back('\n');
            return;
        }
        emitBlockOpen();
        for (const auto &f : rec.fields) {
            emitCommentsBefore(f.span.begin, 1);
            emitIndent(1);
            out_ += f.name + ": " + (f.type ? fmtType(*f.type) : "?") + "\n";
        }
        for (size_t i = 0; i < inlineMethods.size(); ++i) {
            if (i > 0 || !rec.fields.empty()) {
                emitBlankLine();
            }
            emitCommentsBefore(inlineMethods[i]->span.begin, 1);
            emitFn(*inlineMethods[i], 1);
        }
        emitBlockClose(0);
    }

    void emitChoice(const ast::ChoiceDecl &ch) {
        if (ch.isPub) out_ += "pub ";
        out_ += "choice " + ch.name + fmtGenericParams(ch.typeParams);
        emitBlockOpen();
        auto inlineMethods = findInlineMethods(ch.name, ch.span);
        if (ch.variants.empty() && inlineMethods.empty()) {
            if (!useBraces()) {
                emitIndent(1);
                out_ += "pass\n";
            }
            emitBlockClose(0);
            return;
        }
        for (const auto &v : ch.variants) {
            emitCommentsBefore(v.span.begin, 1);
            emitIndent(1);
            out_ += v.name;
            if (v.kind == VariantKind::Tuple) {
                out_ += "(" + (v.tuplePayloadType ? fmtType(*v.tuplePayloadType) : "?") + ")";
            } else if (v.kind == VariantKind::Record) {
                out_ += " { ";
                for (size_t i = 0; i < v.fields.size(); ++i) {
                    if (i > 0) out_ += ", ";
                    out_ += v.fields[i].name + ": " +
                            (v.fields[i].type ? fmtType(*v.fields[i].type) : "?");
                }
                out_ += " }";
            }
            out_.push_back('\n');
        }
        for (size_t i = 0; i < inlineMethods.size(); ++i) {
            if (i > 0 || !ch.variants.empty()) {
                emitBlankLine();
            }
            emitCommentsBefore(inlineMethods[i]->span.begin, 1);
            emitFn(*inlineMethods[i], 1);
        }
        emitBlockClose(0);
    }

    void emitTrait(const ast::TraitDecl &tr) {
        if (tr.isPub) out_ += "pub ";
        out_ += "trait " + tr.name;
        if (!tr.supertraits.empty()) {
            out_ += " : ";
            for (size_t i = 0; i < tr.supertraits.size(); ++i) {
                if (i > 0) out_ += " + ";
                out_ += fmtTraitRef(tr.supertraits[i]);
            }
        }
        if (tr.assocTypes.empty() && tr.methods.empty()) {
            out_.push_back('\n');
            return;
        }
        emitBlockOpen();
        for (const auto &at : tr.assocTypes) {
            emitCommentsBefore(at.span.begin, 1);
            emitIndent(1);
            out_ += "type " + at.name;
            if (at.defaultType) {
                out_ += " = " + fmtType(*at.defaultType);
            }
            out_.push_back('\n');
        }
        for (size_t i = 0; i < tr.methods.size(); ++i) {
            if (i > 0 && (tr.methods[i].body || tr.methods[i - 1].body)) {
                emitBlankLine();
            }
            emitCommentsBefore(tr.methods[i].span.begin, 1);
            emitFn(tr.methods[i], 1);
        }
        emitBlockClose(0);
    }

    void emitAttach(const ast::OnDecl &on) {
        out_ += "attach";
        if (!on.typeParams.empty()) {
            out_ += fmtGenericParams(on.typeParams);
        }
        out_ += " " + on.targetType;
        if (!on.typeParams.empty()) {
            out_ += "[";
            for (size_t i = 0; i < on.typeParams.size(); ++i) {
                if (i > 0) out_ += ", ";
                out_ += on.typeParams[i].name;
            }
            out_ += "]";
        }
        if (on.forTrait.has_value()) {
            out_ += " : " + fmtTraitRef(*on.forTrait);
        }
        emitBlockOpen();
        if (on.assocTypes.empty() && on.methods.empty()) {
            if (!useBraces()) {
                emitIndent(1);
                out_ += "pass\n";
            }
            emitBlockClose(0);
            return;
        }
        for (const auto &at : on.assocTypes) {
            emitCommentsBefore(at.span.begin, 1);
            emitIndent(1);
            out_ += "type " + at.name + " = " + (at.defaultType ? fmtType(*at.defaultType) : "?") +
                    "\n";
        }
        for (size_t i = 0; i < on.methods.size(); ++i) {
            if (i > 0 || !on.assocTypes.empty()) {
                emitBlankLine();
            }
            emitCommentsBefore(on.methods[i].span.begin, 1);
            emitFn(on.methods[i], 1);
        }
        emitBlockClose(0);
    }

    static std::string blockHeaderPrefix(const ast::BlockExpr &blk) {
        if (blk.isTrusted && blk.isCritical) return "@trusted @critical";
        if (blk.isTrusted) return "@trusted";
        if (blk.isCritical) return "@critical";
        return "do";
    }

    void emitHintsLines(const std::vector<ast::HintAttr> &hints, int indent) {
        for (const auto &h : hints) {
            emitIndent(indent);
            out_ += "@" + h.name;
            if (h.exprArg) {
                out_ += "(" + fmtExprInline(*h.exprArg, 0) + ")";
            } else if (h.intArg.has_value()) {
                out_ += "(" + std::to_string(*h.intArg) + ")";
            }
            out_ += "\n";
        }
    }

    std::string fmtHintsInlinePrefixStr(const std::vector<ast::HintAttr> &hints) const {
        std::string s;
        for (const auto &h : hints) {
            s += "@" + h.name;
            if (h.exprArg) {
                s += "(" + fmtExprInline(*h.exprArg, 0) + ")";
            } else if (h.intArg.has_value()) {
                s += "(" + std::to_string(*h.intArg) + ")";
            }
            s += " ";
        }
        return s;
    }

    void emitHintsInlinePrefix(const std::vector<ast::HintAttr> &hints) {
        out_ += fmtHintsInlinePrefixStr(hints);
    }

    void emitFn(const ast::FnDecl &fn, int indent) {
        emitHintsLines(fn.hints, indent);
        emitIndent(indent);
        if (fn.isPub) out_ += "pub ";
        if (fn.isExtern) {
            if (fn.callingConv == CallingConv::C || fn.callingConv == CallingConv::Stag) {
                out_ += "extern ";
            } else {
                out_ += "extern \"" + std::string(callingConvName(fn.callingConv)) + "\" ";
            }
        }
        if (fn.isConst) out_ += "const ";
        out_ += "func " + fn.name + fmtGenericParams(fn.typeParams) + "(";

        bool first = true;
        switch (fn.selfKind) {
        case ast::SelfKind::None: break;
        case ast::SelfKind::Value: out_ += "self"; first = false; break;
        case ast::SelfKind::MutValue: out_ += "var self"; first = false; break;
        case ast::SelfKind::Ref: out_ += "in self"; first = false; break;
        case ast::SelfKind::MutRef: out_ += "mut self"; first = false; break;
        }
        for (const auto &p : fn.params) {
            if (!first) out_ += ", ";
            first = false;
            if (p.isNoAlias) out_ += "@noalias ";
            if (p.isMutable) out_ += "var ";
            out_ += p.name + ": " + (p.type ? fmtType(*p.type) : "?");
            if (p.defaultValue) {
                out_ += " = " + fmtExprInline(*p.defaultValue, 0);
            }
        }
        if (fn.isVariadic) {
            if (!first) out_ += ", ";
            out_ += "...";
        }
        out_ += ")";
        if (fn.returnType) {
            out_ += " -> " + fmtType(*fn.returnType);
        }

        if (!fn.body) {
            emitStmtEnd();
            return;
        }

        if (const auto *blkPtr = std::get_if<std::unique_ptr<ast::BlockExpr>>(&fn.body->node)) {
            emitBlockOpen();
            if (*blkPtr) {
                emitBlockBody(**blkPtr, indent + 1);
            } else if (!useBraces()) {
                emitIndent(indent + 1);
                out_ += "pass\n";
            }
            emitBlockClose(indent);
        } else if (!exprNeedsMultiLine(*fn.body)) {
            out_ += " = " + fmtExprInline(*fn.body, 0);
            emitStmtEnd();
        } else {
            emitBlockOpen();
            emitExprStmtOrTail(*fn.body, indent + 1, false);
            emitBlockClose(indent);
        }
    }

    void emitTest(const ast::TestDecl &td) {
        out_ += "test \"" + escapeString(td.name, false) + "\"";
        emitBlockOpen();
        if (td.body) {
            emitBlockBody(*td.body, 1);
        } else if (!useBraces()) {
            emitIndent(1);
            out_ += "pass\n";
        }
        emitBlockClose(0);
    }

    std::string fmtDestructItem(const ast::DestructItem &item, int depth = 0) const {
        if (depth > kMaxFormatDepth) return "_";
        if (item.isWildcard) return "_";
        if (item.isNested) {
            std::string s = "(";
            for (size_t i = 0; i < item.nested.size(); ++i) {
                if (i > 0) s += ", ";
                s += fmtDestructItem(item.nested[i], depth + 1);
            }
            s += ")";
            return s;
        }
        return (item.isMutable ? "var " : "") + item.name;
    }

    void emitBlockBody(const ast::BlockExpr &blk, int indent) {
        if (blk.stmts.empty() &&
            (!blk.tail || std::holds_alternative<ast::UnitLitExpr>(blk.tail->node))) {
            if (!useBraces()) {
                emitIndent(indent);
                out_ += "pass\n";
            }
            return;
        }
        for (size_t i = 0; i < blk.stmts.size(); ++i) {
            const auto &stmt = blk.stmts[i];
            if (!stmt) continue;
            emitCommentsBefore(stmt->span.begin, indent);
            const bool isFinalWithoutTail = (i + 1 == blk.stmts.size() && blk.tail == nullptr);
            emitStmt(*stmt, indent, isFinalWithoutTail);
        }
        if (blk.tail) {
            emitCommentsBefore(blk.tail->span.begin, indent);
            emitExprStmtOrTail(*blk.tail, indent, false, false);
        }
    }

    void emitStmt(const ast::Stmt &stmt, int indent, bool isFinalWithoutTail) {
        if (const auto *b = std::get_if<ast::BindingStmt>(&stmt.node)) {
            emitIndent(indent);
            if (b->isMutable) {
                out_ += "var " + b->name;
                if (b->typeAnn) out_ += ": " + fmtType(*b->typeAnn);
                out_ += " = ";
            } else {
                out_ += b->name;
                if (b->typeAnn) out_ += ": " + fmtType(*b->typeAnn);
                out_ += " := ";
            }
            const bool multiIndentInit =
                b->init && exprNeedsMultiLine(*b->init) && !useBraces() && !useEnd();
            if (b->init) {
                emitValueExpr(*b->init, indent);
            }
            if (multiIndentInit) {
                out_.push_back('\n');
            } else {
                emitStmtEnd();
            }
        } else if (const auto *td = std::get_if<ast::TupleDestructStmt>(&stmt.node)) {
            emitIndent(indent);
            out_.push_back('(');
            for (size_t i = 0; i < td->items.size(); ++i) {
                if (i > 0) out_ += ", ";
                out_ += fmtDestructItem(td->items[i]);
            }
            out_.push_back(')');
            if (td->typeAnn) out_ += ": " + fmtType(*td->typeAnn);
            out_ += " := ";
            const bool multiIndentInit =
                td->init && exprNeedsMultiLine(*td->init) && !useBraces() && !useEnd();
            if (td->init) {
                emitValueExpr(*td->init, indent);
            }
            if (multiIndentInit) {
                out_.push_back('\n');
            } else {
                emitStmtEnd();
            }
        } else if (const auto *d = std::get_if<ast::DeferStmt>(&stmt.node)) {
            emitIndent(indent);
            if (d->condition) {
                out_ += "defer if " + fmtExprInline(*d->condition, 0);
                if (d->body) {
                    if (const auto *bp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&d->body->node)) {
                        emitBlockOpen();
                        if (*bp) emitBlockBody(**bp, indent + 1);
                        else if (!useBraces()) { emitIndent(indent + 1); out_ += "pass\n"; }
                        emitBlockClose(indent);
                        return;
                    }
                    out_ += " then " + fmtExprInline(*d->body, 0);
                    emitStmtEnd();
                    return;
                }
                emitStmtEnd();
            } else if (d->body) {
                if (const auto *bp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&d->body->node)) {
                    out_ += "defer";
                    emitBlockOpen();
                    if (*bp) emitBlockBody(**bp, indent + 1);
                    else if (!useBraces()) { emitIndent(indent + 1); out_ += "pass\n"; }
                    emitBlockClose(indent);
                    return;
                }
                out_ += "defer " + fmtExprInline(*d->body, 0);
                emitStmtEnd();
            }
        } else if (const auto *es = std::get_if<ast::ExprStmt>(&stmt.node)) {
            if (!es->expr) return;
            emitExprStmtOrTail(*es->expr, indent, isFinalWithoutTail && es->hasSemicolon, true);
        }
    }

    void emitExprStmtOrTail(const ast::Expr &expr, int indent, bool forceSemicolon,
                            bool isStmt = false) {
        if (const auto *ifE = std::get_if<ast::IfExpr>(&expr.node)) {
            emitIndent(indent);
            emitIfMultiLine(*ifE, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *w = std::get_if<ast::WhenExpr>(&expr.node)) {
            emitIndent(indent);
            emitWhenMultiLine(*w, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *wm = std::get_if<ast::WhenMatchExpr>(&expr.node)) {
            emitIndent(indent);
            emitMatchMultiLine(*wm, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *lp = std::get_if<ast::LoopExpr>(&expr.node)) {
            emitIndent(indent);
            emitLoopMultiLine(*lp, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *fe = std::get_if<ast::ForExpr>(&expr.node)) {
            emitIndent(indent);
            emitForMultiLine(*fe, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *ze = std::get_if<ast::ZoneExpr>(&expr.node)) {
            emitIndent(indent);
            emitZoneMultiLine(*ze, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *disp = std::get_if<ast::DispatchExpr>(&expr.node)) {
            emitIndent(indent);
            emitDispatchMultiLine(*disp, indent);
            out_.push_back('\n');
            return;
        }
        if (const auto *bp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&expr.node)) {
            emitIndent(indent);
            out_ += *bp ? blockHeaderPrefix(**bp) : std::string("do");
            emitBlockOpen();
            if (*bp) emitBlockBody(**bp, indent + 1);
            else if (!useBraces()) { emitIndent(indent + 1); out_ += "pass\n"; }
            emitBlockClose(indent);
            return;
        }
        if (const auto *ret = std::get_if<ast::ReturnExpr>(&expr.node)) {
            emitIndent(indent);
            for (const auto &h : ret->hints) {
                out_ += "@" + h.name + " ";
            }
            out_ += "return";
            const bool multiIndentVal =
                ret->value && exprNeedsMultiLine(*ret->value) && !useBraces() && !useEnd();
            if (ret->value) {
                out_.push_back(' ');
                emitValueExpr(*ret->value, indent);
            }
            if (isStmt && !multiIndentVal) emitStmtEnd();
            else out_.push_back('\n');
            return;
        }
        if (const auto *brk = std::get_if<ast::BreakExpr>(&expr.node)) {
            emitIndent(indent);
            out_ += "break";
            if (brk->label.has_value()) out_ += " @" + *brk->label;
            const bool multiIndentVal =
                brk->value && exprNeedsMultiLine(*brk->value) && !useBraces() && !useEnd();
            if (brk->value) {
                out_.push_back(' ');
                emitValueExpr(*brk->value, indent);
            }
            if (isStmt && !multiIndentVal) emitStmtEnd();
            else out_.push_back('\n');
            return;
        }
        if (const auto *asg = std::get_if<ast::AssignExpr>(&expr.node)) {
            emitIndent(indent);
            out_ += fmtExprInline(*asg->target, 2) + " " +
                    std::string(ast::assignOpName(asg->op)) + " ";
            const bool multiIndentVal =
                asg->value && exprNeedsMultiLine(*asg->value) && !useBraces() && !useEnd();
            emitValueExpr(*asg->value, indent);
            if (isStmt && !multiIndentVal) emitStmtEnd();
            else out_.push_back('\n');
            return;
        }

        emitIndent(indent);
        // Protect bare identifier `end` in statement/tail position so it is never
        // re-parsed as a contextual block-closing `end` terminator on subsequent passes.
        if (const auto *id = std::get_if<ast::IdentExpr>(&expr.node); id && id->name == "end") {
            out_ += "(end)";
        } else {
            out_ += fmtExprInline(expr, 0);
        }
        if (isStmt && requireSemi()) {
            out_.push_back(';');
        } else if (forceSemicolon && !forbidSemi() && !expr.isBlockLike() &&
                   !std::holds_alternative<ast::ReturnExpr>(expr.node) &&
                   !std::holds_alternative<ast::BreakExpr>(expr.node) &&
                   !std::holds_alternative<ast::ContinueExpr>(expr.node) &&
                   !std::holds_alternative<ast::AssignExpr>(expr.node)) {
            out_.push_back(';');
        }
        out_.push_back('\n');
    }

    // Emits an expression that starts at the end of a header line (e.g. `x := <expr>` or `return <expr>`)
    void emitValueExpr(const ast::Expr &expr, int indent) {
        if (const auto *ifE = std::get_if<ast::IfExpr>(&expr.node)) {
            if (exprNeedsMultiLine(expr)) {
                emitIfMultiLine(*ifE, indent);
                return;
            }
        } else if (const auto *w = std::get_if<ast::WhenExpr>(&expr.node)) {
            emitWhenMultiLine(*w, indent);
            return;
        } else if (const auto *wm = std::get_if<ast::WhenMatchExpr>(&expr.node)) {
            emitMatchMultiLine(*wm, indent);
            return;
        } else if (const auto *lp = std::get_if<ast::LoopExpr>(&expr.node)) {
            emitLoopMultiLine(*lp, indent);
            return;
        } else if (const auto *fe = std::get_if<ast::ForExpr>(&expr.node)) {
            emitForMultiLine(*fe, indent);
            return;
        } else if (const auto *ze = std::get_if<ast::ZoneExpr>(&expr.node)) {
            emitZoneMultiLine(*ze, indent);
            return;
        } else if (const auto *disp = std::get_if<ast::DispatchExpr>(&expr.node)) {
            emitDispatchMultiLine(*disp, indent);
            return;
        } else if (const auto *bp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&expr.node)) {
            if (*bp && !isSimpleSingleExprBlock(**bp)) {
                out_ += blockHeaderPrefix(**bp);
                emitBlockOpen();
                emitBlockBody(**bp, indent + 1);
                emitBlockClose(indent);
                if (!out_.empty() && out_.back() == '\n') out_.pop_back();
                return;
            }
        } else if (const auto *cl = std::get_if<ast::ClosureExpr>(&expr.node)) {
            if (cl->body) {
                if (const auto *cbp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&cl->body->node)) {
                    if (*cbp && !isSimpleSingleExprBlock(**cbp)) {
                        out_ += fmtClosureHeader(*cl);
                        emitBlockOpen();
                        emitBlockBody(**cbp, indent + 1);
                        emitBlockClose(indent);
                        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
                        return;
                    }
                }
            }
        }
        out_ += fmtExprInline(expr, 0);
    }

    // Check whether an expression ends syntactically with an unparenthesized record literal `{ ... }`,
    // which would be ambiguous directly before a brace-style block opener `{`.
    bool endsWithRecordLit(const ast::Expr &e, int depth = 0) const noexcept {
        if (depth > 32) return false;
        if (std::holds_alternative<ast::RecordLitExpr>(e.node)) return true;
        if (const auto *b = std::get_if<ast::BinaryExpr>(&e.node)) {
            return b->rhs && endsWithRecordLit(*b->rhs, depth + 1);
        }
        if (const auto *r = std::get_if<ast::RangeExpr>(&e.node)) {
            return r->end && endsWithRecordLit(*r->end, depth + 1);
        }
        if (const auto *u = std::get_if<ast::UnaryExpr>(&e.node)) {
            return u->operand && endsWithRecordLit(*u->operand, depth + 1);
        }
        if (const auto *p = std::get_if<ast::PipeExpr>(&e.node)) {
            return p->rhs && endsWithRecordLit(*p->rhs, depth + 1);
        }
        return false;
    }

    std::string fmtHeaderExpr(const ast::Expr &e, bool followedByBrace) const {
        std::string s = fmtExprInline(e, 0);
        if (followedByBrace && endsWithRecordLit(e)) {
            return "(" + s + ")";
        }
        return s;
    }

    void emitIfMultiLine(const ast::IfExpr &ifE, int indent) {
        emitHintsInlinePrefix(ifE.hints);
        out_ += "if " + (ifE.condition ? fmtHeaderExpr(*ifE.condition, useBraces()) : "false");
        emitBlockOpen();
        if (ifE.thenBranch) {
            emitBlockBody(*ifE.thenBranch, indent + 1);
        } else if (!useBraces()) {
            emitIndent(indent + 1);
            out_ += "pass\n";
        }
        const ast::Expr *curElse = ifE.elseBranch.get();
        while (curElse != nullptr) {
            if (const auto *elifE = std::get_if<ast::IfExpr>(&curElse->node)) {
                emitIndent(indent);
                if (useBraces()) out_ += "} ";
                out_ += "elif " + (elifE->condition ? fmtHeaderExpr(*elifE->condition, useBraces()) : "false");
                emitBlockOpen();
                if (elifE->thenBranch) {
                    emitBlockBody(*elifE->thenBranch, indent + 1);
                } else if (!useBraces()) {
                    emitIndent(indent + 1);
                    out_ += "pass\n";
                }
                curElse = elifE->elseBranch.get();
            } else if (const auto *elseBlk =
                           std::get_if<std::unique_ptr<ast::BlockExpr>>(&curElse->node)) {
                emitIndent(indent);
                if (useBraces()) out_ += "} ";
                out_ += "else";
                emitBlockOpen();
                if (*elseBlk) {
                    emitBlockBody(**elseBlk, indent + 1);
                } else if (!useBraces()) {
                    emitIndent(indent + 1);
                    out_ += "pass\n";
                }
                curElse = nullptr;
            } else {
                emitIndent(indent);
                if (useBraces()) out_ += "} ";
                out_ += "else";
                emitBlockOpen();
                emitExprStmtOrTail(*curElse, indent + 1, false);
                curElse = nullptr;
            }
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    void emitArmBody(const ast::Expr &body, int armIndent) {
        if (const auto *bp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&body.node)) {
            if (!*bp || ((*bp)->stmts.empty() &&
                         (!(*bp)->tail ||
                          std::holds_alternative<ast::UnitLitExpr>((*bp)->tail->node)))) {
                out_ += useBraces() ? " {}\n" : ": pass\n";
                return;
            }
            if (isSimpleSingleExprBlock(**bp)) {
                out_ += ": " + fmtExprInline(*(*bp)->tail, 0) + "\n";
                return;
            }
            if ((*bp)->stmts.size() == 1 && (*bp)->tail == nullptr) {
                if (const auto *es = std::get_if<ast::ExprStmt>(&(*bp)->stmts[0]->node)) {
                    if (es->expr && !exprNeedsMultiLine(*es->expr) &&
                        (std::holds_alternative<ast::AssignExpr>(es->expr->node) ||
                         std::holds_alternative<ast::ReturnExpr>(es->expr->node) ||
                         std::holds_alternative<ast::BreakExpr>(es->expr->node) ||
                         std::holds_alternative<ast::ContinueExpr>(es->expr->node))) {
                        out_ += ": " + fmtExprInline(*es->expr, 0);
                        emitStmtEnd();
                        return;
                    }
                }
            }
            emitBlockOpen();
            emitBlockBody(**bp, armIndent + 1);
            emitBlockClose(armIndent);
            return;
        }
        if (std::holds_alternative<ast::UnitLitExpr>(body.node)) {
            out_ += useBraces() ? " {}\n" : ": pass\n";
            return;
        }
        if (!exprNeedsMultiLine(body)) {
            out_ += ": " + fmtExprInline(body, 0) + "\n";
            return;
        }
        emitBlockOpen();
        emitExprStmtOrTail(body, armIndent + 1, false);
        emitBlockClose(armIndent);
    }

    void emitWhenMultiLine(const ast::WhenExpr &w, int indent) {
        if (w.arms.empty() && !useBraces() && !useEnd()) {
            out_ += "match {}";
            return;
        }
        out_ += "match";
        emitBlockOpen();
        for (const auto &arm : w.arms) {
            emitCommentsBefore(arm.span.begin, indent + 1);
            emitIndent(indent + 1);
            if (arm.isElse) {
                out_ += "else";
            } else {
                out_ += "case " + (arm.condition ? fmtExprInline(*arm.condition, 0) : "false");
            }
            if (arm.body) {
                emitArmBody(*arm.body, indent + 1);
            } else {
                out_ += ": pass\n";
            }
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    std::string fmtMatchPattern(const ast::MatchPattern &pat) const {
        return std::visit(
            [&](const auto &p) -> std::string {
                using T = std::decay_t<decltype(p)>;
                if constexpr (std::is_same_v<T, ast::ElsePattern>) {
                    return "else";
                } else if constexpr (std::is_same_v<T, ast::IntPattern>) {
                    std::string s;
                    if (p.isNegative) s.push_back('-');
                    s += std::to_string(p.magnitude);
                    if (p.suffix != LiteralSuffix::None) s += literalSuffixName(p.suffix);
                    return s;
                } else if constexpr (std::is_same_v<T, ast::BoolPattern>) {
                    return p.value ? "true" : "false";
                } else if constexpr (std::is_same_v<T, ast::StrPattern>) {
                    return "\"" + escapeString(p.value, false) + "\"";
                } else if constexpr (std::is_same_v<T, ast::ConstPattern>) {
                    if (p.moduleAlias.has_value()) return *p.moduleAlias + "." + p.name;
                    return p.name;
                } else if constexpr (std::is_same_v<T, ast::ChoicePattern>) {
                    std::string s;
                    if (p.moduleAlias.has_value()) s += *p.moduleAlias + ".";
                    s += p.choiceName;
                    s += fmtTypeArgs(p.typeArgs);
                    s += "." + p.variantName;
                    if (p.hasTupleBind) {
                        s += "(";
                        if (p.tupleBindMutable) s += "var ";
                        if (p.tupleBindDeref) s += "*";
                        s += p.tupleBindName + ")";
                    } else if (p.hasRecordFields) {
                        s += " { ";
                        for (size_t i = 0; i < p.fields.size(); ++i) {
                            if (i > 0) s += ", ";
                            const auto &f = p.fields[i];
                            if (f.fieldName == f.bindName) {
                                if (f.isMutable) s += "var ";
                                s += f.fieldName;
                            } else {
                                s += f.fieldName + ": ";
                                if (f.isMutable) s += "var ";
                                s += f.bindName;
                            }
                        }
                        s += " }";
                    }
                    return s;
                }
            },
            pat.node);
    }

    void emitMatchMultiLine(const ast::WhenMatchExpr &wm, int indent) {
        if (wm.arms.empty() && !useBraces() && !useEnd()) {
            out_ += "match " + (wm.subject ? fmtHeaderExpr(*wm.subject, true) : "?") + " {}";
            return;
        }
        out_ += "match " + (wm.subject ? fmtHeaderExpr(*wm.subject, useBraces()) : "?");
        emitBlockOpen();
        for (const auto &arm : wm.arms) {
            emitCommentsBefore(arm.span.begin, indent + 1);
            emitIndent(indent + 1);
            if (std::holds_alternative<ast::ElsePattern>(arm.pattern.node)) {
                out_ += "else";
            } else {
                out_ += "case " + fmtMatchPattern(arm.pattern);
            }
            if (arm.body) {
                emitArmBody(*arm.body, indent + 1);
            } else {
                out_ += ": pass\n";
            }
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    void emitDispatchMultiLine(const ast::DispatchExpr &disp, int indent) {
        out_ += "dispatch " +
                (disp.indexExpr ? fmtHeaderExpr(*disp.indexExpr, useBraces()) : "?") + " in [";
        for (size_t i = 0; i < disp.targets.size(); ++i) {
            if (i > 0) out_ += ", ";
            out_ += "@" + disp.targets[i];
        }
        out_ += "]";
        emitBlockOpen();
        for (const auto &arm : disp.arms) {
            emitCommentsBefore(arm.span.begin, indent + 1);
            emitIndent(indent + 1);
            out_ += "@" + arm.label;
            emitBlockOpen();
            if (arm.body) {
                emitBlockBody(*arm.body, indent + 2);
            } else if (!useBraces()) {
                emitIndent(indent + 2);
                out_ += "pass\n";
            }
            emitBlockClose(indent + 1);
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    void emitLoopMultiLine(const ast::LoopExpr &lp, int indent) {
        emitHintsInlinePrefix(lp.hints);
        if (lp.label.has_value()) {
            out_ += "@" + *lp.label + ": ";
        }
        if (lp.condition) {
            out_ += "while " + fmtHeaderExpr(*lp.condition, useBraces());
        } else {
            out_ += "loop";
        }
        emitBlockOpen();
        if (lp.body) {
            emitBlockBody(*lp.body, indent + 1);
        } else if (!useBraces()) {
            emitIndent(indent + 1);
            out_ += "pass\n";
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    void emitForMultiLine(const ast::ForExpr &fe, int indent) {
        emitHintsInlinePrefix(fe.hints);
        if (fe.label.has_value()) {
            out_ += "@" + *fe.label + ": ";
        }
        out_ += "for ";
        if (fe.isMutable) out_ += "var ";
        out_ += fe.varName + " in " + (fe.iterable ? fmtHeaderExpr(*fe.iterable, useBraces()) : "?");
        emitBlockOpen();
        if (fe.body) {
            emitBlockBody(*fe.body, indent + 1);
        } else if (!useBraces()) {
            emitIndent(indent + 1);
            out_ += "pass\n";
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    void emitZoneMultiLine(const ast::ZoneExpr &ze, int indent) {
        out_ += "zone " + ze.name;
        emitBlockOpen();
        if (ze.body) {
            emitBlockBody(*ze.body, indent + 1);
        } else if (!useBraces()) {
            emitIndent(indent + 1);
            out_ += "pass\n";
        }
        emitBlockClose(indent);
        if (!out_.empty() && out_.back() == '\n') out_.pop_back();
    }

    std::string fmtClosureHeader(const ast::ClosureExpr &cl) const {
        std::string s = "func(";
        for (size_t i = 0; i < cl.params.size(); ++i) {
            if (i > 0) s += ", ";
            if (cl.params[i].isMutable) s += "var ";
            s += cl.params[i].name;
            if (cl.params[i].type) {
                s += ": " + fmtType(*cl.params[i].type);
            }
        }
        s += ")";
        if (cl.returnType) {
            s += " -> " + fmtType(*cl.returnType);
        }
        return s;
    }

    std::string fmtBraceBlockInline(const ast::BlockExpr &blk, int depth = 0) const {
        if (depth > kMaxFormatDepth) return "{ }";
        if (blk.stmts.empty() && !blk.tail) return "{ }";
        std::string s = "{ ";
        for (size_t i = 0; i < blk.stmts.size(); ++i) {
            if (i > 0) s += "; ";
            s += fmtStmtInline(*blk.stmts[i], depth + 1);
        }
        if (blk.tail) {
            if (!blk.stmts.empty()) s += "; ";
            if (const auto *id = std::get_if<ast::IdentExpr>(&blk.tail->node);
                id && id->name == "end") {
                s += "(end)";
            } else {
                s += fmtExprInline(*blk.tail, 0, depth + 1);
            }
        } else if (!blk.stmts.empty()) {
            if (const auto *es = std::get_if<ast::ExprStmt>(&blk.stmts.back()->node);
                es && es->hasSemicolon) {
                s += ";";
            }
        }
        s += " }";
        return s;
    }

    std::string fmtBranchBlockInline(const ast::BlockExpr &blk, int depth = 0) const {
        if (blk.stmts.empty() && blk.tail) {
            const int tailPrec = std::holds_alternative<ast::IfExpr>(blk.tail->node) ? 1 : 0;
            return fmtExprInline(*blk.tail, tailPrec, depth + 1);
        }
        return "do " + fmtBraceBlockInline(blk, depth);
    }

    std::string fmtBlockInline(const ast::BlockExpr &blk, int depth = 0) const {
        return blockHeaderPrefix(blk) + " " + fmtBraceBlockInline(blk, depth);
    }

    std::string fmtStmtInline(const ast::Stmt &stmt, int depth = 0) const {
        if (depth > kMaxFormatDepth) return "pass";
        if (const auto *b = std::get_if<ast::BindingStmt>(&stmt.node)) {
            std::string s;
            if (b->isMutable) {
                s = "var " + b->name;
                if (b->typeAnn) s += ": " + fmtType(*b->typeAnn);
                s += " = ";
            } else {
                s = b->name;
                if (b->typeAnn) s += ": " + fmtType(*b->typeAnn);
                s += " := ";
            }
            if (b->init) s += fmtExprInline(*b->init, 0, depth + 1);
            return s;
        }
        if (const auto *td = std::get_if<ast::TupleDestructStmt>(&stmt.node)) {
            std::string s = "(";
            for (size_t i = 0; i < td->items.size(); ++i) {
                if (i > 0) s += ", ";
                s += fmtDestructItem(td->items[i]);
            }
            s += ")";
            if (td->typeAnn) s += ": " + fmtType(*td->typeAnn);
            s += " := ";
            if (td->init) s += fmtExprInline(*td->init, 0, depth + 1);
            return s;
        }
        if (const auto *d = std::get_if<ast::DeferStmt>(&stmt.node)) {
            std::string s = "defer ";
            if (d->condition) {
                s += "if " + fmtExprInline(*d->condition, 0, depth + 1) + " then ";
            }
            if (d->body) s += fmtExprInline(*d->body, 0, depth + 1);
            return s;
        }
        if (const auto *es = std::get_if<ast::ExprStmt>(&stmt.node)) {
            if (!es->expr) return "pass";
            if (const auto *id = std::get_if<ast::IdentExpr>(&es->expr->node);
                id && id->name == "end") {
                return "(end)";
            }
            return fmtExprInline(*es->expr, 0, depth + 1);
        }
        return "pass";
    }

    std::string fmtCallArgList(const std::vector<ast::ExprPtr> &args,
                               const std::vector<std::optional<std::string>> &argNames,
                               int depth) const {
        std::string out;
        for (size_t i = 0; i < args.size(); ++i) {
            if (i > 0) out += ", ";
            if (i < argNames.size() && argNames[i].has_value()) {
                out += *argNames[i] + "=";
            }
            out += args[i] ? fmtExprInline(*args[i], 0, depth + 1) : "?";
        }
        return out;
    }

    std::string fmtExprInline(const ast::Expr &expr, int parentPrec, int depth = 0) const {
        if (depth > kMaxFormatDepth) return "()";
        const int prec = exprPrecedence(expr);
        const bool needParens = (parentPrec > 0 && prec < parentPrec);

        std::string s = std::visit(
            [&](const auto &n) -> std::string {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, ast::IntLitExpr>) {
                    std::string out = std::to_string(n.value);
                    if (n.suffix != LiteralSuffix::None) out += literalSuffixName(n.suffix);
                    return out;
                } else if constexpr (std::is_same_v<T, ast::FloatLitExpr>) {
                    return formatFloatLiteral(n.value, n.suffix);
                } else if constexpr (std::is_same_v<T, ast::BoolLitExpr>) {
                    return n.value ? "true" : "false";
                } else if constexpr (std::is_same_v<T, ast::UnitLitExpr>) {
                    return "()";
                } else if constexpr (std::is_same_v<T, ast::NullLitExpr>) {
                    return "null";
                } else if constexpr (std::is_same_v<T, ast::StringLitExpr>) {
                    return "\"" + escapeString(n.value, false) + "\"";
                } else if constexpr (std::is_same_v<T, ast::FStringExpr>) {
                    std::string out = "f\"";
                    for (const auto &part : n.parts) {
                        if (part.isExpr && part.expr) {
                            out += "{" + fmtExprInline(*part.expr, 0, depth + 1) + "}";
                        } else {
                            out += escapeString(part.literal, true);
                        }
                    }
                    out.push_back('"');
                    return out;
                } else if constexpr (std::is_same_v<T, ast::IdentExpr>) {
                    return n.name;
                } else if constexpr (std::is_same_v<T, ast::PathExpr>) {
                    return fmtPath(n.segments, n.segmentTypeArgs);
                } else if constexpr (std::is_same_v<T, ast::UnaryExpr>) {
                    const std::string op(ast::unaryOpName(n.op));
                    const std::string rhs = n.operand ? fmtExprInline(*n.operand, 14, depth + 1) : "?";
                    // Separate adjacent `- -` or `+ +` with a space instead of extra parens so
                    // deeply nested unary chains never inflate parser nesting depth!
                    if (!rhs.empty() && ((op == "-" && rhs[0] == '-') || (op == "+" && rhs[0] == '+'))) {
                        return op + " " + rhs;
                    }
                    return op + rhs;
                } else if constexpr (std::is_same_v<T, ast::AddrOfExpr>) {
                    return std::string(n.isMutable ? "&mut " : "&") +
                           (n.operand ? fmtExprInline(*n.operand, 14, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::DerefExpr>) {
                    return "*" + (n.operand ? fmtExprInline(*n.operand, 14, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::TryExpr>) {
                    return (n.operand ? fmtExprInline(*n.operand, 15, depth + 1) : "?") + "?";
                } else if constexpr (std::is_same_v<T, ast::FieldAccessExpr>) {
                    return (n.base ? fmtExprInline(*n.base, 15, depth + 1) : "?") + "." + n.field;
                } else if constexpr (std::is_same_v<T, ast::TupleIndexExpr>) {
                    std::string baseStr = n.base ? fmtExprInline(*n.base, 15, depth + 1) : "?";
                    if (n.base && (std::holds_alternative<ast::IntLitExpr>(n.base->node) ||
                                   std::holds_alternative<ast::FloatLitExpr>(n.base->node))) {
                        baseStr = "(" + baseStr + ")";
                    }
                    return baseStr + "." + std::to_string(n.index);
                } else if constexpr (std::is_same_v<T, ast::TupleLitExpr>) {
                    std::string out = "(";
                    for (size_t i = 0; i < n.elements.size(); ++i) {
                        if (i > 0) out += ", ";
                        out += n.elements[i] ? fmtExprInline(*n.elements[i], 0, depth + 1) : "?";
                    }
                    if (n.elements.size() == 1) out += ",";
                    out += ")";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::MethodCallExpr>) {
                    std::string out =
                        (n.receiver ? fmtExprInline(*n.receiver, 15, depth + 1) : "?") + "." +
                        n.method + fmtTypeArgs(n.typeArgs) + "(" +
                        fmtCallArgList(n.args, n.argNames, depth) + ")";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::IndexExpr>) {
                    return (n.base ? fmtExprInline(*n.base, 15, depth + 1) : "?") + "[" +
                           (n.index ? fmtExprInline(*n.index, 0, depth + 1) : "?") + "]";
                } else if constexpr (std::is_same_v<T, ast::SliceExpr>) {
                    std::string out = (n.base ? fmtExprInline(*n.base, 15, depth + 1) : "?") + "[";
                    if (n.start) out += fmtExprInline(*n.start, 4, depth + 1);
                    out += n.inclusive ? "..=" : "..";
                    if (n.end) out += fmtExprInline(*n.end, 4, depth + 1);
                    out += "]";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::RangeExpr>) {
                    return (n.start ? fmtExprInline(*n.start, 4, depth + 1) : "?") +
                           (n.inclusive ? "..=" : "..") +
                           (n.end ? fmtExprInline(*n.end, 4, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::ClosureExpr>) {
                    std::string out = fmtClosureHeader(n);
                    if (!n.body) return out + " = ()";
                    if (const auto *bp = std::get_if<std::unique_ptr<ast::BlockExpr>>(&n.body->node)) {
                        if (*bp && isSimpleSingleExprBlock(**bp)) {
                            return out + " = " + fmtExprInline(*(*bp)->tail, 0, depth + 1);
                        }
                        if (*bp) {
                            return out + " " + fmtBraceBlockInline(**bp, depth + 1);
                        }
                    }
                    return out + " = " + fmtExprInline(*n.body, 0, depth + 1);
                } else if constexpr (std::is_same_v<T, ast::RecordLitExpr>) {
                    std::string out = fmtPath(n.path, n.pathTypeArgs) + " {";
                    if (!n.fields.empty()) {
                        out += " ";
                        for (size_t i = 0; i < n.fields.size(); ++i) {
                            if (i > 0) out += ", ";
                            out += n.fields[i].name + ": " +
                                   (n.fields[i].value ? fmtExprInline(*n.fields[i].value, 0, depth + 1)
                                                      : "?");
                        }
                        out += " ";
                    }
                    out += "}";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ArrayLitExpr>) {
                    std::string out = "[";
                    for (size_t i = 0; i < n.elements.size(); ++i) {
                        if (i > 0) out += ", ";
                        out += n.elements[i] ? fmtExprInline(*n.elements[i], 0, depth + 1) : "?";
                    }
                    out += "]";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ArrayRepeatExpr>) {
                    return "[" + (n.value ? fmtExprInline(*n.value, 0, depth + 1) : "?") + "; " +
                           (n.countExpr ? fmtExprInline(*n.countExpr, 0, depth + 1) : "?") + "]";
                } else if constexpr (std::is_same_v<T, ast::BinaryExpr>) {
                    const int myPrec = exprPrecedence(expr);
                    const std::string lhs = n.lhs ? fmtExprInline(*n.lhs, myPrec, depth + 1) : "?";
                    // For non-associative / left-associative ops, parenthesize equal-prec RHS.
                    const std::string rhs =
                        n.rhs ? fmtExprInline(*n.rhs, myPrec + 1, depth + 1) : "?";
                    return lhs + " " + std::string(ast::binaryOpName(n.op)) + " " + rhs;
                } else if constexpr (std::is_same_v<T, ast::AssignExpr>) {
                    return (n.target ? fmtExprInline(*n.target, 2, depth + 1) : "?") + " " +
                           std::string(ast::assignOpName(n.op)) + " " +
                           (n.value ? fmtExprInline(*n.value, 1, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::PipeExpr>) {
                    return (n.lhs ? fmtExprInline(*n.lhs, 2, depth + 1) : "?") + " |> " +
                           (n.rhs ? fmtExprInline(*n.rhs, 3, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::CastExpr>) {
                    return (n.expr ? fmtExprInline(*n.expr, 13, depth + 1) : "?") + " as " +
                           (n.targetType ? fmtType(*n.targetType) : "?");
                } else if constexpr (std::is_same_v<T, ast::CallExpr>) {
                    return fmtPath(n.path, n.pathTypeArgs) + "(" +
                           fmtCallArgList(n.args, n.argNames, depth) + ")";
                } else if constexpr (std::is_same_v<T, ast::IndirectCallExpr>) {
                    const bool mustParen =
                        n.callee && (std::holds_alternative<ast::IdentExpr>(n.callee->node) ||
                                     std::holds_alternative<ast::PathExpr>(n.callee->node) ||
                                     std::holds_alternative<ast::FieldAccessExpr>(n.callee->node));
                    std::string calleeStr = n.callee ? fmtExprInline(*n.callee, 15, depth + 1) : "?";
                    if (mustParen) calleeStr = "(" + calleeStr + ")";
                    return calleeStr + "(" + fmtCallArgList(n.args, n.argNames, depth) + ")";
                } else if constexpr (std::is_same_v<T, ast::SizeofExpr>) {
                    return std::string(n.isAlignof ? "alignof(" : "sizeof(") +
                           (n.targetType ? fmtType(*n.targetType) : "?") + ")";
                } else if constexpr (std::is_same_v<T, std::unique_ptr<ast::BlockExpr>>) {
                    return n ? fmtBlockInline(*n) : "()";
                } else if constexpr (std::is_same_v<T, ast::IfExpr>) {
                    const int condPrec =
                        (n.condition && std::holds_alternative<ast::IfExpr>(n.condition->node)) ? 1 : 0;
                    std::string out = "if " + (n.condition ? fmtExprInline(*n.condition, condPrec, depth + 1) : "false");
                    if (n.thenBranch) {
                        out += " then " + fmtBranchBlockInline(*n.thenBranch, depth);
                    }
                    const ast::Expr *curElse = n.elseBranch.get();
                    while (curElse != nullptr) {
                        if (const auto *elifE = std::get_if<ast::IfExpr>(&curElse->node)) {
                            const int eCondPrec =
                                (elifE->condition &&
                                 std::holds_alternative<ast::IfExpr>(elifE->condition->node))
                                    ? 1
                                    : 0;
                            out += " elif " +
                                   (elifE->condition ? fmtExprInline(*elifE->condition, eCondPrec, depth + 1) : "false");
                            if (elifE->thenBranch) {
                                out += " then " + fmtBranchBlockInline(*elifE->thenBranch, depth);
                            }
                            curElse = elifE->elseBranch.get();
                        } else if (const auto *eb =
                                       std::get_if<std::unique_ptr<ast::BlockExpr>>(&curElse->node)) {
                            out += " else ";
                            if (*eb) {
                                out += fmtBranchBlockInline(**eb, depth);
                            } else {
                                out += "do { }";
                            }
                            curElse = nullptr;
                        } else {
                            out += " else " + fmtExprInline(*curElse, 0, depth + 1);
                            curElse = nullptr;
                        }
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, ast::BreakExpr>) {
                    std::string out = "break";
                    if (n.label.has_value()) out += " @" + *n.label;
                    if (n.value) out += " " + fmtExprInline(*n.value, 0, depth + 1);
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ContinueExpr>) {
                    std::string out = "continue";
                    if (n.label.has_value()) out += " @" + *n.label;
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ReturnExpr>) {
                    std::string out;
                    for (const auto &h : n.hints) {
                        out += "@" + h.name + " ";
                    }
                    out += "return";
                    if (n.value) out += " " + fmtExprInline(*n.value, 0, depth + 1);
                    return out;
                } else if constexpr (std::is_same_v<T, ast::DispatchExpr>) {
                    std::string out = "dispatch ";
                    if (n.indexExpr) out += fmtExprInline(*n.indexExpr, 0, depth + 1);
                    out += " in [";
                    for (size_t i = 0; i < n.targets.size(); ++i) {
                        if (i > 0) out += ", ";
                        out += "@" + n.targets[i];
                    }
                    out += "] { ";
                    for (size_t i = 0; i < n.arms.size(); ++i) {
                        if (i > 0) out += " ";
                        out += "@" + n.arms[i].label + " ";
                        if (n.arms[i].body) {
                            if (n.arms[i].body->isTrusted || n.arms[i].body->isCritical) {
                                out += "{ " + fmtBlockInline(*n.arms[i].body, depth + 1) + " }";
                            } else {
                                out += fmtBraceBlockInline(*n.arms[i].body, depth + 1);
                            }
                        } else {
                            out += "{ }";
                        }
                    }
                    out += " }";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::JumpExpr>) {
                    if (n.isAddr) {
                        return "jump_addr(" +
                               (n.target ? fmtExprInline(*n.target, 0, depth + 1) : "?") + ")";
                    }
                    return "jump " + (n.target ? fmtExprInline(*n.target, 0, depth + 1) : "?");
                } else if constexpr (std::is_same_v<T, ast::DispatchAddrExpr>) {
                    return "dispatch_addr(@" + n.label + ")";
                } else if constexpr (std::is_same_v<T, ast::AsmExpr>) {
                    std::string out = "asm";
                    if (n.isVolatile) out += " volatile";
                    if (n.isPure) out += " pure";
                    if (n.isAlignStack) out += " alignstack";
                    if (n.hasIntel) out += " intel";
                    if (n.hasAtt) out += " att";
                    out += " { ";
                    for (size_t i = 0; i < n.templates.size(); ++i) {
                        if (i > 0) out += ", ";
                        out += "\"" + escapeString(n.templates[i], false) + "\"";
                    }
                    out += " }";
                    if (!n.inputs.empty()) {
                        out += " in(";
                        for (size_t i = 0; i < n.inputs.size(); ++i) {
                            if (i > 0) out += ", ";
                            if (n.inputs[i].name.has_value()) out += *n.inputs[i].name + ": ";
                            out += "\"" + escapeString(n.inputs[i].constraint, false) + "\"(" +
                                   (n.inputs[i].value ? fmtExprInline(*n.inputs[i].value, 0, depth + 1) : "?") +
                                   ")";
                        }
                        out += ")";
                    }
                    if (!n.inouts.empty()) {
                        out += " inout(";
                        for (size_t i = 0; i < n.inouts.size(); ++i) {
                            if (i > 0) out += ", ";
                            if (n.inouts[i].name.has_value()) out += *n.inouts[i].name + ": ";
                            out += "\"" + escapeString(n.inouts[i].constraint, false) + "\"(" +
                                   (n.inouts[i].value ? fmtExprInline(*n.inouts[i].value, 0, depth + 1) : "?") +
                                   ")";
                        }
                        out += ")";
                    }
                    if (!n.outputs.empty()) {
                        out += " out(";
                        for (size_t i = 0; i < n.outputs.size(); ++i) {
                            if (i > 0) out += ", ";
                            if (n.outputs[i].name.has_value()) out += *n.outputs[i].name + ": ";
                            out += "\"" + escapeString(n.outputs[i].constraint, false) + "\": " +
                                   (n.outputs[i].type ? fmtType(*n.outputs[i].type) : "?");
                        }
                        out += ")";
                    }
                    if (!n.clobbers.empty()) {
                        out += " clobber(";
                        for (size_t i = 0; i < n.clobbers.size(); ++i) {
                            if (i > 0) out += ", ";
                            out += "\"" + escapeString(n.clobbers[i].name, false) + "\"";
                        }
                        out += ")";
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ProofAssertExpr>) {
                    return "@assert(" +
                           (n.condition ? fmtExprInline(*n.condition, 0, depth + 1) : "true") +
                           ")";
                } else if constexpr (std::is_same_v<T, ast::ForallExpr>) {
                    std::string out = "forall(" + n.varName + " in ";
                    if (n.start) out += fmtExprInline(*n.start, 0, depth + 1);
                    out += n.inclusive ? "..=" : "..";
                    if (n.end) out += fmtExprInline(*n.end, 0, depth + 1);
                    out += ", ";
                    if (n.body) out += fmtExprInline(*n.body, 0, depth + 1);
                    out += ")";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::WhenExpr>) {
                    // Guarded `match` in inline expression position lowers cleanly to `if ... then ... elif ... else ...`
                    if (n.arms.empty()) return "match {}";
                    std::string out;
                    for (size_t i = 0; i < n.arms.size(); ++i) {
                        const auto &arm = n.arms[i];
                        if (arm.isElse) {
                            out += (i == 0 ? "" : " else ") +
                                   (arm.body ? fmtExprInline(*arm.body, 0, depth + 1) : "()");
                        } else {
                            out += (i == 0 ? "if " : " elif ") +
                                   (arm.condition ? fmtExprInline(*arm.condition, 0, depth + 1) : "false") +
                                   " then " + (arm.body ? fmtExprInline(*arm.body, 0, depth + 1) : "()");
                        }
                    }
                    return out;
                } else if constexpr (std::is_same_v<T, ast::WhenMatchExpr>) {
                    std::string out = "match ";
                    if (n.subject) {
                        const bool needSubjectParen =
                            std::holds_alternative<ast::RecordLitExpr>(n.subject->node);
                        std::string subj = fmtExprInline(*n.subject, 0, depth + 1);
                        out += needSubjectParen ? ("(" + subj + ")") : subj;
                    } else {
                        out += "?";
                    }
                    out += " { ";
                    for (size_t i = 0; i < n.arms.size(); ++i) {
                        if (i > 0) out += "; ";
                        const auto &arm = n.arms[i];
                        if (std::holds_alternative<ast::ElsePattern>(arm.pattern.node)) {
                            out += "else ";
                        } else {
                            out += "case " + fmtMatchPattern(arm.pattern) + " ";
                        }
                        if (arm.body) {
                            if (const auto *bptr =
                                    std::get_if<std::unique_ptr<ast::BlockExpr>>(&arm.body->node);
                                bptr && *bptr) {
                                out += fmtBraceBlockInline(**bptr, depth + 1);
                            } else {
                                out += "{ " + fmtExprInline(*arm.body, 0, depth + 1) + " }";
                            }
                        } else {
                            out += "{ }";
                        }
                    }
                    out += " }";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::LoopExpr>) {
                    std::string out = fmtHintsInlinePrefixStr(n.hints);
                    if (n.label.has_value()) out += "@" + *n.label + ": ";
                    if (n.condition) {
                        const bool needCondParen =
                            std::holds_alternative<ast::RecordLitExpr>(n.condition->node);
                        std::string cond = fmtExprInline(*n.condition, 0, depth + 1);
                        out += "while " + (needCondParen ? ("(" + cond + ")") : cond) + " ";
                    } else {
                        out += "loop ";
                    }
                    out += n.body ? fmtBraceBlockInline(*n.body, depth + 1) : "{ }";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ForExpr>) {
                    std::string out = fmtHintsInlinePrefixStr(n.hints);
                    if (n.label.has_value()) out += "@" + *n.label + ": ";
                    out += "for ";
                    if (n.isMutable) out += "var ";
                    out += n.varName + " in ";
                    if (n.iterable) {
                        const bool needIterParen =
                            std::holds_alternative<ast::RecordLitExpr>(n.iterable->node);
                        std::string it = fmtExprInline(*n.iterable, 0, depth + 1);
                        out += needIterParen ? ("(" + it + ")") : it;
                    } else {
                        out += "?";
                    }
                    out += " ";
                    out += n.body ? fmtBraceBlockInline(*n.body, depth + 1) : "{ }";
                    return out;
                } else if constexpr (std::is_same_v<T, ast::ZoneExpr>) {
                    std::string out = "zone " + n.name + " ";
                    out += n.body ? fmtBraceBlockInline(*n.body, depth + 1) : "{ }";
                    return out;
                }
            },
            expr.node);

        if (needParens) {
            return "(" + s + ")";
        }
        return s;
    }

    const ast::Program &program_;
    const std::vector<Comment> &comments_;
    const FormatOptions &options_;
    size_t commentIdx_ = 0;
    std::string out_;
};

} // namespace

std::string formatProgram(const ast::Program &program, const std::vector<Comment> &comments,
                          std::string_view /*originalSource*/, const FormatOptions &options) {
    PrettyPrinter printer(program, comments, options);
    return printer.run();
}

FormatResult formatSource(std::string_view source, const std::string &virtualPath,
                          DiagnosticEngine &diags, const FormatOptions &options) {
    FormatResult res;

    SourceManager scratchSources;
    const FileId fid = scratchSources.addBuffer(virtualPath, std::string(source));

    std::vector<Comment> comments;
    Lexer lexer(fid, source, diags, 0, true, &comments);
    auto tokens = lexer.tokenize();
    if (diags.hasErrors()) {
        return res;
    }

    // Allow parsing legacy indentation/`end` blocks without error or W1001 so the formatter
    // can automatically migrate legacy Stag files into official brace-delimited `{ ... }` syntax.
    Parser parser(tokens, diags, 0, /*allowLegacyBlocks=*/true,
                  /*suppressLegacyBlockWarning=*/true);
    auto prog = parser.parseProgram();
    if (diags.hasErrors()) {
        return res;
    }

    std::string candidate = formatProgram(prog, comments, source, options);

    // Built-in safety verification: re-lex and re-parse the formatted output in strict
    // brace-only mode before accepting it so the formatter can never corrupt a source file
    // or emit non-brace legacy syntax.
    {
        SourceManager verifySources;
        DiagnosticEngine verifyDiags;
        const FileId vfid = verifySources.addBuffer(virtualPath, candidate);
        Lexer verifyLexer(vfid, verifySources.getFile(vfid)->content, verifyDiags);
        auto verifyTokens = verifyLexer.tokenize();
        if (!verifyDiags.hasErrors()) {
            Parser verifyParser(verifyTokens, verifyDiags, 0, /*allowLegacyBlocks=*/false);
            (void)verifyParser.parseProgram();
        }
        if (verifyDiags.hasErrors()) {
            std::string detail = verifyDiags.diagnostics().empty()
                                     ? "formatted output did not re-parse cleanly"
                                     : (verifyDiags.diagnostics()[0].code + ": " +
                                        verifyDiags.diagnostics()[0].message);
            diags.error("E1999",
                        "internal formatter safety check failed (" + detail +
                            "); original source preserved",
                        Span{});
            return res;
        }
    }

    res.success = true;
    res.formatted = std::move(candidate);
    return res;
}

} // namespace stag
