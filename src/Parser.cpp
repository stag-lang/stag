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

#include "stag/Parser.hpp"
#include "stag/Lexer.hpp"

#include <utility>

namespace stag {

namespace {

int binaryPrecedence(TokenKind kind) noexcept {
    switch (kind) {
    case TokenKind::PipeGt: return 1;
    case TokenKind::DotDot:
    case TokenKind::DotDotEq: return 2;
    case TokenKind::PipePipe: return 3;
    case TokenKind::AmpAmp: return 4;
    case TokenKind::EqEq:
    case TokenKind::BangEq:
    case TokenKind::Lt:
    case TokenKind::LtEq:
    case TokenKind::Gt:
    case TokenKind::GtEq: return 5;
    case TokenKind::Pipe: return 6;
    case TokenKind::Caret: return 7;
    case TokenKind::Amp: return 8;
    case TokenKind::Shl:
    case TokenKind::Shr: return 9;
    case TokenKind::Plus:
    case TokenKind::Minus: return 10;
    case TokenKind::Star:
    case TokenKind::Slash:
    case TokenKind::Percent: return 11;
    case TokenKind::KwAs: return 12;
    default: return 0;
    }
}

bool isComparisonOp(TokenKind kind) noexcept {
    switch (kind) {
    case TokenKind::EqEq:
    case TokenKind::BangEq:
    case TokenKind::Lt:
    case TokenKind::LtEq:
    case TokenKind::Gt:
    case TokenKind::GtEq:
        return true;
    default:
        return false;
    }
}

ast::BinaryOp tokenToBinaryOp(TokenKind kind) noexcept {
    switch (kind) {
    case TokenKind::Plus: return ast::BinaryOp::Add;
    case TokenKind::Minus: return ast::BinaryOp::Sub;
    case TokenKind::Star: return ast::BinaryOp::Mul;
    case TokenKind::Slash: return ast::BinaryOp::Div;
    case TokenKind::Percent: return ast::BinaryOp::Rem;
    case TokenKind::Amp: return ast::BinaryOp::BitAnd;
    case TokenKind::Pipe: return ast::BinaryOp::BitOr;
    case TokenKind::Caret: return ast::BinaryOp::BitXor;
    case TokenKind::Shl: return ast::BinaryOp::Shl;
    case TokenKind::Shr: return ast::BinaryOp::Shr;
    case TokenKind::AmpAmp: return ast::BinaryOp::LogAnd;
    case TokenKind::PipePipe: return ast::BinaryOp::LogOr;
    case TokenKind::EqEq: return ast::BinaryOp::Eq;
    case TokenKind::BangEq: return ast::BinaryOp::Ne;
    case TokenKind::Lt: return ast::BinaryOp::Lt;
    case TokenKind::LtEq: return ast::BinaryOp::Le;
    case TokenKind::Gt: return ast::BinaryOp::Gt;
    case TokenKind::GtEq: return ast::BinaryOp::Ge;
    default: return ast::BinaryOp::Add;
    }
}

std::optional<ast::AssignOp> tokenToAssignOp(TokenKind kind) noexcept {
    switch (kind) {
    case TokenKind::Eq: return ast::AssignOp::Assign;
    case TokenKind::PlusEq: return ast::AssignOp::AddAssign;
    case TokenKind::MinusEq: return ast::AssignOp::SubAssign;
    case TokenKind::StarEq: return ast::AssignOp::MulAssign;
    case TokenKind::SlashEq: return ast::AssignOp::DivAssign;
    case TokenKind::PercentEq: return ast::AssignOp::RemAssign;
    case TokenKind::AmpEq: return ast::AssignOp::BitAndAssign;
    case TokenKind::PipeEq: return ast::AssignOp::BitOrAssign;
    case TokenKind::CaretEq: return ast::AssignOp::BitXorAssign;
    case TokenKind::ShlEq: return ast::AssignOp::ShlAssign;
    case TokenKind::ShrEq: return ast::AssignOp::ShrAssign;
    default: return std::nullopt;
    }
}

int hexVal(char c) noexcept {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

ast::ExprPtr makeUnitExpr(Span span) {
    auto e = std::make_unique<ast::Expr>();
    e->node = ast::UnitLitExpr{};
    e->span = span;
    return e;
}

std::unique_ptr<ast::BlockExpr> wrapExprInBlock(ast::ExprPtr expr, Span span) {
    auto block = std::make_unique<ast::BlockExpr>();
    block->span = expr ? expr->span : span;
    block->isInlineExpr = true;
    block->tail = std::move(expr);
    return block;
}

} // namespace

Parser::DepthGuard::DepthGuard(Parser &p, Span span) : parser(p) {
    if (parser.depth_ >= Parser::kMaxNestingDepth) {
        ok = false;
        if (!parser.depthErrorReported_) {
            parser.depthErrorReported_ = true;
            parser.diags_.error("E1099", "maximum nesting depth exceeded", span);
        }
        return;
    }
    ++parser.depth_;
}

Parser::DepthGuard::~DepthGuard() {
    if (ok && parser.depth_ > 0) {
        --parser.depth_;
    }
}

Parser::Parser(const std::vector<Token> &tokens, DiagnosticEngine &diags,
               uint32_t initialDepth, bool allowLegacyBlocks,
               bool suppressLegacyBlockWarning) noexcept
    : tokens_(tokens), diags_(diags), depth_(initialDepth),
      allowLegacyBlocks_(allowLegacyBlocks),
      suppressLegacyBlockWarning_(suppressLegacyBlockWarning) {}

const Token &Parser::peek(size_t offset) const noexcept {
    const size_t idx = pos_ + offset;
    if (idx >= tokens_.size()) {
        return tokens_.back();
    }
    return tokens_[idx];
}

const Token &Parser::previous() const noexcept {
    if (pos_ == 0) {
        return tokens_.front();
    }
    return tokens_[pos_ - 1];
}

bool Parser::isAtEnd() const noexcept {
    return peek().kind == TokenKind::Eof;
}

bool Parser::check(TokenKind kind) const noexcept {
    return peek().kind == kind;
}

bool Parser::checkIdent(std::string_view text) const noexcept {
    return peek().kind == TokenKind::Ident && peek().text == text;
}

bool Parser::checkContextualEnd(size_t offset) const noexcept {
    const Token &tok = peek(offset);
    if (tok.kind != TokenKind::Ident || tok.text != "end") {
        return false;
    }
    const Token &next = peek(offset + 1);
    switch (next.kind) {
    case TokenKind::Newline:
    case TokenKind::Dedent:
    case TokenKind::Eof:
    case TokenKind::Semicolon:
    case TokenKind::RBrace:
    case TokenKind::RParen:
    case TokenKind::RBracket:
    case TokenKind::Comma:
    case TokenKind::KwElif:
    case TokenKind::KwElse:
        return true;
    default:
        // Inside `{ ... }` brace blocks, `Newline` tokens are suppressed and `precededByNewline`
        // marks line breaks; `end` followed by a new line (not an infix operator) is a terminator.
        if (braceBlockDepth_ > 0 && groupingDepth_ == 0 && next.precededByNewline) {
            return true;
        }
        return false;
    }
}

bool Parser::isBraceNewlineBreak() const noexcept {
    return braceBlockDepth_ > 0 && groupingDepth_ == 0 && peek().precededByNewline;
}

bool Parser::isAdjacentColonColon(size_t offset) const noexcept {
    const Token &a = peek(offset);
    const Token &b = peek(offset + 1);
    return a.kind == TokenKind::Colon && b.kind == TokenKind::Colon &&
           a.span.end == b.span.begin;
}

bool Parser::isAdjacentFatArrow(size_t offset) const noexcept {
    const Token &a = peek(offset);
    const Token &b = peek(offset + 1);
    return a.kind == TokenKind::Eq && b.kind == TokenKind::Gt &&
           a.span.end == b.span.begin;
}

const Token &Parser::advance() noexcept {
    if (!isAtEnd()) {
        ++pos_;
    }
    return previous();
}

bool Parser::match(TokenKind kind) noexcept {
    if (check(kind)) {
        advance();
        return true;
    }
    return false;
}

bool Parser::matchIdent(std::string_view text) noexcept {
    if (checkIdent(text)) {
        advance();
        return true;
    }
    return false;
}

void Parser::skipNewlines() noexcept {
    while (check(TokenKind::Newline)) {
        advance();
    }
}

void Parser::skipLineSeparators() noexcept {
    while (check(TokenKind::Newline) || check(TokenKind::Semicolon)) {
        advance();
    }
}

bool Parser::consumeLineEnd(const char *code, const char *message) {
    bool sawSemi = false;
    if (check(TokenKind::Semicolon)) {
        sawSemi = true;
    }
    if (check(TokenKind::Newline) || check(TokenKind::Semicolon)) {
        while (check(TokenKind::Newline) || check(TokenKind::Semicolon)) {
            if (check(TokenKind::Semicolon)) sawSemi = true;
            advance();
        }
        return sawSemi;
    }
    if (check(TokenKind::Dedent) || isAtEnd()) {
        return false;
    }
    if (braceBlockDepth_ > 0 && groupingDepth_ == 0) {
        if (check(TokenKind::RBrace) || peek().precededByNewline) {
            return false;
        }
    }
    if (checkContextualEnd()) {
        return false;
    }
    diags_.error(code, message, peek().span);
    synchronizeLine();
    return sawSemi;
}

void Parser::reportLegacySyntax(Span span, const char *legacyForm, const char *replacement) {
    diags_.error("E1101",
                 std::string("unexpected syntax '") + legacyForm + "'; use " + replacement, span);
}

bool Parser::isStmtEnd() const noexcept {
    if (isBraceNewlineBreak()) {
        return true;
    }
    switch (peek().kind) {
    case TokenKind::Newline:
    case TokenKind::Dedent:
    case TokenKind::Semicolon:
    case TokenKind::Eof:
    case TokenKind::KwElif:
    case TokenKind::KwElse:
    case TokenKind::RParen:
    case TokenKind::RBracket:
    case TokenKind::RBrace:
    case TokenKind::Comma:
        return true;
    default:
        return false;
    }
}

bool Parser::expect(TokenKind kind, const char *code, const char *message,
                    std::vector<std::string> helps) {
    if (check(kind)) {
        advance();
        return true;
    }
    diags_.error(code, message, peek().span, {}, std::move(helps));
    return false;
}

std::string Parser::describeToken(const Token &tok) const {
    if (tok.kind == TokenKind::Ident) return "identifier '" + tok.text + "'";
    if (tok.kind == TokenKind::IntLiteral) return "integer literal";
    if (tok.kind == TokenKind::FloatLiteral) return "float literal";
    if (tok.kind == TokenKind::StringLiteral) return "string literal";
    if (tok.kind == TokenKind::FStringLiteral) return "formatted string literal";
    if (tok.kind == TokenKind::Eof) return "end of file";
    return "'" + std::string(tokenKindName(tok.kind)) + "'";
}

void Parser::synchronizeTopLevel() noexcept {
    int indentDepth = 0;
    while (!isAtEnd()) {
        if (check(TokenKind::Indent)) {
            ++indentDepth;
            advance();
            continue;
        }
        if (check(TokenKind::Dedent)) {
            if (indentDepth > 0) --indentDepth;
            advance();
            continue;
        }
        if (indentDepth == 0) {
            switch (peek().kind) {
            case TokenKind::KwUse:
            case TokenKind::KwPub:
            case TokenKind::KwFunc:
            case TokenKind::KwExtern:
            case TokenKind::KwRecord:
            case TokenKind::KwUnion:
            case TokenKind::KwChoice:
            case TokenKind::KwTrait:
            case TokenKind::KwAttach:
            case TokenKind::KwConst:
            case TokenKind::KwStatic:
                return;
            default:
                if (checkIdent("test") && peek(1).kind == TokenKind::StringLiteral) {
                    return;
                }
                break;
            }
        }
        advance();
    }
}

void Parser::synchronizeLine() noexcept {
    bool consumedAny = false;
    while (!isAtEnd() && !check(TokenKind::Newline) && !check(TokenKind::Semicolon)) {
        if (check(TokenKind::Dedent)) {
            // Inside a brace block, a stray Dedent from mismatched delimiters must be consumed
            // so the enclosing `{ ... }` loop always makes forward progress.
            if (braceBlockDepth_ > 0 && !consumedAny) {
                advance();
            }
            return;
        }
        if (braceBlockDepth_ > 0 &&
            (check(TokenKind::RBrace) || (consumedAny && peek().precededByNewline))) {
            return;
        }
        advance();
        consumedAny = true;
    }
    if (check(TokenKind::Newline) || check(TokenKind::Semicolon)) {
        advance();
    }
}

bool Parser::looksLikeRecordLitAfter(size_t lbraceOffset, bool allowRecordLit) const noexcept {
    if (peek(lbraceOffset).kind != TokenKind::LBrace) {
        return false;
    }
    size_t inner = lbraceOffset + 1;
    while (peek(inner).kind == TokenKind::Newline || peek(inner).kind == TokenKind::Indent ||
           peek(inner).kind == TokenKind::Dedent) {
        ++inner;
    }
    const TokenKind after1 = peek(inner).kind;
    const bool hasRecShape =
        (after1 == TokenKind::RBrace) ||
        (after1 == TokenKind::Ident && peek(inner + 1).kind == TokenKind::Colon);
    if (!hasRecShape) {
        return false;
    }
    if (allowRecordLit) {
        return true;
    }
    // Inside a block-header expression (`if`, `elif`, `while`, `for`, `match`),
    // distinguish record literals (`Counter { cur: 0 }:`, `Vec2 { x: 1 } { body }`,
    // `Pair { a: 1 }.sum() < 10:`) from brace-style control-flow bodies
    // (`if cond { x: i64 := 1 }` or `if cond {}`). Scan to the matching `}` and check
    // whether the body contains statement-only tokens or whether the header continues.
    size_t scan = lbraceOffset + 1;
    int braceDepth = 1;
    int parenDepth = 0;
    int bracketDepth = 0;
    while (braceDepth > 0 && peek(scan).kind != TokenKind::Eof) {
        const TokenKind k = peek(scan).kind;
        if (k == TokenKind::LBrace) {
            ++braceDepth;
        } else if (k == TokenKind::RBrace) {
            --braceDepth;
            if (braceDepth == 0) {
                ++scan;
                break;
            }
        } else if (k == TokenKind::LParen) {
            ++parenDepth;
        } else if (k == TokenKind::RParen) {
            if (parenDepth > 0) --parenDepth;
        } else if (k == TokenKind::LBracket) {
            ++bracketDepth;
        } else if (k == TokenKind::RBracket) {
            if (bracketDepth > 0) --bracketDepth;
        } else if (braceDepth == 1 && parenDepth == 0 && bracketDepth == 0) {
            // Top-level statement-only tokens cannot appear directly inside a record literal.
            if (k == TokenKind::ColonEq || k == TokenKind::KwVar || k == TokenKind::KwDefer ||
                k == TokenKind::Semicolon) {
                return false;
            }
        }
        ++scan;
    }
    if (braceDepth != 0) {
        return false;
    }
    const Token &afterTok = peek(scan);
    if (afterTok.precededByNewline) {
        // Inside an enclosing brace block, a new line starting with `(`, `[`, `-`, `+`, `*`, `&`
        // begins the next statement rather than continuing a record literal on the prior line.
        switch (afterTok.kind) {
        case TokenKind::Colon:
        case TokenKind::LBrace:
        case TokenKind::KwThen:
        case TokenKind::Dot:
        case TokenKind::PipeGt:
        case TokenKind::KwAs:
            return true;
        default:
            return false;
        }
    }
    switch (afterTok.kind) {
    case TokenKind::Colon:
    case TokenKind::LBrace:
    case TokenKind::KwThen:
    case TokenKind::Dot:
    case TokenKind::LBracket:
    case TokenKind::LParen:
    case TokenKind::PipeGt:
    case TokenKind::DotDot:
    case TokenKind::DotDotEq:
    case TokenKind::KwAs:
    case TokenKind::EqEq:
    case TokenKind::BangEq:
    case TokenKind::Lt:
    case TokenKind::LtEq:
    case TokenKind::Gt:
    case TokenKind::GtEq:
    case TokenKind::AmpAmp:
    case TokenKind::PipePipe:
    case TokenKind::Plus:
    case TokenKind::Minus:
    case TokenKind::Star:
    case TokenKind::Slash:
    case TokenKind::Percent:
    case TokenKind::Amp:
    case TokenKind::Pipe:
    case TokenKind::Caret:
    case TokenKind::Shl:
    case TokenKind::Shr:
        return true;
    default:
        return false;
    }
}

bool Parser::looksLikeTupleDestruct() const noexcept {
    if (!check(TokenKind::LParen)) {
        return false;
    }
    size_t scan = 1;
    int pDepth = 1;
    bool sawComma = false;
    while (pDepth > 0 && peek(scan).kind != TokenKind::Eof) {
        const TokenKind k = peek(scan).kind;
        if (k == TokenKind::LParen) {
            ++pDepth;
        } else if (k == TokenKind::RParen) {
            --pDepth;
            if (pDepth == 0) {
                ++scan;
                break;
            }
        } else if (pDepth == 1 && k == TokenKind::Comma) {
            sawComma = true;
        } else if (k != TokenKind::Ident && k != TokenKind::KwVar && k != TokenKind::Comma) {
            return false;
        }
        ++scan;
    }
    if (pDepth != 0 || !sawComma) {
        return false;
    }
    if (peek(scan).kind == TokenKind::ColonEq) {
        return true;
    }
    if (peek(scan).kind == TokenKind::Colon && !isAdjacentColonColon(scan)) {
        ++scan;
        int bDepth = 0;
        int tpDepth = 0;
        while (peek(scan).kind != TokenKind::Eof && peek(scan).kind != TokenKind::Newline &&
               peek(scan).kind != TokenKind::Dedent && peek(scan).kind != TokenKind::Semicolon &&
               !(braceBlockDepth_ > 0 && groupingDepth_ == 0 && peek(scan).precededByNewline)) {
            const TokenKind k = peek(scan).kind;
            if (k == TokenKind::LBracket) ++bDepth;
            else if (k == TokenKind::RBracket && bDepth > 0) --bDepth;
            else if (k == TokenKind::LParen) ++tpDepth;
            else if (k == TokenKind::RParen && tpDepth > 0) --tpDepth;
            else if (bDepth == 0 && tpDepth == 0 && k == TokenKind::ColonEq) {
                return true;
            }
            ++scan;
        }
    }
    return false;
}

bool Parser::looksLikeTypeArgs(size_t offset, bool allowRecordLit) const noexcept {
    if (peek(offset).kind != TokenKind::LBracket) {
        return false;
    }
    size_t i = offset + 1;
    if (peek(i).kind == TokenKind::RBracket || peek(i).kind == TokenKind::Eof) {
        return false;
    }

    int bracketDepth = 1;
    int parenDepth = 0;
    int commaCount = 0;
    bool hasDefiniteTypeMarker = false;
    size_t elemCount = 0;

    auto startsDefiniteType = [&](size_t idx) -> bool {
        const TokenKind k = peek(idx).kind;
        if (isTypeKeyword(k)) return true;
        if (k == TokenKind::KwFunc || k == TokenKind::KwExtern) return true;
        if (k == TokenKind::Star) {
            const TokenKind next = peek(idx + 1).kind;
            if (next == TokenKind::KwMut || isTypeKeyword(next) || next == TokenKind::Star ||
                next == TokenKind::LBracket || next == TokenKind::KwFunc ||
                next == TokenKind::KwExtern) {
                return true;
            }
        }
        if (k == TokenKind::LBracket && peek(idx + 1).kind == TokenKind::RBracket) {
            return true;
        }
        if (k == TokenKind::KwZone) {
            return true;
        }
        if (k == TokenKind::Ident && peek(idx).text == "vec" &&
            peek(idx + 1).kind == TokenKind::LBracket) {
            return true;
        }
        if (k == TokenKind::LParen) {
            const TokenKind next = peek(idx + 1).kind;
            if (next == TokenKind::RParen || isTypeKeyword(next) || next == TokenKind::Star ||
                next == TokenKind::LBracket || next == TokenKind::LParen) {
                return true;
            }
        }
        return false;
    };

    if (startsDefiniteType(i)) {
        hasDefiniteTypeMarker = true;
    }

    while (bracketDepth > 0 && peek(i).kind != TokenKind::Eof) {
        const TokenKind k = peek(i).kind;
        if (k == TokenKind::LBracket) {
            ++bracketDepth;
            if (bracketDepth == 2 && peek(i + 1).kind == TokenKind::RBracket) {
                hasDefiniteTypeMarker = true;
            }
        } else if (k == TokenKind::RBracket) {
            --bracketDepth;
            if (bracketDepth == 0) break;
        } else if (k == TokenKind::LParen) {
            ++parenDepth;
        } else if (k == TokenKind::RParen) {
            if (parenDepth > 0) --parenDepth;
        } else if (bracketDepth == 1 && parenDepth == 0) {
            if (k == TokenKind::Comma) {
                ++commaCount;
                if (startsDefiniteType(i + 1)) {
                    hasDefiniteTypeMarker = true;
                }
            } else if (k == TokenKind::KwMut) {
                hasDefiniteTypeMarker = true;
            } else if (k == TokenKind::DotDot || k == TokenKind::DotDotEq ||
                       k == TokenKind::Plus || k == TokenKind::Minus ||
                       k == TokenKind::Slash || k == TokenKind::Percent ||
                       k == TokenKind::EqEq || k == TokenKind::BangEq ||
                       k == TokenKind::Lt || k == TokenKind::Gt ||
                       k == TokenKind::AmpAmp || k == TokenKind::PipePipe ||
                       k == TokenKind::StringLiteral || k == TokenKind::FStringLiteral ||
                       k == TokenKind::IntLiteral || k == TokenKind::FloatLiteral ||
                       k == TokenKind::KwTrue || k == TokenKind::KwFalse ||
                       k == TokenKind::KwNull) {
                // Inside `[N]T` array type, `IntLiteral` is inside inner `[...]` (bracketDepth >= 2),
                // so a literal or operator at bracketDepth == 1 is definitely a runtime index/slice!
                return false;
            }
            ++elemCount;
        }
        ++i;
    }
    if (bracketDepth != 0 || elemCount == 0) {
        return false;
    }

    const TokenKind after = peek(i + 1).kind;
    if (after == TokenKind::LBrace && looksLikeRecordLitAfter(i + 1, allowRecordLit)) {
        return true;
    }
    if (hasDefiniteTypeMarker || commaCount > 0) {
        return after == TokenKind::Dot || after == TokenKind::LParen ||
               (after == TokenKind::LBrace && looksLikeRecordLitAfter(i + 1, allowRecordLit));
    }
    // Single ambiguous identifier like `List[Text].new()` vs `arr[idx].len()`:
    // let single-arg `Ident[Ident]` parse as IndexExpr and let Sema disambiguate cleanly!
    return false;
}

bool Parser::canStartExpr(TokenKind kind) const noexcept {
    switch (kind) {
    case TokenKind::IntLiteral:
    case TokenKind::FloatLiteral:
    case TokenKind::StringLiteral:
    case TokenKind::FStringLiteral:
    case TokenKind::KwTrue:
    case TokenKind::KwFalse:
    case TokenKind::KwNull:
    case TokenKind::KwSelf:
    case TokenKind::Ident:
    case TokenKind::Label:
    case TokenKind::LParen:
    case TokenKind::LBracket:
    case TokenKind::Minus:
    case TokenKind::Plus:
    case TokenKind::Bang:
    case TokenKind::Tilde:
    case TokenKind::Amp:
    case TokenKind::Star:
    case TokenKind::KwIf:
    case TokenKind::KwMatch:
    case TokenKind::KwLoop:
    case TokenKind::KwWhile:
    case TokenKind::KwFor:
    case TokenKind::KwDo:
    case TokenKind::KwZone:
    case TokenKind::KwFunc:
    case TokenKind::KwBreak:
    case TokenKind::KwContinue:
    case TokenKind::KwReturn:
    case TokenKind::KwSizeof:
    case TokenKind::KwAlignof:
    case TokenKind::KwAsm:
        return true;
    default:
        return false;
    }
}

std::optional<CallingConv> Parser::parseCallingConv(bool &hadExplicit) {
    hadExplicit = false;
    if (!check(TokenKind::StringLiteral)) {
        return CallingConv::C;
    }
    hadExplicit = true;
    const Token abiTok = advance();
    if (abiTok.text == "C") return CallingConv::C;
    if (abiTok.text == "win64") return CallingConv::Win64;
    if (abiTok.text == "sysv64") return CallingConv::SysV64;
    if (abiTok.text == "stdcall") return CallingConv::StdCall;
    if (abiTok.text == "fastcall") return CallingConv::FastCall;
    diags_.error("E1090", "unknown extern calling convention '" + abiTok.text + "'", abiTok.span,
                 {}, {"supported ABIs: \"C\", \"win64\", \"sysv64\", \"stdcall\", \"fastcall\""});
    return std::nullopt;
}

std::optional<ast::TraitRef> Parser::parseTraitRef() {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1064", "expected trait name", peek().span);
        return std::nullopt;
    }
    const Token first = advance();
    ast::TraitRef ref;
    if (match(TokenKind::Dot)) {
        if (!check(TokenKind::Ident)) {
            diags_.error("E1065", "expected trait name after '.'", peek().span);
            return std::nullopt;
        }
        const Token second = advance();
        ref.moduleAlias = first.text;
        ref.name = second.text;
        ref.span = Span::merge(first.span, second.span);
    } else if (isAdjacentColonColon()) {
        reportLegacySyntax(Span::merge(peek().span, peek(1).span), "::", "'.'");
        return std::nullopt;
    } else {
        ref.name = first.text;
        ref.span = first.span;
    }
    return ref;
}

bool Parser::parseTypeParamList(std::vector<ast::GenericParam> &out) {
    if (check(TokenKind::Lt)) {
        reportLegacySyntax(peek().span, "<T>", "'[T]' for generic parameters");
        return false;
    }
    if (!match(TokenKind::LBracket)) {
        return true;
    }
    GroupingGuard gg(*this);
    if (check(TokenKind::RBracket)) {
        diags_.error("E1051", "empty generic parameter list '[]' is not allowed", peek().span);
        advance();
        return false;
    }
    while (!isAtEnd() && !check(TokenKind::RBracket)) {
        if (!check(TokenKind::Ident)) {
            diags_.error("E1052", "expected generic type parameter name", peek().span);
            return false;
        }
        const Token nameTok = advance();
        ast::GenericParam gp;
        gp.name = nameTok.text;
        gp.span = nameTok.span;
        if (match(TokenKind::Colon)) {
            while (true) {
                auto tr = parseTraitRef();
                if (!tr) return false;
                gp.bounds.push_back(std::move(*tr));
                if (!match(TokenKind::Plus)) break;
            }
        }
        out.push_back(std::move(gp));
        if (!match(TokenKind::Comma)) {
            break;
        }
    }
    return expect(TokenKind::RBracket, "E1053", "expected ']' to close generic parameter list");
}

bool Parser::parseTypeArgList(std::vector<ast::TypeExprPtr> &out) {
    if (!match(TokenKind::LBracket)) {
        return false;
    }
    GroupingGuard gg(*this);
    if (check(TokenKind::RBracket)) {
        diags_.error("E1054", "empty generic type argument list '[]' is not allowed", peek().span);
        advance();
        return false;
    }
    while (!isAtEnd() && !check(TokenKind::RBracket)) {
        auto ty = parseType();
        if (!ty) return false;
        out.push_back(std::move(ty));
        if (!match(TokenKind::Comma)) {
            break;
        }
    }
    return expect(TokenKind::RBracket, "E1055", "expected ']' to close generic type arguments");
}

bool Parser::parseHints(std::vector<ast::HintAttr> &out) {
    bool parsedAny = false;
    auto parseOptIntArg = [&](std::optional<int64_t> &intArgOut, Span &endSpan) -> bool {
        if (!match(TokenKind::LParen)) return true;
        bool neg = match(TokenKind::Minus);
        if (!check(TokenKind::IntLiteral)) {
            diags_.error("E6003", "expected integer argument inside hint '(...)'", peek().span);
            while (!isAtEnd() && !check(TokenKind::RParen) && !check(TokenKind::Newline)) {
                advance();
            }
            (void)match(TokenKind::RParen);
            return false;
        }
        const Token num = advance();
        int64_t val = static_cast<int64_t>(num.intValue);
        if (neg) val = -val;
        intArgOut = val;
        if (!expect(TokenKind::RParen, "E6003", "expected ')' after hint argument")) {
            return false;
        }
        endSpan = previous().span;
        return true;
    };

    auto isContractAttr = [](std::string_view name) noexcept -> bool {
        return name == "requires" || name == "ensures" || name == "invariant" ||
               name == "decreases";
    };

    auto parseContractExprArg = [&](std::shared_ptr<ast::Expr> &exprOut, Span &endSpan,
                                    const std::string &attrName) -> bool {
        const std::string openMsg = "contract attribute '@" + attrName + "' requires '(expr)'";
        if (!expect(TokenKind::LParen, "E6003", openMsg.c_str())) {
            return false;
        }
        GroupingGuard gg(*this);
        ast::ExprPtr e = parseExpr();
        if (!e) {
            while (!isAtEnd() && !check(TokenKind::RParen) && !check(TokenKind::Newline)) {
                advance();
            }
            (void)match(TokenKind::RParen);
            return false;
        }
        exprOut = std::shared_ptr<ast::Expr>(std::move(e));
        const std::string closeMsg =
            "expected ')' after '@" + attrName + "' contract expression";
        if (!expect(TokenKind::RParen, "E6003", closeMsg.c_str())) {
            return false;
        }
        endSpan = previous().span;
        return true;
    };

    auto isBlockAttrSequence = [&]() -> bool {
        std::size_t off = 0;
        while (peek(off).kind == TokenKind::Label &&
               (peek(off).text == "trusted" || peek(off).text == "critical")) {
            ++off;
        }
        return off > 0 &&
               (peek(off).kind == TokenKind::Colon || peek(off).kind == TokenKind::LBrace);
    };

    while (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
        // Stop before `@trusted:` / `@critical:` / `@trusted @critical { ... }` block
        // expressions so `parsePrimaryExpr` attaches them to the suite block.
        if (isBlockAttrSequence()) {
            break;
        }
        parsedAny = true;
        const Token lbl = advance();
        if (lbl.text == "hint" && match(TokenKind::LParen)) {
            bool first = true;
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                if (!first) {
                    if (!expect(TokenKind::Comma, "E6003", "expected ',' between hints in '@hint(...)'")) {
                        break;
                    }
                    if (check(TokenKind::RParen)) break;
                }
                first = false;
                if (!check(TokenKind::Ident)) {
                    diags_.error("E6001", "expected hint name inside '@hint(...)'", peek().span);
                    advance();
                    continue;
                }
                const Token hName = advance();
                ast::HintAttr attr;
                attr.name = hName.text;
                Span endSp = hName.span;
                if (isContractAttr(attr.name)) {
                    (void)parseContractExprArg(attr.exprArg, endSp, attr.name);
                } else {
                    (void)parseOptIntArg(attr.intArg, endSp);
                }
                attr.span = Span::merge(hName.span, endSp);
                out.push_back(std::move(attr));
            }
            if (first) {
                diags_.error("E6003", "'@hint(...)' requires at least one hint name", lbl.span);
            }
            (void)expect(TokenKind::RParen, "E6003", "expected ')' to close '@hint(...)'");
        } else {
            ast::HintAttr attr;
            attr.name = lbl.text;
            Span endSp = lbl.span;
            if (isContractAttr(attr.name)) {
                (void)parseContractExprArg(attr.exprArg, endSp, attr.name);
            } else {
                (void)parseOptIntArg(attr.intArg, endSp);
            }
            attr.span = Span::merge(lbl.span, endSp);
            out.push_back(std::move(attr));
        }
        while (check(TokenKind::Newline)) {
            advance();
        }
    }
    return parsedAny;
}

ast::Program Parser::parseProgram() {
    ast::Program program;
    usesFString_ = false;
    skipLineSeparators();

    while (!isAtEnd()) {
        if (check(TokenKind::Hash)) {
            const Span hashSpan = advance().span;
            diags_.error("E1100", "unexpected '#' directive at top level", hashSpan);
            synchronizeLine();
            skipLineSeparators();
            continue;
        }

        if (check(TokenKind::Indent) || check(TokenKind::Dedent)) {
            diags_.error("E1009", "unexpected indentation at top level", peek().span);
            advance();
            synchronizeTopLevel();
            skipLineSeparators();
            continue;
        }

        // Diagnostics for removed legacy top-level keywords
        if (checkIdent("fn")) {
            reportLegacySyntax(advance().span, "fn", "'func'");
            synchronizeTopLevel();
            skipLineSeparators();
            continue;
        }
        if (checkIdent("on")) {
            reportLegacySyntax(advance().span, "on",
                               "inline methods inside 'record'/'choice' or 'attach'");
            synchronizeTopLevel();
            skipLineSeparators();
            continue;
        }
        if (checkIdent("let")) {
            reportLegacySyntax(advance().span, "let", "'const', 'static', or ':='");
            synchronizeTopLevel();
            skipLineSeparators();
            continue;
        }
        if (checkIdent("when")) {
            reportLegacySyntax(advance().span, "when", "'match'");
            synchronizeTopLevel();
            skipLineSeparators();
            continue;
        }
        if (checkIdent("end")) {
            diags_.error("E1001", "unexpected 'end' without a matching block", advance().span);
            synchronizeLine();
            skipLineSeparators();
            continue;
        }

        if (check(TokenKind::KwUse)) {
            const Span startSpan = advance().span;
            if (auto imp = parseImportDecl(startSpan)) {
                program.imports.push_back(std::move(*imp));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (checkIdent("test")) {
            const Span startSpan = advance().span;
            if (auto td = parseTestDecl(startSpan)) {
                program.tests.push_back(std::move(*td));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (check(TokenKind::KwAttach)) {
            const Span startSpan = advance().span;
            if (auto onDecl = parseAttachDecl(startSpan)) {
                program.onBlocks.push_back(std::move(*onDecl));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        std::vector<ast::HintAttr> topHints;
        if (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
            (void)parseHints(topHints);
        }

        const Span startSpan = topHints.empty() ? peek().span : topHints.front().span;
        const bool isPub = match(TokenKind::KwPub);

        if (checkIdent("fn")) {
            reportLegacySyntax(advance().span, "pub fn", "'pub func'");
            synchronizeTopLevel();
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwConst)) {
            if (match(TokenKind::KwFunc)) {
                if (auto fn = parseFnDecl(false, isPub, false, true, CallingConv::Stag, startSpan)) {
                    fn->hints = std::move(topHints);
                    program.functions.push_back(std::move(*fn));
                } else {
                    synchronizeTopLevel();
                }
            } else if (checkIdent("fn")) {
                reportLegacySyntax(advance().span, "const fn", "'const func'");
                synchronizeTopLevel();
            } else {
                if (!topHints.empty()) {
                    diags_.error("E6002",
                                 "optimization hint '@" + topHints.front().name +
                                     "' cannot be attached to a 'const' declaration",
                                 topHints.front().span);
                }
                if (auto c = parseConstDecl(isPub, startSpan)) {
                    program.constants.push_back(std::move(*c));
                } else {
                    synchronizeTopLevel();
                }
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwStatic)) {
            const bool isMut = match(TokenKind::KwVar);
            if (auto st = parseStaticDecl(isPub, isMut, startSpan)) {
                program.statics.push_back(std::move(*st));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwExtern)) {
            bool hadExplicitAbi = false;
            auto ccOpt = parseCallingConv(hadExplicitAbi);
            if (!ccOpt) {
                synchronizeTopLevel();
                skipLineSeparators();
                continue;
            }
            const CallingConv cc = *ccOpt;

            // Block form: `extern "C": ...` (indent or `end`) OR `extern "C" { ... }` (braces)
            if (check(TokenKind::Colon) || check(TokenKind::LBrace)) {
                const bool isBraceExtern = match(TokenKind::LBrace);
                bool isFlatEndExtern = false;
                if (!isBraceExtern) {
                    advance(); // ':'
                    if (!expect(TokenKind::Newline, "E1002", "expected newline after 'extern:'")) {
                        synchronizeTopLevel();
                        skipLineSeparators();
                        continue;
                    }
                    skipNewlines();
                    if (check(TokenKind::Indent)) {
                        advance();
                    } else {
                        isFlatEndExtern = true;
                    }
                }
                std::optional<BraceBlockGuard> bg;
                if (isBraceExtern) {
                    bg.emplace(*this);
                }
                auto atExternEnd = [&]() -> bool {
                    if (isAtEnd()) return true;
                    if (isBraceExtern) return check(TokenKind::RBrace);
                    if (isFlatEndExtern) {
                        return checkContextualEnd() || check(TokenKind::Dedent) ||
                               check(TokenKind::RBrace);
                    }
                    return check(TokenKind::Dedent);
                };
                while (!atExternEnd()) {
                    skipLineSeparators();
                    if (atExternEnd()) break;
                    const Span itemStart = peek().span;
                    const bool itemPub = isPub || match(TokenKind::KwPub);
                    if (match(TokenKind::KwFunc)) {
                        if (auto fn = parseFnDecl(true, itemPub, false, false, cc, itemStart)) {
                            program.functions.push_back(std::move(*fn));
                        } else {
                            synchronizeLine();
                        }
                    } else if (match(TokenKind::KwConst)) {
                        if (auto eg = parseExternGlobalDecl(itemPub, false, itemStart)) {
                            program.externGlobals.push_back(std::move(*eg));
                        } else {
                            synchronizeLine();
                        }
                    } else if (match(TokenKind::KwVar)) {
                        if (auto eg = parseExternGlobalDecl(itemPub, true, itemStart)) {
                            program.externGlobals.push_back(std::move(*eg));
                        } else {
                            synchronizeLine();
                        }
                    } else if (matchIdent("packed")) {
                        if (match(TokenKind::KwRecord)) {
                            if (auto rec = parseRecordDecl(itemPub, true, false, true, itemStart,
                                                           program.onBlocks)) {
                                program.records.push_back(std::move(*rec));
                            } else {
                                synchronizeLine();
                            }
                        } else if (match(TokenKind::KwUnion)) {
                            if (auto rec = parseRecordDecl(itemPub, true, true, true, itemStart,
                                                           program.onBlocks)) {
                                program.records.push_back(std::move(*rec));
                            } else {
                                synchronizeLine();
                            }
                        } else {
                            diags_.error("E1040", "expected 'record' or 'union' after 'packed'",
                                         peek().span);
                            synchronizeLine();
                        }
                    } else if (match(TokenKind::KwRecord)) {
                        if (auto rec = parseRecordDecl(itemPub, true, false, false, itemStart,
                                                       program.onBlocks)) {
                            program.records.push_back(std::move(*rec));
                        } else {
                            synchronizeLine();
                        }
                    } else if (match(TokenKind::KwUnion)) {
                        if (auto rec = parseRecordDecl(itemPub, true, true, false, itemStart,
                                                       program.onBlocks)) {
                            program.records.push_back(std::move(*rec));
                        } else {
                            synchronizeLine();
                        }
                    } else if (checkIdent("fn")) {
                        reportLegacySyntax(advance().span, "fn", "'func'");
                        synchronizeLine();
                    } else if (checkIdent("let")) {
                        reportLegacySyntax(advance().span, previous().text.c_str(),
                                           "'const' or 'var'");
                        synchronizeLine();
                    } else {
                        diags_.error("E1001",
                                     "expected 'func', 'const', 'var', 'record', or 'union' inside 'extern' block, found " +
                                         describeToken(peek()),
                                     peek().span);
                        synchronizeLine();
                    }
                    skipLineSeparators();
                }
                if (isBraceExtern) {
                    bg.reset();
                    expect(TokenKind::RBrace, "E1002", "expected '}' to close 'extern' block");
                } else if (isFlatEndExtern) {
                    if (checkContextualEnd()) {
                        advance();
                    } else {
                        diags_.error("E1002", "expected 'end' to close 'extern' block", peek().span);
                    }
                } else {
                    match(TokenKind::Dedent);
                    if (checkContextualEnd()) {
                        advance();
                    }
                }
                skipLineSeparators();
                continue;
            }

            if (match(TokenKind::KwFunc)) {
                if (auto fn = parseFnDecl(true, isPub, false, false, cc, startSpan)) {
                    program.functions.push_back(std::move(*fn));
                } else {
                    synchronizeTopLevel();
                }
            } else if (checkIdent("fn")) {
                reportLegacySyntax(advance().span, "extern fn", "'extern func'");
                synchronizeTopLevel();
            } else if (match(TokenKind::KwConst)) {
                if (match(TokenKind::KwFunc)) {
                    if (auto fn = parseFnDecl(true, isPub, false, true, cc, startSpan)) {
                        program.functions.push_back(std::move(*fn));
                    } else {
                        synchronizeTopLevel();
                    }
                } else {
                    if (hadExplicitAbi) {
                        diags_.error("E1091",
                                     "calling convention ABI applies only to extern functions",
                                     startSpan);
                    }
                    if (auto eg = parseExternGlobalDecl(isPub, false, startSpan)) {
                        program.externGlobals.push_back(std::move(*eg));
                    } else {
                        synchronizeTopLevel();
                    }
                }
            } else if (match(TokenKind::KwVar)) {
                if (hadExplicitAbi) {
                    diags_.error("E1091", "calling convention ABI applies only to extern functions",
                                 startSpan);
                }
                if (auto eg = parseExternGlobalDecl(isPub, true, startSpan)) {
                    program.externGlobals.push_back(std::move(*eg));
                } else {
                    synchronizeTopLevel();
                }
            } else if (checkIdent("let")) {
                reportLegacySyntax(advance().span, previous().text.c_str(),
                                   "'extern const' or 'extern var'");
                synchronizeTopLevel();
            } else if (matchIdent("packed")) {
                if (hadExplicitAbi) {
                    diags_.error("E1091", "calling convention ABI applies only to extern functions",
                                 startSpan);
                }
                if (match(TokenKind::KwRecord)) {
                    if (auto rec = parseRecordDecl(isPub, true, false, true, startSpan,
                                                   program.onBlocks)) {
                        program.records.push_back(std::move(*rec));
                    } else {
                        synchronizeTopLevel();
                    }
                } else if (match(TokenKind::KwUnion)) {
                    if (auto rec = parseRecordDecl(isPub, true, true, true, startSpan,
                                                   program.onBlocks)) {
                        program.records.push_back(std::move(*rec));
                    } else {
                        synchronizeTopLevel();
                    }
                } else {
                    diags_.error("E1040", "expected 'record' or 'union' after 'packed'",
                                 peek().span);
                    synchronizeTopLevel();
                }
            } else if (match(TokenKind::KwRecord)) {
                if (hadExplicitAbi) {
                    diags_.error("E1091", "calling convention ABI applies only to extern functions",
                                 startSpan);
                }
                if (auto rec = parseRecordDecl(isPub, true, false, false, startSpan,
                                               program.onBlocks)) {
                    program.records.push_back(std::move(*rec));
                } else {
                    synchronizeTopLevel();
                }
            } else if (match(TokenKind::KwUnion)) {
                if (hadExplicitAbi) {
                    diags_.error("E1091", "calling convention ABI applies only to extern functions",
                                 startSpan);
                }
                if (auto rec = parseRecordDecl(isPub, true, true, false, startSpan,
                                               program.onBlocks)) {
                    program.records.push_back(std::move(*rec));
                } else {
                    synchronizeTopLevel();
                }
            } else {
                diags_.error("E1001",
                             "expected 'func', 'const', 'var', 'record', 'union', or ':' after 'extern', found " +
                                 describeToken(peek()),
                             peek().span);
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (matchIdent("packed")) {
            if (match(TokenKind::KwRecord)) {
                if (auto rec = parseRecordDecl(isPub, false, false, true, startSpan,
                                               program.onBlocks)) {
                    program.records.push_back(std::move(*rec));
                } else {
                    synchronizeTopLevel();
                }
            } else if (match(TokenKind::KwUnion)) {
                if (auto rec = parseRecordDecl(isPub, false, true, true, startSpan,
                                               program.onBlocks)) {
                    program.records.push_back(std::move(*rec));
                } else {
                    synchronizeTopLevel();
                }
            } else {
                diags_.error("E1040", "expected 'record' or 'union' after 'packed'", peek().span);
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwRecord)) {
            if (auto rec = parseRecordDecl(isPub, false, false, false, startSpan,
                                           program.onBlocks)) {
                program.records.push_back(std::move(*rec));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwUnion)) {
            if (auto rec = parseRecordDecl(isPub, false, true, false, startSpan,
                                           program.onBlocks)) {
                program.records.push_back(std::move(*rec));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwChoice)) {
            if (auto ch = parseChoiceDecl(isPub, startSpan, program.onBlocks)) {
                program.choices.push_back(std::move(*ch));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwTrait)) {
            if (auto tr = parseTraitDecl(isPub, startSpan)) {
                program.traits.push_back(std::move(*tr));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (match(TokenKind::KwFunc)) {
            if (auto fn = parseFnDecl(false, isPub, false, false, CallingConv::Stag, startSpan)) {
                fn->hints = std::move(topHints);
                program.functions.push_back(std::move(*fn));
            } else {
                synchronizeTopLevel();
            }
            skipLineSeparators();
            continue;
        }

        if (!topHints.empty()) {
            diags_.error("E6002",
                         "optimization hint '@" + topHints.front().name +
                             "' at top level must precede a 'func' declaration",
                         topHints.front().span);
            skipLineSeparators();
            continue;
        }

        diags_.error("E1001",
                     "expected top-level declaration ('func', 'record', 'choice', 'trait', 'attach', 'const', 'static', 'extern', 'use', or 'test'), found " +
                         describeToken(peek()),
                     peek().span);
        advance();
        synchronizeTopLevel();
        skipLineSeparators();
    }

    program.usesFString = usesFString_;
    return program;
}

std::optional<ast::ImportDecl> Parser::parseImportDecl(Span startSpan) {
    ast::ImportDecl decl;
    if (check(TokenKind::Ident) && peek().text == "c" &&
        (peek(1).kind == TokenKind::StringLiteral || peek(1).kind == TokenKind::Lt)) {
        (void)advance(); // consume contextual `c`
        decl.isCImport = true;
        if (match(TokenKind::StringLiteral)) {
            decl.cIsSystemHeader = false;
            decl.cHeaderPath = previous().text;
        } else {
            (void)advance(); // consume `<`
            decl.cIsSystemHeader = true;
            std::string header;
            while (!isAtEnd() && !check(TokenKind::Gt) && !check(TokenKind::Newline) &&
                   !check(TokenKind::Semicolon)) {
                const Token t = advance();
                header += t.text;
            }
            if (!expect(TokenKind::Gt, "E1077",
                        "expected '>' to close C system header path in 'use c <...>'")) {
                return std::nullopt;
            }
            if (header.empty()) {
                diags_.error("E1077", "empty C system header path in 'use c <>'",
                             previous().span);
                return std::nullopt;
            }
            decl.cHeaderPath = std::move(header);
        }
    } else {
        if (!check(TokenKind::Ident)) {
            diags_.error("E1070", "expected module path after 'use'", peek().span);
            return std::nullopt;
        }
        decl.path.push_back(advance().text);

        while (match(TokenKind::Dot)) {
            if (!check(TokenKind::Ident)) {
                diags_.error("E1071", "expected module path segment after '.'", peek().span);
                return std::nullopt;
            }
            decl.path.push_back(advance().text);
        }

        if (isAdjacentColonColon()) {
            reportLegacySyntax(Span::merge(peek().span, peek(1).span), "::",
                               "'.' and '(Item1, Item2)' in 'use'");
            return std::nullopt;
        }
    }

    if (match(TokenKind::LParen)) {
        GroupingGuard gg(*this);
        while (!isAtEnd() && !check(TokenKind::RParen)) {
            if (!check(TokenKind::Ident)) {
                diags_.error("E1072", "expected symbol name in 'use' import list", peek().span);
                return std::nullopt;
            }
            const Token itemTok = advance();
            decl.items.push_back(ast::ImportItem{itemTok.text, itemTok.span});
            if (!match(TokenKind::Comma)) {
                break;
            }
        }
        if (!expect(TokenKind::RParen, "E1073", "expected ')' to close 'use' import list")) {
            return std::nullopt;
        }
        if (decl.items.empty()) {
            diags_.error("E1074", "empty import list '()' in 'use'", previous().span);
            return std::nullopt;
        }
    } else if (match(TokenKind::KwAs)) {
        if (!check(TokenKind::Ident)) {
            diags_.error("E1075", "expected alias identifier after 'as'", peek().span);
            return std::nullopt;
        }
        const Token aliasTok = advance();
        decl.alias = aliasTok.text;
        decl.aliasSpan = aliasTok.span;
    }

    decl.span = Span::merge(startSpan, previous().span);
    decl.hasSemicolon = consumeLineEnd("E1076", "expected newline after 'use' declaration");
    return decl;
}

std::optional<ast::ConstDecl> Parser::parseConstDecl(bool isPub, Span startSpan) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1080", "expected constant name after 'const'", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    if (!expect(TokenKind::Colon, "E1081", "expected ':' and type annotation on 'const' declaration")) {
        return std::nullopt;
    }
    auto type = parseType();
    if (!type) return std::nullopt;
    if (!expect(TokenKind::Eq, "E1082", "expected '=' in 'const' declaration")) {
        return std::nullopt;
    }
    auto val = parseExpr();
    if (!val) return std::nullopt;
    ast::ConstDecl decl;
    decl.isPub = isPub;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;
    decl.type = std::move(type);
    decl.value = std::move(val);
    decl.span = Span::merge(startSpan, previous().span);
    decl.hasSemicolon = consumeLineEnd("E1083", "expected newline after 'const' declaration");
    return decl;
}

std::optional<ast::StaticDecl> Parser::parseStaticDecl(bool isPub, bool isMutable, Span startSpan) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1084", "expected global name after 'static'", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    if (!expect(TokenKind::Colon, "E1085", "expected ':' and type annotation on 'static' declaration")) {
        return std::nullopt;
    }
    auto type = parseType();
    if (!type) return std::nullopt;
    if (!expect(TokenKind::Eq, "E1086", "expected '=' in 'static' declaration")) {
        return std::nullopt;
    }
    auto val = parseExpr();
    if (!val) return std::nullopt;
    ast::StaticDecl decl;
    decl.isPub = isPub;
    decl.isMutable = isMutable;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;
    decl.type = std::move(type);
    decl.value = std::move(val);
    decl.span = Span::merge(startSpan, previous().span);
    decl.hasSemicolon = consumeLineEnd("E1087", "expected newline after 'static' declaration");
    return decl;
}

std::optional<ast::ExternGlobalDecl> Parser::parseExternGlobalDecl(bool isPub, bool isMutable,
                                                                   Span startSpan) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1088", "expected global name in 'extern' declaration", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    if (!expect(TokenKind::Colon, "E1089", "expected ':' and type annotation on 'extern' global")) {
        return std::nullopt;
    }
    auto type = parseType();
    if (!type) return std::nullopt;
    ast::ExternGlobalDecl decl;
    decl.isPub = isPub;
    decl.isMutable = isMutable;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;
    decl.type = std::move(type);
    decl.span = Span::merge(startSpan, previous().span);
    decl.hasSemicolon = consumeLineEnd("E1089", "expected newline after 'extern' global declaration");
    return decl;
}

std::optional<ast::RecordDecl> Parser::parseRecordDecl(bool isPub, bool isExtern, bool isUnion,
                                                       bool isPacked, Span startSpan,
                                                       std::vector<ast::OnDecl> &inlineMethodsOut) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1040", isUnion ? "expected union name" : "expected record name",
                     peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    ast::RecordDecl decl;
    decl.isPub = isPub;
    decl.isExtern = isExtern;
    decl.isUnion = isUnion;
    decl.isPacked = isPacked;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;

    if (!parseTypeParamList(decl.typeParams)) {
        return std::nullopt;
    }

    const bool isBraceRecord = match(TokenKind::LBrace);
    bool isFlatEndRecord = false;
    if (isBraceRecord) {
        decl.blockStyle = ast::BlockStyle::Braces;
    } else if (!match(TokenKind::Colon)) {
        // Opaque extern record or empty marker record: no `:` or `{` before newline/EOF.
        if (isExtern && !isUnion) {
            decl.isOpaque = true;
        }
        decl.span = Span::merge(startSpan, previous().span);
        consumeLineEnd("E1041", "expected ':', '{', or newline after record header");
        return decl;
    } else {
        if (!expect(TokenKind::Newline, "E1041", "expected newline after ':' in record declaration")) {
            return std::nullopt;
        }
        skipNewlines();
        if (check(TokenKind::Indent)) {
            advance();
            warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
        } else {
            isFlatEndRecord = true;
            decl.blockStyle = ast::BlockStyle::End;
            warnNonBraceBlock(startSpan, ast::BlockStyle::End);
        }
    }

    std::optional<BraceBlockGuard> bg;
    if (isBraceRecord) {
        bg.emplace(*this);
    }
    auto atRecordEnd = [&]() -> bool {
        if (isAtEnd()) return true;
        if (isBraceRecord) return check(TokenKind::RBrace);
        if (isFlatEndRecord) {
            return checkContextualEnd() || check(TokenKind::Dedent) || check(TokenKind::RBrace);
        }
        return check(TokenKind::Dedent);
    };

    std::vector<ast::FnDecl> inlineMethods;
    while (!atRecordEnd()) {
        skipLineSeparators();
        if (atRecordEnd()) break;
        if (match(TokenKind::KwPass)) {
            consumeLineEnd("E1041", "expected newline after 'pass'");
            continue;
        }

        // Inline method: `[pub] [const] func ...`
        std::vector<ast::HintAttr> mHints;
        if (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
            (void)parseHints(mHints);
        }
        const bool isMethodStart =
            !mHints.empty() ||
            check(TokenKind::KwFunc) ||
            (check(TokenKind::KwConst) && peek(1).kind == TokenKind::KwFunc) ||
            (check(TokenKind::KwPub) &&
             (peek(1).kind == TokenKind::KwFunc ||
              (peek(1).kind == TokenKind::KwConst && peek(2).kind == TokenKind::KwFunc)));
        if (isMethodStart) {
            const Span mStart = mHints.empty() ? peek().span : mHints.front().span;
            const bool mPub = match(TokenKind::KwPub);
            const bool mConst = match(TokenKind::KwConst);
            if (!expect(TokenKind::KwFunc, "E6002",
                        "expected 'func' after method optimization hint")) {
                synchronizeLine();
                skipLineSeparators();
                continue;
            }
            if (auto fn = parseFnDecl(false, mPub, true, mConst, CallingConv::Stag, mStart)) {
                fn->hints = std::move(mHints);
                inlineMethods.push_back(std::move(*fn));
            } else {
                synchronizeLine();
            }
            skipLineSeparators();
            continue;
        }

        if (checkIdent("fn") || (check(TokenKind::KwPub) && peek(1).kind == TokenKind::Ident &&
                                 peek(1).text == "fn")) {
            reportLegacySyntax(peek().span, "fn", "'func'");
            synchronizeLine();
            continue;
        }

        // Field declaration: `name: Type`
        if (!check(TokenKind::Ident)) {
            diags_.error("E1042",
                         "expected field name or method declaration inside record, found " +
                             describeToken(peek()),
                         peek().span);
            synchronizeLine();
            continue;
        }
        const Token fieldTok = advance();
        if (!expect(TokenKind::Colon, "E1043", "expected ':' after field name")) {
            synchronizeLine();
            continue;
        }
        auto fieldType = parseType();
        if (!fieldType) {
            synchronizeLine();
            continue;
        }
        ast::RecordFieldDecl field;
        field.name = fieldTok.text;
        field.nameSpan = fieldTok.span;
        field.type = std::move(fieldType);
        field.span = Span::merge(fieldTok.span, previous().span);
        decl.fields.push_back(std::move(field));
        const bool hadComma = match(TokenKind::Comma);
        if (!hadComma || !isBraceRecord) {
            consumeLineEnd("E1044", "expected newline after record field");
        }
    }
    if (isBraceRecord) {
        bg.reset();
        if (!expect(TokenKind::RBrace, "E1044", "expected '}' to close record declaration")) {
            return std::nullopt;
        }
    } else if (isFlatEndRecord) {
        if (checkContextualEnd()) {
            advance();
        } else {
            diags_.error("E1044", "expected 'end' to close record declaration", peek().span);
            return std::nullopt;
        }
    } else {
        match(TokenKind::Dedent);
        if (checkContextualEnd()) {
            advance();
            decl.blockStyle = ast::BlockStyle::End;
        }
    }
    decl.span = Span::merge(startSpan, previous().span);

    if (!inlineMethods.empty()) {
        ast::OnDecl inlineOn;
        inlineOn.targetType = decl.name;
        inlineOn.targetTypeSpan = decl.nameSpan;
        inlineOn.typeParams = decl.typeParams;
        inlineOn.methods = std::move(inlineMethods);
        inlineOn.wasInline = true;
        inlineOn.blockStyle = decl.blockStyle;
        inlineOn.span = decl.span;
        inlineMethodsOut.push_back(std::move(inlineOn));
    }
    return decl;
}

std::optional<ast::ChoiceDecl> Parser::parseChoiceDecl(bool isPub, Span startSpan,
                                                       std::vector<ast::OnDecl> &inlineMethodsOut) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1060", "expected choice name after 'choice'", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    ast::ChoiceDecl decl;
    decl.isPub = isPub;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;

    if (!parseTypeParamList(decl.typeParams)) {
        return std::nullopt;
    }

    const bool isBraceChoice = match(TokenKind::LBrace);
    bool isFlatEndChoice = false;
    if (isBraceChoice) {
        decl.blockStyle = ast::BlockStyle::Braces;
    } else {
        if (!expect(TokenKind::Colon, "E1061", "expected ':' or '{' after choice header")) {
            return std::nullopt;
        }
        if (!expect(TokenKind::Newline, "E1061", "expected newline after ':' in choice declaration")) {
            return std::nullopt;
        }
        skipNewlines();
        if (check(TokenKind::Indent)) {
            advance();
            warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
        } else {
            isFlatEndChoice = true;
            decl.blockStyle = ast::BlockStyle::End;
            warnNonBraceBlock(startSpan, ast::BlockStyle::End);
        }
    }

    std::optional<BraceBlockGuard> bg;
    if (isBraceChoice) {
        bg.emplace(*this);
    }
    auto atChoiceEnd = [&]() -> bool {
        if (isAtEnd()) return true;
        if (isBraceChoice) return check(TokenKind::RBrace);
        if (isFlatEndChoice) {
            return checkContextualEnd() || check(TokenKind::Dedent) || check(TokenKind::RBrace);
        }
        return check(TokenKind::Dedent);
    };

    std::vector<ast::FnDecl> inlineMethods;
    while (!atChoiceEnd()) {
        skipLineSeparators();
        if (atChoiceEnd()) break;
        if (match(TokenKind::KwPass)) {
            consumeLineEnd("E1063", "expected newline after 'pass'");
            continue;
        }

        // Inline method: `[pub] [const] func ...`
        std::vector<ast::HintAttr> mHints;
        if (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
            (void)parseHints(mHints);
        }
        const bool isMethodStart =
            !mHints.empty() ||
            check(TokenKind::KwFunc) ||
            (check(TokenKind::KwConst) && peek(1).kind == TokenKind::KwFunc) ||
            (check(TokenKind::KwPub) &&
             (peek(1).kind == TokenKind::KwFunc ||
              (peek(1).kind == TokenKind::KwConst && peek(2).kind == TokenKind::KwFunc)));
        if (isMethodStart) {
            const Span mStart = mHints.empty() ? peek().span : mHints.front().span;
            const bool mPub = match(TokenKind::KwPub);
            const bool mConst = match(TokenKind::KwConst);
            if (!expect(TokenKind::KwFunc, "E6002",
                        "expected 'func' after method optimization hint")) {
                synchronizeLine();
                skipLineSeparators();
                continue;
            }
            if (auto fn = parseFnDecl(false, mPub, true, mConst, CallingConv::Stag, mStart)) {
                fn->hints = std::move(mHints);
                inlineMethods.push_back(std::move(*fn));
            } else {
                synchronizeLine();
            }
            skipLineSeparators();
            continue;
        }

        if (!check(TokenKind::Ident)) {
            diags_.error("E1062",
                         "expected choice variant or method declaration, found " +
                             describeToken(peek()),
                         peek().span);
            synchronizeLine();
            continue;
        }
        const Token varTok = advance();
        ast::ChoiceVariantDecl v;
        v.name = varTok.text;
        v.nameSpan = varTok.span;
        v.kind = VariantKind::Unit;

        if (match(TokenKind::LParen)) {
            GroupingGuard gg(*this);
            v.kind = VariantKind::Tuple;
            v.tuplePayloadType = parseType();
            if (!v.tuplePayloadType) {
                synchronizeLine();
                continue;
            }
            if (!expect(TokenKind::RParen, "E1063", "expected ')' after tuple variant payload")) {
                synchronizeLine();
                continue;
            }
        } else if (match(TokenKind::LBrace)) {
            GroupingGuard gg(*this);
            v.kind = VariantKind::Record;
            while (!isAtEnd() && !check(TokenKind::RBrace)) {
                if (!check(TokenKind::Ident)) {
                    diags_.error("E1042", "expected field name in record variant", peek().span);
                    return std::nullopt;
                }
                const Token fTok = advance();
                if (!expect(TokenKind::Colon, "E1043", "expected ':' after variant field name")) {
                    return std::nullopt;
                }
                auto fTy = parseType();
                if (!fTy) return std::nullopt;
                v.fields.push_back(ast::RecordFieldDecl{
                    fTok.text, fTok.span, std::move(fTy), Span::merge(fTok.span, previous().span)});
                if (!match(TokenKind::Comma)) {
                    break;
                }
            }
            if (!expect(TokenKind::RBrace, "E1063", "expected '}' to close record variant fields")) {
                return std::nullopt;
            }
        }

        v.span = Span::merge(varTok.span, previous().span);
        decl.variants.push_back(std::move(v));
        const bool hadComma = match(TokenKind::Comma);
        if (!hadComma || !isBraceChoice) {
            consumeLineEnd("E1063", "expected newline after choice variant");
        }
    }
    if (isBraceChoice) {
        bg.reset();
        if (!expect(TokenKind::RBrace, "E1063", "expected '}' to close choice declaration")) {
            return std::nullopt;
        }
    } else if (isFlatEndChoice) {
        if (checkContextualEnd()) {
            advance();
        } else {
            diags_.error("E1063", "expected 'end' to close choice declaration", peek().span);
            return std::nullopt;
        }
    } else {
        match(TokenKind::Dedent);
        if (checkContextualEnd()) {
            advance();
            decl.blockStyle = ast::BlockStyle::End;
        }
    }
    decl.span = Span::merge(startSpan, previous().span);

    if (!inlineMethods.empty()) {
        ast::OnDecl inlineOn;
        inlineOn.targetType = decl.name;
        inlineOn.targetTypeSpan = decl.nameSpan;
        inlineOn.typeParams = decl.typeParams;
        inlineOn.methods = std::move(inlineMethods);
        inlineOn.wasInline = true;
        inlineOn.blockStyle = decl.blockStyle;
        inlineOn.span = decl.span;
        inlineMethodsOut.push_back(std::move(inlineOn));
    }
    return decl;
}

std::optional<ast::TraitDecl> Parser::parseTraitDecl(bool isPub, Span startSpan) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1066", "expected trait name after 'trait'", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    ast::TraitDecl decl;
    decl.isPub = isPub;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;

    // Disambiguate `trait Name:`, `trait Name { ... }`,
    // `trait Name : Super1 + Super2:` / `trait Name : Super1 + Super2 { ... }`,
    // and `trait Marker` (empty marker trait).
    bool hasBody = false;
    bool isBraceTrait = false;
    if (match(TokenKind::LBrace)) {
        hasBody = true;
        isBraceTrait = true;
        decl.blockStyle = ast::BlockStyle::Braces;
    } else if (match(TokenKind::Colon)) {
        if (check(TokenKind::Newline) || isAtEnd()) {
            hasBody = true;
        } else {
            // Supertrait list!
            while (true) {
                auto tr = parseTraitRef();
                if (!tr) return std::nullopt;
                decl.supertraits.push_back(std::move(*tr));
                if (!match(TokenKind::Plus)) break;
            }
            if (match(TokenKind::LBrace)) {
                hasBody = true;
                isBraceTrait = true;
                decl.blockStyle = ast::BlockStyle::Braces;
            } else if (match(TokenKind::Colon)) {
                hasBody = true;
            }
        }
    }

    if (!hasBody) {
        decl.span = Span::merge(startSpan, previous().span);
        consumeLineEnd("E1067", "expected ':', '{', or newline after trait header");
        return decl;
    }

    bool isFlatEndTrait = false;
    if (!isBraceTrait) {
        if (!expect(TokenKind::Newline, "E1067", "expected newline after ':' in trait declaration")) {
            return std::nullopt;
        }
        skipNewlines();
        if (check(TokenKind::Indent)) {
            advance();
            warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
        } else {
            isFlatEndTrait = true;
            decl.blockStyle = ast::BlockStyle::End;
            warnNonBraceBlock(startSpan, ast::BlockStyle::End);
        }
    }

    std::optional<BraceBlockGuard> bg;
    if (isBraceTrait) {
        bg.emplace(*this);
    }
    auto atTraitEnd = [&]() -> bool {
        if (isAtEnd()) return true;
        if (isBraceTrait) return check(TokenKind::RBrace);
        if (isFlatEndTrait) {
            return checkContextualEnd() || check(TokenKind::Dedent) || check(TokenKind::RBrace);
        }
        return check(TokenKind::Dedent);
    };

    while (!atTraitEnd()) {
        skipLineSeparators();
        if (atTraitEnd()) break;
        if (match(TokenKind::KwPass)) {
            consumeLineEnd("E1067", "expected newline after 'pass'");
            continue;
        }
        if (matchIdent("type")) {
            const Span tStart = previous().span;
            if (!check(TokenKind::Ident)) {
                diags_.error("E1068", "expected associated type name after 'type'", peek().span);
                synchronizeLine();
                continue;
            }
            const Token atName = advance();
            ast::AssocTypeDecl at;
            at.name = atName.text;
            at.nameSpan = atName.span;
            if (match(TokenKind::Eq)) {
                at.defaultType = parseType();
                if (!at.defaultType) {
                    synchronizeLine();
                    continue;
                }
            }
            at.span = Span::merge(tStart, previous().span);
            decl.assocTypes.push_back(std::move(at));
            consumeLineEnd("E1068", "expected newline after associated type declaration");
            continue;
        }

        const Span mStart = peek().span;
        const bool mPub = match(TokenKind::KwPub);
        const bool mConst = match(TokenKind::KwConst);
        if (match(TokenKind::KwFunc)) {
            if (auto fn = parseFnDecl(false, mPub, true, mConst, CallingConv::Stag, mStart, true)) {
                decl.methods.push_back(std::move(*fn));
            } else {
                synchronizeLine();
            }
        } else if (checkIdent("fn")) {
            reportLegacySyntax(advance().span, "fn", "'func'");
            synchronizeLine();
        } else {
            diags_.error("E1069",
                         "expected 'func' or 'type' inside trait body, found " +
                             describeToken(peek()),
                         peek().span);
            synchronizeLine();
        }
        skipLineSeparators();
    }
    if (isBraceTrait) {
        bg.reset();
        if (!expect(TokenKind::RBrace, "E1067", "expected '}' to close trait declaration")) {
            return std::nullopt;
        }
    } else if (isFlatEndTrait) {
        if (checkContextualEnd()) {
            advance();
        } else {
            diags_.error("E1067", "expected 'end' to close trait declaration", peek().span);
            return std::nullopt;
        }
    } else {
        match(TokenKind::Dedent);
        if (checkContextualEnd()) {
            advance();
            decl.blockStyle = ast::BlockStyle::End;
        }
    }
    decl.span = Span::merge(startSpan, previous().span);
    return decl;
}

std::optional<ast::OnDecl> Parser::parseAttachDecl(Span startSpan) {
    ast::OnDecl decl;
    if (!parseTypeParamList(decl.typeParams)) {
        return std::nullopt;
    }

    // Target type may be an Ident or a primitive type keyword (e.g. `attach i64 : Show:`)
    if (check(TokenKind::Ident) || isTypeKeyword(peek().kind)) {
        const Token tTok = advance();
        decl.targetType = tTok.text;
        decl.targetTypeSpan = tTok.span;
    } else {
        diags_.error("E1045", "expected target type name after 'attach'", peek().span);
        return std::nullopt;
    }

    // Optional type args on target type (e.g. `attach[T] List[T]:` or `attach[T] List[T] : Eq:`)
    if (check(TokenKind::LBracket)) {
        std::vector<ast::GenericParam> targetParams;
        if (!parseTypeParamList(targetParams)) {
            return std::nullopt;
        }
        if (decl.typeParams.empty()) {
            decl.typeParams = std::move(targetParams);
        }
    }

    bool isBraceAttach = false;
    bool isFlatEndAttach = false;
    if (match(TokenKind::LBrace)) {
        isBraceAttach = true;
        decl.blockStyle = ast::BlockStyle::Braces;
    } else {
        // Disambiguate `attach Type:` vs `attach Type : Trait:` / `attach Type : Trait { ... }`
        if (!expect(TokenKind::Colon, "E1046", "expected ':' or '{' after target type in 'attach'")) {
            return std::nullopt;
        }
        if (!check(TokenKind::Newline) && !isAtEnd()) {
            auto tr = parseTraitRef();
            if (!tr) return std::nullopt;
            decl.forTrait = std::move(*tr);
            if (match(TokenKind::LBrace)) {
                isBraceAttach = true;
                decl.blockStyle = ast::BlockStyle::Braces;
            } else if (!expect(TokenKind::Colon, "E1046",
                               "expected ':' or '{' after trait name in 'attach'")) {
                return std::nullopt;
            }
        }
    }

    if (!isBraceAttach) {
        if (!expect(TokenKind::Newline, "E1046", "expected newline after ':' in 'attach'")) {
            return std::nullopt;
        }
        skipNewlines();
        if (check(TokenKind::Indent)) {
            advance();
            warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
        } else {
            isFlatEndAttach = true;
            decl.blockStyle = ast::BlockStyle::End;
            warnNonBraceBlock(startSpan, ast::BlockStyle::End);
        }
    }

    std::optional<BraceBlockGuard> bg;
    if (isBraceAttach) {
        bg.emplace(*this);
    }
    auto atAttachEnd = [&]() -> bool {
        if (isAtEnd()) return true;
        if (isBraceAttach) return check(TokenKind::RBrace);
        if (isFlatEndAttach) {
            return checkContextualEnd() || check(TokenKind::Dedent) || check(TokenKind::RBrace);
        }
        return check(TokenKind::Dedent);
    };

    while (!atAttachEnd()) {
        skipLineSeparators();
        if (atAttachEnd()) break;
        if (match(TokenKind::KwPass)) {
            consumeLineEnd("E1047", "expected newline after 'pass'");
            continue;
        }
        if (matchIdent("type")) {
            const Span tStart = previous().span;
            if (!check(TokenKind::Ident)) {
                diags_.error("E1068", "expected associated type name after 'type'", peek().span);
                synchronizeLine();
                continue;
            }
            const Token atName = advance();
            if (!expect(TokenKind::Eq, "E1068", "expected '=' in associated type binding")) {
                synchronizeLine();
                continue;
            }
            auto ty = parseType();
            if (!ty) {
                synchronizeLine();
                continue;
            }
            ast::AssocTypeDecl at;
            at.name = atName.text;
            at.nameSpan = atName.span;
            at.defaultType = std::move(ty);
            at.span = Span::merge(tStart, previous().span);
            decl.assocTypes.push_back(std::move(at));
            consumeLineEnd("E1068", "expected newline after associated type binding");
            continue;
        }

        std::vector<ast::HintAttr> mHints;
        if (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
            (void)parseHints(mHints);
        }
        const Span mStart = mHints.empty() ? peek().span : mHints.front().span;
        const bool mPub = match(TokenKind::KwPub);
        const bool mConst = match(TokenKind::KwConst);
        if (match(TokenKind::KwFunc)) {
            if (auto fn = parseFnDecl(false, mPub, true, mConst, CallingConv::Stag, mStart)) {
                fn->hints = std::move(mHints);
                decl.methods.push_back(std::move(*fn));
            } else {
                synchronizeLine();
            }
        } else if (checkIdent("fn")) {
            reportLegacySyntax(advance().span, "fn", "'func'");
            synchronizeLine();
        } else {
            diags_.error("E1047",
                         "expected 'func' or 'type' inside 'attach' block, found " +
                             describeToken(peek()),
                         peek().span);
            synchronizeLine();
        }
        skipLineSeparators();
    }
    if (isBraceAttach) {
        bg.reset();
        if (!expect(TokenKind::RBrace, "E1046", "expected '}' to close 'attach' block")) {
            return std::nullopt;
        }
    } else if (isFlatEndAttach) {
        if (checkContextualEnd()) {
            advance();
        } else {
            diags_.error("E1046", "expected 'end' to close 'attach' block", peek().span);
            return std::nullopt;
        }
    } else {
        match(TokenKind::Dedent);
        if (checkContextualEnd()) {
            advance();
            decl.blockStyle = ast::BlockStyle::End;
        }
    }
    decl.span = Span::merge(startSpan, previous().span);
    return decl;
}

std::optional<ast::TestDecl> Parser::parseTestDecl(Span startSpan) {
    if (!check(TokenKind::StringLiteral)) {
        diags_.error("E1092", "expected string literal name after 'test'", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();
    if (nameTok.text.empty()) {
        diags_.error("E1092", "test name cannot be empty", nameTok.span);
        return std::nullopt;
    }
    auto body = parseSuiteBlock(startSpan, "test declaration");
    if (!body) return std::nullopt;
    ast::TestDecl decl;
    decl.name = nameTok.text;
    decl.nameSpan = nameTok.span;
    decl.span = Span::merge(startSpan, body->span);
    decl.body = std::move(body);
    return decl;
}

std::optional<ast::FnDecl> Parser::parseFnDecl(bool isExtern, bool isPub, bool allowSelf,
                                               bool isConst, CallingConv callingConv,
                                               Span startSpan, bool allowBodyless) {
    if (!check(TokenKind::Ident)) {
        diags_.error("E1003", "expected function name after 'func'", peek().span);
        return std::nullopt;
    }
    const Token nameTok = advance();

    ast::FnDecl fn;
    fn.isExtern = isExtern;
    fn.isPub = isPub;
    fn.isConst = isConst;
    fn.callingConv = callingConv;
    fn.name = nameTok.text;
    fn.nameSpan = nameTok.span;

    if (!parseTypeParamList(fn.typeParams)) {
        return std::nullopt;
    }

    if (!expect(TokenKind::LParen, "E1004", "expected '(' after function name")) {
        return std::nullopt;
    }

    {
        GroupingGuard gg(*this);
        bool firstParam = true;
        while (!isAtEnd() && !check(TokenKind::RParen)) {
            if (isExtern && match(TokenKind::Ellipsis)) {
                fn.isVariadic = true;
                break;
            }
            // Method receiver forms: `in self`, `mut self`, `self`, `var self`
            if (firstParam && allowSelf) {
                if (check(TokenKind::KwIn) && peek(1).kind == TokenKind::KwSelf) {
                    const Span s0 = advance().span;
                    const Span s1 = advance().span;
                    fn.selfKind = ast::SelfKind::Ref;
                    fn.selfSpan = Span::merge(s0, s1);
                    firstParam = false;
                    if (!match(TokenKind::Comma)) break;
                    continue;
                }
                if (check(TokenKind::KwMut) && peek(1).kind == TokenKind::KwSelf) {
                    const Span s0 = advance().span;
                    const Span s1 = advance().span;
                    fn.selfKind = ast::SelfKind::MutRef;
                    fn.selfSpan = Span::merge(s0, s1);
                    firstParam = false;
                    if (!match(TokenKind::Comma)) break;
                    continue;
                }
                if (check(TokenKind::KwVar) && peek(1).kind == TokenKind::KwSelf) {
                    const Span s0 = advance().span;
                    const Span s1 = advance().span;
                    fn.selfKind = ast::SelfKind::MutValue;
                    fn.selfSpan = Span::merge(s0, s1);
                    firstParam = false;
                    if (!match(TokenKind::Comma)) break;
                    continue;
                }
                if (check(TokenKind::KwSelf)) {
                    fn.selfKind = ast::SelfKind::Value;
                    fn.selfSpan = advance().span;
                    firstParam = false;
                    if (!match(TokenKind::Comma)) break;
                    continue;
                }
                if (check(TokenKind::Amp) && peek(1).kind == TokenKind::KwSelf) {
                    reportLegacySyntax(peek().span, "&self", "'in self' or 'mut self'");
                    return std::nullopt;
                }
            }
            firstParam = false;

            const Span pStart = peek().span;
            bool pNoAlias = false;
            Span pNoAliasSpan{};
            while (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
                const Token lbl = advance();
                if (lbl.text == "noalias" || lbl.text == "restrict") {
                    pNoAlias = true;
                    pNoAliasSpan = lbl.span;
                } else {
                    diags_.error("E6002",
                                 "unknown parameter attribute '@" + lbl.text + "'", lbl.span, {},
                                 {"supported parameter attributes are '@noalias' and '@restrict'"});
                }
            }
            // Optional `in` borrow qualifier (e.g., `in z: zone`)
            (void)match(TokenKind::KwIn);
            const bool pMut = match(TokenKind::KwVar);
            if (!check(TokenKind::Ident)) {
                diags_.error("E1005", "expected parameter name", peek().span);
                return std::nullopt;
            }
            const Token pName = advance();
            if (!expect(TokenKind::Colon, "E1006", "expected ':' after parameter name")) {
                return std::nullopt;
            }
            auto pType = parseType();
            if (!pType) return std::nullopt;
            ast::ExprPtr defaultVal;
            if (match(TokenKind::Eq)) {
                defaultVal = parseExpr();
                if (!defaultVal) return std::nullopt;
            }
            fn.params.push_back(ast::Param{pMut, pName.text, pName.span, std::move(pType),
                                           std::move(defaultVal),
                                           Span::merge(pStart, previous().span), pNoAlias,
                                           pNoAliasSpan});
            if (!match(TokenKind::Comma)) {
                break;
            }
        }
    }

    if (!expect(TokenKind::RParen, "E1007", "expected ')' after parameter list")) {
        return std::nullopt;
    }

    if (match(TokenKind::Arrow)) {
        fn.returnType = parseType();
        if (!fn.returnType) return std::nullopt;
    }

    if ((isExtern || allowBodyless) &&
        (check(TokenKind::Newline) || check(TokenKind::Dedent) ||
         check(TokenKind::Semicolon) || check(TokenKind::RBrace) ||
         isBraceNewlineBreak() || checkContextualEnd() || isAtEnd())) {
        fn.span = Span::merge(startSpan, previous().span);
        fn.hasSemicolon = consumeLineEnd("E1008", "expected newline after function declaration");
        return fn;
    }

    if (isAdjacentFatArrow()) {
        reportLegacySyntax(Span::merge(peek().span, peek(1).span), "=>", "'=' or ':'");
        return std::nullopt;
    }

    if (match(TokenKind::Eq)) {
        fn.body = parseExpr();
        if (!fn.body) return std::nullopt;
        fn.span = Span::merge(startSpan, fn.body->span);
        fn.hasSemicolon = consumeLineEnd("E1008", "expected newline after function expression body");
        return fn;
    }

    auto body = parseSuiteBlock(startSpan, "function declaration");
    if (!body) return std::nullopt;
    fn.span = Span::merge(startSpan, body->span);
    auto bodyExpr = std::make_unique<ast::Expr>();
    bodyExpr->span = body->span;
    bodyExpr->node = std::move(body);
    fn.body = std::move(bodyExpr);
    return fn;
}

ast::TypeExprPtr Parser::parseType() {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = peek().span;

    // Reject legacy `^T` pointer type with migration hint
    if (check(TokenKind::Caret)) {
        reportLegacySyntax(peek().span, "^T", "'*T' (or '*mut T' for mutable pointers)");
        return nullptr;
    }

    // Pointer type: `*T` or `*mut T`
    if (match(TokenKind::Star)) {
        const bool isMut = match(TokenKind::KwMut);
        auto pointee = parseType();
        if (!pointee) return nullptr;
        auto ty = std::make_unique<ast::TypeExpr>();
        ty->span = Span::merge(startSpan, pointee->span);
        ty->node = ast::PtrTypeExpr{isMut, std::move(pointee)};
        return ty;
    }

    // Slice (`[]T` / `[]mut T`) or fixed array (`[N]T`)
    if (match(TokenKind::LBracket)) {
        GroupingGuard gg(*this);
        if (match(TokenKind::RBracket)) {
            const bool isMut = match(TokenKind::KwMut);
            auto elem = parseType();
            if (!elem) return nullptr;
            auto ty = std::make_unique<ast::TypeExpr>();
            ty->span = Span::merge(startSpan, elem->span);
            ty->node = ast::SliceTypeExpr{isMut, std::move(elem)};
            return ty;
        }
        auto lenExpr = parseExpr();
        if (!lenExpr) return nullptr;
        const Span lenSpan = lenExpr->span;
        if (!expect(TokenKind::RBracket, "E1022", "expected ']' in array type")) {
            return nullptr;
        }
        auto elem = parseType();
        if (!elem) return nullptr;
        auto ty = std::make_unique<ast::TypeExpr>();
        ty->span = Span::merge(startSpan, elem->span);
        ty->node = ast::ArrayTypeExpr{std::move(lenExpr), lenSpan, std::move(elem)};
        return ty;
    }

    // Function pointer type: `[extern ["abi"]] func(T1, T2, [...]) [-> Ret]`
    if (check(TokenKind::KwExtern) || check(TokenKind::KwFunc)) {
        const bool isExtern = match(TokenKind::KwExtern);
        CallingConv cc = CallingConv::Stag;
        if (isExtern) {
            bool hadExplicit = false;
            auto ccOpt = parseCallingConv(hadExplicit);
            if (!ccOpt) return nullptr;
            cc = *ccOpt;
        }
        if (checkIdent("fn")) {
            reportLegacySyntax(peek().span, "fn(...)", "'func(...)'");
            return nullptr;
        }
        if (!expect(TokenKind::KwFunc, "E1023", "expected 'func' in function pointer type")) {
            return nullptr;
        }
        if (!expect(TokenKind::LParen, "E1024", "expected '(' in function pointer type")) {
            return nullptr;
        }
        ast::FnPtrTypeExpr fnTy;
        fnTy.isExtern = isExtern;
        fnTy.callingConv = cc;
        {
            GroupingGuard gg(*this);
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                if (isExtern && match(TokenKind::Ellipsis)) {
                    fnTy.isVariadic = true;
                    break;
                }
                auto pt = parseType();
                if (!pt) return nullptr;
                fnTy.paramTypes.push_back(std::move(pt));
                if (!match(TokenKind::Comma)) break;
            }
        }
        if (!expect(TokenKind::RParen, "E1025", "expected ')' in function pointer type")) {
            return nullptr;
        }
        if (match(TokenKind::Arrow)) {
            fnTy.returnType = parseType();
            if (!fnTy.returnType) return nullptr;
        }
        auto ty = std::make_unique<ast::TypeExpr>();
        ty->span = Span::merge(startSpan, previous().span);
        ty->node = std::move(fnTy);
        return ty;
    }

    if (checkIdent("fn")) {
        reportLegacySyntax(peek().span, "fn(...)", "'func(...)'");
        return nullptr;
    }

    // Primitive type keyword (plus contextual `zone` borrow type)
    if (isTypeKeyword(peek().kind) || check(TokenKind::KwZone)) {
        const Token tok = advance();
        auto ty = std::make_unique<ast::TypeExpr>();
        ty->span = tok.span;
        ty->node = ast::NamedTypeExpr{std::nullopt, tok.text, {}};
        return ty;
    }

    // Named / module-qualified / generic type (`Point`, `mod.Point`, `List[i64]`, `mod.Map[K, V]`)
    // plus explicit SIMD vector type (`vec[N]T`)
    if (check(TokenKind::Ident)) {
        if (peek().text == "vec" && peek(1).kind == TokenKind::LBracket) {
            advance(); // 'vec'
            advance(); // '['
            ast::ExprPtr lenExpr;
            Span lenSpan;
            {
                GroupingGuard gg(*this);
                lenExpr = parseExpr();
                if (!lenExpr) return nullptr;
                lenSpan = lenExpr->span;
                if (!expect(TokenKind::RBracket, "E1022", "expected ']' in vector type")) {
                    return nullptr;
                }
            }
            auto elem = parseType();
            if (!elem) return nullptr;
            auto ty = std::make_unique<ast::TypeExpr>();
            ty->span = Span::merge(startSpan, elem->span);
            ty->node = ast::VectorTypeExpr{std::move(lenExpr), lenSpan, std::move(elem)};
            return ty;
        }
        const Token first = advance();
        ast::NamedTypeExpr named;
        if (match(TokenKind::Dot)) {
            if (!check(TokenKind::Ident)) {
                diags_.error("E1026", "expected type name after '.'", peek().span);
                return nullptr;
            }
            const Token second = advance();
            named.moduleAlias = first.text;
            named.name = second.text;
        } else if (isAdjacentColonColon()) {
            reportLegacySyntax(Span::merge(peek().span, peek(1).span), "::", "'.'");
            return nullptr;
        } else {
            named.name = first.text;
        }

        if (check(TokenKind::LBracket)) {
            if (!parseTypeArgList(named.typeArgs)) {
                return nullptr;
            }
        } else if (check(TokenKind::Lt)) {
            reportLegacySyntax(peek().span, "Type<T>", "'Type[T]' for generic arguments");
            return nullptr;
        }

        auto ty = std::make_unique<ast::TypeExpr>();
        ty->span = Span::merge(startSpan, previous().span);
        ty->node = std::move(named);
        return ty;
    }

    // Unit type `()`, grouped type `(T)`, or tuple type `(T1, T2, ...)`
    if (match(TokenKind::LParen)) {
        GroupingGuard gg(*this);
        if (match(TokenKind::RParen)) {
            auto ty = std::make_unique<ast::TypeExpr>();
            ty->span = Span::merge(startSpan, previous().span);
            ty->node = ast::NamedTypeExpr{std::nullopt, "unit", {}};
            return ty;
        }
        auto first = parseType();
        if (!first) return nullptr;
        if (match(TokenKind::Comma)) {
            std::vector<ast::TypeExprPtr> elems;
            elems.push_back(std::move(first));
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                auto elem = parseType();
                if (!elem) return nullptr;
                elems.push_back(std::move(elem));
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RParen, "E1021", "expected ')' to close tuple type")) {
                return nullptr;
            }
            if (elems.size() < 2) {
                diags_.error("E1021", "tuple type requires at least 2 element types",
                             Span::merge(startSpan, previous().span));
                return nullptr;
            }
            auto ty = std::make_unique<ast::TypeExpr>();
            ty->span = Span::merge(startSpan, previous().span);
            ty->node = ast::TupleTypeExpr{std::move(elems)};
            return ty;
        }
        if (!expect(TokenKind::RParen, "E1021", "expected ')' after parenthesized type")) {
            return nullptr;
        }
        return first;
    }

    diags_.error("E1020", "expected type, found " + describeToken(peek()), peek().span);
    return nullptr;
}

uint32_t Parser::columnOfSpanStart(uint32_t offset) const noexcept {
    if (tokens_.empty()) return 0;
    size_t idx = pos_ < tokens_.size() ? pos_ : tokens_.size() - 1;
    while (idx > 0 && tokens_[idx].span.begin > offset) {
        --idx;
    }
    while (idx > 0 && !tokens_[idx].precededByNewline &&
           tokens_[idx - 1].kind != TokenKind::Newline &&
           tokens_[idx - 1].kind != TokenKind::Indent &&
           tokens_[idx - 1].kind != TokenKind::Dedent) {
        --idx;
    }
    return tokens_[idx].column;
}

void Parser::warnNonBraceBlock(Span span, ast::BlockStyle style) {
    if (warnedNonBraceBlock_ || style == ast::BlockStyle::Braces) {
        return;
    }
    const char *kindDesc =
        (style == ast::BlockStyle::End) ? "'end'-terminated" : "indentation-based";
    if (!allowLegacyBlocks_) {
        warnedNonBraceBlock_ = true;
        diags_.error(
            "E1090",
            std::string("non-brace block syntax (") + kindDesc +
                ") is rejected by default; brace-delimited '{ ... }' is the official Stag block syntax",
            span, {},
            {"run 'stagc --fmt-experimental -i <file>' to automatically convert legacy blocks to '{ ... }'",
             "pass '--allow-legacy-blocks' to permit legacy indentation/'end' blocks "
             "(new compiler features are brace-only and not guaranteed to work with legacy blocks)"});
        return;
    }
    if (suppressLegacyBlockWarning_) {
        return;
    }
    warnedNonBraceBlock_ = true;
    diags_.warning(
        "W1001",
        std::string("non-brace block syntax (") + kindDesc +
            ") is a legacy compatibility mode; new Stag compiler features only support '{ ... }' braces",
        span, {},
        {"run 'stagc --fmt-experimental -i <file>' to convert legacy blocks to official '{ ... }' syntax",
         "indentation and 'end' block forms are frozen and carry no forward-compatibility guarantee"});
}

std::unique_ptr<ast::BlockExpr> Parser::parseSuiteBlock(Span headerSpan, const char *context,
                                                        bool consumeTrailingEnd,
                                                        bool allowInlineColon) {
    if (check(TokenKind::LBrace)) {
        return parseBraceBlock(headerSpan);
    }
    if (!expect(TokenKind::Colon, "E1011",
                (std::string("expected ':' or '{' to start ") + context).c_str())) {
        return nullptr;
    }
    if (check(TokenKind::Newline)) {
        advance();
        skipNewlines();
        if (check(TokenKind::Indent)) {
            auto blk = parseIndentedBlock(headerSpan);
            if (!blk) return nullptr;
            if (consumeTrailingEnd && checkContextualEnd()) {
                const Token endTok = advance();
                blk->span = Span::merge(headerSpan, endTok.span);
                blk->blockStyle = ast::BlockStyle::End;
                skipLineSeparators();
            }
            warnNonBraceBlock(headerSpan, blk->blockStyle);
            return blk;
        }
        auto blk = parseEndBlock(headerSpan, !consumeTrailingEnd);
        if (blk) {
            warnNonBraceBlock(headerSpan, ast::BlockStyle::End);
        }
        return blk;
    }
    if (isBraceNewlineBreak()) {
        const uint32_t headerCol = columnOfSpanStart(headerSpan.begin);
        const uint32_t bodyCol = peek().column;
        if (bodyCol > headerCol) {
            auto blk = parseBraceIndentedBlock(headerSpan, bodyCol);
            if (!blk) return nullptr;
            if (consumeTrailingEnd && checkContextualEnd()) {
                const Token endTok = advance();
                blk->span = Span::merge(headerSpan, endTok.span);
                blk->blockStyle = ast::BlockStyle::End;
                skipLineSeparators();
            }
            warnNonBraceBlock(headerSpan, blk->blockStyle);
            return blk;
        }
        auto blk = parseEndBlock(headerSpan, !consumeTrailingEnd);
        if (blk) {
            warnNonBraceBlock(headerSpan, ast::BlockStyle::End);
        }
        return blk;
    }
    auto blk = parseInlineBlock(headerSpan);
    if (!blk) return nullptr;
    if (consumeTrailingEnd && checkContextualEnd()) {
        const Token endTok = advance();
        blk->span = Span::merge(headerSpan, endTok.span);
        blk->blockStyle = ast::BlockStyle::End;
    }
    if (!allowInlineColon || blk->blockStyle == ast::BlockStyle::End) {
        warnNonBraceBlock(headerSpan, blk->blockStyle);
    }
    return blk;
}

std::unique_ptr<ast::BlockExpr> Parser::parseBraceIndentedBlock(Span startSpan, uint32_t bodyCol) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    auto block = std::make_unique<ast::BlockExpr>();
    block->blockStyle = ast::BlockStyle::Indent;
    auto atEnd = [&]() -> bool {
        if (isAtEnd() || check(TokenKind::RBrace)) return true;
        if (peek().precededByNewline && peek().column < bodyCol) return true;
        return false;
    };
    while (!atEnd()) {
        skipLineSeparators();
        if (atEnd()) break;
        const size_t before = pos_;
        parseStmtIntoBlock(*block);
        if (pos_ == before && !atEnd()) {
            advance();
        }
    }
    block->span = Span::merge(startSpan, previous().span);
    if (!block->stmts.empty()) {
        auto &last = block->stmts.back();
        if (auto *es = std::get_if<ast::ExprStmt>(&last->node)) {
            if (!es->hasSemicolon && es->expr) {
                block->tail = std::move(es->expr);
                block->stmts.pop_back();
            }
        }
    }
    return block;
}

std::unique_ptr<ast::BlockExpr> Parser::parseIndentedBlock(Span startSpan) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    if (!expect(TokenKind::Indent, "E1011", "expected indented block")) {
        return nullptr;
    }
    auto block = std::make_unique<ast::BlockExpr>();
    block->blockStyle = ast::BlockStyle::Indent;
    while (!isAtEnd() && !check(TokenKind::Dedent)) {
        skipLineSeparators();
        if (check(TokenKind::Dedent) || isAtEnd()) break;
        const size_t before = pos_;
        parseStmtIntoBlock(*block);
        if (pos_ == before && !isAtEnd() && !check(TokenKind::Dedent)) {
            advance();
        }
    }
    const Span endSpan = check(TokenKind::Dedent) ? advance().span : previous().span;
    block->span = Span::merge(startSpan, endSpan);

    // Promote last non-semicolon expression statement to block tail value.
    if (!block->stmts.empty()) {
        auto &last = block->stmts.back();
        if (auto *es = std::get_if<ast::ExprStmt>(&last->node)) {
            if (!es->hasSemicolon && es->expr) {
                block->tail = std::move(es->expr);
                block->stmts.pop_back();
            }
        }
    }
    return block;
}

std::unique_ptr<ast::BlockExpr> Parser::parseBraceBlock(Span startSpan) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    if (!expect(TokenKind::LBrace, "E1011", "expected '{' to start block")) {
        return nullptr;
    }
    auto block = std::make_unique<ast::BlockExpr>();
    block->blockStyle = ast::BlockStyle::Braces;
    {
        BraceBlockGuard bg(*this);
        while (!isAtEnd() && !check(TokenKind::RBrace)) {
            skipLineSeparators();
            if (check(TokenKind::RBrace) || isAtEnd()) break;
            const size_t before = pos_;
            parseStmtIntoBlock(*block);
            if (pos_ == before && !isAtEnd() && !check(TokenKind::RBrace)) {
                advance();
            }
        }
    }
    if (!expect(TokenKind::RBrace, "E1011", "expected '}' to close block")) {
        return nullptr;
    }
    block->span = Span::merge(startSpan, previous().span);

    // Promote last non-semicolon expression statement to block tail value.
    if (!block->stmts.empty()) {
        auto &last = block->stmts.back();
        if (auto *es = std::get_if<ast::ExprStmt>(&last->node)) {
            if (!es->hasSemicolon && es->expr) {
                block->tail = std::move(es->expr);
                block->stmts.pop_back();
            }
        }
    }
    return block;
}

std::unique_ptr<ast::BlockExpr> Parser::parseEndBlock(Span startSpan, bool stopAtElifElse) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    auto block = std::make_unique<ast::BlockExpr>();
    block->blockStyle = ast::BlockStyle::End;
    auto atEnd = [&]() -> bool {
        if (isAtEnd() || check(TokenKind::Dedent) || check(TokenKind::RBrace)) return true;
        if (checkContextualEnd()) return true;
        if (stopAtElifElse && (check(TokenKind::KwElif) || check(TokenKind::KwElse))) return true;
        return false;
    };
    while (!atEnd()) {
        skipLineSeparators();
        if (atEnd()) break;
        const size_t before = pos_;
        parseStmtIntoBlock(*block);
        if (pos_ == before && !atEnd()) {
            advance();
        }
    }
    if (!stopAtElifElse) {
        if (checkContextualEnd()) {
            const Token endTok = advance();
            block->span = Span::merge(startSpan, endTok.span);
            skipLineSeparators();
        } else {
            diags_.error("E1011", "expected indented block or 'end' to close block", peek().span);
            return nullptr;
        }
    } else {
        block->span = Span::merge(startSpan, previous().span);
    }

    if (!block->stmts.empty()) {
        auto &last = block->stmts.back();
        if (auto *es = std::get_if<ast::ExprStmt>(&last->node)) {
            if (!es->hasSemicolon && es->expr) {
                block->tail = std::move(es->expr);
                block->stmts.pop_back();
            }
        }
    }
    return block;
}

std::unique_ptr<ast::BlockExpr> Parser::parseInlineBlock(Span startSpan) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    auto block = std::make_unique<ast::BlockExpr>();
    block->blockStyle = ast::BlockStyle::Indent;
    while (!isAtEnd() && !check(TokenKind::Newline) && !check(TokenKind::Dedent) &&
           !check(TokenKind::KwElif) && !check(TokenKind::KwElse) &&
           !check(TokenKind::RParen) && !check(TokenKind::RBracket) &&
           !check(TokenKind::RBrace) && !check(TokenKind::Comma) &&
           !isBraceNewlineBreak() && !checkContextualEnd()) {
        if (match(TokenKind::Semicolon)) {
            continue;
        }
        const size_t before = pos_;
        parseStmtIntoBlock(*block);
        if (pos_ == before) break;
        // Inside an inline block `: s1; s2`, continue only when separated by `;`.
        if (previous().kind != TokenKind::Semicolon && !check(TokenKind::Semicolon)) {
            break;
        }
    }
    block->span = Span::merge(startSpan, previous().span);
    if (!block->stmts.empty()) {
        auto &last = block->stmts.back();
        if (auto *es = std::get_if<ast::ExprStmt>(&last->node)) {
            if (!es->hasSemicolon && es->expr) {
                block->tail = std::move(es->expr);
                block->stmts.pop_back();
            }
        }
    }
    return block;
}

void Parser::parseStmtIntoBlock(ast::BlockExpr &block) {
    // No-op `pass`
    if (match(TokenKind::KwPass)) {
        const Span sp = previous().span;
        const bool hadSemi = match(TokenKind::Semicolon);
        if (check(TokenKind::Newline)) advance();
        auto stmt = std::make_unique<ast::Stmt>();
        stmt->span = sp;
        stmt->node = ast::ExprStmt{makeUnitExpr(sp), hadSemi};
        block.stmts.push_back(std::move(stmt));
        return;
    }

    // Legacy syntax diagnostics inside blocks
    if (checkIdent("let") && peek(1).kind == TokenKind::Ident) {
        reportLegacySyntax(advance().span, "let", "'x := ...' (immutable) or 'var x = ...' (mutable)");
        synchronizeLine();
        return;
    }
    if (checkIdent("when")) {
        reportLegacySyntax(advance().span, "when", "'match'");
        synchronizeLine();
        return;
    }

    // Mutable binding: `var name [: Type] = expr`
    if (check(TokenKind::KwVar)) {
        if (auto st = parseVarBindingStmt()) {
            block.stmts.push_back(std::move(st));
        } else {
            synchronizeLine();
        }
        return;
    }

    // Defer statement: `defer if cond: ...` / `defer: ...` / `defer { ... }` / `defer expr`
    if (check(TokenKind::KwDefer)) {
        if (auto st = parseDeferStmt()) {
            block.stmts.push_back(std::move(st));
        } else {
            synchronizeLine();
        }
        return;
    }

    // Tuple destructuring binding: `(a, b) := expr`, `(var a, _) := expr`, `((a, b), c) := expr`
    if (looksLikeTupleDestruct()) {
        if (auto st = parseTupleDestructStmt()) {
            block.stmts.push_back(std::move(st));
        } else {
            synchronizeLine();
        }
        return;
    }

    // Immutable binding: `name := expr` or `name: Type := expr`
    if (check(TokenKind::Ident)) {
        if (peek(1).kind == TokenKind::ColonEq) {
            if (auto st = parseColonEqBindingStmt()) {
                block.stmts.push_back(std::move(st));
            } else {
                synchronizeLine();
            }
            return;
        }
        if (peek(1).kind == TokenKind::Colon && !isAdjacentColonColon(1)) {
            // Check whether this is `name: Type := expr` (scan balanced brackets/parens for `:=`).
            size_t scan = 2;
            int bDepth = 0;
            int pDepth = 0;
            bool foundColonEq = false;
            while (peek(scan).kind != TokenKind::Eof &&
                   peek(scan).kind != TokenKind::Newline &&
                   peek(scan).kind != TokenKind::Dedent &&
                   peek(scan).kind != TokenKind::Semicolon &&
                   !(braceBlockDepth_ > 0 && groupingDepth_ == 0 &&
                     peek(scan).precededByNewline)) {
                const TokenKind k = peek(scan).kind;
                if (k == TokenKind::LBracket) ++bDepth;
                else if (k == TokenKind::RBracket && bDepth > 0) --bDepth;
                else if (k == TokenKind::LParen) ++pDepth;
                else if (k == TokenKind::RParen && pDepth > 0) --pDepth;
                else if (bDepth == 0 && pDepth == 0 && k == TokenKind::ColonEq) {
                    foundColonEq = true;
                    break;
                }
                ++scan;
            }
            if (foundColonEq) {
                if (auto st = parseColonEqBindingStmt()) {
                    block.stmts.push_back(std::move(st));
                } else {
                    synchronizeLine();
                }
                return;
            }
        }
    }

    // Expression statement
    const Span startSpan = peek().span;
    auto expr = parseExpr();
    if (!expr) {
        synchronizeLine();
        return;
    }
    const bool hadSemi = match(TokenKind::Semicolon);
    if (!hadSemi && check(TokenKind::Newline)) {
        advance();
    }
    auto stmt = std::make_unique<ast::Stmt>();
    stmt->span = Span::merge(startSpan, expr->span);
    stmt->node = ast::ExprStmt{std::move(expr), hadSemi};
    block.stmts.push_back(std::move(stmt));
}

ast::StmtPtr Parser::parseVarBindingStmt() {
    const Span startSpan = advance().span; // consume `var`
    if (!check(TokenKind::Ident)) {
        diags_.error("E1012", "expected variable name after 'var'", peek().span);
        return nullptr;
    }
    const Token nameTok = advance();
    ast::TypeExprPtr typeAnn;
    if (match(TokenKind::Colon)) {
        typeAnn = parseType();
        if (!typeAnn) return nullptr;
    }
    if (!expect(TokenKind::Eq, "E1013", "expected '=' in 'var' binding")) {
        return nullptr;
    }
    auto init = parseExpr();
    if (!init) return nullptr;
    const Span endSpan = init->span;
    const bool hadSemi = match(TokenKind::Semicolon);
    if (!hadSemi && check(TokenKind::Newline)) {
        advance();
    }
    auto stmt = std::make_unique<ast::Stmt>();
    stmt->span = Span::merge(startSpan, endSpan);
    stmt->node = ast::BindingStmt{true, nameTok.text, nameTok.span, std::move(typeAnn),
                                  std::move(init), hadSemi};
    return stmt;
}

ast::StmtPtr Parser::parseColonEqBindingStmt() {
    const Token nameTok = advance();
    ast::TypeExprPtr typeAnn;
    if (match(TokenKind::Colon)) {
        typeAnn = parseType();
        if (!typeAnn) return nullptr;
    }
    if (!expect(TokenKind::ColonEq, "E1013", "expected ':=' in immutable binding")) {
        return nullptr;
    }
    auto init = parseExpr();
    if (!init) return nullptr;
    const Span endSpan = init->span;
    const bool hadSemi = match(TokenKind::Semicolon);
    if (!hadSemi && check(TokenKind::Newline)) {
        advance();
    }
    auto stmt = std::make_unique<ast::Stmt>();
    stmt->span = Span::merge(nameTok.span, endSpan);
    stmt->node = ast::BindingStmt{false, nameTok.text, nameTok.span, std::move(typeAnn),
                                  std::move(init), hadSemi};
    return stmt;
}

std::optional<ast::DestructItem> Parser::parseDestructItem() {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return std::nullopt;

    const Span startSpan = peek().span;
    if (match(TokenKind::LParen)) {
        GroupingGuard gg(*this);
        ast::DestructItem item;
        item.isNested = true;
        while (!isAtEnd() && !check(TokenKind::RParen)) {
            auto sub = parseDestructItem();
            if (!sub) return std::nullopt;
            item.nested.push_back(std::move(*sub));
            if (!match(TokenKind::Comma)) break;
        }
        if (!expect(TokenKind::RParen, "E1013", "expected ')' in nested tuple destructuring")) {
            return std::nullopt;
        }
        if (item.nested.size() < 2) {
            diags_.error("E1013", "tuple destructuring requires at least 2 bindings",
                         Span::merge(startSpan, previous().span));
            return std::nullopt;
        }
        item.span = Span::merge(startSpan, previous().span);
        return item;
    }

    const bool isMut = match(TokenKind::KwVar);
    if (!check(TokenKind::Ident)) {
        diags_.error("E1012", "expected identifier or '_' in tuple destructuring", peek().span);
        return std::nullopt;
    }
    const Token tok = advance();
    ast::DestructItem item;
    if (tok.text == "_") {
        if (isMut) {
            diags_.error("E1012", "wildcard '_' cannot be marked 'var'", tok.span);
            return std::nullopt;
        }
        item.isWildcard = true;
        item.span = tok.span;
        return item;
    }
    item.isMutable = isMut;
    item.name = tok.text;
    item.nameSpan = tok.span;
    item.span = Span::merge(startSpan, tok.span);
    return item;
}

ast::StmtPtr Parser::parseTupleDestructStmt() {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = peek().span;
    if (!expect(TokenKind::LParen, "E1012", "expected '(' to start tuple destructuring")) {
        return nullptr;
    }
    std::vector<ast::DestructItem> items;
    {
        GroupingGuard gg(*this);
        while (!isAtEnd() && !check(TokenKind::RParen)) {
            auto item = parseDestructItem();
            if (!item) return nullptr;
            items.push_back(std::move(*item));
            if (!match(TokenKind::Comma)) break;
        }
    }
    if (!expect(TokenKind::RParen, "E1013", "expected ')' after tuple destructuring bindings")) {
        return nullptr;
    }
    ast::TypeExprPtr typeAnn;
    if (match(TokenKind::Colon)) {
        typeAnn = parseType();
        if (!typeAnn) return nullptr;
    }
    if (!expect(TokenKind::ColonEq, "E1013", "expected ':=' in tuple destructuring binding")) {
        return nullptr;
    }
    auto init = parseExpr();
    if (!init) return nullptr;
    const Span endSpan = init->span;
    const bool hadSemi = match(TokenKind::Semicolon);
    if (!hadSemi && check(TokenKind::Newline)) {
        advance();
    }
    auto stmt = std::make_unique<ast::Stmt>();
    stmt->span = Span::merge(startSpan, endSpan);
    stmt->node = ast::TupleDestructStmt{std::move(items), std::move(typeAnn), std::move(init),
                                        hadSemi};
    return stmt;
}

ast::StmtPtr Parser::parseDeferStmt() {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = advance().span; // consume `defer`
    ast::ExprPtr cond;
    ast::ExprPtr body;

    if (match(TokenKind::KwIf)) {
        cond = parseExpr(false);
        if (!cond) return nullptr;
        if (match(TokenKind::KwThen)) {
            if (match(TokenKind::KwPass)) {
                body = makeUnitExpr(previous().span);
            } else {
                body = parseExpr();
                if (!body) return nullptr;
            }
        } else {
            auto blk = parseSuiteBlock(startSpan, "'defer if' statement");
            if (!blk) return nullptr;
            auto bExpr = std::make_unique<ast::Expr>();
            bExpr->span = blk->span;
            bExpr->node = std::move(blk);
            body = std::move(bExpr);
        }
    } else if (check(TokenKind::Colon) || check(TokenKind::LBrace)) {
        auto blk = parseSuiteBlock(startSpan, "'defer' block");
        if (!blk) return nullptr;
        auto bExpr = std::make_unique<ast::Expr>();
        bExpr->span = blk->span;
        bExpr->node = std::move(blk);
        body = std::move(bExpr);
    } else {
        body = parseExpr();
        if (!body) return nullptr;
    }

    const Span endSpan = body->span;
    const bool hadSemi = match(TokenKind::Semicolon);
    if (!hadSemi && check(TokenKind::Newline)) {
        advance();
    }
    auto stmt = std::make_unique<ast::Stmt>();
    stmt->span = Span::merge(startSpan, endSpan);
    stmt->node = ast::DeferStmt{std::move(cond), std::move(body), hadSemi};
    return stmt;
}

bool Parser::parseCallArgs(std::vector<ast::ExprPtr> &args,
                           std::vector<std::optional<std::string>> &argNames,
                           std::vector<Span> &argNameSpans, const char *closeErrCode,
                           const char *closeErrMsg) {
    GroupingGuard gg(*this);
    bool anyNamed = false;
    std::vector<std::optional<std::string>> tmpNames;
    std::vector<Span> tmpSpans;
    while (!isAtEnd() && !check(TokenKind::RParen)) {
        std::optional<std::string> name;
        Span nameSpan;
        if (check(TokenKind::Ident) && peek(1).kind == TokenKind::Eq) {
            const Token nTok = advance();
            advance(); // '='
            name = nTok.text;
            nameSpan = nTok.span;
            anyNamed = true;
        }
        auto arg = parseExpr();
        if (!arg) return false;
        args.push_back(std::move(arg));
        tmpNames.push_back(std::move(name));
        tmpSpans.push_back(nameSpan);
        if (!match(TokenKind::Comma)) break;
    }
    if (!expect(TokenKind::RParen, closeErrCode, closeErrMsg)) {
        return false;
    }
    if (anyNamed) {
        argNames = std::move(tmpNames);
        argNameSpans = std::move(tmpSpans);
    }
    return true;
}

ast::ExprPtr Parser::parseStandaloneExpr() {
    skipNewlines();
    auto expr = parseExpr();
    skipNewlines();
    if (expr && !isAtEnd()) {
        diags_.error("E1032", "unexpected trailing token " + describeToken(peek()) +
                                  " in expression",
                     peek().span);
    }
    return expr;
}

ast::ExprPtr Parser::parseExpr(bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    auto lhs = parsePrecedence(1, allowRecordLit);
    if (!lhs) return nullptr;

    if (isAdjacentFatArrow()) {
        reportLegacySyntax(Span::merge(peek().span, peek(1).span), "=>", "'=' or ':'");
        return nullptr;
    }

    if (auto assignOp = tokenToAssignOp(peek().kind)) {
        advance();
        auto rhs = parseExpr(allowRecordLit);
        if (!rhs) return nullptr;
        auto expr = std::make_unique<ast::Expr>();
        expr->span = Span::merge(lhs->span, rhs->span);
        expr->node = ast::AssignExpr{*assignOp, std::move(lhs), std::move(rhs)};
        return expr;
    }
    return lhs;
}

ast::ExprPtr Parser::parsePrecedence(int minPrec, bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    auto lhs = parseUnary(allowRecordLit);
    if (!lhs) return nullptr;

    while (!isAtEnd()) {
        if (check(TokenKind::Newline) || check(TokenKind::Dedent) || isBraceNewlineBreak()) {
            break;
        }
        if (lhs->isBlockLike() &&
            (previous().kind == TokenKind::Dedent || previous().kind == TokenKind::Newline)) {
            break;
        }
        const TokenKind opKind = peek().kind;
        const int prec = binaryPrecedence(opKind);
        if (prec == 0 || prec < minPrec) {
            break;
        }
        if ((opKind == TokenKind::DotDot || opKind == TokenKind::DotDotEq) &&
            peek(1).kind == TokenKind::RBracket) {
            // Open-ended slice `arr[lo..]` — let `parsePostfix` handle it.
            break;
        }

        if (opKind == TokenKind::KwAs) {
            advance();
            auto targetType = parseType();
            if (!targetType) return nullptr;
            auto expr = std::make_unique<ast::Expr>();
            expr->span = Span::merge(lhs->span, targetType->span);
            expr->node = ast::CastExpr{std::move(lhs), std::move(targetType)};
            lhs = std::move(expr);
            continue;
        }

        if (opKind == TokenKind::PipeGt) {
            advance();
            auto rhs = parsePrecedence(prec + 1, allowRecordLit);
            if (!rhs) return nullptr;
            auto expr = std::make_unique<ast::Expr>();
            expr->span = Span::merge(lhs->span, rhs->span);
            expr->node = ast::PipeExpr{std::move(lhs), std::move(rhs)};
            lhs = std::move(expr);
            continue;
        }

        if (opKind == TokenKind::DotDot || opKind == TokenKind::DotDotEq) {
            const bool inclusive = (opKind == TokenKind::DotDotEq);
            advance();
            auto rhs = parsePrecedence(prec + 1, allowRecordLit);
            if (!rhs) return nullptr;
            auto expr = std::make_unique<ast::Expr>();
            expr->span = Span::merge(lhs->span, rhs->span);
            expr->node = ast::RangeExpr{std::move(lhs), std::move(rhs), inclusive};
            lhs = std::move(expr);
            continue;
        }

        advance();
        auto rhs = parsePrecedence(prec + 1, allowRecordLit);
        if (!rhs) return nullptr;

        if (isComparisonOp(opKind) && isComparisonOp(peek().kind)) {
            diags_.error("E1033", "chained comparisons are not allowed; use '&&'", peek().span);
        }

        auto expr = std::make_unique<ast::Expr>();
        expr->span = Span::merge(lhs->span, rhs->span);
        expr->node = ast::BinaryExpr{tokenToBinaryOp(opKind), std::move(lhs), std::move(rhs)};
        lhs = std::move(expr);
    }

    return lhs;
}

ast::ExprPtr Parser::parseUnary(bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = peek().span;

    // Prefix pointer dereference: `*expr`
    if (match(TokenKind::Star)) {
        auto operand = parseUnary(allowRecordLit);
        if (!operand) return nullptr;
        auto expr = std::make_unique<ast::Expr>();
        expr->span = Span::merge(startSpan, operand->span);
        expr->node = ast::DerefExpr{std::move(operand)};
        return expr;
    }

    // Address-of: `&expr` or `&mut expr`
    if (match(TokenKind::Amp)) {
        const bool isMut = match(TokenKind::KwMut);
        auto operand = parseUnary(allowRecordLit);
        if (!operand) return nullptr;
        auto expr = std::make_unique<ast::Expr>();
        expr->span = Span::merge(startSpan, operand->span);
        expr->node = ast::AddrOfExpr{isMut, std::move(operand)};
        return expr;
    }

    if (check(TokenKind::Minus) || check(TokenKind::Plus) || check(TokenKind::Bang) ||
        check(TokenKind::Tilde)) {
        const TokenKind opTok = advance().kind;
        auto operand = parseUnary(allowRecordLit);
        if (!operand) return nullptr;
        ast::UnaryOp uop = ast::UnaryOp::Neg;
        if (opTok == TokenKind::Plus) uop = ast::UnaryOp::Pos;
        else if (opTok == TokenKind::Bang) uop = ast::UnaryOp::Not;
        else if (opTok == TokenKind::Tilde) uop = ast::UnaryOp::BitNot;
        auto expr = std::make_unique<ast::Expr>();
        expr->span = Span::merge(startSpan, operand->span);
        expr->node = ast::UnaryExpr{uop, std::move(operand)};
        return expr;
    }

    return parsePostfix(allowRecordLit);
}

ast::ExprPtr Parser::parsePostfix(bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    auto expr = parsePrimary(allowRecordLit);
    if (!expr) return nullptr;

    while (!isAtEnd()) {
        if (check(TokenKind::Newline) || check(TokenKind::Dedent) || isBraceNewlineBreak()) {
            break;
        }
        if (expr->isBlockLike() &&
            (previous().kind == TokenKind::Dedent || previous().kind == TokenKind::Newline)) {
            break;
        }

        // Postfix `?` try operator
        if (match(TokenKind::Question)) {
            auto tryExpr = std::make_unique<ast::Expr>();
            tryExpr->span = Span::merge(expr->span, previous().span);
            tryExpr->node = ast::TryExpr{std::move(expr)};
            expr = std::move(tryExpr);
            continue;
        }

        // Legacy `::` diagnostic in postfix position
        if (isAdjacentColonColon()) {
            reportLegacySyntax(Span::merge(peek().span, peek(1).span), "::", "'.' and '[T]'");
            return nullptr;
        }

        // Member access, tuple index (`.0`, `.0.1`), method call, or legacy `.^` rejection
        if (match(TokenKind::Dot)) {
            if (check(TokenKind::Caret)) {
                reportLegacySyntax(Span::merge(previous().span, peek().span), ".^",
                                   "prefix '*p' for pointer dereference");
                return nullptr;
            }
            if (check(TokenKind::IntLiteral)) {
                const Token idxTok = advance();
                if (idxTok.suffix != LiteralSuffix::None) {
                    diags_.error("E1034", "tuple index cannot have a numeric type suffix",
                                 idxTok.span);
                    return nullptr;
                }
                auto ti = std::make_unique<ast::Expr>();
                ti->span = Span::merge(expr->span, idxTok.span);
                ti->node = ast::TupleIndexExpr{std::move(expr),
                                               static_cast<uint32_t>(idxTok.intValue), idxTok.span};
                expr = std::move(ti);
                continue;
            }
            if (check(TokenKind::FloatLiteral)) {
                // Split nested tuple index like `t.0.1` lexed as `.` followed by `0.1`!
                const Token fltTok = advance();
                const size_t dotPos = fltTok.text.find('.');
                auto parsePureIndex = [](std::string_view sv, uint32_t &out) -> bool {
                    if (sv.empty()) return false;
                    uint64_t val = 0;
                    for (char c : sv) {
                        if (c < '0' || c > '9') return false;
                        val = val * 10 + static_cast<uint64_t>(c - '0');
                        if (val > 1000000) return false;
                    }
                    out = static_cast<uint32_t>(val);
                    return true;
                };
                uint32_t idx1 = 0;
                uint32_t idx2 = 0;
                if (fltTok.suffix == LiteralSuffix::None && dotPos != std::string::npos &&
                    parsePureIndex(std::string_view(fltTok.text).substr(0, dotPos), idx1) &&
                    parsePureIndex(std::string_view(fltTok.text).substr(dotPos + 1), idx2)) {
                    const Span span1{fltTok.span.fileId, fltTok.span.begin,
                                     fltTok.span.begin + static_cast<uint32_t>(dotPos)};
                    const Span span2{fltTok.span.fileId,
                                     fltTok.span.begin + static_cast<uint32_t>(dotPos + 1),
                                     fltTok.span.end};
                    auto ti1 = std::make_unique<ast::Expr>();
                    ti1->span = Span::merge(expr->span, span1);
                    ti1->node = ast::TupleIndexExpr{std::move(expr), idx1, span1};
                    auto ti2 = std::make_unique<ast::Expr>();
                    ti2->span = Span::merge(ti1->span, span2);
                    ti2->node = ast::TupleIndexExpr{std::move(ti1), idx2, span2};
                    expr = std::move(ti2);
                    continue;
                }
                diags_.error("E1034", "expected field, tuple index, or method name after '.'",
                             fltTok.span);
                return nullptr;
            }
            if (!check(TokenKind::Ident)) {
                diags_.error("E1034", "expected field, tuple index, or method name after '.'",
                             peek().span);
                return nullptr;
            }
            const Token memberTok = advance();
            std::vector<ast::TypeExprPtr> typeArgs;
            if (!isBraceNewlineBreak() && check(TokenKind::LBracket) &&
                looksLikeTypeArgs(0, allowRecordLit)) {
                if (!parseTypeArgList(typeArgs)) return nullptr;
            }

            if (!isBraceNewlineBreak() && match(TokenKind::LParen)) {
                std::vector<ast::ExprPtr> args;
                std::vector<std::optional<std::string>> argNames;
                std::vector<Span> argNameSpans;
                if (!parseCallArgs(args, argNames, argNameSpans, "E1035",
                                   "expected ')' after method call arguments")) {
                    return nullptr;
                }
                auto mc = std::make_unique<ast::Expr>();
                mc->span = Span::merge(expr->span, previous().span);
                mc->node = ast::MethodCallExpr{std::move(expr), memberTok.text, memberTok.span,
                                               std::move(typeArgs), std::move(args),
                                               std::move(argNames), std::move(argNameSpans)};
                expr = std::move(mc);
            } else {
                if (!typeArgs.empty()) {
                    // Module-qualified generic type/choice path: `mod.Option[i64].None`
                    ast::PathExpr path;
                    if (auto *id = std::get_if<ast::IdentExpr>(&expr->node)) {
                        path.segments.push_back(id->name);
                        path.segmentSpans.push_back(expr->span);
                        path.segmentTypeArgs.emplace_back();
                    } else if (auto *p = std::get_if<ast::PathExpr>(&expr->node)) {
                        path = std::move(*p);
                    } else if (auto *fa = std::get_if<ast::FieldAccessExpr>(&expr->node)) {
                        if (auto *rootId = std::get_if<ast::IdentExpr>(&fa->base->node)) {
                            path.segments.push_back(rootId->name);
                            path.segmentSpans.push_back(fa->base->span);
                            path.segmentTypeArgs.emplace_back();
                            path.segments.push_back(fa->field);
                            path.segmentSpans.push_back(fa->fieldSpan);
                            path.segmentTypeArgs.emplace_back();
                        }
                    }
                    if (!path.segments.empty()) {
                        path.segments.push_back(memberTok.text);
                        path.segmentSpans.push_back(memberTok.span);
                        path.segmentTypeArgs.push_back(std::move(typeArgs));
                        while (!isBraceNewlineBreak() && check(TokenKind::Dot) &&
                               peek(1).kind == TokenKind::Ident &&
                               (peek(2).kind != TokenKind::LParen ||
                                (braceBlockDepth_ > 0 && groupingDepth_ == 0 &&
                                 peek(2).precededByNewline))) {
                            advance();
                            const Token seg = advance();
                            path.segments.push_back(seg.text);
                            path.segmentSpans.push_back(seg.span);
                            std::vector<ast::TypeExprPtr> segArgs;
                            if (!isBraceNewlineBreak() && check(TokenKind::LBracket) &&
                                looksLikeTypeArgs(0, allowRecordLit)) {
                                if (!parseTypeArgList(segArgs)) return nullptr;
                            }
                            path.segmentTypeArgs.push_back(std::move(segArgs));
                        }
                        auto pe = std::make_unique<ast::Expr>();
                        pe->span = Span::merge(expr->span, previous().span);
                        pe->node = std::move(path);
                        expr = std::move(pe);
                        continue;
                    }
                    diags_.error("E1035", "expected '(' after generic method type arguments",
                                 peek().span);
                    return nullptr;
                }
                auto fa = std::make_unique<ast::Expr>();
                fa->span = Span::merge(expr->span, memberTok.span);
                fa->node = ast::FieldAccessExpr{std::move(expr), memberTok.text, memberTok.span};
                expr = std::move(fa);
            }
            continue;
        }

        // Indexing or slicing: `base[idx]`, `base[lo..hi]`, `base[..]`, etc.
        if (match(TokenKind::LBracket)) {
            GroupingGuard gg(*this);
            if (check(TokenKind::DotDot) || check(TokenKind::DotDotEq)) {
                const bool inclusive = (advance().kind == TokenKind::DotDotEq);
                ast::ExprPtr endExpr;
                if (!check(TokenKind::RBracket)) {
                    endExpr = parseExpr();
                    if (!endExpr) return nullptr;
                }
                if (!expect(TokenKind::RBracket, "E1036", "expected ']' to close slice")) {
                    return nullptr;
                }
                auto sl = std::make_unique<ast::Expr>();
                sl->span = Span::merge(expr->span, previous().span);
                sl->node = ast::SliceExpr{std::move(expr), nullptr, std::move(endExpr), inclusive};
                expr = std::move(sl);
                continue;
            }
            auto idxExpr = parseExpr();
            if (!idxExpr) return nullptr;
            if (check(TokenKind::DotDot) || check(TokenKind::DotDotEq)) {
                const bool inclusive = (advance().kind == TokenKind::DotDotEq);
                ast::ExprPtr endExpr;
                if (!check(TokenKind::RBracket)) {
                    endExpr = parseExpr();
                    if (!endExpr) return nullptr;
                }
                if (!expect(TokenKind::RBracket, "E1036", "expected ']' to close slice")) {
                    return nullptr;
                }
                auto sl = std::make_unique<ast::Expr>();
                sl->span = Span::merge(expr->span, previous().span);
                sl->node = ast::SliceExpr{std::move(expr), std::move(idxExpr), std::move(endExpr),
                                          inclusive};
                expr = std::move(sl);
                continue;
            }
            // Note: `parseExpr()` parses `a..b` as `RangeExpr`! Convert `base[a..b]` into `SliceExpr`.
            if (!expect(TokenKind::RBracket, "E1036", "expected ']' after index expression")) {
                return nullptr;
            }
            if (auto *rng = std::get_if<ast::RangeExpr>(&idxExpr->node)) {
                auto sl = std::make_unique<ast::Expr>();
                sl->span = Span::merge(expr->span, previous().span);
                sl->node = ast::SliceExpr{std::move(expr), std::move(rng->start),
                                          std::move(rng->end), rng->inclusive};
                expr = std::move(sl);
            } else {
                auto ix = std::make_unique<ast::Expr>();
                ix->span = Span::merge(expr->span, previous().span);
                ix->node = ast::IndexExpr{std::move(expr), std::move(idxExpr)};
                expr = std::move(ix);
            }
            continue;
        }

        // Indirect call: `expr(args...)` (also disambiguated in Sema for `id[T](args...)`)
        if (match(TokenKind::LParen)) {
            std::vector<ast::ExprPtr> args;
            std::vector<std::optional<std::string>> argNames;
            std::vector<Span> argNameSpans;
            if (!parseCallArgs(args, argNames, argNameSpans, "E1037",
                               "expected ')' after call arguments")) {
                return nullptr;
            }
            auto ic = std::make_unique<ast::Expr>();
            ic->span = Span::merge(expr->span, previous().span);
            ic->node = ast::IndirectCallExpr{std::move(expr), std::move(args),
                                             std::move(argNames), std::move(argNameSpans)};
            expr = std::move(ic);
            continue;
        }

        break;
    }

    return expr;
}

ast::ExprPtr Parser::parsePrimary(bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = peek().span;

    // Literals
    if (check(TokenKind::IntLiteral)) {
        const Token tok = advance();
        auto e = std::make_unique<ast::Expr>();
        e->span = tok.span;
        e->node = ast::IntLitExpr{tok.intValue, tok.suffix};
        return e;
    }
    if (check(TokenKind::FloatLiteral)) {
        const Token tok = advance();
        auto e = std::make_unique<ast::Expr>();
        e->span = tok.span;
        e->node = ast::FloatLitExpr{tok.floatValue, tok.suffix};
        return e;
    }
    if (check(TokenKind::StringLiteral)) {
        const Token tok = advance();
        auto e = std::make_unique<ast::Expr>();
        e->span = tok.span;
        e->node = ast::StringLitExpr{tok.text};
        return e;
    }
    if (check(TokenKind::FStringLiteral)) {
        const Token tok = advance();
        return parseFStringExpr(tok);
    }
    if (match(TokenKind::KwTrue)) {
        auto e = std::make_unique<ast::Expr>();
        e->span = startSpan;
        e->node = ast::BoolLitExpr{true};
        return e;
    }
    if (match(TokenKind::KwFalse)) {
        auto e = std::make_unique<ast::Expr>();
        e->span = startSpan;
        e->node = ast::BoolLitExpr{false};
        return e;
    }
    if (match(TokenKind::KwNull)) {
        auto e = std::make_unique<ast::Expr>();
        e->span = startSpan;
        e->node = ast::NullLitExpr{};
        return e;
    }
    if (match(TokenKind::KwSelf)) {
        auto e = std::make_unique<ast::Expr>();
        e->span = startSpan;
        e->node = ast::IdentExpr{"self"};
        return e;
    }

    // Primitive type associated function/trait call: `i64.zero()`, `u32.from[T](x)`
    if (isTypeKeyword(peek().kind) && peek(1).kind == TokenKind::Dot &&
        peek(2).kind == TokenKind::Ident) {
        const Token prim = advance();
        advance(); // '.'
        const Token member = advance();
        std::vector<ast::TypeExprPtr> memberTypeArgs;
        if (!isBraceNewlineBreak() && check(TokenKind::LBracket) && looksLikeTypeArgs(0, allowRecordLit)) {
            if (!parseTypeArgList(memberTypeArgs)) return nullptr;
        }
        if (!isBraceNewlineBreak() && match(TokenKind::LParen)) {
            std::vector<ast::ExprPtr> args;
            std::vector<std::optional<std::string>> argNames;
            std::vector<Span> argNameSpans;
            if (!parseCallArgs(args, argNames, argNameSpans, "E1037",
                               "expected ')' after call arguments")) {
                return nullptr;
            }
            ast::CallExpr call;
            call.path = {prim.text, member.text};
            call.pathSpans = {prim.span, member.span};
            call.pathTypeArgs.emplace_back();
            call.pathTypeArgs.push_back(std::move(memberTypeArgs));
            call.args = std::move(args);
            call.argNames = std::move(argNames);
            call.argNameSpans = std::move(argNameSpans);
            auto e = std::make_unique<ast::Expr>();
            e->span = Span::merge(prim.span, previous().span);
            e->node = std::move(call);
            return e;
        }
        ast::PathExpr path;
        path.segments = {prim.text, member.text};
        path.segmentSpans = {prim.span, member.span};
        path.segmentTypeArgs.emplace_back();
        path.segmentTypeArgs.push_back(std::move(memberTypeArgs));
        auto e = std::make_unique<ast::Expr>();
        e->span = Span::merge(prim.span, previous().span);
        e->node = std::move(path);
        return e;
    }

    // Control-flow & structured expressions
    if (check(TokenKind::KwIf)) return parseIfExpr(true, allowRecordLit);
    if (check(TokenKind::KwMatch)) return parseMatchExpr();
    if (check(TokenKind::KwDo)) return parseDoBlockExpr();
    if (check(TokenKind::KwZone)) return parseZoneExpr();
    if (check(TokenKind::KwFunc)) return parseClosureExpr(allowRecordLit);
    if (check(TokenKind::KwBreak)) return parseBreakExpr(allowRecordLit);
    if (check(TokenKind::KwContinue)) return parseContinueExpr();
    if (check(TokenKind::KwReturn)) return parseReturnExpr(allowRecordLit);
    if (check(TokenKind::KwAsm)) return parseAsmExpr();
    if (looksLikeDispatchExpr()) return parseDispatchExpr();
    if (dispatchDepth_ > 0 && checkIdent("jump") && peek(1).kind != TokenKind::Eq &&
        peek(1).kind != TokenKind::ColonEq && peek(1).kind != TokenKind::Dot) {
        return parseJumpExpr(false);
    }
    if (checkIdent("jump_addr") && peek(1).kind == TokenKind::LParen) {
        return parseJumpExpr(true);
    }
    if (checkIdent("dispatch_addr") && peek(1).kind == TokenKind::LParen) {
        return parseDispatchAddrExpr();
    }

    // Scoped `@trusted:` / `@critical:` block expressions (supports stacking `@trusted @critical:`
    // and all 3 block styles: `:`, `{ ... }`, `end`).
    if (check(TokenKind::Label) && (peek().text == "trusted" || peek().text == "critical")) {
        const bool isDirectBlock =
            (peek(1).kind == TokenKind::LBrace) ||
            (peek(1).kind == TokenKind::Colon && peek(2).kind != TokenKind::KwLoop &&
             peek(2).kind != TokenKind::KwWhile && peek(2).kind != TokenKind::KwFor);
        const bool isStackedBlock =
            (peek(1).kind == TokenKind::Label &&
             (peek(1).text == "trusted" || peek(1).text == "critical") &&
             (peek(2).kind == TokenKind::Colon || peek(2).kind == TokenKind::LBrace));
        if (isDirectBlock || isStackedBlock) {
            bool blkTrusted = false;
            bool blkCritical = false;
            while (check(TokenKind::Label) &&
                   (peek().text == "trusted" || peek().text == "critical")) {
                const Token attrTok = advance();
                if (attrTok.text == "trusted") blkTrusted = true;
                else blkCritical = true;
                if (check(TokenKind::Colon) || check(TokenKind::LBrace)) break;
            }
            auto blk = parseSuiteBlock(startSpan, blkCritical ? "'@critical' block"
                                                              : "'@trusted' block");
            if (!blk) return nullptr;
            blk->isTrusted = blkTrusted;
            blk->isCritical = blkCritical;
            auto e = std::make_unique<ast::Expr>();
            e->span = Span::merge(startSpan, blk->span);
            e->node = std::move(blk);
            return e;
        }
    }

    // Inline formal proof checkpoint: `@assert(bool_expr)`
    if (check(TokenKind::Label) && peek().text == "assert") {
        const Token atTok = advance();
        if (!expect(TokenKind::LParen, "E6003", "'@assert' requires '(expr)'")) {
            return nullptr;
        }
        GroupingGuard gg(*this);
        ast::ExprPtr cond = parseExpr();
        if (!cond) return nullptr;
        if (!expect(TokenKind::RParen, "E6003", "expected ')' to close '@assert(...)'")) {
            return nullptr;
        }
        auto e = std::make_unique<ast::Expr>();
        e->span = Span::merge(atTok.span, previous().span);
        e->node = ast::ProofAssertExpr{std::move(cond)};
        return e;
    }

    // Optimization & contract hints before control-flow expressions (`@likely if ...:`,
    // `@parallel for ...:`, `@invariant(...) @decreases(...) while ...:`, `@musttail return ...`)
    if (check(TokenKind::Label) && peek(1).kind != TokenKind::Colon) {
        std::vector<ast::HintAttr> exprHints;
        (void)parseHints(exprHints);
        ast::ExprPtr targetExpr;
        if (check(TokenKind::KwReturn)) {
            targetExpr = parseReturnExpr(allowRecordLit);
            if (targetExpr) {
                if (auto *re = std::get_if<ast::ReturnExpr>(&targetExpr->node)) {
                    re->hints = std::move(exprHints);
                }
            }
            return targetExpr;
        }
        if (check(TokenKind::KwIf)) {
            targetExpr = parseIfExpr(true, allowRecordLit);
            if (targetExpr) {
                if (auto *ie = std::get_if<ast::IfExpr>(&targetExpr->node)) {
                    ie->hints = std::move(exprHints);
                }
            }
            return targetExpr;
        }
        std::optional<std::string> lblName;
        Span lblSpan;
        if (check(TokenKind::Label) && peek(1).kind == TokenKind::Colon) {
            const Token lbl = advance();
            advance(); // ':'
            lblName = lbl.text;
            lblSpan = lbl.span;
        }
        if (match(TokenKind::KwLoop)) {
            targetExpr = parseLoopExpr(lblName, lblSpan, startSpan, false);
            if (targetExpr) {
                if (auto *le = std::get_if<ast::LoopExpr>(&targetExpr->node)) {
                    le->hints = std::move(exprHints);
                }
            }
            return targetExpr;
        }
        if (match(TokenKind::KwWhile)) {
            targetExpr = parseLoopExpr(lblName, lblSpan, startSpan, true);
            if (targetExpr) {
                if (auto *le = std::get_if<ast::LoopExpr>(&targetExpr->node)) {
                    le->hints = std::move(exprHints);
                }
            }
            return targetExpr;
        }
        if (match(TokenKind::KwFor)) {
            targetExpr = parseForExpr(lblName, lblSpan, startSpan);
            if (targetExpr) {
                if (auto *fe = std::get_if<ast::ForExpr>(&targetExpr->node)) {
                    fe->hints = std::move(exprHints);
                }
            }
            return targetExpr;
        }
        if (exprHints.empty()) {
            return nullptr;
        }
        diags_.error("E6002",
                     "optimization hint '@" + exprHints.front().name +
                         "' inside a function must precede 'if', 'for', 'while', or 'loop'",
                     exprHints.front().span);
        return nullptr;
    }

    // Labeled or unlabeled loops (`@lbl: loop:`, `@lbl: while ...:`, `@lbl: for ...:`)
    if (check(TokenKind::Label)) {
        const Token lbl = advance();
        if (!expect(TokenKind::Colon, "E1038", "expected ':' after loop label")) {
            return nullptr;
        }
        if (check(TokenKind::KwLoop)) {
            advance();
            return parseLoopExpr(lbl.text, lbl.span, startSpan, false);
        }
        if (check(TokenKind::KwWhile)) {
            advance();
            return parseLoopExpr(lbl.text, lbl.span, startSpan, true);
        }
        if (check(TokenKind::KwFor)) {
            advance();
            return parseForExpr(lbl.text, lbl.span, startSpan);
        }
        diags_.error("E1039", "expected 'loop', 'while', or 'for' after loop label", peek().span);
        return nullptr;
    }
    if (match(TokenKind::KwLoop)) {
        return parseLoopExpr(std::nullopt, {}, startSpan, false);
    }
    if (match(TokenKind::KwWhile)) {
        return parseLoopExpr(std::nullopt, {}, startSpan, true);
    }
    if (match(TokenKind::KwFor)) {
        return parseForExpr(std::nullopt, {}, startSpan);
    }

    // sizeof(Type) / alignof(Type)
    if (check(TokenKind::KwSizeof) || check(TokenKind::KwAlignof)) {
        const bool isAlign = (advance().kind == TokenKind::KwAlignof);
        if (!expect(TokenKind::LParen, "E1030", "expected '(' after sizeof/alignof")) {
            return nullptr;
        }
        GroupingGuard gg(*this);
        auto ty = parseType();
        if (!ty) return nullptr;
        if (!expect(TokenKind::RParen, "E1031", "expected ')' after type in sizeof/alignof")) {
            return nullptr;
        }
        auto e = std::make_unique<ast::Expr>();
        e->span = Span::merge(startSpan, previous().span);
        e->node = ast::SizeofExpr{std::move(ty), isAlign};
        return e;
    }

    // Parenthesized expression, unit literal `()`, or tuple literal `(a, b, ...)`
    if (match(TokenKind::LParen)) {
        GroupingGuard gg(*this);
        if (match(TokenKind::RParen)) {
            return makeUnitExpr(Span::merge(startSpan, previous().span));
        }
        auto inner = parseExpr(true);
        if (!inner) return nullptr;
        if (match(TokenKind::Comma)) {
            std::vector<ast::ExprPtr> elems;
            elems.push_back(std::move(inner));
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                auto elem = parseExpr(true);
                if (!elem) return nullptr;
                elems.push_back(std::move(elem));
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RParen, "E1031", "expected ')' to close tuple literal")) {
                return nullptr;
            }
            if (elems.size() < 2) {
                diags_.error("E1031", "tuple literal requires at least 2 elements",
                             Span::merge(startSpan, previous().span));
                return nullptr;
            }
            auto tup = std::make_unique<ast::Expr>();
            tup->span = Span::merge(startSpan, previous().span);
            tup->node = ast::TupleLitExpr{std::move(elems)};
            return tup;
        }
        if (!expect(TokenKind::RParen, "E1031", "expected ')' after expression")) {
            return nullptr;
        }
        return inner;
    }

    // Array literal or repeat `[a, b, c]` / `[0; N]`
    if (check(TokenKind::LBracket)) {
        return parseArrayLitOrRepeat();
    }

    // Reject legacy pipe closures `|x| ...` and block expr `{ ... }`
    if (check(TokenKind::Pipe) || check(TokenKind::PipePipe)) {
        reportLegacySyntax(peek().span, "|x| ...", "'func(x) = ...'");
        return nullptr;
    }
    if (check(TokenKind::LBrace)) {
        reportLegacySyntax(peek().span, "{ ... }", "'do:' or 'do { ... }'");
        return nullptr;
    }
    if (checkIdent("when")) {
        reportLegacySyntax(peek().span, "when", "'match'");
        return nullptr;
    }

    // Identifier, qualified path (`List[i64].new()`), function call (`foo(a)`), or record literal (`Point { x: 1 }`)
    if (check(TokenKind::Ident)) {
        const Token first = advance();

        // Check legacy `::` right after identifier
        if (isAdjacentColonColon()) {
            reportLegacySyntax(Span::merge(peek().span, peek(1).span), "::", "'.' and '[T]'");
            return nullptr;
        }

        // Inside `{ ... }` brace blocks, a newline terminates expression continuations
        // so `x := tup\n(a, b) := tup` never misparses `tup(a, b)` as a call!
        if (isBraceNewlineBreak()) {
            auto e = std::make_unique<ast::Expr>();
            e->span = first.span;
            e->node = ast::IdentExpr{first.text};
            return e;
        }

        // Contextual formal quantifier: `forall(i in lo..hi, pred)` / `forall(i in lo..=hi, pred)`
        if (first.text == "forall" && check(TokenKind::LParen) &&
            peek(1).kind == TokenKind::Ident && peek(2).kind == TokenKind::KwIn) {
            advance(); // '('
            GroupingGuard gg(*this);
            const Token varTok = advance(); // bound variable identifier
            advance();                      // 'in'
            ast::ExprPtr rangeExpr = parseExpr();
            if (!rangeExpr) return nullptr;
            auto *rng = std::get_if<ast::RangeExpr>(&rangeExpr->node);
            if (!rng || !rng->start || !rng->end) {
                diags_.error("E6009",
                             "'forall' domain must be a bounded range 'lo..hi' or 'lo..=hi'",
                             rangeExpr->span);
                return nullptr;
            }
            if (!expect(TokenKind::Comma, "E6009",
                        "expected ',' after range in 'forall(i in lo..hi, pred)'")) {
                return nullptr;
            }
            ast::ExprPtr predExpr = parseExpr();
            if (!predExpr) return nullptr;
            if (!expect(TokenKind::RParen, "E6009", "expected ')' to close 'forall(...)'")) {
                return nullptr;
            }
            auto e = std::make_unique<ast::Expr>();
            e->span = Span::merge(first.span, previous().span);
            e->node = ast::ForallExpr{varTok.text,        varTok.span,
                                      std::move(rng->start), std::move(rng->end),
                                      rng->inclusive,     std::move(predExpr)};
            return e;
        }

        // Direct call: `foo(args...)`
        if (check(TokenKind::LParen)) {
            advance();
            std::vector<ast::ExprPtr> args;
            std::vector<std::optional<std::string>> argNames;
            std::vector<Span> argNameSpans;
            if (!parseCallArgs(args, argNames, argNameSpans, "E1037",
                               "expected ')' after call arguments")) {
                return nullptr;
            }
            ast::CallExpr call;
            call.path.push_back(first.text);
            call.pathSpans.push_back(first.span);
            call.pathTypeArgs.emplace_back();
            call.args = std::move(args);
            call.argNames = std::move(argNames);
            call.argNameSpans = std::move(argNameSpans);
            auto e = std::make_unique<ast::Expr>();
            e->span = Span::merge(first.span, previous().span);
            e->node = std::move(call);
            return e;
        }

        // Direct record literal: `Point { x: 1, y: 2 }`
        if (check(TokenKind::LBrace) && looksLikeRecordLitAfter(0, allowRecordLit)) {
            advance();
            GroupingGuard gg(*this);
            ast::RecordLitExpr rec;
            rec.path.push_back(first.text);
            rec.pathSpans.push_back(first.span);
            rec.pathTypeArgs.emplace_back();
            while (!isAtEnd() && !check(TokenKind::RBrace)) {
                if (!check(TokenKind::Ident)) {
                    diags_.error("E1042", "expected field name in record literal", peek().span);
                    return nullptr;
                }
                const Token fTok = advance();
                if (!expect(TokenKind::Colon, "E1043", "expected ':' after field name")) {
                    return nullptr;
                }
                auto fVal = parseExpr();
                if (!fVal) return nullptr;
                rec.fields.push_back(ast::RecordFieldInit{
                    fTok.text, fTok.span, std::move(fVal), Span::merge(fTok.span, previous().span)});
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RBrace, "E1044", "expected '}' to close record literal")) {
                return nullptr;
            }
            auto e = std::make_unique<ast::Expr>();
            e->span = Span::merge(first.span, previous().span);
            e->node = std::move(rec);
            return e;
        }

        // Zero-turbofish generic path head: `List[i64].new()`, `id[i64](1)`, `Wrap[i64] { v: 1 }`,
        // `mod.List[i64].new()`, `Shape.Rect { w: 1, h: 2 }`
        if (check(TokenKind::LBracket) && looksLikeTypeArgs(0, allowRecordLit)) {
            std::vector<std::string> segments{first.text};
            std::vector<Span> segSpans{first.span};
            std::vector<std::vector<ast::TypeExprPtr>> segTypeArgs;
            std::vector<ast::TypeExprPtr> firstArgs;
            if (!parseTypeArgList(firstArgs)) return nullptr;
            segTypeArgs.push_back(std::move(firstArgs));

            while (!isBraceNewlineBreak() && check(TokenKind::Dot) && peek(1).kind == TokenKind::Ident) {
                advance(); // '.'
                const Token nextSeg = advance();
                segments.push_back(nextSeg.text);
                segSpans.push_back(nextSeg.span);
                std::vector<ast::TypeExprPtr> nextArgs;
                if (!isBraceNewlineBreak() && check(TokenKind::LBracket) && looksLikeTypeArgs(0, allowRecordLit)) {
                    if (!parseTypeArgList(nextArgs)) return nullptr;
                }
                segTypeArgs.push_back(std::move(nextArgs));
            }

            if (!isBraceNewlineBreak() && match(TokenKind::LParen)) {
                std::vector<ast::ExprPtr> args;
                std::vector<std::optional<std::string>> argNames;
                std::vector<Span> argNameSpans;
                if (!parseCallArgs(args, argNames, argNameSpans, "E1037",
                                   "expected ')' after call arguments")) {
                    return nullptr;
                }
                ast::CallExpr call;
                call.path = std::move(segments);
                call.pathSpans = std::move(segSpans);
                call.pathTypeArgs = std::move(segTypeArgs);
                call.args = std::move(args);
                call.argNames = std::move(argNames);
                call.argNameSpans = std::move(argNameSpans);
                auto e = std::make_unique<ast::Expr>();
                e->span = Span::merge(first.span, previous().span);
                e->node = std::move(call);
                return e;
            }

            if (!isBraceNewlineBreak() && check(TokenKind::LBrace) && looksLikeRecordLitAfter(0, allowRecordLit)) {
                advance();
                GroupingGuard gg(*this);
                ast::RecordLitExpr rec;
                rec.path = std::move(segments);
                rec.pathSpans = std::move(segSpans);
                rec.pathTypeArgs = std::move(segTypeArgs);
                while (!isAtEnd() && !check(TokenKind::RBrace)) {
                    if (!check(TokenKind::Ident)) {
                        diags_.error("E1042", "expected field name in record literal", peek().span);
                        return nullptr;
                    }
                    const Token fTok = advance();
                    if (!expect(TokenKind::Colon, "E1043", "expected ':' after field name")) {
                        return nullptr;
                    }
                    auto fVal = parseExpr();
                    if (!fVal) return nullptr;
                    rec.fields.push_back(ast::RecordFieldInit{
                        fTok.text, fTok.span, std::move(fVal),
                        Span::merge(fTok.span, previous().span)});
                    if (!match(TokenKind::Comma)) break;
                }
                if (!expect(TokenKind::RBrace, "E1044", "expected '}' to close record literal")) {
                    return nullptr;
                }
                auto e = std::make_unique<ast::Expr>();
                e->span = Span::merge(first.span, previous().span);
                e->node = std::move(rec);
                return e;
            }

            auto e = std::make_unique<ast::Expr>();
            e->span = Span::merge(first.span, previous().span);
            e->node = ast::PathExpr{std::move(segments), std::move(segSpans),
                                    std::move(segTypeArgs)};
            return e;
        }

        // Qualified struct/variant literal without generics on first segment:
        // `Shape.Rect { w: 1, h: 2 }` or `mod.Point { x: 1, y: 2 }` or `mod.Wrap[i64] { v: 1 }`
        if (check(TokenKind::Dot) && peek(1).kind == TokenKind::Ident) {
            size_t look = 0;
            bool isQualifiedRecLit = false;
            while (peek(look).kind == TokenKind::Dot && peek(look + 1).kind == TokenKind::Ident) {
                look += 2;
                if (peek(look).kind == TokenKind::LBracket && looksLikeTypeArgs(look, true)) {
                    // Advance past balanced `[...]`
                    int d = 1;
                    ++look;
                    while (d > 0 && peek(look).kind != TokenKind::Eof) {
                        if (peek(look).kind == TokenKind::LBracket) ++d;
                        else if (peek(look).kind == TokenKind::RBracket) --d;
                        ++look;
                    }
                }
            }
            if (peek(look).kind == TokenKind::LBrace &&
                looksLikeRecordLitAfter(look, allowRecordLit)) {
                isQualifiedRecLit = true;
            }
            if (isQualifiedRecLit) {
                ast::RecordLitExpr rec;
                rec.path.push_back(first.text);
                rec.pathSpans.push_back(first.span);
                rec.pathTypeArgs.emplace_back();
                while (check(TokenKind::Dot) && peek(1).kind == TokenKind::Ident) {
                    advance();
                    const Token seg = advance();
                    rec.path.push_back(seg.text);
                    rec.pathSpans.push_back(seg.span);
                    std::vector<ast::TypeExprPtr> segArgs;
                    if (check(TokenKind::LBracket) && looksLikeTypeArgs(0, true)) {
                        if (!parseTypeArgList(segArgs)) return nullptr;
                    }
                    rec.pathTypeArgs.push_back(std::move(segArgs));
                }
                advance(); // '{'
                GroupingGuard gg(*this);
                while (!isAtEnd() && !check(TokenKind::RBrace)) {
                    if (!check(TokenKind::Ident)) {
                        diags_.error("E1042", "expected field name in record literal", peek().span);
                        return nullptr;
                    }
                    const Token fTok = advance();
                    if (!expect(TokenKind::Colon, "E1043", "expected ':' after field name")) {
                        return nullptr;
                    }
                    auto fVal = parseExpr();
                    if (!fVal) return nullptr;
                    rec.fields.push_back(ast::RecordFieldInit{
                        fTok.text, fTok.span, std::move(fVal),
                        Span::merge(fTok.span, previous().span)});
                    if (!match(TokenKind::Comma)) break;
                }
                if (!expect(TokenKind::RBrace, "E1044", "expected '}' to close record literal")) {
                    return nullptr;
                }
                auto e = std::make_unique<ast::Expr>();
                e->span = Span::merge(first.span, previous().span);
                e->node = std::move(rec);
                return e;
            }
        }

        // Plain identifier (dot-chains like `mod.foo(x)` and `Shape.Circle(r)` are parsed by
        // `parsePostfix` into `FieldAccessExpr`/`MethodCallExpr` and resolved cleanly by Sema!).
        auto e = std::make_unique<ast::Expr>();
        e->span = first.span;
        e->node = ast::IdentExpr{first.text};
        return e;
    }

    diags_.error("E1032", "expected expression, found " + describeToken(peek()), peek().span);
    return nullptr;
}

ast::ExprPtr Parser::parseIfExpr(bool allowOuterEnd, bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = advance().span; // consume `if` or `elif`
    auto cond = parseExpr(false);
    if (!cond) return nullptr;

    std::unique_ptr<ast::BlockExpr> thenBranch;
    bool isInlineThen = false;

    if (match(TokenKind::KwThen)) {
        isInlineThen = true;
        auto thenExpr = parseExpr(allowRecordLit);
        if (!thenExpr) return nullptr;
        thenBranch = wrapExprInBlock(std::move(thenExpr), startSpan);
    } else {
        thenBranch = parseSuiteBlock(startSpan, "'if' expression", /*consumeTrailingEnd=*/false);
        if (!thenBranch) return nullptr;
    }

    ast::ExprPtr elseBranch;

    // Allow `elif` / `else` directly after Dedent OR after a single newline following inline `if`.
    if (check(TokenKind::Newline) &&
        (peek(1).kind == TokenKind::KwElif || peek(1).kind == TokenKind::KwElse)) {
        advance();
    }

    if (check(TokenKind::KwElif)) {
        elseBranch = parseIfExpr(allowOuterEnd, allowRecordLit);
        if (!elseBranch) return nullptr;
        if (auto *eif = std::get_if<ast::IfExpr>(&elseBranch->node)) {
            if (eif->thenBranch && eif->thenBranch->blockStyle == ast::BlockStyle::End &&
                thenBranch->blockStyle == ast::BlockStyle::Indent) {
                thenBranch->blockStyle = ast::BlockStyle::End;
            }
        }
    } else if (match(TokenKind::KwElse)) {
        const Span elseSpan = previous().span;
        if (check(TokenKind::KwIf)) {
            elseBranch = parseIfExpr(allowOuterEnd, allowRecordLit);
            if (!elseBranch) return nullptr;
            if (auto *eif = std::get_if<ast::IfExpr>(&elseBranch->node)) {
                if (eif->thenBranch && eif->thenBranch->blockStyle == ast::BlockStyle::End &&
                    thenBranch->blockStyle == ast::BlockStyle::Indent) {
                    thenBranch->blockStyle = ast::BlockStyle::End;
                }
            }
        } else if (check(TokenKind::Colon) || check(TokenKind::LBrace)) {
            auto elseBlk = parseSuiteBlock(elseSpan, "'else' branch",
                                           /*consumeTrailingEnd=*/allowOuterEnd);
            if (!elseBlk) return nullptr;
            if (elseBlk->blockStyle == ast::BlockStyle::End &&
                thenBranch->blockStyle == ast::BlockStyle::Indent) {
                thenBranch->blockStyle = ast::BlockStyle::End;
            }
            elseBranch = std::make_unique<ast::Expr>();
            elseBranch->span = elseBlk->span;
            elseBranch->node = std::move(elseBlk);
        } else if (isInlineThen) {
            auto elseExpr = parseExpr(allowRecordLit);
            if (!elseExpr) return nullptr;
            auto elseBlk = wrapExprInBlock(std::move(elseExpr), elseSpan);
            elseBranch = std::make_unique<ast::Expr>();
            elseBranch->span = elseBlk->span;
            elseBranch->node = std::move(elseBlk);
        } else {
            diags_.error("E1011", "expected ':' or '{' after 'else'", peek().span);
            return nullptr;
        }
    } else {
        // No `elif` or `else`: check for trailing `end`!
        if (allowOuterEnd && checkContextualEnd()) {
            const Token endTok = advance();
            thenBranch->span = Span::merge(thenBranch->span, endTok.span);
            thenBranch->blockStyle = ast::BlockStyle::End;
            skipLineSeparators();
        } else if (thenBranch->blockStyle == ast::BlockStyle::End) {
            diags_.error("E1011", "expected 'end', 'elif', or 'else' to close 'if' block",
                         peek().span);
            return nullptr;
        }
    }

    const Span endSpan = elseBranch ? elseBranch->span : thenBranch->span;
    auto expr = std::make_unique<ast::Expr>();
    expr->span = Span::merge(startSpan, endSpan);
    expr->node = ast::IfExpr{std::move(cond), std::move(thenBranch), std::move(elseBranch), {}};
    return expr;
}

ast::ExprPtr Parser::parseMatchExpr() {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = advance().span; // consume `match`
    ast::ExprPtr subject;
    if (!check(TokenKind::Colon) && !check(TokenKind::LBrace)) {
        subject = parseExpr(false);
        if (!subject) return nullptr;
    }

    ast::BlockStyle style = ast::BlockStyle::Indent;
    const bool isBraceMatch = match(TokenKind::LBrace);
    bool isFlatEndMatch = false;
    bool isBraceIndentedMatch = false;
    uint32_t braceMatchArmCol = 0;
    if (isBraceMatch) {
        style = ast::BlockStyle::Braces;
    } else {
        if (!expect(TokenKind::Colon, "E1014", "expected ':' or '{' after 'match' header")) {
            return nullptr;
        }
        if (check(TokenKind::Newline)) {
            advance();
            skipNewlines();
            if (check(TokenKind::Indent)) {
                advance();
                warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
            } else {
                isFlatEndMatch = true;
                style = ast::BlockStyle::End;
                warnNonBraceBlock(startSpan, ast::BlockStyle::End);
            }
        } else if (isBraceNewlineBreak()) {
            const uint32_t matchCol = columnOfSpanStart(startSpan.begin);
            const uint32_t armCol = peek().column;
            if (armCol > matchCol) {
                isBraceIndentedMatch = true;
                braceMatchArmCol = armCol;
                warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
            } else {
                isFlatEndMatch = true;
                style = ast::BlockStyle::End;
                warnNonBraceBlock(startSpan, ast::BlockStyle::End);
            }
        } else {
            diags_.error("E1014", "expected newline after 'match:'", peek().span);
            return nullptr;
        }
    }

    std::optional<BraceBlockGuard> bg;
    if (isBraceMatch) {
        bg.emplace(*this);
    }
    auto atMatchEnd = [&]() -> bool {
        if (isAtEnd()) return true;
        if (isBraceMatch) return check(TokenKind::RBrace);
        if (isBraceIndentedMatch) {
            return check(TokenKind::RBrace) ||
                   (peek().precededByNewline && peek().column < braceMatchArmCol);
        }
        if (isFlatEndMatch) {
            return checkContextualEnd() || check(TokenKind::Dedent) || check(TokenKind::RBrace);
        }
        return check(TokenKind::Dedent);
    };

    if (!subject) {
        // Guarded match (`WhenExpr`)
        ast::WhenExpr whenExpr;
        whenExpr.blockStyle = style;
        while (!atMatchEnd()) {
            skipLineSeparators();
            if (atMatchEnd()) break;
            const size_t beforePos = pos_;
            const Span armStart = peek().span;
            if (match(TokenKind::KwCase)) {
                auto cond = parseExpr(false);
                if (!cond) return nullptr;
                auto blk = parseSuiteBlock(armStart, "'case' arm", true, true);
                if (!blk) return nullptr;
                auto bodyExpr = std::make_unique<ast::Expr>();
                bodyExpr->span = blk->span;
                bodyExpr->node = std::move(blk);
                whenExpr.arms.push_back(ast::WhenArm{
                    false, std::move(cond), std::move(bodyExpr),
                    Span::merge(armStart, previous().span)});
            } else if (match(TokenKind::KwElse)) {
                auto blk = parseSuiteBlock(armStart, "'else' arm", true, true);
                if (!blk) return nullptr;
                auto bodyExpr = std::make_unique<ast::Expr>();
                bodyExpr->span = blk->span;
                bodyExpr->node = std::move(blk);
                whenExpr.arms.push_back(ast::WhenArm{
                    true, nullptr, std::move(bodyExpr),
                    Span::merge(armStart, previous().span)});
            } else {
                diags_.error("E1015", "expected 'case' or 'else' inside 'match' block", peek().span);
                synchronizeLine();
                if (pos_ == beforePos && !atMatchEnd()) advance();
                continue;
            }
            if (pos_ == beforePos && !atMatchEnd()) advance();
            skipLineSeparators();
        }
        Span endSpan = previous().span;
        if (isBraceMatch) {
            bg.reset();
            if (!expect(TokenKind::RBrace, "E1014", "expected '}' to close 'match' block")) {
                return nullptr;
            }
            endSpan = previous().span;
        } else if (isFlatEndMatch) {
            if (checkContextualEnd()) {
                endSpan = advance().span;
                skipLineSeparators();
            } else {
                diags_.error("E1014", "expected 'end' to close 'match' block", peek().span);
                return nullptr;
            }
        } else {
            endSpan = check(TokenKind::Dedent) ? advance().span : previous().span;
            if (checkContextualEnd()) {
                endSpan = advance().span;
                whenExpr.blockStyle = ast::BlockStyle::End;
                skipLineSeparators();
            }
        }
        auto e = std::make_unique<ast::Expr>();
        e->span = Span::merge(startSpan, endSpan);
        e->node = std::move(whenExpr);
        return e;
    }

    // Subject match (`WhenMatchExpr`)
    ast::WhenMatchExpr matchExpr;
    matchExpr.subject = std::move(subject);
    matchExpr.blockStyle = style;
    while (!atMatchEnd()) {
        skipLineSeparators();
        if (atMatchEnd()) break;
        const size_t beforePos = pos_;
        const Span armStart = peek().span;
        if (match(TokenKind::KwCase)) {
            auto pat = parseMatchPattern();
            if (!pat) return nullptr;
            auto blk = parseSuiteBlock(armStart, "'case' arm", true, true);
            if (!blk) return nullptr;
            auto bodyExpr = std::make_unique<ast::Expr>();
            bodyExpr->span = blk->span;
            bodyExpr->node = std::move(blk);
            matchExpr.arms.push_back(ast::MatchArm{
                std::move(*pat), std::move(bodyExpr), Span::merge(armStart, previous().span)});
        } else if (match(TokenKind::KwElse)) {
            ast::MatchPattern elsePat;
            elsePat.node = ast::ElsePattern{};
            elsePat.span = armStart;
            auto blk = parseSuiteBlock(armStart, "'else' arm", true, true);
            if (!blk) return nullptr;
            auto bodyExpr = std::make_unique<ast::Expr>();
            bodyExpr->span = blk->span;
            bodyExpr->node = std::move(blk);
            matchExpr.arms.push_back(ast::MatchArm{
                std::move(elsePat), std::move(bodyExpr), Span::merge(armStart, previous().span)});
        } else {
            diags_.error("E1015", "expected 'case' or 'else' inside 'match' block", peek().span);
            synchronizeLine();
            if (pos_ == beforePos && !atMatchEnd()) advance();
            continue;
        }
        if (pos_ == beforePos && !atMatchEnd()) advance();
        skipLineSeparators();
    }
    Span endSpan = previous().span;
    if (isBraceMatch) {
        bg.reset();
        if (!expect(TokenKind::RBrace, "E1014", "expected '}' to close 'match' block")) {
            return nullptr;
        }
        endSpan = previous().span;
    } else if (isFlatEndMatch) {
        if (checkContextualEnd()) {
            endSpan = advance().span;
            skipLineSeparators();
        } else {
            diags_.error("E1014", "expected 'end' to close 'match' block", peek().span);
            return nullptr;
        }
    } else {
        endSpan = check(TokenKind::Dedent) ? advance().span : previous().span;
        if (checkContextualEnd()) {
            endSpan = advance().span;
            matchExpr.blockStyle = ast::BlockStyle::End;
            skipLineSeparators();
        }
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, endSpan);
    e->node = std::move(matchExpr);
    return e;
}

std::optional<ast::MatchPattern> Parser::parseMatchPattern() {
    const Span startSpan = peek().span;

    if (match(TokenKind::KwElse)) {
        return ast::MatchPattern{ast::ElsePattern{}, startSpan};
    }
    if (match(TokenKind::KwTrue)) {
        return ast::MatchPattern{ast::BoolPattern{true}, startSpan};
    }
    if (match(TokenKind::KwFalse)) {
        return ast::MatchPattern{ast::BoolPattern{false}, startSpan};
    }
    if (check(TokenKind::StringLiteral)) {
        const Token tok = advance();
        return ast::MatchPattern{ast::StrPattern{tok.text}, tok.span};
    }
    if (check(TokenKind::Minus) && peek(1).kind == TokenKind::IntLiteral) {
        advance();
        const Token tok = advance();
        return ast::MatchPattern{ast::IntPattern{tok.intValue, true, tok.suffix},
                                 Span::merge(startSpan, tok.span)};
    }
    if (check(TokenKind::IntLiteral)) {
        const Token tok = advance();
        return ast::MatchPattern{ast::IntPattern{tok.intValue, false, tok.suffix}, tok.span};
    }

    if (check(TokenKind::Ident)) {
        struct PatSeg {
            Token tok;
            std::vector<ast::TypeExprPtr> typeArgs;
        };
        std::vector<PatSeg> segs;
        while (true) {
            const Token segTok = advance();
            std::vector<ast::TypeExprPtr> segTypeArgs;
            if (check(TokenKind::LBracket)) {
                if (!parseTypeArgList(segTypeArgs)) return std::nullopt;
            }
            segs.push_back(PatSeg{segTok, std::move(segTypeArgs)});
            if (isAdjacentColonColon()) {
                reportLegacySyntax(Span::merge(peek().span, peek(1).span), "::", "'.'");
                return std::nullopt;
            }
            if (!match(TokenKind::Dot)) {
                break;
            }
            if (!check(TokenKind::Ident)) {
                diags_.error("E1016", "expected variant or constant name after '.' in pattern",
                             peek().span);
                return std::nullopt;
            }
        }

        if (segs.size() == 1) {
            if (!segs[0].typeArgs.empty()) {
                diags_.error("E1016", "expected '.Variant' after generic choice name in pattern",
                             peek().span);
                return std::nullopt;
            }
            return ast::MatchPattern{ast::ConstPattern{std::nullopt, segs[0].tok.text},
                                     segs[0].tok.span};
        }

        if (!segs.back().typeArgs.empty()) {
            diags_.error("E1016",
                         "unexpected type arguments on variant or constant name in pattern",
                         segs.back().tok.span);
            return std::nullopt;
        }
        for (size_t i = 0; i + 2 < segs.size(); ++i) {
            if (!segs[i].typeArgs.empty()) {
                diags_.error("E1016", "module path segment cannot take type arguments in pattern",
                             segs[i].tok.span);
                return std::nullopt;
            }
        }

        ast::ChoicePattern cp;
        if (segs.size() >= 3) {
            // `mod.Choice[T].Variant` or `a.b.Choice[T].Variant` (or `a.b.CONST`)
            std::string modPath;
            for (size_t i = 0; i + 2 < segs.size(); ++i) {
                if (i > 0) modPath += ".";
                modPath += segs[i].tok.text;
            }
            cp.moduleAlias = std::move(modPath);
            cp.choiceName = segs[segs.size() - 2].tok.text;
            cp.choiceSpan = segs[segs.size() - 2].tok.span;
            cp.typeArgs = std::move(segs[segs.size() - 2].typeArgs);
            cp.variantName = segs.back().tok.text;
            cp.variantSpan = segs.back().tok.span;
        } else {
            // `Choice[T].Variant` OR `mod.CONST`
            cp.choiceName = segs[0].tok.text;
            cp.choiceSpan = segs[0].tok.span;
            cp.typeArgs = std::move(segs[0].typeArgs);
            cp.variantName = segs[1].tok.text;
            cp.variantSpan = segs[1].tok.span;
        }

        auto looksLikeRecordVariantPattern = [&]() -> bool {
            if (!check(TokenKind::LBrace)) return false;
            int depth = 0;
            size_t off = 0;
            while (peek(off).kind != TokenKind::Eof) {
                const TokenKind k = peek(off).kind;
                if (k == TokenKind::LBrace) {
                    ++depth;
                } else if (k == TokenKind::RBrace) {
                    --depth;
                    if (depth == 0) {
                        const TokenKind after = peek(off + 1).kind;
                        return after == TokenKind::Colon || after == TokenKind::LBrace;
                    }
                }
                ++off;
            }
            return false;
        };

        if (match(TokenKind::LParen)) {
            GroupingGuard gg(*this);
            cp.hasTupleBind = true;
            cp.tupleBindDeref = match(TokenKind::Star);
            cp.tupleBindMutable = match(TokenKind::KwVar);
            if (!cp.tupleBindDeref) {
                cp.tupleBindDeref = match(TokenKind::Star);
            }
            if (!check(TokenKind::Ident)) {
                diags_.error("E1017", "expected binding name inside tuple variant pattern",
                             peek().span);
                return std::nullopt;
            }
            const Token bindTok = advance();
            cp.tupleBindName = bindTok.text;
            cp.tupleBindSpan = bindTok.span;
            if (!expect(TokenKind::RParen, "E1017", "expected ')' to close tuple variant pattern")) {
                return std::nullopt;
            }
        } else if (looksLikeRecordVariantPattern() && match(TokenKind::LBrace)) {
            GroupingGuard gg(*this);
            cp.hasRecordFields = true;
            while (!isAtEnd() && !check(TokenKind::RBrace)) {
                const bool leadMut = match(TokenKind::KwVar);
                if (!check(TokenKind::Ident)) {
                    diags_.error("E1018", "expected field name in record variant pattern",
                                 peek().span);
                    return std::nullopt;
                }
                const Token fTok = advance();
                ast::FieldPatternBind fb;
                fb.fieldName = fTok.text;
                fb.fieldSpan = fTok.span;
                if (match(TokenKind::Colon)) {
                    fb.isMutable = leadMut || match(TokenKind::KwVar);
                    if (!check(TokenKind::Ident)) {
                        diags_.error("E1018", "expected binding name after ':' in pattern",
                                     peek().span);
                        return std::nullopt;
                    }
                    const Token bTok = advance();
                    fb.bindName = bTok.text;
                    fb.bindSpan = bTok.span;
                } else {
                    fb.isMutable = leadMut;
                    fb.bindName = fTok.text;
                    fb.bindSpan = fTok.span;
                }
                cp.fields.push_back(std::move(fb));
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RBrace, "E1018", "expected '}' to close record variant pattern")) {
                return std::nullopt;
            }
        }

        return ast::MatchPattern{std::move(cp), Span::merge(startSpan, previous().span)};
    }

    diags_.error("E1016", "expected match pattern, found " + describeToken(peek()), peek().span);
    return std::nullopt;
}

ast::ExprPtr Parser::parseDoBlockExpr() {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = advance().span; // consume `do`
    auto blk = parseSuiteBlock(startSpan, "'do' block");
    if (!blk) return nullptr;
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, blk->span);
    e->node = std::move(blk);
    return e;
}

ast::ExprPtr Parser::parseZoneExpr() {
    const Span startSpan = peek().span;
    DepthGuard dg(*this, startSpan);
    if (!dg.ok) return nullptr;

    advance(); // consume 'zone'
    if (!check(TokenKind::Ident)) {
        diags_.error("E1041", "expected zone identifier after 'zone'", peek().span);
        return nullptr;
    }
    const Token nameTok = advance();
    auto body = parseSuiteBlock(startSpan, "'zone' block");
    if (!body) return nullptr;
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, body->span);
    e->node = ast::ZoneExpr{nameTok.text, nameTok.span, std::move(body)};
    return e;
}

ast::ExprPtr Parser::parseLoopExpr(std::optional<std::string> label, Span labelSpan,
                                   Span startSpan, bool isWhile) {
    DepthGuard dg(*this, startSpan);
    if (!dg.ok) return nullptr;

    ast::ExprPtr cond;
    if (isWhile) {
        cond = parseExpr(false);
        if (!cond) return nullptr;
    } else if (check(TokenKind::KwWhile)) {
        reportLegacySyntax(peek().span, "loop while", "'while'");
        return nullptr;
    }
    auto body = parseSuiteBlock(startSpan, isWhile ? "'while' loop" : "'loop'");
    if (!body) return nullptr;
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, body->span);
    e->node = ast::LoopExpr{std::move(label), labelSpan, std::move(cond), std::move(body), {}};
    return e;
}

ast::ExprPtr Parser::parseForExpr(std::optional<std::string> label, Span labelSpan,
                                  Span startSpan) {
    DepthGuard dg(*this, startSpan);
    if (!dg.ok) return nullptr;

    const bool isMut = match(TokenKind::KwVar);
    if (!check(TokenKind::Ident)) {
        diags_.error("E1019", "expected loop variable name after 'for'", peek().span);
        return nullptr;
    }
    const Token varTok = advance();
    if (!expect(TokenKind::KwIn, "E1019", "expected 'in' in 'for' loop")) {
        return nullptr;
    }
    auto iter = parseExpr(false);
    if (!iter) return nullptr;
    auto body = parseSuiteBlock(startSpan, "'for' loop");
    if (!body) return nullptr;
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, body->span);
    e->node = ast::ForExpr{std::move(label), labelSpan, isMut, varTok.text, varTok.span,
                           std::move(iter), std::move(body), {}};
    return e;
}

ast::ExprPtr Parser::parseClosureExpr(bool allowRecordLit) {
    DepthGuard dg(*this, peek().span);
    if (!dg.ok) return nullptr;

    const Span startSpan = advance().span; // consume `func`
    if (!expect(TokenKind::LParen, "E1028", "expected '(' after 'func' in closure")) {
        return nullptr;
    }
    ast::ClosureExpr closure;
    {
        GroupingGuard gg(*this);
        while (!isAtEnd() && !check(TokenKind::RParen)) {
            const Span pStart = peek().span;
            const bool pMut = match(TokenKind::KwVar);
            if (!check(TokenKind::Ident)) {
                diags_.error("E1028", "expected closure parameter name", peek().span);
                return nullptr;
            }
            const Token pName = advance();
            ast::TypeExprPtr pType;
            if (match(TokenKind::Colon)) {
                pType = parseType();
                if (!pType) return nullptr;
            }
            closure.params.push_back(ast::ClosureParam{
                pMut, pName.text, pName.span, std::move(pType),
                Span::merge(pStart, previous().span)});
            if (!match(TokenKind::Comma)) break;
        }
    }
    if (!expect(TokenKind::RParen, "E1028", "expected ')' after closure parameters")) {
        return nullptr;
    }
    if (match(TokenKind::Arrow)) {
        closure.returnType = parseType();
        if (!closure.returnType) return nullptr;
    }
    if (isAdjacentFatArrow()) {
        reportLegacySyntax(Span::merge(peek().span, peek(1).span), "=>", "'=' or ':'");
        return nullptr;
    }
    if (match(TokenKind::Eq)) {
        closure.body = parseExpr(allowRecordLit);
        if (!closure.body) return nullptr;
    } else if (check(TokenKind::Colon) || check(TokenKind::LBrace)) {
        auto blk = parseSuiteBlock(startSpan, "closure body");
        if (!blk) return nullptr;
        auto bExpr = std::make_unique<ast::Expr>();
        bExpr->span = blk->span;
        bExpr->node = std::move(blk);
        closure.body = std::move(bExpr);
    } else {
        diags_.error("E1029", "expected '=', ':', or '{' for closure body", peek().span);
        return nullptr;
    }

    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, closure.body->span);
    e->node = std::move(closure);
    return e;
}

ast::ExprPtr Parser::parseBreakExpr(bool allowRecordLit) {
    const Span startSpan = advance().span;
    std::optional<std::string> label;
    Span labelSpan;
    if (!isBraceNewlineBreak() && check(TokenKind::Label)) {
        const Token lbl = advance();
        label = lbl.text;
        labelSpan = lbl.span;
    }
    ast::ExprPtr val;
    if (!isStmtEnd() && canStartExpr(peek().kind)) {
        val = parseExpr(allowRecordLit);
        if (!val) return nullptr;
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, val ? val->span : previous().span);
    e->node = ast::BreakExpr{std::move(label), labelSpan, std::move(val)};
    return e;
}

ast::ExprPtr Parser::parseContinueExpr() {
    const Span startSpan = advance().span;
    std::optional<std::string> label;
    Span labelSpan;
    if (!isBraceNewlineBreak() && check(TokenKind::Label)) {
        const Token lbl = advance();
        label = lbl.text;
        labelSpan = lbl.span;
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, previous().span);
    e->node = ast::ContinueExpr{std::move(label), labelSpan};
    return e;
}

ast::ExprPtr Parser::parseReturnExpr(bool allowRecordLit) {
    const Span startSpan = advance().span;
    ast::ExprPtr val;
    if (!isStmtEnd() && canStartExpr(peek().kind)) {
        val = parseExpr(allowRecordLit);
        if (!val) return nullptr;
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, val ? val->span : previous().span);
    e->node = ast::ReturnExpr{std::move(val), {}};
    return e;
}

bool Parser::looksLikeDispatchExpr() const noexcept {
    if (!checkIdent("dispatch")) {
        return false;
    }
    // Scan ahead on the same logical line for `in [@label`
    int parenDepth = 0;
    int bracketDepth = 0;
    for (size_t i = 1; i < 64; ++i) {
        const Token &t = peek(i);
        if (t.kind == TokenKind::Eof || t.kind == TokenKind::Newline ||
            t.kind == TokenKind::Semicolon || t.kind == TokenKind::Dedent) {
            return false;
        }
        if (t.kind == TokenKind::LParen) {
            ++parenDepth;
        } else if (t.kind == TokenKind::RParen) {
            if (parenDepth == 0) return false;
            --parenDepth;
        } else if (t.kind == TokenKind::LBracket) {
            ++bracketDepth;
        } else if (t.kind == TokenKind::RBracket) {
            if (bracketDepth == 0) return false;
            --bracketDepth;
        } else if (parenDepth == 0 && bracketDepth == 0 && t.kind == TokenKind::KwIn) {
            return peek(i + 1).kind == TokenKind::LBracket &&
                   (peek(i + 2).kind == TokenKind::Label || peek(i + 2).kind == TokenKind::RBracket);
        }
    }
    return false;
}

ast::ExprPtr Parser::parseDispatchExpr() {
    const Span startSpan = advance().span; // consume `dispatch`
    auto idxExpr = parseExpr(false);
    if (!idxExpr) return nullptr;

    if (!expect(TokenKind::KwIn, "E1098", "expected 'in' after dispatch index expression")) {
        return nullptr;
    }
    if (!expect(TokenKind::LBracket, "E1098",
                "expected '[' followed by '@label' targets in 'dispatch'")) {
        return nullptr;
    }

    ast::DispatchExpr disp;
    disp.indexExpr = std::move(idxExpr);
    {
        GroupingGuard gg(*this);
        while (!isAtEnd() && !check(TokenKind::RBracket)) {
            if (!check(TokenKind::Label)) {
                diags_.error("E1098", "expected '@label' target inside 'dispatch' target list",
                             peek().span);
                return nullptr;
            }
            const Token lbl = advance();
            disp.targets.push_back(lbl.text);
            disp.targetSpans.push_back(lbl.span);
            if (!match(TokenKind::Comma)) break;
        }
    }
    if (!expect(TokenKind::RBracket, "E1098", "expected ']' after 'dispatch' target list")) {
        return nullptr;
    }

    bool isBraceDispatch = false;
    bool isFlatEndDispatch = false;
    ast::BlockStyle style = ast::BlockStyle::Indent;
    std::optional<BraceBlockGuard> bg;
    if (match(TokenKind::LBrace)) {
        isBraceDispatch = true;
        style = ast::BlockStyle::Braces;
        bg.emplace(*this);
        skipLineSeparators();
    } else {
        if (!expect(TokenKind::Colon, "E1098", "expected ':' or '{' after 'dispatch' header")) {
            return nullptr;
        }
        skipLineSeparators();
        if (match(TokenKind::Indent)) {
            style = ast::BlockStyle::Indent;
            warnNonBraceBlock(startSpan, ast::BlockStyle::Indent);
        } else {
            isFlatEndDispatch = true;
            style = ast::BlockStyle::End;
            warnNonBraceBlock(startSpan, ast::BlockStyle::End);
        }
    }

    auto atDispatchEnd = [&]() -> bool {
        if (isAtEnd()) return true;
        if (isBraceDispatch) return check(TokenKind::RBrace);
        if (isFlatEndDispatch) return checkContextualEnd();
        return check(TokenKind::Dedent) || checkContextualEnd();
    };

    disp.blockStyle = style;
    ++dispatchDepth_;
    while (!atDispatchEnd()) {
        skipLineSeparators();
        if (atDispatchEnd()) break;
        const size_t beforePos = pos_;
        const Span armStart = peek().span;
        if (!check(TokenKind::Label)) {
            diags_.error("E1098", "expected '@label:' arm inside 'dispatch' block", peek().span);
            synchronizeLine();
            if (pos_ == beforePos && !atDispatchEnd()) advance();
            continue;
        }
        const Token lbl = advance();
        auto blk = parseSuiteBlock(armStart, "'dispatch' arm", true, true);
        if (!blk) {
            --dispatchDepth_;
            return nullptr;
        }
        disp.arms.push_back(
            ast::DispatchArm{lbl.text, lbl.span, std::move(blk),
                             Span::merge(armStart, previous().span)});
        if (pos_ == beforePos && !atDispatchEnd()) advance();
        skipLineSeparators();
    }
    --dispatchDepth_;

    Span endSpan = previous().span;
    if (isBraceDispatch) {
        bg.reset();
        if (!expect(TokenKind::RBrace, "E1098", "expected '}' to close 'dispatch' block")) {
            return nullptr;
        }
        endSpan = previous().span;
    } else if (isFlatEndDispatch) {
        if (checkContextualEnd()) {
            endSpan = advance().span;
            skipLineSeparators();
        } else {
            diags_.error("E1098", "expected 'end' to close 'dispatch' block", peek().span);
            return nullptr;
        }
    } else {
        endSpan = check(TokenKind::Dedent) ? advance().span : previous().span;
        if (checkContextualEnd()) {
            endSpan = advance().span;
            disp.blockStyle = ast::BlockStyle::End;
            skipLineSeparators();
        }
    }

    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, endSpan);
    e->node = std::move(disp);
    return e;
}

ast::ExprPtr Parser::parseJumpExpr(bool isAddr) {
    const Span startSpan = advance().span; // consume `jump` or `jump_addr`
    ast::ExprPtr target;
    if (isAddr) {
        if (!expect(TokenKind::LParen, "E1098", "expected '(' after 'jump_addr'")) {
            return nullptr;
        }
        {
            GroupingGuard gg(*this);
            target = parseExpr();
            if (!target) return nullptr;
        }
        if (!expect(TokenKind::RParen, "E1098", "expected ')' after 'jump_addr' argument")) {
            return nullptr;
        }
    } else {
        target = parseExpr();
        if (!target) return nullptr;
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, previous().span);
    e->node = ast::JumpExpr{std::move(target), isAddr};
    return e;
}

ast::ExprPtr Parser::parseDispatchAddrExpr() {
    const Span startSpan = advance().span; // consume `dispatch_addr`
    if (!expect(TokenKind::LParen, "E1098", "expected '(' after 'dispatch_addr'")) {
        return nullptr;
    }
    Token lbl;
    {
        GroupingGuard gg(*this);
        if (!check(TokenKind::Label)) {
            diags_.error("E1098", "expected '@label' argument in 'dispatch_addr(@label)'",
                         peek().span);
            return nullptr;
        }
        lbl = advance();
    }
    if (!expect(TokenKind::RParen, "E1098", "expected ')' after 'dispatch_addr' argument")) {
        return nullptr;
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, previous().span);
    e->node = ast::DispatchAddrExpr{lbl.text, lbl.span};
    return e;
}

ast::ExprPtr Parser::parseAsmExpr() {
    const Span startSpan = advance().span; // consume `asm`
    ast::AsmExpr asmExpr;

    // Optional modifiers: `volatile`, `pure`, `alignstack`, `intel`, `att`
    while (check(TokenKind::Ident)) {
        if (matchIdent("volatile")) {
            asmExpr.isVolatile = true;
        } else if (matchIdent("pure")) {
            asmExpr.isPure = true;
        } else if (matchIdent("alignstack")) {
            asmExpr.isAlignStack = true;
        } else if (matchIdent("intel")) {
            asmExpr.hasIntel = true;
            asmExpr.intelSpan = previous().span;
        } else if (matchIdent("att")) {
            asmExpr.hasAtt = true;
            asmExpr.attSpan = previous().span;
        } else {
            break;
        }
    }

    if (!expect(TokenKind::LBrace, "E1095", "expected '{' to start inline assembly template")) {
        return nullptr;
    }
    {
        GroupingGuard gg(*this);
        while (!isAtEnd() && !check(TokenKind::RBrace)) {
            if (!check(TokenKind::StringLiteral)) {
                diags_.error("E1096", "expected string literal instruction inside 'asm { ... }'",
                             peek().span);
                return nullptr;
            }
            const Token t = advance();
            asmExpr.templates.push_back(t.text);
            asmExpr.templateSpans.push_back(t.span);
            match(TokenKind::Comma);
        }
    }
    if (!expect(TokenKind::RBrace, "E1096", "expected '}' to close inline assembly template")) {
        return nullptr;
    }

    // Optional clauses: `in(...)`, `out(...)`, `inout(...)`, `clobber(...)`
    while (!isAtEnd() && !check(TokenKind::Newline) && !check(TokenKind::Dedent) &&
           !isBraceNewlineBreak()) {
        if (match(TokenKind::KwIn)) {
            if (!expect(TokenKind::LParen, "E1097", "expected '(' after 'in' in asm")) {
                return nullptr;
            }
            GroupingGuard gg(*this);
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                const Span iStart = peek().span;
                std::optional<std::string> opName;
                Span opNameSpan{};
                if (check(TokenKind::Ident) && peek(1).kind == TokenKind::Colon) {
                    const Token nTok = advance();
                    advance(); // ':'
                    opName = nTok.text;
                    opNameSpan = nTok.span;
                }
                if (!check(TokenKind::StringLiteral)) {
                    diags_.error("E1097", "expected constraint string in asm 'in(...)'", peek().span);
                    return nullptr;
                }
                const Token cTok = advance();
                if (!expect(TokenKind::LParen, "E1097", "expected '(' after asm input constraint")) {
                    return nullptr;
                }
                auto val = parseExpr();
                if (!val) return nullptr;
                if (!expect(TokenKind::RParen, "E1097", "expected ')' after asm input value")) {
                    return nullptr;
                }
                asmExpr.inputs.push_back(ast::AsmInput{
                    std::move(opName), opNameSpan, cTok.text, cTok.span, std::move(val),
                    Span::merge(iStart, previous().span)});
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RParen, "E1097", "expected ')' to close asm 'in(...)'")) {
                return nullptr;
            }
        } else if (matchIdent("out")) {
            if (!expect(TokenKind::LParen, "E1097", "expected '(' after 'out' in asm")) {
                return nullptr;
            }
            GroupingGuard gg(*this);
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                const Span oStart = peek().span;
                std::optional<std::string> opName;
                Span opNameSpan{};
                if (check(TokenKind::Ident) && peek(1).kind == TokenKind::Colon) {
                    const Token nTok = advance();
                    advance(); // ':'
                    opName = nTok.text;
                    opNameSpan = nTok.span;
                }
                if (!check(TokenKind::StringLiteral)) {
                    diags_.error("E1097", "expected constraint string in asm 'out(...)'",
                                 peek().span);
                    return nullptr;
                }
                const Token cTok = advance();
                if (!expect(TokenKind::Colon, "E1097", "expected ':' after asm output constraint")) {
                    return nullptr;
                }
                auto ty = parseType();
                if (!ty) return nullptr;
                asmExpr.outputs.push_back(ast::AsmOutput{
                    std::move(opName), opNameSpan, cTok.text, cTok.span, std::move(ty),
                    Span::merge(oStart, previous().span)});
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RParen, "E1097", "expected ')' to close asm 'out(...)'")) {
                return nullptr;
            }
        } else if (matchIdent("inout")) {
            if (!expect(TokenKind::LParen, "E1097", "expected '(' after 'inout' in asm")) {
                return nullptr;
            }
            GroupingGuard gg(*this);
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                const Span ioStart = peek().span;
                std::optional<std::string> opName;
                Span opNameSpan{};
                if (check(TokenKind::Ident) && peek(1).kind == TokenKind::Colon) {
                    const Token nTok = advance();
                    advance(); // ':'
                    opName = nTok.text;
                    opNameSpan = nTok.span;
                }
                if (!check(TokenKind::StringLiteral)) {
                    diags_.error("E1097", "expected constraint string in asm 'inout(...)'",
                                 peek().span);
                    return nullptr;
                }
                const Token cTok = advance();
                if (!expect(TokenKind::LParen, "E1097",
                            "expected '(' after asm inout constraint")) {
                    return nullptr;
                }
                auto val = parseExpr();
                if (!val) return nullptr;
                if (!expect(TokenKind::RParen, "E1097", "expected ')' after asm inout value")) {
                    return nullptr;
                }
                asmExpr.inouts.push_back(ast::AsmInOut{
                    std::move(opName), opNameSpan, cTok.text, cTok.span, std::move(val),
                    Span::merge(ioStart, previous().span)});
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RParen, "E1097", "expected ')' to close asm 'inout(...)'")) {
                return nullptr;
            }
        } else if (matchIdent("clobber")) {
            if (!expect(TokenKind::LParen, "E1097", "expected '(' after 'clobber' in asm")) {
                return nullptr;
            }
            GroupingGuard gg(*this);
            while (!isAtEnd() && !check(TokenKind::RParen)) {
                if (!check(TokenKind::StringLiteral)) {
                    diags_.error("E1097", "expected clobber string in asm 'clobber(...)'",
                                 peek().span);
                    return nullptr;
                }
                const Token cTok = advance();
                asmExpr.clobbers.push_back(ast::AsmClobber{cTok.text, cTok.span});
                if (!match(TokenKind::Comma)) break;
            }
            if (!expect(TokenKind::RParen, "E1097", "expected ')' to close asm 'clobber(...)'")) {
                return nullptr;
            }
        } else {
            break;
        }
    }

    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, previous().span);
    e->node = std::move(asmExpr);
    return e;
}

ast::ExprPtr Parser::parseArrayLitOrRepeat() {
    const Span startSpan = advance().span; // consume '['
    GroupingGuard gg(*this);

    if (match(TokenKind::RBracket)) {
        diags_.error("E1050", "empty array literal '[]' is not allowed",
                     Span::merge(startSpan, previous().span));
        return nullptr;
    }

    auto first = parseExpr();
    if (!first) return nullptr;

    if (match(TokenKind::Semicolon)) {
        auto count = parseExpr();
        if (!count) return nullptr;
        const Span countSpan = count->span;
        if (!expect(TokenKind::RBracket, "E1050", "expected ']' to close array repeat literal")) {
            return nullptr;
        }
        auto e = std::make_unique<ast::Expr>();
        e->span = Span::merge(startSpan, previous().span);
        e->node = ast::ArrayRepeatExpr{std::move(first), std::move(count), countSpan};
        return e;
    }

    std::vector<ast::ExprPtr> elems;
    elems.push_back(std::move(first));
    while (match(TokenKind::Comma)) {
        if (check(TokenKind::RBracket)) break;
        auto elem = parseExpr();
        if (!elem) return nullptr;
        elems.push_back(std::move(elem));
    }
    if (!expect(TokenKind::RBracket, "E1050", "expected ']' to close array literal")) {
        return nullptr;
    }
    auto e = std::make_unique<ast::Expr>();
    e->span = Span::merge(startSpan, previous().span);
    e->node = ast::ArrayLitExpr{std::move(elems)};
    return e;
}

ast::ExprPtr Parser::parseFStringExpr(const Token &tok) {
    DepthGuard dg(*this, tok.span);
    if (!dg.ok) return nullptr;

    usesFString_ = true;
    ast::FStringExpr fstr;
    const std::string &raw = tok.text;
    const uint32_t contentBase = tok.span.begin + 2; // skip `f"`
    size_t i = 0;
    std::string litBuf;
    uint32_t litStart = contentBase;

    auto flushLit = [&](uint32_t endOff) {
        if (!litBuf.empty()) {
            ast::FStringPart part;
            part.isExpr = false;
            part.literal = std::move(litBuf);
            part.span = Span{tok.span.fileId, litStart, endOff};
            fstr.parts.push_back(std::move(part));
            litBuf.clear();
        }
    };

    while (i < raw.size()) {
        const char c = raw[i];
        if (c == '\\' && i + 1 < raw.size()) {
            const char esc = raw[i + 1];
            switch (esc) {
            case 'n': litBuf.push_back('\n'); i += 2; break;
            case 'r': litBuf.push_back('\r'); i += 2; break;
            case 't': litBuf.push_back('\t'); i += 2; break;
            case '\\': litBuf.push_back('\\'); i += 2; break;
            case '"': litBuf.push_back('"'); i += 2; break;
            case '0': litBuf.push_back('\0'); i += 2; break;
            case 'x':
                if (i + 3 < raw.size() && hexVal(raw[i + 2]) >= 0 && hexVal(raw[i + 3]) >= 0) {
                    const int v = (hexVal(raw[i + 2]) << 4) | hexVal(raw[i + 3]);
                    litBuf.push_back(static_cast<char>(v));
                    i += 4;
                } else {
                    diags_.error("E0008", "invalid '\\xHH' escape in formatted string",
                                 Span{tok.span.fileId, contentBase + static_cast<uint32_t>(i),
                                      contentBase + static_cast<uint32_t>(i + 2)});
                    i += 2;
                }
                break;
            default:
                diags_.error("E0008", std::string("unknown escape '\\") + esc +
                                          "' in formatted string",
                             Span{tok.span.fileId, contentBase + static_cast<uint32_t>(i),
                                  contentBase + static_cast<uint32_t>(i + 2)});
                i += 2;
                break;
            }
            continue;
        }
        if (c == '{') {
            if (i + 1 < raw.size() && raw[i + 1] == '{') {
                litBuf.push_back('{');
                i += 2;
                continue;
            }
            flushLit(contentBase + static_cast<uint32_t>(i));
            const size_t exprStart = i + 1;
            int depth = 1;
            ++i;
            while (i < raw.size() && depth > 0) {
                if (raw[i] == '{') {
                    ++depth;
                    ++i;
                } else if (raw[i] == '}') {
                    --depth;
                    if (depth == 0) break;
                    ++i;
                } else if (raw[i] == '"') {
                    ++i;
                    while (i < raw.size() && raw[i] != '"') {
                        if (raw[i] == '\\' && i + 1 < raw.size()) i += 2;
                        else ++i;
                    }
                    if (i < raw.size()) ++i;
                } else {
                    ++i;
                }
            }
            const size_t exprEnd = i;
            if (i < raw.size() && raw[i] == '}') {
                ++i;
            }
            const std::string_view exprSrc(raw.data() + exprStart, exprEnd - exprStart);
            const uint32_t exprBase = contentBase + static_cast<uint32_t>(exprStart);
            const Span exprSpan{tok.span.fileId, exprBase,
                                contentBase + static_cast<uint32_t>(exprEnd)};
            if (exprSrc.find_first_not_of(" \t\r\n") == std::string_view::npos) {
                diags_.error("E1093", "empty interpolation '{}' in formatted string", exprSpan);
            } else {
                Lexer subLexer(tok.span.fileId, exprSrc, diags_, exprBase, false);
                auto subTokens = subLexer.tokenize();
                Parser subParser(subTokens, diags_, depth_);
                auto subExpr = subParser.parseStandaloneExpr();
                if (subParser.usesFString_) {
                    usesFString_ = true;
                }
                if (subExpr) {
                    ast::FStringPart part;
                    part.isExpr = true;
                    part.expr = std::move(subExpr);
                    part.span = exprSpan;
                    fstr.parts.push_back(std::move(part));
                }
            }
            litStart = contentBase + static_cast<uint32_t>(i);
            continue;
        }
        if (c == '}') {
            if (i + 1 < raw.size() && raw[i + 1] == '}') {
                litBuf.push_back('}');
                i += 2;
                continue;
            }
            diags_.error("E1094", "unmatched '}' in formatted string (use '}}' for a literal '}')",
                         Span{tok.span.fileId, contentBase + static_cast<uint32_t>(i),
                              contentBase + static_cast<uint32_t>(i + 1)});
            ++i;
            continue;
        }
        litBuf.push_back(c);
        ++i;
    }
    flushLit(contentBase + static_cast<uint32_t>(raw.size()));

    auto e = std::make_unique<ast::Expr>();
    e->span = tok.span;
    e->node = std::move(fstr);
    return e;
}

} // namespace stag
