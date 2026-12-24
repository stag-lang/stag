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

#pragma once

#include "stag/Ast.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Token.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace stag {

class Parser {
public:
    static constexpr uint32_t kMaxNestingDepth = 256;

    Parser(const std::vector<Token> &tokens, DiagnosticEngine &diags,
           uint32_t initialDepth = 0, bool allowLegacyBlocks = false,
           bool suppressLegacyBlockWarning = false) noexcept;

    [[nodiscard]] ast::Program parseProgram();
    [[nodiscard]] ast::ExprPtr parseStandaloneExpr();

private:
    struct DepthGuard {
        Parser &parser;
        bool ok = true;
        explicit DepthGuard(Parser &p, Span span);
        ~DepthGuard();
    };

    struct GroupingGuard {
        Parser &parser;
        explicit GroupingGuard(Parser &p) noexcept : parser(p) { ++parser.groupingDepth_; }
        ~GroupingGuard() noexcept { --parser.groupingDepth_; }
    };

    struct BraceBlockGuard {
        Parser &parser;
        uint32_t savedGroupingDepth = 0;
        explicit BraceBlockGuard(Parser &p) noexcept
            : parser(p), savedGroupingDepth(p.groupingDepth_) {
            ++parser.braceBlockDepth_;
            parser.groupingDepth_ = 0;
        }
        ~BraceBlockGuard() noexcept {
            --parser.braceBlockDepth_;
            parser.groupingDepth_ = savedGroupingDepth;
        }
    };

    [[nodiscard]] const Token &peek(size_t offset = 0) const noexcept;
    [[nodiscard]] const Token &previous() const noexcept;
    [[nodiscard]] bool isAtEnd() const noexcept;
    [[nodiscard]] bool check(TokenKind kind) const noexcept;
    [[nodiscard]] bool checkIdent(std::string_view text) const noexcept;
    [[nodiscard]] bool checkContextualEnd(size_t offset = 0) const noexcept;
    [[nodiscard]] bool isBraceNewlineBreak() const noexcept;
    [[nodiscard]] bool isAdjacentColonColon(size_t offset = 0) const noexcept;
    [[nodiscard]] bool isAdjacentFatArrow(size_t offset = 0) const noexcept;
    const Token &advance() noexcept;
    bool match(TokenKind kind) noexcept;
    bool matchIdent(std::string_view text) noexcept;
    void skipNewlines() noexcept;
    void skipLineSeparators() noexcept;
    bool consumeLineEnd(const char *code, const char *message);
    void reportLegacySyntax(Span span, const char *legacyForm, const char *replacement);
    void warnNonBraceBlock(Span span, ast::BlockStyle style);
    [[nodiscard]] bool looksLikeTypeArgs(size_t offset, bool allowRecordLit) const noexcept;
    [[nodiscard]] bool looksLikeRecordLitAfter(size_t lbraceOffset,
                                               bool allowRecordLit = true) const noexcept;
    [[nodiscard]] bool looksLikeTupleDestruct() const noexcept;
    [[nodiscard]] bool isStmtEnd() const noexcept;
    bool expect(TokenKind kind, const char *code, const char *message,
                std::vector<std::string> helps = {});
    [[nodiscard]] std::string describeToken(const Token &tok) const;

    void synchronizeTopLevel() noexcept;
    void synchronizeLine() noexcept;

    std::optional<ast::TraitRef> parseTraitRef();
    bool parseTypeParamList(std::vector<ast::GenericParam> &out);
    bool parseTypeArgList(std::vector<ast::TypeExprPtr> &out);

    std::optional<ast::ImportDecl> parseImportDecl(Span startSpan);
    std::optional<ast::ConstDecl> parseConstDecl(bool isPub, Span startSpan);
    std::optional<ast::StaticDecl> parseStaticDecl(bool isPub, bool isMutable, Span startSpan);
    std::optional<ast::ExternGlobalDecl> parseExternGlobalDecl(bool isPub, bool isMutable,
                                                               Span startSpan);
    std::optional<CallingConv> parseCallingConv(bool &hadExplicit);
    std::optional<ast::RecordDecl> parseRecordDecl(bool isPub, bool isExtern, bool isUnion,
                                                   bool isPacked, Span startSpan,
                                                   std::vector<ast::OnDecl> &inlineMethodsOut);
    std::optional<ast::ChoiceDecl> parseChoiceDecl(bool isPub, Span startSpan,
                                                   std::vector<ast::OnDecl> &inlineMethodsOut);
    std::optional<ast::TraitDecl> parseTraitDecl(bool isPub, Span startSpan);
    std::optional<ast::OnDecl> parseAttachDecl(Span startSpan);
    std::optional<ast::TestDecl> parseTestDecl(Span startSpan);
    bool parseHints(std::vector<ast::HintAttr> &out);
    std::optional<ast::FnDecl> parseFnDecl(bool isExtern, bool isPub, bool allowSelf, bool isConst,
                                           CallingConv callingConv, Span startSpan,
                                           bool allowBodyless = false);
    ast::TypeExprPtr parseType();

    // Parse `{ ... }` (official), or deprecated `: NEWLINE INDENT ... DEDENT`, `: ... end`, or `: inline_stmt`
    std::unique_ptr<ast::BlockExpr> parseSuiteBlock(Span headerSpan, const char *context,
                                                    bool consumeTrailingEnd = true,
                                                    bool allowInlineColon = false);
    std::unique_ptr<ast::BlockExpr> parseIndentedBlock(Span startSpan);
    std::unique_ptr<ast::BlockExpr> parseBraceIndentedBlock(Span startSpan, uint32_t bodyCol);
    std::unique_ptr<ast::BlockExpr> parseBraceBlock(Span startSpan);
    std::unique_ptr<ast::BlockExpr> parseEndBlock(Span startSpan, bool stopAtElifElse);
    std::unique_ptr<ast::BlockExpr> parseInlineBlock(Span startSpan);
    [[nodiscard]] uint32_t columnOfSpanStart(uint32_t offset) const noexcept;
    void parseStmtIntoBlock(ast::BlockExpr &block);
    ast::StmtPtr parseVarBindingStmt();
    ast::StmtPtr parseColonEqBindingStmt();
    ast::StmtPtr parseTupleDestructStmt();
    std::optional<ast::DestructItem> parseDestructItem();
    ast::StmtPtr parseDeferStmt();

    bool parseCallArgs(std::vector<ast::ExprPtr> &args,
                       std::vector<std::optional<std::string>> &argNames,
                       std::vector<Span> &argNameSpans, const char *closeErrCode,
                       const char *closeErrMsg);

    ast::ExprPtr parseExpr(bool allowRecordLit = true);
    ast::ExprPtr parsePrecedence(int minPrec, bool allowRecordLit);
    ast::ExprPtr parseUnary(bool allowRecordLit);
    ast::ExprPtr parsePostfix(bool allowRecordLit);
    ast::ExprPtr parsePrimary(bool allowRecordLit);
    ast::ExprPtr parseIfExpr(bool allowOuterEnd = true, bool allowRecordLit = true);
    ast::ExprPtr parseMatchExpr();
    ast::ExprPtr parseDoBlockExpr();
    ast::ExprPtr parseZoneExpr();
    std::optional<ast::MatchPattern> parseMatchPattern();
    ast::ExprPtr parseLoopExpr(std::optional<std::string> label, Span labelSpan, Span startSpan,
                               bool isWhile);
    ast::ExprPtr parseForExpr(std::optional<std::string> label, Span labelSpan, Span startSpan);
    ast::ExprPtr parseClosureExpr(bool allowRecordLit);
    ast::ExprPtr parseBreakExpr(bool allowRecordLit = true);
    ast::ExprPtr parseContinueExpr();
    ast::ExprPtr parseReturnExpr(bool allowRecordLit = true);
    ast::ExprPtr parseDispatchExpr();
    ast::ExprPtr parseJumpExpr(bool isAddr);
    ast::ExprPtr parseDispatchAddrExpr();
    ast::ExprPtr parseAsmExpr();
    [[nodiscard]] bool looksLikeDispatchExpr() const noexcept;
    ast::ExprPtr parseArrayLitOrRepeat();
    ast::ExprPtr parseFStringExpr(const Token &tok);

    [[nodiscard]] bool canStartExpr(TokenKind kind) const noexcept;

    const std::vector<Token> &tokens_;
    DiagnosticEngine &diags_;
    size_t pos_ = 0;
    uint32_t depth_ = 0;
    uint32_t groupingDepth_ = 0;
    uint32_t braceBlockDepth_ = 0;
    uint32_t dispatchDepth_ = 0;
    bool depthErrorReported_ = false;
    bool usesFString_ = false;
    bool allowLegacyBlocks_ = false;
    bool suppressLegacyBlockWarning_ = false;
    bool warnedNonBraceBlock_ = false;
};

} // namespace stag
