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

#include "stag/FormatConfig.hpp"

#include <cctype>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <variant>

namespace stag {

namespace {

// Minimal, strict RFC-8259 JSON parser for `format.json` (zero external dependencies).
class JsonParser {
public:
    explicit JsonParser(std::string_view src) noexcept : src_(src) {}

    bool parseObject(FormatConfig &cfg, std::string &err) {
        skipWs();
        if (!consume('{')) {
            err = "format.json must contain a top-level JSON object '{ ... }'";
            return false;
        }
        skipWs();
        if (consume('}')) {
            skipWs();
            if (pos_ != src_.size()) {
                err = "unexpected trailing content after JSON object";
                return false;
            }
            return true;
        }
        while (true) {
            skipWs();
            std::string key;
            if (!parseString(key, err)) return false;
            skipWs();
            if (!consume(':')) {
                err = "expected ':' after key '" + key + "' in format.json";
                return false;
            }
            skipWs();
            if (!parseKeyValue(key, cfg, err)) return false;
            skipWs();
            if (consume(',')) {
                skipWs();
                // Allow trailing comma? Strictly reject for clean JSON, or handle closing '}' cleanly.
                if (peek() == '}') {
                    advance();
                    break;
                }
                continue;
            }
            if (consume('}')) {
                break;
            }
            err = "expected ',' or '}' in format.json near key '" + key + "'";
            return false;
        }
        skipWs();
        if (pos_ != src_.size()) {
            err = "unexpected trailing characters after format.json object";
            return false;
        }
        return true;
    }

private:
    char peek() const noexcept { return pos_ < src_.size() ? src_[pos_] : '\0'; }
    char advance() noexcept { return pos_ < src_.size() ? src_[pos_++] : '\0'; }

    bool consume(char c) noexcept {
        if (peek() == c) {
            ++pos_;
            return true;
        }
        return false;
    }

    void skipWs() noexcept {
        while (pos_ < src_.size()) {
            const char c = src_[pos_];
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                ++pos_;
            } else {
                break;
            }
        }
    }

    bool parseString(std::string &out, std::string &err) {
        if (!consume('"')) {
            err = "expected string literal in format.json";
            return false;
        }
        out.clear();
        while (pos_ < src_.size()) {
            const char c = advance();
            if (c == '"') return true;
            if (c == '\\') {
                if (pos_ >= src_.size()) {
                    err = "unterminated escape in format.json string";
                    return false;
                }
                const char esc = advance();
                switch (esc) {
                case '"': out.push_back('"'); break;
                case '\\': out.push_back('\\'); break;
                case '/': out.push_back('/'); break;
                case 'b': out.push_back('\b'); break;
                case 'f': out.push_back('\f'); break;
                case 'n': out.push_back('\n'); break;
                case 'r': out.push_back('\r'); break;
                case 't': out.push_back('\t'); break;
                default:
                    err = std::string("unsupported escape '\\") + esc + "' in format.json";
                    return false;
                }
            } else if (static_cast<unsigned char>(c) < 0x20) {
                err = "unescaped control character in format.json string";
                return false;
            } else {
                out.push_back(c);
            }
        }
        err = "unterminated string literal in format.json";
        return false;
    }

    bool parseInt(int &out, std::string &err) {
        bool neg = false;
        if (consume('-')) neg = true;
        if (!std::isdigit(static_cast<unsigned char>(peek()))) {
            err = "expected integer value in format.json";
            return false;
        }
        int64_t val = 0;
        while (std::isdigit(static_cast<unsigned char>(peek()))) {
            val = val * 10 + (advance() - '0');
            if (val > 10000000) {
                err = "integer value out of range in format.json";
                return false;
            }
        }
        if (neg) val = -val;
        out = static_cast<int>(val);
        return true;
    }

    bool parseBool(bool &out, std::string &err) {
        if (src_.substr(pos_).starts_with("true")) {
            pos_ += 4;
            out = true;
            return true;
        }
        if (src_.substr(pos_).starts_with("false")) {
            pos_ += 5;
            out = false;
            return true;
        }
        err = "expected boolean ('true' or 'false') in format.json";
        return false;
    }

    static bool parseNaming(std::string_view v, NamingPolicy &out) noexcept {
        if (v == "any") { out = NamingPolicy::Any; return true; }
        if (v == "snake_case") { out = NamingPolicy::SnakeCase; return true; }
        if (v == "camelCase") { out = NamingPolicy::CamelCase; return true; }
        if (v == "PascalCase") { out = NamingPolicy::PascalCase; return true; }
        if (v == "UPPER_SNAKE") { out = NamingPolicy::UpperSnake; return true; }
        return false;
    }

    bool parseKeyValue(const std::string &key, FormatConfig &cfg, std::string &err) {
        if (key == "block_style") {
            std::string v;
            if (!parseString(v, err)) return false;
            if (v == "braces" || v == "any") {
                cfg.blockStyle = BlockStylePolicy::Braces;
                return true;
            }
            if (v == "indent" || v == "end") {
                err = "'block_style' cannot select legacy '" + v +
                      "' in format.json; brace-delimited '{ ... }' is the official Stag block "
                      "syntax and format.json only configures formatting cleanliness";
                return false;
            }
            err = "invalid 'block_style' value '" + v +
                  "' (brace-delimited '{ ... }' is the sole official block syntax)";
            return false;
        }
        if (key == "semicolons") {
            std::string v;
            if (!parseString(v, err)) return false;
            if (v == "optional") cfg.semicolons = SemicolonPolicy::Optional;
            else if (v == "required") cfg.semicolons = SemicolonPolicy::Required;
            else if (v == "forbidden") cfg.semicolons = SemicolonPolicy::Forbidden;
            else {
                err = "invalid 'semicolons' value '" + v +
                      "' (expected 'optional', 'required', or 'forbidden')";
                return false;
            }
            return true;
        }
        if (key == "indent_style") {
            std::string v;
            if (!parseString(v, err)) return false;
            if (v == "spaces") cfg.indentStyle = IndentStylePolicy::Spaces;
            else if (v == "tabs") cfg.indentStyle = IndentStylePolicy::Tabs;
            else {
                err = "invalid 'indent_style' value '" + v + "' (expected 'spaces' or 'tabs')";
                return false;
            }
            return true;
        }
        if (key == "indent_width") {
            int n = 0;
            if (!parseInt(n, err)) return false;
            if (n < 1 || n > 16) {
                err = "'indent_width' must be between 1 and 16";
                return false;
            }
            cfg.indentWidth = n;
            return true;
        }
        if (key == "max_line_length") {
            int n = 0;
            if (!parseInt(n, err)) return false;
            if (n < 0) { err = "'max_line_length' cannot be negative"; return false; }
            cfg.maxLineLength = n;
            return true;
        }
        if (key == "max_fn_statements") {
            int n = 0;
            if (!parseInt(n, err)) return false;
            if (n < 0) { err = "'max_fn_statements' cannot be negative"; return false; }
            cfg.maxFnStatements = n;
            return true;
        }
        if (key == "max_fn_params") {
            int n = 0;
            if (!parseInt(n, err)) return false;
            if (n < 0) { err = "'max_fn_params' cannot be negative"; return false; }
            cfg.maxFnParams = n;
            return true;
        }
        if (key == "max_nesting_depth") {
            int n = 0;
            if (!parseInt(n, err)) return false;
            if (n < 0) { err = "'max_nesting_depth' cannot be negative"; return false; }
            cfg.maxNestingDepth = n;
            return true;
        }
        if (key == "max_file_lines") {
            int n = 0;
            if (!parseInt(n, err)) return false;
            if (n < 0) { err = "'max_file_lines' cannot be negative"; return false; }
            cfg.maxFileLines = n;
            return true;
        }
        if (key == "require_return_type") return parseBool(cfg.requireReturnType, err);
        if (key == "no_trailing_whitespace") return parseBool(cfg.noTrailingWhitespace, err);
        if (key == "require_final_newline") return parseBool(cfg.requireFinalNewline, err);
        if (key == "disallow_unchecked") return parseBool(cfg.disallowUnchecked, err);
        if (key == "forbid_unused_warnings") return parseBool(cfg.forbidUnusedWarnings, err);
        if (key == "enforce") return parseBool(cfg.enforce, err);
        if (key == "naming_functions") {
            std::string v;
            if (!parseString(v, err)) return false;
            if (!parseNaming(v, cfg.namingFunctions)) {
                err = "invalid 'naming_functions' value '" + v + "'";
                return false;
            }
            return true;
        }
        if (key == "naming_types") {
            std::string v;
            if (!parseString(v, err)) return false;
            if (!parseNaming(v, cfg.namingTypes)) {
                err = "invalid 'naming_types' value '" + v + "'";
                return false;
            }
            return true;
        }
        if (key == "naming_constants") {
            std::string v;
            if (!parseString(v, err)) return false;
            if (!parseNaming(v, cfg.namingConstants)) {
                err = "invalid 'naming_constants' value '" + v + "'";
                return false;
            }
            return true;
        }
        err = "unknown format.json key '" + key + "'";
        return false;
    }

    std::string_view src_;
    size_t pos_ = 0;
};

[[maybe_unused]] const char *blockStyleName(ast::BlockStyle s) noexcept {
    switch (s) {
    case ast::BlockStyle::Indent: return "indent";
    case ast::BlockStyle::Braces: return "braces";
    case ast::BlockStyle::End: return "end";
    }
    return "indent";
}

[[maybe_unused]] const char *blockPolicyName(BlockStylePolicy p) noexcept {
    switch (p) {
    case BlockStylePolicy::Any: return "any";
    case BlockStylePolicy::Indent: return "indent";
    case BlockStylePolicy::Braces: return "braces";
    case BlockStylePolicy::End: return "end";
    }
    return "any";
}

[[maybe_unused]] bool blockStyleMatches(ast::BlockStyle actual, BlockStylePolicy policy) noexcept {
    switch (policy) {
    case BlockStylePolicy::Any: return true;
    case BlockStylePolicy::Indent: return actual == ast::BlockStyle::Indent;
    case BlockStylePolicy::Braces: return actual == ast::BlockStyle::Braces;
    case BlockStylePolicy::End: return actual == ast::BlockStyle::End;
    }
    return true;
}

bool matchesNaming(std::string_view name, NamingPolicy policy) noexcept {
    if (policy == NamingPolicy::Any || name.empty()) return true;
    // Strip leading underscores for private helper conventions
    while (!name.empty() && name.front() == '_') name.remove_prefix(1);
    if (name.empty()) return true;

    switch (policy) {
    case NamingPolicy::Any:
        return true;
    case NamingPolicy::SnakeCase:
        for (char c : name) {
            if (std::isupper(static_cast<unsigned char>(c))) return false;
        }
        return true;
    case NamingPolicy::CamelCase:
        if (std::isupper(static_cast<unsigned char>(name.front()))) return false;
        if (name.find('_') != std::string_view::npos) return false;
        return true;
    case NamingPolicy::PascalCase:
        if (!std::isupper(static_cast<unsigned char>(name.front()))) return false;
        if (name.find('_') != std::string_view::npos) return false;
        return true;
    case NamingPolicy::UpperSnake:
        for (char c : name) {
            if (std::islower(static_cast<unsigned char>(c))) return false;
        }
        return true;
    }
    return true;
}

const char *namingPolicyName(NamingPolicy policy) noexcept {
    switch (policy) {
    case NamingPolicy::Any: return "any";
    case NamingPolicy::SnakeCase: return "snake_case";
    case NamingPolicy::CamelCase: return "camelCase";
    case NamingPolicy::PascalCase: return "PascalCase";
    case NamingPolicy::UpperSnake: return "UPPER_SNAKE";
    }
    return "any";
}

class StyleValidator {
public:
    StyleValidator(const FormatConfig &cfg, FileId fid, DiagnosticEngine &diags)
        : cfg_(cfg), fileId_(fid), diags_(diags) {}

    void validateSourceText(std::string_view src) {
        if (cfg_.requireFinalNewline && !src.empty() && src.back() != '\n') {
            const uint32_t endOff = static_cast<uint32_t>(src.size());
            diags_.error("E5005", "file must end with a trailing newline (required by format.json)",
                         Span{fileId_, endOff > 0 ? endOff - 1 : 0, endOff});
        }

        int lineCount = 0;
        size_t pos = 0;
        while (pos < src.size()) {
            ++lineCount;
            const size_t lineStart = pos;
            while (pos < src.size() && src[pos] != '\n') {
                ++pos;
            }
            size_t lineEnd = pos;
            if (lineEnd > lineStart && src[lineEnd - 1] == '\r') {
                --lineEnd;
            }
            const std::string_view line = src.substr(lineStart, lineEnd - lineStart);

            if (cfg_.maxLineLength > 0 && static_cast<int>(line.size()) > cfg_.maxLineLength) {
                diags_.error("E5003",
                             "line length (" + std::to_string(line.size()) +
                                 ") exceeds format.json max_line_length (" +
                                 std::to_string(cfg_.maxLineLength) + ")",
                             Span{fileId_, static_cast<uint32_t>(lineStart),
                                  static_cast<uint32_t>(lineEnd)});
            }

            if (cfg_.noTrailingWhitespace && !line.empty() &&
                (line.back() == ' ' || line.back() == '\t')) {
                size_t wsStart = line.size();
                while (wsStart > 0 && (line[wsStart - 1] == ' ' || line[wsStart - 1] == '\t')) {
                    --wsStart;
                }
                diags_.error("E5004", "trailing whitespace is forbidden by format.json",
                             Span{fileId_, static_cast<uint32_t>(lineStart + wsStart),
                                  static_cast<uint32_t>(lineEnd)});
            }

            // Check leading indentation style (spaces vs tabs)
            if (!line.empty()) {
                size_t i = 0;
                bool sawTab = false;
                bool sawSpace = false;
                while (i < line.size() && (line[i] == ' ' || line[i] == '\t')) {
                    if (line[i] == '\t') sawTab = true;
                    else sawSpace = true;
                    ++i;
                }
                if (i > 0 && i < line.size()) {
                    if (cfg_.indentStyle == IndentStylePolicy::Spaces && sawTab) {
                        diags_.error("E5006",
                                     "tab indentation is forbidden by format.json (expected spaces)",
                                     Span{fileId_, static_cast<uint32_t>(lineStart),
                                          static_cast<uint32_t>(lineStart + i)});
                    } else if (cfg_.indentStyle == IndentStylePolicy::Tabs && sawSpace) {
                        diags_.error("E5006",
                                     "space indentation is forbidden by format.json (expected tabs)",
                                     Span{fileId_, static_cast<uint32_t>(lineStart),
                                          static_cast<uint32_t>(lineStart + i)});
                    }
                }
            }

            if (pos < src.size() && src[pos] == '\n') {
                ++pos;
            }
        }

        if (cfg_.maxFileLines > 0 && lineCount > cfg_.maxFileLines) {
            diags_.error("E5007",
                         "file has " + std::to_string(lineCount) +
                             " lines, exceeding format.json max_file_lines (" +
                             std::to_string(cfg_.maxFileLines) + ")",
                         Span{fileId_, 0, 0});
        }
    }

    void validateProgram(const ast::Program &prog) {
        for (const auto &imp : prog.imports) {
            checkSemicolon(imp.hasSemicolon, imp.span, "'use' import");
        }
        for (const auto &c : prog.constants) {
            checkSemicolon(c.hasSemicolon, c.span, "'const' declaration");
            checkNaming(c.name, c.nameSpan, cfg_.namingConstants, "constant");
        }
        for (const auto &st : prog.statics) {
            checkSemicolon(st.hasSemicolon, st.span, "'static' declaration");
        }
        for (const auto &eg : prog.externGlobals) {
            checkSemicolon(eg.hasSemicolon, eg.span, "'extern' global");
        }
        for (const auto &rec : prog.records) {
            checkNaming(rec.name, rec.nameSpan, cfg_.namingTypes, "record");
            if (!rec.isOpaque && !rec.fields.empty()) {
                checkBlockStyle(rec.blockStyle, rec.span, "record '" + rec.name + "'");
            }
        }
        for (const auto &ch : prog.choices) {
            checkNaming(ch.name, ch.nameSpan, cfg_.namingTypes, "choice");
            checkBlockStyle(ch.blockStyle, ch.span, "choice '" + ch.name + "'");
        }
        for (const auto &tr : prog.traits) {
            checkNaming(tr.name, tr.nameSpan, cfg_.namingTypes, "trait");
            if (!tr.methods.empty() || !tr.assocTypes.empty()) {
                checkBlockStyle(tr.blockStyle, tr.span, "trait '" + tr.name + "'");
            }
            for (const auto &m : tr.methods) {
                validateFn(m);
            }
        }
        for (const auto &on : prog.onBlocks) {
            if (!on.wasInline) {
                checkBlockStyle(on.blockStyle, on.span, "attach '" + on.targetType + "'");
            }
            for (const auto &m : on.methods) {
                validateFn(m);
            }
        }
        for (const auto &fn : prog.functions) {
            validateFn(fn);
        }
        for (const auto &td : prog.tests) {
            if (td.body) {
                checkBlockStyle(td.body->blockStyle, td.span, "test \"" + td.name + "\"");
                int stmtCount = 0;
                validateBlock(*td.body, 0, stmtCount, 0);
            }
        }
    }

private:
    static constexpr int kMaxWalkDepth = 256;

    void checkBlockStyle(ast::BlockStyle /*actual*/, Span /*span*/, const std::string & /*context*/) {
        // Block syntax is no longer configured or enforced by format.json.
        // Official `{ ... }` brace syntax is enforced directly by the parser (E1090).
    }

    void checkSemicolon(bool hasSemi, Span span, const char *context) {
        if (cfg_.semicolons == SemicolonPolicy::Required && !hasSemi) {
            diags_.error("E5002",
                         std::string("missing ';' after ") + context +
                             " (required by format.json semicolons=\"required\")",
                         span, {},
                         {"run 'stagc --fmt-experimental --format-config <path> -i <file>' to auto-format"});
        } else if (cfg_.semicolons == SemicolonPolicy::Forbidden && hasSemi) {
            diags_.error("E5002",
                         std::string("unexpected ';' after ") + context +
                             " (forbidden by format.json semicolons=\"forbidden\")",
                         span, {},
                         {"run 'stagc --fmt-experimental --format-config <path> -i <file>' to auto-format"});
        }
    }

    void checkNaming(const std::string &name, Span span, NamingPolicy policy, const char *kind) {
        if (!matchesNaming(name, policy)) {
            diags_.error("E5011",
                         std::string(kind) + " name '" + name + "' violates format.json naming (" +
                             namingPolicyName(policy) + ")",
                         span);
        }
    }

    void validateFn(const ast::FnDecl &fn) {
        if (!fn.isExtern) {
            checkNaming(fn.name, fn.nameSpan, cfg_.namingFunctions, "function");
        }
        if (cfg_.maxFnParams > 0 && static_cast<int>(fn.params.size()) > cfg_.maxFnParams) {
            diags_.error("E5008",
                         "function '" + fn.name + "' has " + std::to_string(fn.params.size()) +
                             " parameters, exceeding format.json max_fn_params (" +
                             std::to_string(cfg_.maxFnParams) + ")",
                         fn.nameSpan);
        }
        if (cfg_.requireReturnType && !fn.returnType && fn.name != "main") {
            diags_.error("E5010",
                         "function '" + fn.name +
                             "' is missing an explicit return type (required by format.json)",
                         fn.nameSpan);
        }
        if (!fn.body) {
            checkSemicolon(fn.hasSemicolon, fn.span, "function declaration");
            return;
        }
        int stmtCount = 0;
        if (const auto *blkPtr = std::get_if<std::unique_ptr<ast::BlockExpr>>(&fn.body->node)) {
            if (*blkPtr) {
                checkBlockStyle((*blkPtr)->blockStyle, fn.span, "function '" + fn.name + "'");
                validateBlock(**blkPtr, 0, stmtCount, 0);
            }
        } else {
            checkSemicolon(fn.hasSemicolon, fn.span, "expression-bodied function");
            validateExpr(*fn.body, 0, stmtCount, 0);
        }
        if (cfg_.maxFnStatements > 0 && stmtCount > cfg_.maxFnStatements) {
            diags_.error("E5008",
                         "function '" + fn.name + "' has " + std::to_string(stmtCount) +
                             " statements, exceeding format.json max_fn_statements (" +
                             std::to_string(cfg_.maxFnStatements) + ")",
                         fn.nameSpan);
        }
    }

    void validateBlock(const ast::BlockExpr &blk, int nesting, int &stmtCount, int walkDepth) {
        if (walkDepth > kMaxWalkDepth) return;
        if (cfg_.maxNestingDepth > 0 && nesting > cfg_.maxNestingDepth) {
            diags_.error("E5009",
                         "block nesting depth (" + std::to_string(nesting) +
                             ") exceeds format.json max_nesting_depth (" +
                             std::to_string(cfg_.maxNestingDepth) + ")",
                         blk.span);
        }
        for (const auto &stmt : blk.stmts) {
            if (!stmt) continue;
            ++stmtCount;
            if (const auto *b = std::get_if<ast::BindingStmt>(&stmt->node)) {
                const bool blockInit = b->init && b->init->isBlockLike();
                if (!(blockInit && cfg_.semicolons == SemicolonPolicy::Required &&
                      cfg_.blockStyle != BlockStylePolicy::Braces &&
                      cfg_.blockStyle != BlockStylePolicy::End)) {
                    checkSemicolon(b->hasSemicolon, stmt->span, "binding statement");
                }
                if (b->init) validateExpr(*b->init, nesting, stmtCount, walkDepth + 1);
            } else if (const auto *td = std::get_if<ast::TupleDestructStmt>(&stmt->node)) {
                const bool blockInit = td->init && td->init->isBlockLike();
                if (!(blockInit && cfg_.semicolons == SemicolonPolicy::Required &&
                      cfg_.blockStyle != BlockStylePolicy::Braces &&
                      cfg_.blockStyle != BlockStylePolicy::End)) {
                    checkSemicolon(td->hasSemicolon, stmt->span, "tuple destructuring statement");
                }
                if (td->init) validateExpr(*td->init, nesting, stmtCount, walkDepth + 1);
            } else if (const auto *d = std::get_if<ast::DeferStmt>(&stmt->node)) {
                if (d->condition) validateExpr(*d->condition, nesting, stmtCount, walkDepth + 1);
                if (d->body) {
                    if (const auto *bp =
                            std::get_if<std::unique_ptr<ast::BlockExpr>>(&d->body->node)) {
                        if (*bp) {
                            checkBlockStyle((*bp)->blockStyle, stmt->span, "'defer' block");
                            validateBlock(**bp, nesting + 1, stmtCount, walkDepth + 1);
                        }
                    } else {
                        checkSemicolon(d->hasSemicolon, stmt->span, "'defer' statement");
                        validateExpr(*d->body, nesting, stmtCount, walkDepth + 1);
                    }
                }
            } else if (const auto *es = std::get_if<ast::ExprStmt>(&stmt->node)) {
                if (es->expr) {
                    if (!es->expr->isBlockLike()) {
                        checkSemicolon(es->hasSemicolon, stmt->span, "statement");
                    }
                    validateExpr(*es->expr, nesting, stmtCount, walkDepth + 1);
                }
            }
        }
        if (blk.tail) {
            ++stmtCount;
            validateExpr(*blk.tail, nesting, stmtCount, walkDepth + 1);
        }
    }

    void validateExpr(const ast::Expr &expr, int nesting, int &stmtCount, int walkDepth) {
        if (walkDepth > kMaxWalkDepth) return;
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, std::unique_ptr<ast::BlockExpr>>) {
                    if (n) {
                        checkBlockStyle(n->blockStyle, expr.span, "'do' block");
                        validateBlock(*n, nesting + 1, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::IfExpr>) {
                    if (n.condition) validateExpr(*n.condition, nesting, stmtCount, walkDepth + 1);
                    if (n.thenBranch) {
                        if (!n.thenBranch->isInlineExpr) {
                            checkBlockStyle(n.thenBranch->blockStyle, expr.span, "'if' branch");
                        }
                        validateBlock(*n.thenBranch, nesting + 1, stmtCount, walkDepth + 1);
                    }
                    if (n.elseBranch) {
                        if (const auto *eb =
                                std::get_if<std::unique_ptr<ast::BlockExpr>>(&n.elseBranch->node)) {
                            if (*eb) {
                                if (!(*eb)->isInlineExpr) {
                                    checkBlockStyle((*eb)->blockStyle, (*eb)->span,
                                                    "'else' branch");
                                }
                                validateBlock(**eb, nesting + 1, stmtCount, walkDepth + 1);
                            }
                        } else {
                            validateExpr(*n.elseBranch, nesting, stmtCount, walkDepth + 1);
                        }
                    }
                } else if constexpr (std::is_same_v<T, ast::LoopExpr>) {
                    if (n.condition) validateExpr(*n.condition, nesting, stmtCount, walkDepth + 1);
                    if (n.body) {
                        checkBlockStyle(n.body->blockStyle, expr.span,
                                        n.condition ? "'while' loop" : "'loop'");
                        validateBlock(*n.body, nesting + 1, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::ForExpr>) {
                    if (n.iterable) validateExpr(*n.iterable, nesting, stmtCount, walkDepth + 1);
                    if (n.body) {
                        checkBlockStyle(n.body->blockStyle, expr.span, "'for' loop");
                        validateBlock(*n.body, nesting + 1, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::ZoneExpr>) {
                    if (n.body) {
                        checkBlockStyle(n.body->blockStyle, expr.span, "'zone' block");
                        validateBlock(*n.body, nesting + 1, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::WhenExpr>) {
                    checkBlockStyle(n.blockStyle, expr.span, "'match' expression");
                    for (const auto &arm : n.arms) {
                        if (arm.condition) {
                            validateExpr(*arm.condition, nesting, stmtCount, walkDepth + 1);
                        }
                        if (arm.body) {
                            if (const auto *bp =
                                    std::get_if<std::unique_ptr<ast::BlockExpr>>(&arm.body->node)) {
                                if (*bp) {
                                    validateBlock(**bp, nesting + 1, stmtCount, walkDepth + 1);
                                }
                            } else {
                                validateExpr(*arm.body, nesting + 1, stmtCount, walkDepth + 1);
                            }
                        }
                    }
                } else if constexpr (std::is_same_v<T, ast::WhenMatchExpr>) {
                    checkBlockStyle(n.blockStyle, expr.span, "'match' expression");
                    if (n.subject) validateExpr(*n.subject, nesting, stmtCount, walkDepth + 1);
                    for (const auto &arm : n.arms) {
                        if (arm.body) {
                            if (const auto *bp =
                                    std::get_if<std::unique_ptr<ast::BlockExpr>>(&arm.body->node)) {
                                if (*bp) {
                                    validateBlock(**bp, nesting + 1, stmtCount, walkDepth + 1);
                                }
                            } else {
                                validateExpr(*arm.body, nesting + 1, stmtCount, walkDepth + 1);
                            }
                        }
                    }
                } else if constexpr (std::is_same_v<T, ast::ClosureExpr>) {
                    if (n.body) validateExpr(*n.body, nesting + 1, stmtCount, walkDepth + 1);
                } else if constexpr (std::is_same_v<T, ast::BinaryExpr>) {
                    if (n.lhs) validateExpr(*n.lhs, nesting, stmtCount, walkDepth + 1);
                    if (n.rhs) validateExpr(*n.rhs, nesting, stmtCount, walkDepth + 1);
                } else if constexpr (std::is_same_v<T, ast::AssignExpr>) {
                    if (n.target) validateExpr(*n.target, nesting, stmtCount, walkDepth + 1);
                    if (n.value) validateExpr(*n.value, nesting, stmtCount, walkDepth + 1);
                } else if constexpr (std::is_same_v<T, ast::CallExpr>) {
                    for (const auto &a : n.args) {
                        if (a) validateExpr(*a, nesting, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::MethodCallExpr>) {
                    if (n.receiver) validateExpr(*n.receiver, nesting, stmtCount, walkDepth + 1);
                    for (const auto &a : n.args) {
                        if (a) validateExpr(*a, nesting, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::TupleLitExpr>) {
                    for (const auto &e : n.elements) {
                        if (e) validateExpr(*e, nesting, stmtCount, walkDepth + 1);
                    }
                } else if constexpr (std::is_same_v<T, ast::TupleIndexExpr>) {
                    if (n.base) validateExpr(*n.base, nesting, stmtCount, walkDepth + 1);
                } else if constexpr (std::is_same_v<T, ast::ReturnExpr>) {
                    if (n.value) validateExpr(*n.value, nesting, stmtCount, walkDepth + 1);
                } else if constexpr (std::is_same_v<T, ast::BreakExpr>) {
                    if (n.value) validateExpr(*n.value, nesting, stmtCount, walkDepth + 1);
                }
            },
            expr.node);
    }

    const FormatConfig &cfg_;
    FileId fileId_;
    DiagnosticEngine &diags_;
};

} // namespace

bool parseFormatConfigJson(std::string_view json, FormatConfig &out, std::string &errorOut) {
    out = FormatConfig{};
    if (json.size() >= 3 && static_cast<unsigned char>(json[0]) == 0xEF &&
        static_cast<unsigned char>(json[1]) == 0xBB &&
        static_cast<unsigned char>(json[2]) == 0xBF) {
        json.remove_prefix(3);
    }
    JsonParser parser(json);
    return parser.parseObject(out, errorOut);
}

bool loadFormatConfigFile(const std::string &path, FormatConfig &out, DiagnosticEngine &diags) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        diags.error("E5000", "cannot open format config file '" + path + "'", Span{});
        return false;
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string err;
    if (!parseFormatConfigJson(ss.str(), out, err)) {
        diags.error("E5000", "invalid format config '" + path + "': " + err, Span{});
        return false;
    }
    return true;
}

std::optional<std::string> discoverFormatConfig(const std::string &sourcePath) {
    if (sourcePath.empty()) return std::nullopt;
    namespace fs = std::filesystem;
    std::error_code ec;
    fs::path p(sourcePath);
    fs::path dir = p.has_parent_path() ? p.parent_path() : fs::current_path(ec);
    if (ec) return std::nullopt;
    fs::path candidate = dir / "format.json";
    if (fs::is_regular_file(candidate, ec) && !ec) {
        return candidate.string();
    }
    return std::nullopt;
}

void validateProgramStyle(const ast::Program &program, std::string_view source, FileId fileId,
                          const FormatConfig &config, bool runtimeChecksEnabled,
                          DiagnosticEngine &diags) {
    if (!config.enforce) {
        return;
    }
    if (config.disallowUnchecked && !runtimeChecksEnabled) {
        diags.error("E5012", "'--unchecked' is forbidden by format.json (disallow_unchecked: true)",
                    Span{fileId, 0, 0});
    }
    StyleValidator validator(config, fileId, diags);
    validator.validateSourceText(source);
    validator.validateProgram(program);
}

} // namespace stag
