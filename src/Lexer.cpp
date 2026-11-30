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

#include "stag/Lexer.hpp"

#include <cerrno>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <optional>
#include <string>

namespace stag {

namespace {

constexpr bool isAsciiAlpha(char c) noexcept {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}

constexpr bool isAsciiDigit(char c) noexcept {
    return c >= '0' && c <= '9';
}

constexpr bool isIdentStart(char c) noexcept {
    return isAsciiAlpha(c) || c == '_';
}

constexpr bool isIdentContinue(char c) noexcept {
    return isAsciiAlpha(c) || isAsciiDigit(c) || c == '_';
}

constexpr int hexDigitValue(char c) noexcept {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

std::optional<LiteralSuffix> parseNumericSuffix(std::string_view s) noexcept {
    if (s.empty()) return LiteralSuffix::None;
    if (s == "i8") return LiteralSuffix::I8;
    if (s == "i16") return LiteralSuffix::I16;
    if (s == "i32") return LiteralSuffix::I32;
    if (s == "i64") return LiteralSuffix::I64;
    if (s == "u8") return LiteralSuffix::U8;
    if (s == "u16") return LiteralSuffix::U16;
    if (s == "u32") return LiteralSuffix::U32;
    if (s == "u64") return LiteralSuffix::U64;
    if (s == "f32") return LiteralSuffix::F32;
    if (s == "f64") return LiteralSuffix::F64;
    return std::nullopt;
}

bool isFloatSuffix(LiteralSuffix suffix) noexcept {
    return suffix == LiteralSuffix::F32 || suffix == LiteralSuffix::F64;
}

// Validates a UTF-8 sequence starting at source[pos]; returns sequence length (1..4) or 0 if invalid.
size_t validUtf8Length(std::string_view source, size_t pos) noexcept {
    const unsigned char b0 = static_cast<unsigned char>(source[pos]);
    if (b0 < 0x80) return 1;
    if ((b0 & 0xE0) == 0xC0) {
        if (pos + 1 >= source.size()) return 0;
        const unsigned char b1 = static_cast<unsigned char>(source[pos + 1]);
        if ((b1 & 0xC0) != 0x80) return 0;
        const uint32_t cp = (static_cast<uint32_t>(b0 & 0x1F) << 6) | (b1 & 0x3F);
        return cp >= 0x80 ? 2 : 0;
    }
    if ((b0 & 0xF0) == 0xE0) {
        if (pos + 2 >= source.size()) return 0;
        const unsigned char b1 = static_cast<unsigned char>(source[pos + 1]);
        const unsigned char b2 = static_cast<unsigned char>(source[pos + 2]);
        if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80) return 0;
        const uint32_t cp = (static_cast<uint32_t>(b0 & 0x0F) << 12) |
                            (static_cast<uint32_t>(b1 & 0x3F) << 6) | (b2 & 0x3F);
        if (cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF)) return 0;
        return 3;
    }
    if ((b0 & 0xF8) == 0xF0) {
        if (pos + 3 >= source.size()) return 0;
        const unsigned char b1 = static_cast<unsigned char>(source[pos + 1]);
        const unsigned char b2 = static_cast<unsigned char>(source[pos + 2]);
        const unsigned char b3 = static_cast<unsigned char>(source[pos + 3]);
        if ((b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80) return 0;
        const uint32_t cp = (static_cast<uint32_t>(b0 & 0x07) << 18) |
                            (static_cast<uint32_t>(b1 & 0x3F) << 12) |
                            (static_cast<uint32_t>(b2 & 0x3F) << 6) | (b3 & 0x3F);
        if (cp < 0x10000 || cp > 0x10FFFF) return 0;
        return 4;
    }
    return 0;
}

} // namespace

Lexer::Lexer(FileId fileId, std::string_view source, DiagnosticEngine &diags,
             uint32_t baseOffset, bool trackIndentation,
             std::vector<Comment> *comments) noexcept
    : fileId_(fileId), source_(source), diags_(diags), pos_(0), baseOffset_(baseOffset),
      trackIndentation_(trackIndentation), comments_(comments) {
    // Skip optional UTF-8 BOM at beginning of file.
    if (baseOffset_ == 0 && source_.size() >= 3 &&
        static_cast<unsigned char>(source_[0]) == 0xEF &&
        static_cast<unsigned char>(source_[1]) == 0xBB &&
        static_cast<unsigned char>(source_[2]) == 0xBF) {
        pos_ = 3;
        lineStartOffset_ = 3;
    }
}

char Lexer::peek(size_t offset) const noexcept {
    if (pos_ + offset >= source_.size()) {
        return '\0';
    }
    return source_[pos_ + offset];
}

char Lexer::advance() noexcept {
    if (pos_ >= source_.size()) {
        return '\0';
    }
    const char ch = source_[pos_++];
    if (ch == '\n' || (ch == '\r' && (pos_ >= source_.size() || source_[pos_] != '\n'))) {
        lineStartOffset_ = pos_;
    }
    return ch;
}

bool Lexer::match(char expected) noexcept {
    if (isAtEnd() || source_[pos_] != expected) {
        return false;
    }
    advance();
    return true;
}

bool Lexer::lexBlockComment(uint32_t startOffset) {
    bool sawNewline = false;
    uint32_t depth = 1;
    while (!isAtEnd() && depth > 0) {
        if (peek() == '/' && peek(1) == '*') {
            advance();
            advance();
            ++depth;
        } else if (peek() == '*' && peek(1) == '/') {
            advance();
            advance();
            --depth;
        } else {
            const char ch = advance();
            if (ch == '\n' || ch == '\r') {
                sawNewline = true;
            }
        }
    }
    if (depth > 0) {
        diags_.error("E0002", "unterminated block comment", makeSpan(startOffset, startOffset + 2));
    }
    return sawNewline;
}

Token Lexer::lexIdentifierOrKeyword(uint32_t startOffset) {
    while (!isAtEnd() && isIdentContinue(peek())) {
        advance();
    }
    const uint32_t endOffset = static_cast<uint32_t>(pos_);
    const std::string_view slice = source_.substr(startOffset, endOffset - startOffset);
    Token tok;
    tok.kind = lookupKeyword(slice);
    tok.span = makeSpan(startOffset, endOffset);
    tok.text = std::string(slice);
    return tok;
}

Token Lexer::lexLabel(uint32_t startOffset) {
    advance(); // consume '@'
    const size_t nameStart = pos_;
    if (isAtEnd() || !isIdentStart(peek())) {
        const uint32_t endOffset = static_cast<uint32_t>(pos_);
        diags_.error("E0003", "expected identifier after '@' in loop label",
                     makeSpan(startOffset, endOffset));
        Token tok;
        tok.kind = TokenKind::Invalid;
        tok.span = makeSpan(startOffset, endOffset);
        return tok;
    }
    while (!isAtEnd() && isIdentContinue(peek())) {
        advance();
    }
    const uint32_t endOffset = static_cast<uint32_t>(pos_);
    Token tok;
    tok.kind = TokenKind::Label;
    tok.span = makeSpan(startOffset, endOffset);
    tok.text = std::string(source_.substr(nameStart, pos_ - nameStart));
    return tok;
}

Token Lexer::lexNumber(uint32_t startOffset) {
    uint32_t base = 10;
    bool hasBasePrefix = false;

    if (peek() == '0') {
        const char next = peek(1);
        if (next == 'x' || next == 'X') {
            base = 16;
            hasBasePrefix = true;
            advance();
            advance();
        } else if (next == 'b' || next == 'B') {
            base = 2;
            hasBasePrefix = true;
            advance();
            advance();
        } else if (next == 'o' || next == 'O') {
            base = 8;
            hasBasePrefix = true;
            advance();
            advance();
        }
    }

    if (hasBasePrefix) {
        uint64_t value = 0;
        bool hasDigits = false;
        bool overflow = false;
        bool invalidDigit = false;
        size_t suffixStart = pos_;

        while (!isAtEnd()) {
            const char c = peek();
            if (c == '_') {
                advance();
                continue;
            }
            const int d = hexDigitValue(c);
            if (base == 16) {
                if (d >= 0 && d < 16) {
                    hasDigits = true;
                    if (!overflow) {
                        if (value > (std::numeric_limits<uint64_t>::max() - static_cast<uint64_t>(d)) / 16) {
                            overflow = true;
                        } else {
                            value = value * 16 + static_cast<uint64_t>(d);
                        }
                    }
                    advance();
                    continue;
                }
            } else if (isAsciiDigit(c)) {
                const uint32_t dig = static_cast<uint32_t>(c - '0');
                hasDigits = true;
                if (dig >= base) {
                    invalidDigit = true;
                } else if (!overflow) {
                    if (value > (std::numeric_limits<uint64_t>::max() - dig) / base) {
                        overflow = true;
                    } else {
                        value = value * base + dig;
                    }
                }
                advance();
                continue;
            }
            break;
        }

        suffixStart = pos_;
        while (!isAtEnd() && isIdentContinue(peek())) {
            advance();
        }
        const uint32_t endOffset = static_cast<uint32_t>(pos_);
        const Span span = makeSpan(startOffset, endOffset);
        const std::string_view suffixStr = source_.substr(suffixStart, pos_ - suffixStart);

        Token tok;
        tok.kind = TokenKind::IntLiteral;
        tok.span = span;
        tok.text = std::string(source_.substr(startOffset, endOffset - startOffset));
        tok.intValue = value;

        if (!hasDigits) {
            diags_.error("E0004", "expected digits after base prefix in integer literal", span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }
        if (invalidDigit) {
            diags_.error("E0005", "invalid digit for base in integer literal", span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }
        if (overflow) {
            diags_.error("E0006", "integer literal exceeds 64-bit unsigned range", span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }
        const auto parsedSuffix = parseNumericSuffix(suffixStr);
        if (!parsedSuffix.has_value() || isFloatSuffix(*parsedSuffix)) {
            diags_.error("E0007", "invalid type suffix '" + std::string(suffixStr) +
                                      "' on non-decimal integer literal",
                         span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }
        tok.suffix = *parsedSuffix;
        return tok;
    }

    // Decimal integer or floating-point literal.
    std::string cleaned;
    while (!isAtEnd() && (isAsciiDigit(peek()) || peek() == '_')) {
        const char c = advance();
        if (c != '_') {
            cleaned.push_back(c);
        }
    }

    bool isFloat = false;
    if (peek() == '.' && isAsciiDigit(peek(1))) {
        isFloat = true;
        cleaned.push_back(advance()); // '.'
        while (!isAtEnd() && (isAsciiDigit(peek()) || peek() == '_')) {
            const char c = advance();
            if (c != '_') {
                cleaned.push_back(c);
            }
        }
    }

    bool badExponent = false;
    if (peek() == 'e' || peek() == 'E') {
        isFloat = true;
        cleaned.push_back(advance());
        if (peek() == '+' || peek() == '-') {
            cleaned.push_back(advance());
        }
        bool expHasDigit = false;
        while (!isAtEnd() && (isAsciiDigit(peek()) || peek() == '_')) {
            const char c = advance();
            if (c != '_') {
                expHasDigit = true;
                cleaned.push_back(c);
            }
        }
        if (!expHasDigit) {
            badExponent = true;
        }
    }

    const size_t suffixStart = pos_;
    while (!isAtEnd() && isIdentContinue(peek())) {
        advance();
    }
    const uint32_t endOffset = static_cast<uint32_t>(pos_);
    const Span span = makeSpan(startOffset, endOffset);
    const std::string_view suffixStr = source_.substr(suffixStart, pos_ - suffixStart);

    const auto parsedSuffix = parseNumericSuffix(suffixStr);
    if (!parsedSuffix.has_value()) {
        diags_.error("E0007", "unknown numeric literal suffix '" + std::string(suffixStr) + "'",
                     span);
        Token tok;
        tok.kind = TokenKind::Invalid;
        tok.span = span;
        tok.text = std::string(source_.substr(startOffset, endOffset - startOffset));
        return tok;
    }

    if (isFloatSuffix(*parsedSuffix)) {
        isFloat = true;
    }

    if (isFloat) {
        Token tok;
        tok.span = span;
        tok.text = std::string(source_.substr(startOffset, endOffset - startOffset));
        tok.suffix = *parsedSuffix;

        if (badExponent) {
            diags_.error("E0008", "floating-point literal exponent requires at least one digit",
                         span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }
        if (*parsedSuffix != LiteralSuffix::None && !isFloatSuffix(*parsedSuffix)) {
            diags_.error("E0007", "integer suffix '" + std::string(suffixStr) +
                                      "' cannot be applied to floating-point literal",
                         span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }

        errno = 0;
        char *endPtr = nullptr;
        const double val = std::strtod(cleaned.c_str(), &endPtr);
        if (errno == ERANGE && std::isinf(val)) {
            diags_.error("E0009", "floating-point literal overflows f64 range", span);
            tok.kind = TokenKind::Invalid;
            return tok;
        }
        if (*parsedSuffix == LiteralSuffix::F32) {
            if (std::fabs(val) > static_cast<double>(std::numeric_limits<float>::max())) {
                diags_.error("E0009", "floating-point literal overflows f32 range", span);
                tok.kind = TokenKind::Invalid;
                return tok;
            }
        }
        tok.kind = TokenKind::FloatLiteral;
        tok.floatValue = val;
        return tok;
    }

    // Decimal integer.
    uint64_t value = 0;
    bool overflow = false;
    for (char c : cleaned) {
        const uint64_t dig = static_cast<uint64_t>(c - '0');
        if (value > (std::numeric_limits<uint64_t>::max() - dig) / 10) {
            overflow = true;
            break;
        }
        value = value * 10 + dig;
    }

    Token tok;
    tok.span = span;
    tok.text = std::string(source_.substr(startOffset, endOffset - startOffset));
    tok.suffix = *parsedSuffix;
    if (overflow) {
        diags_.error("E0006", "integer literal exceeds 64-bit unsigned range", span);
        tok.kind = TokenKind::Invalid;
        return tok;
    }
    tok.kind = TokenKind::IntLiteral;
    tok.intValue = value;
    return tok;
}

Token Lexer::lexString(uint32_t startOffset) {
    advance(); // consume opening '"'
    std::string value;
    bool hadError = false;

    while (!isAtEnd()) {
        const char c = peek();
        if (c == '"') {
            advance();
            Token tok;
            tok.kind = hadError ? TokenKind::Invalid : TokenKind::StringLiteral;
            tok.span = makeSpan(startOffset, static_cast<uint32_t>(pos_));
            tok.text = std::move(value);
            return tok;
        }
        if (c == '\n' || c == '\r') {
            diags_.error("E0011", "unterminated string literal",
                         makeSpan(startOffset, static_cast<uint32_t>(pos_)), {},
                         {"close the string literal with '\"' before the end of the line"});
            Token tok;
            tok.kind = TokenKind::Invalid;
            tok.span = makeSpan(startOffset, static_cast<uint32_t>(pos_));
            return tok;
        }
        if (c == '\\') {
            const uint32_t escStart = static_cast<uint32_t>(pos_);
            advance(); // consume '\'
            if (isAtEnd()) {
                break;
            }
            const char esc = advance();
            switch (esc) {
            case 'n': value.push_back('\n'); break;
            case 'r': value.push_back('\r'); break;
            case 't': value.push_back('\t'); break;
            case '\\': value.push_back('\\'); break;
            case '"': value.push_back('"'); break;
            case '0': value.push_back('\0'); break;
            case 'x': {
                const int hi = hexDigitValue(peek(0));
                const int lo = hexDigitValue(peek(1));
                if (hi < 0 || lo < 0) {
                    diags_.error("E0013",
                                 "expected two hexadecimal digits after '\\x' escape",
                                 makeSpan(escStart, static_cast<uint32_t>(pos_)));
                    hadError = true;
                } else {
                    advance();
                    advance();
                    value.push_back(static_cast<char>((hi << 4) | lo));
                }
                break;
            }
            default:
                diags_.error("E0012",
                             "invalid escape sequence '\\" + std::string(1, esc) +
                                 "' in string literal",
                             makeSpan(escStart, static_cast<uint32_t>(pos_)), {},
                             {"valid escapes are \\n, \\r, \\t, \\\\, \\\", \\0, and \\xHH"});
                hadError = true;
                break;
            }
            continue;
        }

        const unsigned char ub = static_cast<unsigned char>(c);
        if (ub >= 0x80) {
            const size_t utf8Len = validUtf8Length(source_, pos_);
            if (utf8Len == 0) {
                const uint32_t badStart = static_cast<uint32_t>(pos_);
                advance();
                diags_.error("E0001", "invalid UTF-8 byte sequence in string literal",
                             makeSpan(badStart, static_cast<uint32_t>(pos_)));
                hadError = true;
            } else {
                value.append(source_.substr(pos_, utf8Len));
                pos_ += utf8Len;
            }
        } else {
            value.push_back(advance());
        }
    }

    diags_.error("E0011", "unterminated string literal",
                 makeSpan(startOffset, static_cast<uint32_t>(pos_)), {},
                 {"add a closing '\"' before end of file"});
    Token tok;
    tok.kind = TokenKind::Invalid;
    tok.span = makeSpan(startOffset, static_cast<uint32_t>(pos_));
    return tok;
}

Token Lexer::lexFString(uint32_t startOffset) {
    // Consume `f"`
    advance();
    advance();
    const size_t bodyStart = pos_;
    uint32_t braceDepth = 0;
    bool hadError = false;

    while (!isAtEnd()) {
        const char c = peek();
        if (braceDepth == 0) {
            if (c == '"') {
                const size_t bodyEnd = pos_;
                advance();
                Token tok;
                tok.kind = hadError ? TokenKind::Invalid : TokenKind::FStringLiteral;
                tok.text = std::string(source_.substr(bodyStart, bodyEnd - bodyStart));
                tok.span = makeSpan(startOffset, static_cast<uint32_t>(pos_));
                return tok;
            }
            if (c == '\\') {
                advance();
                if (!isAtEnd()) {
                    advance();
                }
                continue;
            }
            if (c == '{') {
                if (peek(1) == '{') {
                    advance();
                    advance();
                } else {
                    advance();
                    ++braceDepth;
                }
                continue;
            }
            if (c == '}') {
                if (peek(1) == '}') {
                    advance();
                    advance();
                } else {
                    advance();
                }
                continue;
            }
            const unsigned char ub = static_cast<unsigned char>(c);
            if (ub >= 0x80) {
                const size_t utf8Len = validUtf8Length(source_, pos_);
                if (utf8Len == 0) {
                    const uint32_t badStart = static_cast<uint32_t>(pos_);
                    advance();
                    diags_.error("E0001", "invalid UTF-8 byte sequence in formatted string literal",
                                 makeSpan(badStart, static_cast<uint32_t>(pos_)));
                    hadError = true;
                } else {
                    pos_ += utf8Len;
                }
            } else {
                advance();
            }
        } else {
            // Inside `{ ... }` interpolation expression: track nested braces, strings, comments.
            if (c == '{') {
                advance();
                ++braceDepth;
            } else if (c == '}') {
                advance();
                --braceDepth;
            } else if (c == '"') {
                // Skip inner string literal cleanly so `\"` or `}` inside it does not confuse depth.
                advance();
                while (!isAtEnd() && peek() != '"') {
                    if (peek() == '\\') {
                        advance();
                        if (!isAtEnd()) advance();
                    } else {
                        advance();
                    }
                }
                if (!isAtEnd()) advance();
            } else if (c == '/' && peek(1) == '/') {
                advance();
                advance();
                while (!isAtEnd() && peek() != '\n') advance();
            } else if (c == '/' && peek(1) == '*') {
                const uint32_t cs = static_cast<uint32_t>(pos_);
                advance();
                advance();
                (void)lexBlockComment(cs);
            } else {
                advance();
            }
        }
    }

    diags_.error("E0011", "unterminated formatted string literal",
                 makeSpan(startOffset, static_cast<uint32_t>(pos_)), {},
                 {"add a closing '\"' (and close any open '{...}' interpolation) before end of file"});
    Token tok;
    tok.kind = TokenKind::Invalid;
    tok.span = makeSpan(startOffset, static_cast<uint32_t>(pos_));
    return tok;
}

Token Lexer::lexOperatorOrPunct(uint32_t startOffset) {
    const char c = advance();
    TokenKind kind = TokenKind::Invalid;

    switch (c) {
    case '(': kind = TokenKind::LParen; break;
    case ')': kind = TokenKind::RParen; break;
    case '{': kind = TokenKind::LBrace; break;
    case '}': kind = TokenKind::RBrace; break;
    case '[': kind = TokenKind::LBracket; break;
    case ']': kind = TokenKind::RBracket; break;
    case ',': kind = TokenKind::Comma; break;
    case ':':
        if (match('=')) kind = TokenKind::ColonEq;
        else kind = TokenKind::Colon;
        break;
    case ';': kind = TokenKind::Semicolon; break;
    case '?': kind = TokenKind::Question; break;
    case '#': kind = TokenKind::Hash; break;
    case '.':
        if (match('.')) {
            if (match('.')) kind = TokenKind::Ellipsis;
            else if (match('=')) kind = TokenKind::DotDotEq;
            else kind = TokenKind::DotDot;
        } else {
            kind = TokenKind::Dot;
        }
        break;
    case '~': kind = TokenKind::Tilde; break;
    case '+': kind = match('=') ? TokenKind::PlusEq : TokenKind::Plus; break;
    case '*': kind = match('=') ? TokenKind::StarEq : TokenKind::Star; break;
    case '/': kind = match('=') ? TokenKind::SlashEq : TokenKind::Slash; break;
    case '%': kind = match('=') ? TokenKind::PercentEq : TokenKind::Percent; break;
    case '^': kind = match('=') ? TokenKind::CaretEq : TokenKind::Caret; break;
    case '!': kind = match('=') ? TokenKind::BangEq : TokenKind::Bang; break;
    case '-':
        if (match('>')) kind = TokenKind::Arrow;
        else if (match('=')) kind = TokenKind::MinusEq;
        else kind = TokenKind::Minus;
        break;
    case '=':
        if (match('=')) kind = TokenKind::EqEq;
        else kind = TokenKind::Eq;
        break;
    case '&':
        if (match('&')) kind = TokenKind::AmpAmp;
        else if (match('=')) kind = TokenKind::AmpEq;
        else kind = TokenKind::Amp;
        break;
    case '|':
        if (match('>')) kind = TokenKind::PipeGt;
        else if (match('|')) kind = TokenKind::PipePipe;
        else if (match('=')) kind = TokenKind::PipeEq;
        else kind = TokenKind::Pipe;
        break;
    case '<':
        if (match('<')) {
            kind = match('=') ? TokenKind::ShlEq : TokenKind::Shl;
        } else if (match('=')) {
            kind = TokenKind::LtEq;
        } else {
            kind = TokenKind::Lt;
        }
        break;
    case '>':
        if (match('>')) {
            kind = match('=') ? TokenKind::ShrEq : TokenKind::Shr;
        } else if (match('=')) {
            kind = TokenKind::GtEq;
        } else {
            kind = TokenKind::Gt;
        }
        break;
    default:
        break;
    }

    const uint32_t endOffset = static_cast<uint32_t>(pos_);
    const Span span = makeSpan(startOffset, endOffset);
    if (kind == TokenKind::Invalid) {
        const unsigned char uc = static_cast<unsigned char>(c);
        std::string printable;
        if (uc >= 0x20 && uc <= 0x7E) {
            printable.push_back(c);
        } else {
            static constexpr char kHex[] = "0123456789ABCDEF";
            printable = "\\x";
            printable.push_back(kHex[(uc >> 4) & 0xF]);
            printable.push_back(kHex[uc & 0xF]);
        }
        diags_.error("E0010", "unexpected character '" + printable + "'", span);
    }

    Token tok;
    tok.kind = kind;
    tok.span = span;
    tok.text = std::string(source_.substr(startOffset, endOffset - startOffset));
    return tok;
}

std::vector<Token> Lexer::tokenize() {
    std::vector<Token> tokens;
    std::vector<uint32_t> indentStack{0};
    int parenDepth = 0;
    int squareDepth = 0;
    int braceDepth = 0;
    auto bracketDepth = [&]() noexcept -> int { return parenDepth + squareDepth + braceDepth; };
    bool atLineStart = trackIndentation_;
    bool lineHasToken = false;
    bool pendingNewline = false;
    int indentStyle = 0; // 0 = undecided, 1 = spaces, 2 = tabs

    auto recordLineComment = [&](bool isTrailing) {
        const size_t cStart = pos_;
        advance();
        advance();
        while (!isAtEnd() && peek() != '\n') {
            advance();
        }
        size_t cEnd = pos_;
        while (cEnd > cStart && source_[cEnd - 1] == '\r') {
            --cEnd;
        }
        if (comments_ != nullptr && baseOffset_ == 0) {
            comments_->push_back(Comment{
                static_cast<uint32_t>(cStart),
                static_cast<uint32_t>(cEnd),
                isTrailing,
                std::string(source_.substr(cStart, cEnd - cStart)),
            });
        }
    };

    auto recordBlockComment = [&](bool isTrailing) -> bool {
        const uint32_t cStart = static_cast<uint32_t>(pos_);
        advance();
        advance();
        const bool hadNl = lexBlockComment(cStart);
        if (comments_ != nullptr && baseOffset_ == 0) {
            comments_->push_back(Comment{
                cStart,
                static_cast<uint32_t>(pos_),
                isTrailing,
                std::string(source_.substr(cStart, pos_ - cStart)),
            });
        }
        return hadNl;
    };

    while (!isAtEnd()) {
        // Handle start-of-line indentation when outside brackets and tracking indentation.
        if (trackIndentation_ && atLineStart && bracketDepth() == 0) {
            const uint32_t indentStart = static_cast<uint32_t>(pos_);
            uint32_t col = 0;
            bool sawSpace = false;
            bool sawTab = false;
            while (!isAtEnd() && (peek() == ' ' || peek() == '\t')) {
                if (peek() == ' ') {
                    sawSpace = true;
                    ++col;
                } else {
                    sawTab = true;
                    col += 4;
                }
                advance();
            }

            if (isAtEnd()) {
                break;
            }
            if (peek() == '\r' || peek() == '\n') {
                if (peek() == '\r') advance();
                if (peek() == '\n') advance();
                pendingNewline = true;
                continue;
            }
            if (peek() == '/' && peek(1) == '/') {
                recordLineComment(false);
                if (!isAtEnd() && peek() == '\r') advance();
                if (!isAtEnd() && peek() == '\n') advance();
                pendingNewline = true;
                continue;
            }
            if (peek() == '/' && peek(1) == '*') {
                // Skip leading block comment(s); if the line has only comments/whitespace, ignore indentation.
                bool lineIsCommentOnly = false;
                while (!isAtEnd()) {
                    if (peek() == '/' && peek(1) == '*') {
                        if (recordBlockComment(false)) {
                            pendingNewline = true;
                        }
                        while (!isAtEnd() && (peek() == ' ' || peek() == '\t')) advance();
                    } else if (peek() == '/' && peek(1) == '/') {
                        recordLineComment(false);
                        if (!isAtEnd() && peek() == '\r') advance();
                        if (!isAtEnd() && peek() == '\n') advance();
                        pendingNewline = true;
                        lineIsCommentOnly = true;
                        break;
                    } else if (peek() == '\r' || peek() == '\n') {
                        if (peek() == '\r') advance();
                        if (peek() == '\n') advance();
                        pendingNewline = true;
                        lineIsCommentOnly = true;
                        break;
                    } else {
                        break;
                    }
                }
                if (lineIsCommentOnly || isAtEnd()) {
                    continue;
                }
            }

            // Real code line at indentation `col`.
            if ((sawSpace && sawTab) || (sawSpace && indentStyle == 2) ||
                (sawTab && indentStyle == 1)) {
                diags_.error("E1008", "inconsistent use of tabs and spaces in indentation",
                             makeSpan(indentStart, static_cast<uint32_t>(pos_)), {},
                             {"use spaces consistently (4 spaces per indent level)"});
            } else if (sawSpace) {
                indentStyle = 1;
            } else if (sawTab) {
                indentStyle = 2;
            }

            const uint32_t indentEnd = static_cast<uint32_t>(pos_);
            if (col > indentStack.back()) {
                indentStack.push_back(col);
                Token ind;
                ind.kind = TokenKind::Indent;
                ind.span = makeSpan(indentStart, indentEnd);
                tokens.push_back(std::move(ind));
            } else if (col < indentStack.back()) {
                while (indentStack.size() > 1 && col < indentStack.back()) {
                    indentStack.pop_back();
                    Token ded;
                    ded.kind = TokenKind::Dedent;
                    ded.span = makeSpan(indentStart, indentEnd);
                    tokens.push_back(std::move(ded));
                }
                if (col != indentStack.back()) {
                    diags_.error("E1009", "inconsistent indentation: unindent does not match any outer indentation level",
                                 makeSpan(indentStart, indentEnd));
                }
            }
            atLineStart = false;
        }

        // Skip horizontal whitespace, comments, explicit backslash line continuations, and newlines.
        const char ch = peek();
        if (ch == ' ' || ch == '\t') {
            advance();
            continue;
        }
        if (ch == '\\') {
            // Explicit line continuation: `\` followed by optional horizontal spaces and newline.
            size_t look = 1;
            while (peek(look) == ' ' || peek(look) == '\t') {
                ++look;
            }
            if (peek(look) == '\r' || peek(look) == '\n') {
                for (size_t k = 0; k < look; ++k) advance();
                if (peek() == '\r') advance();
                if (peek() == '\n') advance();
                // Stay on the same logical line (do not set atLineStart = true).
                continue;
            }
        }
        if (ch == '\r' || ch == '\n') {
            const uint32_t nlStart = static_cast<uint32_t>(pos_);
            if (peek() == '\r') advance();
            if (peek() == '\n') advance();
            const uint32_t nlEnd = static_cast<uint32_t>(pos_);
            pendingNewline = true;
            if (trackIndentation_ && bracketDepth() == 0) {
                if (lineHasToken) {
                    Token nl;
                    nl.kind = TokenKind::Newline;
                    nl.span = makeSpan(nlStart, nlEnd);
                    tokens.push_back(std::move(nl));
                    lineHasToken = false;
                }
                atLineStart = true;
            }
            continue;
        }
        if (ch == '/' && peek(1) == '/') {
            recordLineComment(lineHasToken);
            continue;
        }
        if (ch == '/' && peek(1) == '*') {
            if (recordBlockComment(lineHasToken)) {
                pendingNewline = true;
            }
            continue;
        }

        const uint32_t startOffset = static_cast<uint32_t>(pos_);
        const unsigned char ub = static_cast<unsigned char>(peek());
        if (ub >= 0x80) {
            const size_t utf8Len = validUtf8Length(source_, pos_);
            if (utf8Len == 0) {
                advance();
                diags_.error("E0001", "invalid UTF-8 byte sequence",
                             makeSpan(startOffset, static_cast<uint32_t>(pos_)));
            } else {
                pos_ += utf8Len;
                diags_.error("E0010", "unexpected non-ASCII character outside comment",
                             makeSpan(startOffset, static_cast<uint32_t>(pos_)));
            }
            continue;
        }

        const char c = peek();
        const uint32_t tokColumn =
            static_cast<uint32_t>(startOffset >= lineStartOffset_ ? startOffset - lineStartOffset_ : 0);
        Token tok;
        if (c == 'f' && peek(1) == '"') {
            tok = lexFString(startOffset);
        } else if (isIdentStart(c)) {
            tok = lexIdentifierOrKeyword(startOffset);
        } else if (c == '@') {
            tok = lexLabel(startOffset);
        } else if (c == '"') {
            tok = lexString(startOffset);
        } else if (isAsciiDigit(c)) {
            tok = lexNumber(startOffset);
        } else {
            tok = lexOperatorOrPunct(startOffset);
        }

        if (tok.kind == TokenKind::LParen) {
            ++parenDepth;
        } else if (tok.kind == TokenKind::RParen) {
            if (parenDepth > 0) --parenDepth;
        } else if (tok.kind == TokenKind::LBracket) {
            ++squareDepth;
        } else if (tok.kind == TokenKind::RBracket) {
            if (squareDepth > 0) --squareDepth;
        } else if (tok.kind == TokenKind::LBrace) {
            ++braceDepth;
        } else if (tok.kind == TokenKind::RBrace) {
            if (braceDepth > 0) --braceDepth;
        }

        tok.precededByNewline = pendingNewline;
        tok.column = tokColumn;
        pendingNewline = false;
        lineHasToken = true;
        tokens.push_back(std::move(tok));
    }

    const uint32_t eofOffset = static_cast<uint32_t>(source_.size());
    if (trackIndentation_) {
        if (lineHasToken && bracketDepth() == 0) {
            Token nl;
            nl.kind = TokenKind::Newline;
            nl.span = makeSpan(eofOffset, eofOffset);
            tokens.push_back(std::move(nl));
        }
        while (indentStack.size() > 1) {
            indentStack.pop_back();
            Token ded;
            ded.kind = TokenKind::Dedent;
            ded.span = makeSpan(eofOffset, eofOffset);
            tokens.push_back(std::move(ded));
        }
    }

    Token eof;
    eof.kind = TokenKind::Eof;
    eof.span = makeSpan(eofOffset, eofOffset);
    eof.precededByNewline = pendingNewline;
    tokens.push_back(std::move(eof));
    return tokens;
}

} // namespace stag
