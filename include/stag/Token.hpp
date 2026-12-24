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

#include "stag/SourceManager.hpp"

#include <cstdint>
#include <string>
#include <string_view>

namespace stag {

enum class TokenKind : uint16_t {
    Eof = 0,
    Invalid,

    // Logical line structure
    Newline,

    // Identifiers and literals
    Ident,
    Label,
    IntLiteral,
    FloatLiteral,
    StringLiteral,
    FStringLiteral,

    // Keywords
    KwFunc,
    KwExtern,
    KwUse,
    KwPub,
    KwAttach,
    KwTrait,
    KwFor,
    KwIn,
    KwSelf,
    KwDefer,
    KwErrDefer,
    KwStaticAssert,
    KwRecord,
    KwUnion,
    KwChoice,
    KwConst,
    KwStatic,
    KwVar,
    KwMut,
    KwIf,
    KwElif,
    KwThen,
    KwElse,
    KwMatch,
    KwCase,
    KwLoop,
    KwWhile,
    KwDo,
    KwZone,
    KwPass,
    KwBreak,
    KwContinue,
    KwReturn,
    KwAs,
    KwAsm,
    KwSizeof,
    KwAlignof,
    KwTrue,
    KwFalse,
    KwNull,

    // Primitive type keywords
    KwI8,
    KwI16,
    KwI32,
    KwI64,
    KwU8,
    KwU16,
    KwU32,
    KwU64,
    KwF32,
    KwF64,
    KwBool,
    KwUnit,
    KwNever,
    KwStr,

    // Delimiters
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonEq, // :=
    Semicolon,
    Dot,
    DotDot,   // ..
    DotDotEq, // ..=
    Ellipsis, // ...
    Question,         // ?
    QuestionQuestion, // ??
    Hash,             // #

    // Arrows and pipe
    Arrow,  // ->
    PipeGt, // |>

    // Arithmetic & bitwise & logical operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Bang,
    Shl, // <<
    Shr, // >>
    AmpAmp,
    PipePipe,

    // Comparisons
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,

    // Assignments
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,
};

enum class LiteralSuffix : uint8_t {
    None = 0,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
};

struct Token {
    TokenKind kind = TokenKind::Invalid;
    Span span;
    std::string text;
    uint64_t intValue = 0;
    double floatValue = 0.0;
    LiteralSuffix suffix = LiteralSuffix::None;
    bool precededByNewline = false;
    uint32_t column = 0;
};

[[nodiscard]] std::string_view tokenKindName(TokenKind kind) noexcept;
[[nodiscard]] std::string_view literalSuffixName(LiteralSuffix suffix) noexcept;
[[nodiscard]] TokenKind lookupKeyword(std::string_view ident) noexcept;
[[nodiscard]] bool isTypeKeyword(TokenKind kind) noexcept;

} // namespace stag
