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

#include "stag/Token.hpp"

namespace stag {

std::string_view tokenKindName(TokenKind kind) noexcept {
    switch (kind) {
    case TokenKind::Eof: return "EOF";
    case TokenKind::Invalid: return "INVALID";
    case TokenKind::Newline: return "NEWLINE";
    case TokenKind::Ident: return "IDENT";
    case TokenKind::Label: return "LABEL";
    case TokenKind::IntLiteral: return "INT";
    case TokenKind::FloatLiteral: return "FLOAT";
    case TokenKind::StringLiteral: return "STRING";
    case TokenKind::FStringLiteral: return "FSTRING";
    case TokenKind::KwFunc: return "func";
    case TokenKind::KwExtern: return "extern";
    case TokenKind::KwUse: return "use";
    case TokenKind::KwPub: return "pub";
    case TokenKind::KwAttach: return "attach";
    case TokenKind::KwTrait: return "trait";
    case TokenKind::KwFor: return "for";
    case TokenKind::KwIn: return "in";
    case TokenKind::KwSelf: return "self";
    case TokenKind::KwDefer: return "defer";
    case TokenKind::KwErrDefer: return "errdefer";
    case TokenKind::KwStaticAssert: return "static_assert";
    case TokenKind::KwRecord: return "record";
    case TokenKind::KwUnion: return "union";
    case TokenKind::KwChoice: return "choice";
    case TokenKind::KwConst: return "const";
    case TokenKind::KwStatic: return "static";
    case TokenKind::KwVar: return "var";
    case TokenKind::KwMut: return "mut";
    case TokenKind::KwIf: return "if";
    case TokenKind::KwElif: return "elif";
    case TokenKind::KwThen: return "then";
    case TokenKind::KwElse: return "else";
    case TokenKind::KwMatch: return "match";
    case TokenKind::KwCase: return "case";
    case TokenKind::KwLoop: return "loop";
    case TokenKind::KwWhile: return "while";
    case TokenKind::KwDo: return "do";
    case TokenKind::KwZone: return "zone";
    case TokenKind::KwPass: return "pass";
    case TokenKind::KwBreak: return "break";
    case TokenKind::KwContinue: return "continue";
    case TokenKind::KwReturn: return "return";
    case TokenKind::KwAs: return "as";
    case TokenKind::KwAsm: return "asm";
    case TokenKind::KwSizeof: return "sizeof";
    case TokenKind::KwAlignof: return "alignof";
    case TokenKind::KwTrue: return "true";
    case TokenKind::KwFalse: return "false";
    case TokenKind::KwNull: return "null";
    case TokenKind::KwI8: return "i8";
    case TokenKind::KwI16: return "i16";
    case TokenKind::KwI32: return "i32";
    case TokenKind::KwI64: return "i64";
    case TokenKind::KwU8: return "u8";
    case TokenKind::KwU16: return "u16";
    case TokenKind::KwU32: return "u32";
    case TokenKind::KwU64: return "u64";
    case TokenKind::KwF32: return "f32";
    case TokenKind::KwF64: return "f64";
    case TokenKind::KwBool: return "bool";
    case TokenKind::KwUnit: return "unit";
    case TokenKind::KwNever: return "never";
    case TokenKind::KwStr: return "str";
    case TokenKind::LParen: return "(";
    case TokenKind::RParen: return ")";
    case TokenKind::LBrace: return "{";
    case TokenKind::RBrace: return "}";
    case TokenKind::LBracket: return "[";
    case TokenKind::RBracket: return "]";
    case TokenKind::Comma: return ",";
    case TokenKind::Colon: return ":";
    case TokenKind::ColonEq: return ":=";
    case TokenKind::Semicolon: return ";";
    case TokenKind::Dot: return ".";
    case TokenKind::DotDot: return "..";
    case TokenKind::DotDotEq: return "..=";
    case TokenKind::Ellipsis: return "...";
    case TokenKind::Question: return "?";
    case TokenKind::QuestionQuestion: return "??";
    case TokenKind::Hash: return "#";
    case TokenKind::Arrow: return "->";
    case TokenKind::PipeGt: return "|>";
    case TokenKind::Plus: return "+";
    case TokenKind::Minus: return "-";
    case TokenKind::Star: return "*";
    case TokenKind::Slash: return "/";
    case TokenKind::Percent: return "%";
    case TokenKind::Amp: return "&";
    case TokenKind::Pipe: return "|";
    case TokenKind::Caret: return "^";
    case TokenKind::Tilde: return "~";
    case TokenKind::Bang: return "!";
    case TokenKind::Shl: return "<<";
    case TokenKind::Shr: return ">>";
    case TokenKind::AmpAmp: return "&&";
    case TokenKind::PipePipe: return "||";
    case TokenKind::EqEq: return "==";
    case TokenKind::BangEq: return "!=";
    case TokenKind::Lt: return "<";
    case TokenKind::LtEq: return "<=";
    case TokenKind::Gt: return ">";
    case TokenKind::GtEq: return ">=";
    case TokenKind::Eq: return "=";
    case TokenKind::PlusEq: return "+=";
    case TokenKind::MinusEq: return "-=";
    case TokenKind::StarEq: return "*=";
    case TokenKind::SlashEq: return "/=";
    case TokenKind::PercentEq: return "%=";
    case TokenKind::AmpEq: return "&=";
    case TokenKind::PipeEq: return "|=";
    case TokenKind::CaretEq: return "^=";
    case TokenKind::ShlEq: return "<<=";
    case TokenKind::ShrEq: return ">>=";
    }
    return "UNKNOWN";
}

std::string_view literalSuffixName(LiteralSuffix suffix) noexcept {
    switch (suffix) {
    case LiteralSuffix::None: return "";
    case LiteralSuffix::I8: return "i8";
    case LiteralSuffix::I16: return "i16";
    case LiteralSuffix::I32: return "i32";
    case LiteralSuffix::I64: return "i64";
    case LiteralSuffix::U8: return "u8";
    case LiteralSuffix::U16: return "u16";
    case LiteralSuffix::U32: return "u32";
    case LiteralSuffix::U64: return "u64";
    case LiteralSuffix::F32: return "f32";
    case LiteralSuffix::F64: return "f64";
    }
    return "";
}

TokenKind lookupKeyword(std::string_view ident) noexcept {
    if (ident == "func") return TokenKind::KwFunc;
    if (ident == "extern") return TokenKind::KwExtern;
    if (ident == "use") return TokenKind::KwUse;
    if (ident == "pub") return TokenKind::KwPub;
    if (ident == "attach") return TokenKind::KwAttach;
    if (ident == "trait") return TokenKind::KwTrait;
    if (ident == "for") return TokenKind::KwFor;
    if (ident == "in") return TokenKind::KwIn;
    if (ident == "self") return TokenKind::KwSelf;
    if (ident == "defer") return TokenKind::KwDefer;
    if (ident == "errdefer") return TokenKind::KwErrDefer;
    if (ident == "static_assert") return TokenKind::KwStaticAssert;
    if (ident == "record") return TokenKind::KwRecord;
    if (ident == "union") return TokenKind::KwUnion;
    if (ident == "choice") return TokenKind::KwChoice;
    if (ident == "const") return TokenKind::KwConst;
    if (ident == "static") return TokenKind::KwStatic;
    if (ident == "var") return TokenKind::KwVar;
    if (ident == "mut") return TokenKind::KwMut;
    if (ident == "if") return TokenKind::KwIf;
    if (ident == "elif") return TokenKind::KwElif;
    if (ident == "then") return TokenKind::KwThen;
    if (ident == "else") return TokenKind::KwElse;
    if (ident == "match") return TokenKind::KwMatch;
    if (ident == "case") return TokenKind::KwCase;
    if (ident == "loop") return TokenKind::KwLoop;
    if (ident == "while") return TokenKind::KwWhile;
    if (ident == "do") return TokenKind::KwDo;
    if (ident == "zone") return TokenKind::KwZone;
    if (ident == "pass") return TokenKind::KwPass;
    if (ident == "break") return TokenKind::KwBreak;
    if (ident == "continue") return TokenKind::KwContinue;
    if (ident == "return") return TokenKind::KwReturn;
    if (ident == "as") return TokenKind::KwAs;
    if (ident == "asm") return TokenKind::KwAsm;
    if (ident == "sizeof") return TokenKind::KwSizeof;
    if (ident == "alignof") return TokenKind::KwAlignof;
    if (ident == "true") return TokenKind::KwTrue;
    if (ident == "false") return TokenKind::KwFalse;
    if (ident == "null") return TokenKind::KwNull;
    if (ident == "i8") return TokenKind::KwI8;
    if (ident == "i16") return TokenKind::KwI16;
    if (ident == "i32") return TokenKind::KwI32;
    if (ident == "i64") return TokenKind::KwI64;
    if (ident == "u8") return TokenKind::KwU8;
    if (ident == "u16") return TokenKind::KwU16;
    if (ident == "u32") return TokenKind::KwU32;
    if (ident == "u64") return TokenKind::KwU64;
    if (ident == "f32") return TokenKind::KwF32;
    if (ident == "f64") return TokenKind::KwF64;
    if (ident == "bool") return TokenKind::KwBool;
    if (ident == "unit") return TokenKind::KwUnit;
    if (ident == "never") return TokenKind::KwNever;
    if (ident == "str") return TokenKind::KwStr;
    return TokenKind::Ident;
}

bool isTypeKeyword(TokenKind kind) noexcept {
    switch (kind) {
    case TokenKind::KwI8:
    case TokenKind::KwI16:
    case TokenKind::KwI32:
    case TokenKind::KwI64:
    case TokenKind::KwU8:
    case TokenKind::KwU16:
    case TokenKind::KwU32:
    case TokenKind::KwU64:
    case TokenKind::KwF32:
    case TokenKind::KwF64:
    case TokenKind::KwBool:
    case TokenKind::KwUnit:
    case TokenKind::KwNever:
    case TokenKind::KwStr:
        return true;
    default:
        return false;
    }
}

} // namespace stag
