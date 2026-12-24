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

#include "TestFramework.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Formatter.hpp"
#include "stag/Lexer.hpp"
#include "stag/SourceManager.hpp"

using namespace stag;

namespace {

std::vector<Token> lexString(const std::string &src, DiagnosticEngine &diags,
                             std::vector<Comment> *comments = nullptr) {
    SourceManager sm;
    const FileId fid = sm.addBuffer("<test>", src);
    Lexer lexer(fid, sm.getFile(fid)->content, diags, 0, comments);
    return lexer.tokenize();
}

} // namespace

STAG_TEST(lexer_keywords_and_operators) {
    DiagnosticEngine diags;
    const auto toks = lexString(
        "func extern var mut if elif then else match case loop while for in do pass "
        "break continue return as true false "
        "i8 i16 i32 i64 u8 u16 u32 u64 f32 f64 bool unit never str "
        ":= -> |> <<= >>= << >> <= >= == != && || += -= *= /= %= &= |= ^= @outer",
        diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(toks.size() == 60);
    STAG_CHECK_EQ(toks[0].kind, TokenKind::KwFunc);
    STAG_CHECK_EQ(toks[2].kind, TokenKind::KwVar);
    STAG_CHECK_EQ(toks[3].kind, TokenKind::KwMut);
    STAG_CHECK_EQ(toks[8].kind, TokenKind::KwMatch);
    STAG_CHECK_EQ(toks[9].kind, TokenKind::KwCase);
    STAG_CHECK_EQ(toks[15].kind, TokenKind::KwPass);
    STAG_CHECK_EQ(toks[36].kind, TokenKind::ColonEq);
    STAG_CHECK_EQ(toks[37].kind, TokenKind::Arrow);
    STAG_CHECK_EQ(toks[38].kind, TokenKind::PipeGt);
    STAG_CHECK_EQ(toks[39].kind, TokenKind::ShlEq);
    STAG_CHECK_EQ(toks[40].kind, TokenKind::ShrEq);
    STAG_CHECK_EQ(toks[57].kind, TokenKind::Label);
    STAG_CHECK_EQ(toks[57].text, std::string("outer"));
    STAG_CHECK_EQ(toks[58].kind, TokenKind::Newline);
    STAG_CHECK_EQ(toks[59].kind, TokenKind::Eof);
}

STAG_TEST(lexer_legacy_keywords_are_plain_idents) {
    DiagnosticEngine diags;
    const auto toks = lexString("fn let stag on when end", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(toks.size() == 8); // 6 idents + Newline + Eof
    for (size_t i = 0; i < 6; ++i) {
        STAG_CHECK_EQ(toks[i].kind, TokenKind::Ident);
    }
}

STAG_TEST(lexer_nested_comments_and_bom) {
    DiagnosticEngine diags;
    std::vector<Comment> comments;
    const std::string src = "\xEF\xBB\xBF// line comment\n/* outer /* inner /* deep */ */ */ 42";
    const auto toks = lexString(src, diags, &comments);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(toks.size() == 3); // 42, Newline, Eof
    STAG_CHECK_EQ(toks[0].kind, TokenKind::IntLiteral);
    STAG_CHECK_EQ(toks[0].intValue, 42ULL);
    STAG_CHECK_EQ(comments.size(), 2ULL);
}

STAG_TEST(lexer_unterminated_block_comment) {
    DiagnosticEngine diags;
    (void)lexString("/* outer /* inner */", diags);
    STAG_CHECK(diags.hasErrors());
    STAG_REQUIRE(!diags.diagnostics().empty());
    STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0002"));
}

STAG_TEST(lexer_numeric_literals_and_suffixes) {
    DiagnosticEngine diags;
    const auto toks = lexString(
        "0 1_000_000 0xFF_00u32 0b1010_0101u8 0o755i16 3.14 1.5e-2f32 2f64 18446744073709551615u64",
        diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(toks.size() == 11); // 9 literals + Newline + Eof
    STAG_CHECK_EQ(toks[0].intValue, 0ULL);
    STAG_CHECK_EQ(toks[1].intValue, 1000000ULL);
    STAG_CHECK_EQ(toks[2].intValue, 0xFF00ULL);
    STAG_CHECK_EQ(toks[2].suffix, LiteralSuffix::U32);
    STAG_CHECK_EQ(toks[3].intValue, 0xA5ULL);
    STAG_CHECK_EQ(toks[3].suffix, LiteralSuffix::U8);
    STAG_CHECK_EQ(toks[4].intValue, 0755ULL);
    STAG_CHECK_EQ(toks[4].suffix, LiteralSuffix::I16);
    STAG_CHECK_EQ(toks[5].kind, TokenKind::FloatLiteral);
    STAG_CHECK_EQ(toks[6].kind, TokenKind::FloatLiteral);
    STAG_CHECK_EQ(toks[6].suffix, LiteralSuffix::F32);
    STAG_CHECK_EQ(toks[7].kind, TokenKind::FloatLiteral);
    STAG_CHECK_EQ(toks[7].suffix, LiteralSuffix::F64);
    STAG_CHECK_EQ(toks[8].intValue, 18446744073709551615ULL);
    STAG_CHECK_EQ(toks[8].suffix, LiteralSuffix::U64);
}

STAG_TEST(lexer_invalid_numbers_and_utf8) {
    {
        DiagnosticEngine diags;
        (void)lexString("0x", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0004"));
    }
    {
        DiagnosticEngine diags;
        (void)lexString("0b102", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0005"));
    }
    {
        DiagnosticEngine diags;
        (void)lexString("99999999999999999999999999", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0006"));
    }
    {
        DiagnosticEngine diags;
        (void)lexString("42foo", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0007"));
    }
    {
        DiagnosticEngine diags;
        (void)lexString("1.0e+", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0008"));
    }
    {
        DiagnosticEngine diags;
        (void)lexString("@", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0003"));
    }
    {
        DiagnosticEngine diags;
        (void)lexString("\xFF\xFE", diags);
        STAG_CHECK(diags.hasErrors());
        STAG_CHECK_EQ(diags.diagnostics()[0].code, std::string("E0001"));
    }
}

STAG_TEST(lexer_strings_and_asm_keyword) {
    DiagnosticEngine diags;
    const auto toks = lexString("asm \"nop\" \"a\\nb\\t\\x41\\\\\\\"\"", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(toks.size() == 5); // asm, str, str, Newline, Eof
    STAG_CHECK_EQ(toks[0].kind, TokenKind::KwAsm);
    STAG_CHECK_EQ(toks[1].kind, TokenKind::StringLiteral);
    STAG_CHECK_EQ(toks[1].text, std::string("nop"));
    STAG_CHECK_EQ(toks[2].kind, TokenKind::StringLiteral);
    STAG_CHECK_EQ(toks[2].text, std::string("a\nb\tA\\\""));

    {
        DiagnosticEngine d2;
        (void)lexString("\"unterminated\n", d2);
        STAG_CHECK(d2.hasErrors());
        STAG_CHECK_EQ(d2.diagnostics()[0].code, std::string("E0011"));
    }
    {
        DiagnosticEngine d3;
        (void)lexString("\"bad\\q\"", d3);
        STAG_CHECK(d3.hasErrors());
        STAG_CHECK_EQ(d3.diagnostics()[0].code, std::string("E0012"));
    }
    {
        DiagnosticEngine d4;
        (void)lexString("\"bad\\x1Z\"", d4);
        STAG_CHECK(d4.hasErrors());
        STAG_CHECK_EQ(d4.diagnostics()[0].code, std::string("E0013"));
    }
}

STAG_TEST(lexer_pointers_slices_and_ranges) {
    DiagnosticEngine diags;
    const auto toks = lexString("record null [4]i64 *p *mut u8 []mut u8 arr[1..=3] ... ?", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_CHECK_EQ(toks[0].kind, TokenKind::KwRecord);
    STAG_CHECK_EQ(toks[1].kind, TokenKind::KwNull);
    STAG_CHECK_EQ(toks[6].kind, TokenKind::Star);
    STAG_CHECK_EQ(toks[8].kind, TokenKind::Star);
    STAG_CHECK_EQ(toks[9].kind, TokenKind::KwMut);
    STAG_CHECK_EQ(toks[13].kind, TokenKind::KwMut);
    STAG_CHECK_EQ(toks[18].kind, TokenKind::DotDotEq);
    STAG_CHECK_EQ(toks[21].kind, TokenKind::Ellipsis);
    STAG_CHECK_EQ(toks[22].kind, TokenKind::Question);

    {
        DiagnosticEngine d3;
        (void)lexString("1e100f32", d3);
        STAG_CHECK(d3.hasErrors());
        STAG_CHECK_EQ(d3.diagnostics()[0].code, std::string("E0009"));
    }
    {
        DiagnosticEngine d4;
        (void)lexString(std::string("\x07", 1), d4);
        STAG_CHECK(d4.hasErrors());
        STAG_CHECK_EQ(d4.diagnostics()[0].code, std::string("E0010"));
        STAG_CHECK(d4.diagnostics()[0].message.find("\\x07") != std::string::npos);
    }
}

STAG_TEST(lexer_braces_line_continuation_and_new_tokens) {
    DiagnosticEngine diags;
    const auto toks = lexString(
        "func f() {\n"
        "    if true {\n"
        "        x := (\n"
        "            1 +\n"
        "            2\n"
        "        )\n"
        "    }\n"
        "    return 0\n"
        "}\n",
        diags);
    STAG_CHECK(!diags.hasErrors());
    int lbraces = 0;
    int rbraces = 0;
    for (const auto &t : toks) {
        if (t.kind == TokenKind::LBrace) ++lbraces;
        if (t.kind == TokenKind::RBrace) ++rbraces;
    }
    STAG_CHECK_EQ(lbraces, 2);
    STAG_CHECK_EQ(rbraces, 2);
    STAG_CHECK_EQ(toks.back().kind, TokenKind::Eof);

    // Explicit backslash line continuation
    {
        DiagnosticEngine dCont;
        const auto ct = lexString("x := 1 + \\\n    2\n", dCont);
        STAG_CHECK(!dCont.hasErrors());
        int newlines = 0;
        for (const auto &t : ct) {
            if (t.kind == TokenKind::Newline) ++newlines;
        }
        STAG_CHECK_EQ(newlines, 1);
    }

    // New error-handling & metaprogramming tokens: ??, errdefer, static_assert
    {
        DiagnosticEngine dNew;
        const auto nt = lexString("a ?? b\nerrdefer { static_assert(true) }\n", dNew);
        STAG_CHECK(!dNew.hasErrors());
        bool sawQQ = false;
        bool sawErrDefer = false;
        bool sawStaticAssert = false;
        for (const auto &t : nt) {
            if (t.kind == TokenKind::QuestionQuestion) sawQQ = true;
            if (t.kind == TokenKind::KwErrDefer) sawErrDefer = true;
            if (t.kind == TokenKind::KwStaticAssert) sawStaticAssert = true;
        }
        STAG_CHECK(sawQQ);
        STAG_CHECK(sawErrDefer);
        STAG_CHECK(sawStaticAssert);
    }
}

STAG_TEST(lexer_fstring_tokens) {
    DiagnosticEngine diags;
    const auto toks = lexString("f\"hi {name}, {{ok}} {if b then \"y\" else \"n\"}\"", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(toks.size() == 3); // FString, Newline, Eof
    STAG_CHECK_EQ(toks[0].kind, TokenKind::FStringLiteral);
    STAG_CHECK_EQ(toks[2].kind, TokenKind::Eof);

    DiagnosticEngine dErr;
    (void)lexString("f\"unterminated {x", dErr);
    STAG_CHECK(dErr.hasErrors());
    STAG_CHECK_EQ(dErr.diagnostics()[0].code, std::string("E0011"));

    // Phase 14: `zone` keyword token
    DiagnosticEngine dZone;
    const auto zt = lexString("zone scratch:\n    pass\n", dZone);
    STAG_CHECK(!dZone.hasErrors());
    STAG_REQUIRE(zt.size() >= 3);
    STAG_CHECK_EQ(zt[0].kind, TokenKind::KwZone);
    STAG_CHECK_EQ(zt[1].kind, TokenKind::Ident);
    STAG_CHECK_EQ(zt[1].text, std::string("scratch"));
}
