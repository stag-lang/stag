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
#include "stag/CodeGen.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Formatter.hpp"
#include "stag/HintAnalysis.hpp"
#include "stag/Lexer.hpp"
#include "stag/MemoryAnalysis.hpp"
#include "stag/ModuleLoader.hpp"
#include "stag/Optimizer.hpp"
#include "stag/Parser.hpp"
#include "stag/Sema.hpp"
#include "stag/SourceManager.hpp"
#include "stag/Z3MemoryVerifier.hpp"

#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Verifier.h>

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <sstream>

using namespace stag;

namespace {

ast::Program parseString(const std::string &src, DiagnosticEngine &diags,
                         bool allowLegacyBlocks = true) {
    SourceManager sm;
    const FileId fid = sm.addBuffer("<test>", src);
    Lexer lexer(fid, sm.getFile(fid)->content, diags);
    auto toks = lexer.tokenize();
    Parser parser(toks, diags, 0, allowLegacyBlocks);
    return parser.parseProgram();
}

} // namespace

STAG_TEST(parser_functions_bindings_and_precedence) {
    DiagnosticEngine diags;
    const auto prog = parseString(R"(
func add(a: i64, b: i64) -> i64 = a + b

func compute(var n: i64) -> i64:
    x := 1 + 2 * 3
    y: i64 := x |> add(10)
    var total = y
    total += n
    return total
)", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(prog.functions.size() == 2);
    STAG_CHECK_EQ(prog.functions[0].name, std::string("add"));
    STAG_CHECK_EQ(prog.functions[1].name, std::string("compute"));
    STAG_CHECK(prog.functions[1].params[0].isMutable);
}

STAG_TEST(parser_inline_record_and_choice_methods) {
    DiagnosticEngine diags;
    const auto prog = parseString(R"(
pub record Pair[A, B]:
    first: A
    second: B

    pub func new(a: A, b: B) -> Pair[A, B] = Pair[A, B] { first: a, second: b }

    pub func get_first(in self) -> *A = &self.first

pub choice Shape:
    Dot
    Circle(i64)
    Rect { w: i64, h: i64 }

    pub func area(in self) -> i64:
        match self:
            case Shape.Dot: 1
            case Shape.Circle(r): *r * *r * 3
            case Shape.Rect { w, h }: *w * *h

pub trait Printable:
    func show_len(in self) -> i64

attach Shape : Printable:
    pub func show_len(in self) -> i64 = self.area()
)", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(prog.records.size() == 1);
    STAG_CHECK_EQ(prog.records[0].fields.size(), 2ULL);
    STAG_REQUIRE(prog.choices.size() == 1);
    STAG_CHECK_EQ(prog.choices[0].variants.size(), 3ULL);
    STAG_REQUIRE(prog.traits.size() == 1);
    // 2 inline OnDecls (Pair + Shape) + 1 explicit attach (Shape : Printable)
    STAG_REQUIRE(prog.onBlocks.size() == 3);
    STAG_CHECK(prog.onBlocks[0].wasInline);
    STAG_CHECK_EQ(prog.onBlocks[0].targetType, std::string("Pair"));
    STAG_CHECK_EQ(prog.onBlocks[0].methods.size(), 2ULL);
    STAG_CHECK(prog.onBlocks[1].wasInline);
    STAG_CHECK_EQ(prog.onBlocks[1].targetType, std::string("Shape"));
    STAG_CHECK_EQ(prog.onBlocks[1].methods.size(), 1ULL);
    STAG_CHECK(!prog.onBlocks[2].wasInline);
    STAG_CHECK(prog.onBlocks[2].forTrait.has_value());
}

STAG_TEST(parser_control_flow_indentation_and_inline_forms) {
    DiagnosticEngine diags;
    const auto prog = parseString(R"(
func demo(n: i64) -> i64:
    sign := if n < 0:
        -1
    elif n == 0:
        0
    else:
        1

    inline_if := if sign > 0 then 10 elif sign == 0 then 5 else 0

    grade := match:
        case inline_if >= 10: "A"
        else: "B"

    var acc = 0
    for i in 0..=5:
        acc += i

    found := @outer: loop:
        var j = 0
        while j < 4:
            if j == 2 then break @outer acc + j
            j += 1
        break 0

    scoped := do:
        tmp := found + inline_if
        tmp

    if grade == "A": return scoped
    scoped - 1
)", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(prog.functions.size() == 1);
}

STAG_TEST(parser_pointers_deref_and_generics) {
    DiagnosticEngine diags;
    const auto prog = parseString(R"(
func ptr_ops(p: *i64, q: *mut i64, s: []mut u8) -> i64:
    v := *p
    *q = v + 1
    *q += *p * *p
    a := &v
    var b = 3
    c := &mut b
    *c = *a
    var xs = List[*u8].new()
    var ys = List[*mut i64].new()
    xs.len() + ys.len() + s.len
)", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_REQUIRE(prog.functions.size() == 1);
    const auto &params = prog.functions[0].params;
    STAG_REQUIRE(params.size() == 3);
    const auto *p0 = std::get_if<ast::PtrTypeExpr>(&params[0].type->node);
    const auto *p1 = std::get_if<ast::PtrTypeExpr>(&params[1].type->node);
    const auto *s2 = std::get_if<ast::SliceTypeExpr>(&params[2].type->node);
    STAG_REQUIRE(p0 != nullptr && !p0->isMutable);
    STAG_REQUIRE(p1 != nullptr && p1->isMutable);
    STAG_REQUIRE(s2 != nullptr && s2->isMutable);
}

STAG_TEST(parser_extern_blocks_closures_defer_asm_and_tests) {
    DiagnosticEngine diags;
    const auto prog = parseString(R"(
use kit.io (Console)
use kit.math as math

extern "C":
    func malloc(n: u64) -> *mut u8
    func free(p: *mut u8)
    const errno_ro: i32
    var errno_rw: i32

extern record OpaqueHandle
extern packed record Header:
    tag: u8
    len: u32

extern func callback(x: i64) -> i64 = x * 2

func run(cb: func(i64) -> i64) -> i64:
    defer:
        pass
    defer if true then pass
    inc := func(v: i64) -> i64 = v + 1
    multi := func(v: i64) -> i64:
        t := v * 2
        t + 1
    msg := f"res={cb(inc(multi(1)))}"
    _ := msg
    asm volatile { "nop" }
    0

test "basic check":
    x := 2 + 2
    _ := x
)", diags);
    STAG_CHECK(!diags.hasErrors());
    STAG_CHECK_EQ(prog.imports.size(), 2ULL);
    STAG_CHECK_EQ(prog.externGlobals.size(), 2ULL);
    STAG_CHECK_EQ(prog.records.size(), 2ULL);
    STAG_CHECK(prog.records[0].isOpaque);
    STAG_CHECK(prog.records[1].isPacked);
    STAG_CHECK_EQ(prog.tests.size(), 1ULL);
    STAG_CHECK_EQ(prog.tests[0].name, std::string("basic check"));
    STAG_CHECK(prog.usesFString);
}

STAG_TEST(parser_syntax_errors_and_limits) {
    {
        DiagnosticEngine d;
        (void)parseString("func f() -> bool = 1 < 2 < 3\n", d);
        STAG_CHECK(d.hasErrors());
        STAG_CHECK_EQ(d.diagnostics()[0].code, std::string("E1033"));
    }
    {
        DiagnosticEngine d;
        (void)parseString("func f():\n    x := []\n", d);
        STAG_CHECK(d.hasErrors());
        STAG_CHECK_EQ(d.diagnostics()[0].code, std::string("E1050"));
    }
    {
        DiagnosticEngine d;
        (void)parseString("test \"\":\n    pass\n", d);
        STAG_CHECK(d.hasErrors());
        STAG_CHECK_EQ(d.diagnostics()[0].code, std::string("E1092"));
    }
    {
        std::string deep = "func f() -> i64 = ";
        for (int i = 0; i < 300; ++i) deep += "(";
        deep += "1";
        for (int i = 0; i < 300; ++i) deep += ")";
        deep += "\n";
        DiagnosticEngine d;
        (void)parseString(deep, d);
        STAG_CHECK(d.hasErrors());
        STAG_CHECK_EQ(d.diagnostics()[0].code, std::string("E1099"));
    }
}

STAG_TEST(parser_rejects_all_removed_legacy_syntax) {
    const std::vector<std::pair<std::string, std::string>> legacyCases = {
        {"#syntax modern\nfunc main() -> i32 = 0\n", "E1100"},
        {"#syntax legacy\nfn main() -> i32 { 0 }\n", "E1100"},
        {"fn main() -> i32 { 0 }\n", "E1101"},
        {"func main() -> i32:\n    let x = 1\n    0\n", "E1101"},
        {"on Point {\n    fn x(&self) -> i64 => self.x\n}\n", "E1101"},
        {"func f(x: i64) -> i64:\n    when x { 1 => 2, else => 3 }\n", "E1101"},
        {"func f(p: ^i64) -> i64 = 0\n", "E1101"},
        {"func f(p: *i64) -> i64 = p.^\n", "E1101"},
        {"func f() -> i64 = List::new()\n", "E1101"},
        {"func f() -> i64 => 1\n", "E1101"},
        {"func f() -> i64:\n    c := |x: i64| x + 1\n    0\n", "E1101"},
    };
    for (const auto &[code, expectedErr] : legacyCases) {
        DiagnosticEngine d;
        (void)parseString(code, d);
        STAG_CHECK(d.hasErrors());
        if (!d.diagnostics().empty()) {
            STAG_CHECK_EQ(d.diagnostics()[0].code, expectedErr);
        }
    }
}

STAG_TEST(formatter_canonicalizes_spacing_comments_and_preserves_ast) {
    // Messily formatted valid Stag code with 2-space indent, extra spaces, comments,
    // inline record/choice methods, pointers, closures, f-strings, and tests.
    const std::string messy = R"(// Top header comment
use   kit.io  (  Console )
use kit.list(List)

pub record   Point:
  x:i64
  y :  i64

  pub func  sum( in self ) -> i64 = self.x+self.y
  pub func bump(mut self,d:i64):
    self.x+=d

extern func cb(a:*u8)->i64:
  v:=*(a as *i64)
  v+1

func demo(p:*mut Point,raw:*i64)->i64:
  // Inside function comment
  var acc=(*p).x+*raw
  xs:=List[i64].new()
  f:=func(z:i64)->i64=z*2
  msg:=f"val={*raw} len={xs.len()}"
  _:=msg
  while acc<10:
    acc+=f(1)
  match acc:
    case 10:acc
    else:0

test "fmt test":
  x:=2+2
  _:=x
)";

    DiagnosticEngine d1;
    const FormatResult r1 = formatSource(messy, "messy.stag", d1);
    STAG_CHECK(!d1.hasErrors());
    STAG_REQUIRE(r1.success);
    STAG_CHECK(r1.formatted.find("// Top header comment") != std::string::npos);
    STAG_CHECK(r1.formatted.find("// Inside function comment") != std::string::npos);
    STAG_CHECK(r1.formatted.find("use kit.io (Console)") != std::string::npos);
    STAG_CHECK(r1.formatted.find("    pub func sum(in self) -> i64 = self.x + self.y") !=
              std::string::npos);
    STAG_CHECK(r1.formatted.find("    var acc = (*p).x + *raw") != std::string::npos);
    STAG_CHECK(r1.formatted.find("    v := *(a as *i64)") != std::string::npos);
    STAG_CHECK(r1.formatted.find("test \"fmt test\" {") != std::string::npos);

    // 1. Strict idempotency: fmt(fmt(x)) == fmt(x)
    DiagnosticEngine d2;
    const FormatResult r2 = formatSource(r1.formatted, "messy.stag", d2);
    STAG_CHECK(!d2.hasErrors());
    STAG_REQUIRE(r2.success);
    STAG_CHECK_EQ(r2.formatted, r1.formatted);

    // 2. Semantic / AST invariance: dumpAst(parse(messy)) == dumpAst(parse(formatted))!
    DiagnosticEngine da, db;
    const auto astBefore = parseString(messy, da);
    const auto astAfter = parseString(r1.formatted, db);
    STAG_CHECK(!da.hasErrors());
    STAG_CHECK(!db.hasErrors());
    std::ostringstream sa, sb;
    ast::dumpAst(astBefore, sa);
    ast::dumpAst(astAfter, sb);
    STAG_CHECK_EQ(sa.str(), sb.str());

    // 3. Invalid / removed syntax is rejected by formatter as well (formatter is NOT a migrator).
    DiagnosticEngine dOld;
    const FormatResult rOld = formatSource("fn old() -> i32 { 0 }\n", "old.stag", dOld);
    STAG_CHECK(!rOld.success);
    STAG_CHECK(dOld.hasErrors());
}

STAG_TEST(parser_phase14_zone_ast_and_formatter_invariance) {
    const std::string src = R"STAG(
func compute() -> i64:
    total := zone scratch:
        p := scratch.new(40)
        buf := scratch.alloc[i64](4)
        buf[0] = *p + 2
        zone inner:
            tmp := inner.fill(2, 1)
            buf[0] += tmp[0] - tmp[1]
        buf[0]
    total
)STAG";
    DiagnosticEngine d1, d2, dFmt1, dFmt2;
    const auto ast1 = parseString(src, d1);
    STAG_CHECK(!d1.hasErrors());

    const FormatResult r1 = formatSource(src, "zone_test.stag", dFmt1);
    STAG_REQUIRE(r1.success);
    STAG_CHECK(!dFmt1.hasErrors());
    STAG_CHECK(r1.formatted.find("zone scratch {") != std::string::npos);
    STAG_CHECK(r1.formatted.find("zone inner {") != std::string::npos);

    const FormatResult r2 = formatSource(r1.formatted, "zone_test.stag", dFmt2);
    STAG_REQUIRE(r2.success);
    STAG_CHECK_EQ(r2.formatted, r1.formatted);

    const auto ast2 = parseString(r1.formatted, d2);
    STAG_CHECK(!d2.hasErrors());
    std::ostringstream s1, s2;
    ast::dumpAst(ast1, s1);
    ast::dumpAst(ast2, s2);
    STAG_CHECK_EQ(s1.str(), s2.str());
    STAG_CHECK(s1.str().find("Zone scratch") != std::string::npos);
    STAG_CHECK(s1.str().find("Zone inner") != std::string::npos);
}

STAG_TEST(parser_phase17_tri_style_tuples_named_args_and_deep_recursion) {
    // 1. Tri-style blocks: default indent, optional `{ ... }` braces, optional `end` terminators,
    //    plus a variable literally named `end`, tuples, destructuring, named/default args, `*v`,
    //    and `in z: zone`.
    const std::string triSrc = R"STAG(
record Pt {
    x: i64
    y: i64
}

choice Opt[T]:
    None
    Some(T)
end

func plot(x: i64, y: i64 = 10, scale: i64 = 2) -> (i64, (i64, i64)) {
    end := x + y;
    if end > 0 {
        return (end, (x * scale, y * scale));
    } else {
        return (0, (0, 0));
    }
}

func fill_zone(in z: zone, n: i64) -> []mut i64:
    buf := z.alloc[i64](n)
    var i: i64 = 0
    while i < n:
        buf[i] = i
        i += 1
    end
    buf
end

func main() -> i32:
    (total, (sx, _)) := plot(y=20, x=5)
    t := (1, (2, 3))
    v := t.1.0 + total + sx
    o := Opt.Some(v)
    p := &o
    res := match p:
        case Opt.Some(*n): n
        case Opt.None: 0
    res as i32
)STAG";
    DiagnosticEngine d;
    const auto prog = parseString(triSrc, d);
    STAG_CHECK(!d.hasErrors());
    STAG_CHECK_EQ(prog.records.size(), 1U);
    STAG_CHECK_EQ(prog.choices.size(), 1U);
    STAG_CHECK_EQ(prog.functions.size(), 3U);

    // 2. Formatter always emits official brace-delimited `{ ... }` blocks (even if legacy
    //    block styles are requested in FormatOptions) and migrates legacy indent/end inputs to braces.
    for (BlockStylePolicy bs :
         {BlockStylePolicy::Indent, BlockStylePolicy::Braces, BlockStylePolicy::End}) {
        FormatOptions fopt;
        fopt.blockStyle = bs;
        fopt.semicolons = (bs == BlockStylePolicy::Braces) ? SemicolonPolicy::Required
                                                           : SemicolonPolicy::Forbidden;
        DiagnosticEngine df1, df2;
        const FormatResult r1 = formatSource(triSrc, "tri.stag", df1, fopt);
        STAG_REQUIRE(r1.success);
        STAG_CHECK(!df1.hasErrors());
        const FormatResult r2 = formatSource(r1.formatted, "tri.stag", df2, fopt);
        STAG_REQUIRE(r2.success);
        STAG_CHECK(!df2.hasErrors());
        STAG_CHECK_EQ(r1.formatted, r2.formatted);
        STAG_CHECK(r1.formatted.find("func plot(") != std::string::npos);
        STAG_CHECK(r1.formatted.find("} else {") != std::string::npos);
        STAG_CHECK(r1.formatted.find("\nend\n") == std::string::npos);
        // Output must parse cleanly in strict brace-only mode (allowLegacyBlocks=false).
        DiagnosticEngine strictD;
        (void)parseString(r1.formatted, strictD, /*allowLegacyBlocks=*/false);
        STAG_CHECK(!strictD.hasErrors());
    }

    // 3. Deep recursion stability: 400 nested parens, unary `!`, blocks, and pointer types
    //    must all produce clean E1099 diagnostics without stack overflow.
    {
        std::string deepUnary = "func f() -> bool = ";
        for (int i = 0; i < 400; ++i) deepUnary += "!";
        deepUnary += "true\n";
        DiagnosticEngine du;
        (void)parseString(deepUnary, du);
        STAG_CHECK(du.hasErrors());
        STAG_CHECK_EQ(du.diagnostics()[0].code, std::string("E1099"));
    }
    {
        std::string deepPtr = "func f(p: ";
        for (int i = 0; i < 400; ++i) deepPtr += "*";
        deepPtr += "i64) -> i64 = 0\n";
        DiagnosticEngine dp;
        (void)parseString(deepPtr, dp);
        STAG_CHECK(dp.hasErrors());
        STAG_CHECK_EQ(dp.diagnostics()[0].code, std::string("E1099"));
    }
    {
        std::string deepBlk = "func f() -> i64:\n";
        for (int i = 0; i < 320; ++i) deepBlk += "    do { ";
        deepBlk += "1";
        for (int i = 0; i < 320; ++i) deepBlk += " }";
        deepBlk += "\n";
        DiagnosticEngine db;
        (void)parseString(deepBlk, db);
        STAG_CHECK(db.hasErrors());
        STAG_CHECK_EQ(db.diagnostics()[0].code, std::string("E1099"));
    }
}

STAG_TEST(ParserFuzzerHuntedRecoveryNoHang) {
    // Regression tests for all infinite-loop hangs hunted by LLVM libFuzzer:
    // 1. Unmatched `)` inside brace-delimited choice must not corrupt Lexer brace depth.
    {
        DiagnosticEngine d;
        (void)parseString("choice Msg {\n    Empty\n    Val i64)\n    Pair { a: i64, b: i64 }\n}\n",
                          d);
        STAG_CHECK(d.hasErrors());
    }
    // 2. Truncated `match m:` followed immediately by dedented `func` (flat-end Dedent recovery).
    {
        DiagnosticEngine d;
        (void)parseString(
            "func main() -> i32:\n    acc += match m:\nfunc main() -> i32 = 0i32\n", d);
        STAG_CHECK(d.hasErrors());
    }
    // 3. Invalid token at start of line inside brace-delimited `match m { ... }`.
    {
        DiagnosticEngine d;
        (void)parseString("func main() -> i32 {\n    acc += match m {\n        case 1: 0\n"
                          "    when:\n        case true: 1\n    }\n    return 0i32\n}\n",
                          d);
        STAG_CHECK(d.hasErrors());
    }
    // 4. Multi-segment dotted module path in `case` pattern matching (`kit.outcome.Outcome.Ok(v)`).
    {
        DiagnosticEngine d;
        auto prog = parseString(
            "func f(r: i64) -> i64:\n    match r:\n        case kit.outcome.Outcome.Ok(v): v\n"
            "        case kit.outcome.Outcome[i64, i32].Err(e): 0\n",
            d);
        STAG_CHECK(!d.hasErrors());
        STAG_REQUIRE(prog.functions.size() == 1);
    }
}

STAG_TEST(FormatterFuzzerHuntedIdempotenceAndRoundTrip) {
    // Regression tests for all 6 Formatter bugs hunted by the 3-engine fuzzer ensemble:
    // 1. Unary `-` / `&` / `*` and binary assignment over inline control-flow (`for`, `zone`,
    //    `while`, `loop`, `match`, `do`) must preserve the AST losslessly and be idempotent.
    // 2. Deep unary minus chains (70+ `-`) must use `- -x` spacing rather than `-(-x)` parens
    //    so re-parsing never hits E1099 nesting depth overflow.
    // 3. Bare identifier `end` in statement/tail position must emit `(end)` so it is never
    //    re-parsed as a contextual block terminator on the second pass.
    const std::string deepUnary = std::string(70, '-') + "x";
    const std::vector<std::string> cases = {
        "func main() -> i32 {\n    - for i in 0..8 {\n        x := i\n    }\n    return 0i32\n}\n",
        "func main() -> i32 {\n    & for j in 0..4 {\n        y := j\n    }\n    return 0i32\n}\n",
        "func main() -> i32:\n    *zone z:\n        arr := z.alloc[i64](4)\n    end\n    return 0i32\nend\n",
        "func main() -> i32 {\n    for i in 0..4 {\n        a := i\n    } /= acc += 1\n    return 0i32\n}\n",
        "func main() -> i32 {\n    var x: i64 = 1\n    y := " + deepUnary + "\n    return 0i32\n}\n",
        "func main() -> i32:\n    acc := match m:\n        case 1: 10\n        else: 20\n    end\n    end\n    return 0i32\nend\n",
        "func main() -> i32 {\n    a := -(match m { case 1: 2; else: 3 })\n    b := -(do { })\n    return 0i32\n}\n",
    };

    const BlockStylePolicy styles[3] = {
        BlockStylePolicy::Indent,
        BlockStylePolicy::Braces,
        BlockStylePolicy::End,
    };

    const SemicolonPolicy semiPolicies[3] = {
        SemicolonPolicy::Optional,
        SemicolonPolicy::Required,
        SemicolonPolicy::Forbidden,
    };

    for (const auto &src : cases) {
        for (BlockStylePolicy st : styles) {
            for (SemicolonPolicy sp : semiPolicies) {
                FormatOptions opts;
                opts.blockStyle = st;
                opts.semicolons = sp;

                DiagnosticEngine d1;
                const FormatResult r1 = formatSource(src, "<hunted.stag>", d1, opts);
                STAG_REQUIRE(r1.success);
                STAG_CHECK(!d1.hasErrors());

                // Must re-parse cleanly without errors (no E1099 depth blowup!)
                DiagnosticEngine dp;
                (void)parseString(r1.formatted, dp);
                STAG_CHECK(!dp.hasErrors());

                // Must be strictly idempotent: format(format(src)) == format(src)
                DiagnosticEngine d2;
                const FormatResult r2 = formatSource(r1.formatted, "<hunted2.stag>", d2, opts);
                STAG_REQUIRE(r2.success);
                STAG_CHECK(!d2.hasErrors());
                STAG_CHECK_EQ(r2.formatted, r1.formatted);
            }
        }
    }
    // Verify `AssignExpr` with multi-line `match` + `SemicolonPolicy::Required` does not
    // append `;` onto the final match arm (which would change arm type from `i64` to `unit`!).
    {
        const std::string matchAssign =
            "func main() -> i32:\n    var acc: i64 = 1\n    acc += match:\n"
            "        case acc > 0: 1\n        else: 0\n    return acc as i32\n";
        FormatOptions opts;
        opts.blockStyle = BlockStylePolicy::Indent;
        opts.semicolons = SemicolonPolicy::Required;
        DiagnosticEngine d1;
        const FormatResult r1 = formatSource(matchAssign, "<match_semi.stag>", d1, opts);
        STAG_REQUIRE(r1.success);
        STAG_CHECK(r1.formatted.find("else: 0;") == std::string::npos);
        DiagnosticEngine d2;
        const FormatResult r2 = formatSource(r1.formatted, "<match_semi2.stag>", d2, opts);
        STAG_REQUIRE(r2.success);
        STAG_CHECK_EQ(r2.formatted, r1.formatted);
    }
    // Regression for GRAMATRON_AST hunted bug: inside `{ ... }` brace blocks, an identifier
    // at end of line (`(a0, (a1, a2)) := tup`) followed by another tuple destructuring on the
    // next line (`(b0, (b1, b2)) := tup`) must NOT be misparsed as `tup(b0, (b1, b2))`!
    {
        const std::string braceConsecTuple =
            "func main() -> i32 {\n"
            "    tup := (1, (2, true))\n"
            "    (a0, (a1, a2)) := tup\n"
            "    (b0, (b1, b2)) := tup\n"
            "    return (a0 + b0) as i32\n"
            "}\n";
        DiagnosticEngine d;
        auto prog = parseString(braceConsecTuple, d);
        STAG_CHECK(!d.hasErrors());
        STAG_REQUIRE(prog.functions.size() == 1);
    }
    // Regression for 20 hunted bugs: bare `break` / `continue` followed by `@label: for ...`
    // on the next line inside a brace block must NOT consume `@label` as break's target!
    {
        const std::string breakBeforeLabel =
            "func main() -> i32 {\n"
            "    var acc: i64 = 0\n"
            "    break\n"
            "    @outer: for i in 0..4 {\n"
            "        acc += i\n"
            "    }\n"
            "    continue\n"
            "    @inner: while acc < 10 {\n"
            "        acc += 1\n"
            "    }\n"
            "    return acc as i32\n"
            "}\n";
        DiagnosticEngine d;
        auto prog = parseString(breakBeforeLabel, d);
        STAG_CHECK(!d.hasErrors());
        STAG_REQUIRE(prog.functions.size() == 1);
    }
}

STAG_TEST(FuzzerAutoExportedRegressions) {
    // Automatically discovers and verifies every `.stag` regression fixture exported by
    // the standalone fuzzer into `tests/fuzzer_regressions/`.
    namespace fs = std::filesystem;
    const fs::path regDir = fs::path(STAG_SOURCE_DIR) / "tests" / "fuzzer_regressions";
    std::error_code ec;
    STAG_REQUIRE(fs::exists(regDir, ec));

    std::vector<fs::path> fixtures;
    for (const auto &ent : fs::directory_iterator(regDir, ec)) {
        if (ent.is_regular_file() && ent.path().extension() == ".stag") {
            fixtures.push_back(ent.path());
        }
    }
    std::sort(fixtures.begin(), fixtures.end());
    STAG_REQUIRE(!fixtures.empty());

    const BlockStylePolicy styles[3] = {
        BlockStylePolicy::Indent,
        BlockStylePolicy::Braces,
        BlockStylePolicy::End,
    };
    const SemicolonPolicy semiPolicies[3] = {
        SemicolonPolicy::Optional,
        SemicolonPolicy::Required,
        SemicolonPolicy::Forbidden,
    };

    for (const auto &fp : fixtures) {
        std::ifstream ifs(fp, std::ios::binary);
        STAG_REQUIRE(ifs.good());
        std::ostringstream ss;
        ss << ifs.rdbuf();
        const std::string src = ss.str();

        SourceManager sm;
        DiagnosticEngine diags;
        const bool needsKit = (src.find("use") != std::string::npos);
        ModuleLoader loader(sm, diags, {}, {}, "", needsKit);
        ModuleGraph graph = loader.loadFromRootBuffer(fp.filename().string(), src);
        if (diags.hasErrors()) {
            // Syntax-error fixtures must still never emit an internal compiler error (E9xxx).
            for (const auto &diag : diags.diagnostics()) {
                STAG_CHECK(!(diag.code.size() >= 2 && diag.code[0] == 'E' && diag.code[1] == '9'));
            }
            continue;
        }

        // Parse-clean fixtures must pass strict formatter round-trip + idempotence across all 9 policies.
        for (BlockStylePolicy st : styles) {
            for (SemicolonPolicy sp : semiPolicies) {
                FormatOptions fOpts;
                fOpts.blockStyle = st;
                fOpts.semicolons = sp;
                DiagnosticEngine fd1;
                const FormatResult r1 = formatSource(src, fp.filename().string(), fd1, fOpts);
                STAG_CHECK(r1.success);
                STAG_CHECK(!fd1.hasErrors());
                DiagnosticEngine fd2;
                const FormatResult r2 =
                    formatSource(r1.formatted, fp.filename().string(), fd2, fOpts);
                STAG_CHECK(r2.success);
                STAG_CHECK(!fd2.hasErrors());
                STAG_CHECK_EQ(r2.formatted, r1.formatted);
            }
        }

        // Semantic + Memory + Differential Par + Hint + CodeGen + O2 verification on Sema-clean fixtures.
        SemanticAnalyzer sema(diags);
        hir::Program hirProg = sema.analyze(graph);
        if (diags.hasErrors()) continue;

        MemoryAnalyzer memOff(diags);
        memOff.analyze(hirProg, hir::ParMode::Off);
        if (diags.hasErrors()) continue;

        const std::string fname = fp.filename().string();
        if (fname.rfind("fuzz_fatal_crash_", 0) == 0 && findZ3Executable().has_value()) {
            DiagnosticEngine z3Diags;
            MemoryAnalysisOptions z3Opts;
            z3Opts.mode = MemoryVerifyMode::Z3;
            z3Opts.z3.vcTimeoutMs = 150U;
            z3Opts.z3.vcRlimit = 60000U;
            z3Opts.z3.totalBudgetMs = 400U;
            MemoryAnalyzer z3Mem(z3Diags);
            z3Mem.analyze(hirProg, hir::ParMode::Off, z3Opts, &sm);
            for (const auto &d : z3Diags.diagnostics()) {
                STAG_CHECK(d.code != "E4011" && d.code != "E9001" && d.code != "E9002");
            }
            DiagnosticEngine restoreDiags;
            MemoryAnalyzer restoreMem(restoreDiags);
            restoreMem.analyze(hirProg, hir::ParMode::Off);
        }

        DiagnosticEngine parDiags;
        MemoryAnalyzer memForce(parDiags);
        memForce.analyze(hirProg, hir::ParMode::Force);
        STAG_CHECK(!parDiags.hasErrors());

        HintAnalyzer hints(diags);
        hints.analyze(hirProg);
        STAG_CHECK(!diags.hasErrors());

        const auto verifyOptLevel = [&](OptLevel lvl) {
            llvm::LLVMContext llvmCtx;
            DiagnosticEngine cgDiags;
            CodeGen cg(llvmCtx, cgDiags);
            CodeGenOptions cgOpts;
            cgOpts.parMode = hir::ParMode::Force;
            auto mod = cg.emitModule(hirProg, "reg_mod", "", cgOpts, &sm);
            STAG_REQUIRE(mod != nullptr);
            STAG_CHECK(!cgDiags.hasErrors());
            std::string verifyErr;
            llvm::raw_string_ostream vos(verifyErr);
            STAG_CHECK(!llvm::verifyModule(*mod, &vos));
            DiagnosticEngine optDiags;
            STAG_CHECK(optimizeModule(*mod, lvl, optDiags));
            STAG_CHECK(!optDiags.hasErrors());
            std::string postErr;
            llvm::raw_string_ostream pvos(postErr);
            STAG_CHECK(!llvm::verifyModule(*mod, &pvos));
        };
        verifyOptLevel(OptLevel::O2);
        if (src.find("@critical") != std::string::npos) {
            verifyOptLevel(OptLevel::Os);
            verifyOptLevel(OptLevel::Oz);
        }
    }
}

STAG_TEST(parser_and_formatter_hunted_51_regressions) {
    // 1. `stag` must be usable as a normal type/variable identifier (never rejected as legacy syntax)
    {
        const std::string src = R"(record stag:
    v: i64

func use_stag(p: *stag, s: []stag) -> i64:
    stag := stag { v: 7 }
    q := &stag
    return q.v + p.v + s.len
)";
        DiagnosticEngine d;
        auto prog = parseString(src, d);
        STAG_CHECK(!d.hasErrors());
        STAG_CHECK_EQ(prog.records.size(), 1u);
    }

    // 2. All 5 hunted root-cause patterns must format cleanly & idempotently across all 9 policies.
    const std::vector<std::string> cases = {
        "choice Empty:\nend\n",
        "func f(o: i64) -> i64:\n    match o:\n    end\n    match:\n    end\n    return o\nend\n",
        "choice Msg:\n    Empty\n    Val(i64)\n    Pair { a: i64, b: i64 }\nend\n"
        "func f(m: Msg) -> i64:\n    x := Msg.Empty = match m:\n        case Msg.Empty: 0\n"
        "        case Msg.Val(v): v * 2\n        case Msg.Pair { a, b }: a + b\n    end\n    return 0\nend\n",
        "func f() -> i64 {\n    m := Msg.Empty\n    (a, b) := tup\n    (end)\n    return p.x + p.y\n    (end)\n}\n",
        "func f() -> i64:\n    a := 606687 . 2\n    b := 0 . 4\n    c := 0.4\n    d := 606687.2\n    return 0\nend\n",
    };

    const BlockStylePolicy styles[3] = {
        BlockStylePolicy::Indent,
        BlockStylePolicy::Braces,
        BlockStylePolicy::End,
    };
    const SemicolonPolicy semis[3] = {
        SemicolonPolicy::Optional,
        SemicolonPolicy::Required,
        SemicolonPolicy::Forbidden,
    };

    for (const auto &src : cases) {
        for (BlockStylePolicy st : styles) {
            for (SemicolonPolicy sp : semis) {
                FormatOptions opts;
                opts.blockStyle = st;
                opts.semicolons = sp;
                DiagnosticEngine d1;
                const auto r1 = formatSource(src, "<hunted51.stag>", d1, opts);
                STAG_CHECK(r1.success);
                STAG_CHECK(!d1.hasErrors());
                DiagnosticEngine d2;
                const auto r2 = formatSource(r1.formatted, "<hunted51.stag>", d2, opts);
                STAG_CHECK(r2.success);
                STAG_CHECK(!d2.hasErrors());
                STAG_CHECK_EQ(r2.formatted, r1.formatted);
            }
        }
    }
}

STAG_TEST(parser_non_brace_block_deprecation_warning_w1001) {
    // 1. Official brace-delimited syntax (including inline `case Pat: expr` arms) passes strict
    //    default mode (allowLegacyBlocks=false) with zero errors and zero W1001.
    {
        const std::string braceSrc = R"STAG(
record Pair {
    a: i64
    b: i64
}
choice Tag {
    Zero
    One(i64)
}
trait Metric {
    func score(in self) -> i64
}
attach Pair : Metric {
    func score(in self) -> i64 {
        return self.a + self.b
    }
}
func run(t: Tag, x: i64) -> i64 {
    var acc: i64 = 0
    if x > 0 {
        acc += x
    } else {
        acc += 1
    }
    for i in 0..4 {
        acc += i
    }
    acc += match t {
        case Tag.Zero: 0
        case Tag.One(v): v
    }
    return acc
}
test "brace_clean" {
    p := Pair { a: 1, b: 2 }
    _ := p.score() + run(Tag.One(3), 4)
}
)STAG";
        DiagnosticEngine d;
        (void)parseString(braceSrc, d, /*allowLegacyBlocks=*/false);
        STAG_CHECK(!d.hasErrors());
        size_t w1001Count = 0;
        for (const auto &diag : d.diagnostics()) {
            if (diag.code == "W1001") ++w1001Count;
        }
        STAG_CHECK_EQ(w1001Count, 0u);
    }

    // 2. Indentation-based blocks are REJECTED with E1090 by default, and emit W1001 under --allow-legacy-blocks.
    {
        const std::string indentSrc = R"STAG(
record P:
    x: i64
func f(a: i64) -> i64:
    if a > 0:
        return a
    return 0
)STAG";
        DiagnosticEngine dStrict;
        (void)parseString(indentSrc, dStrict, /*allowLegacyBlocks=*/false);
        STAG_CHECK(dStrict.hasErrors());
        size_t e1090Count = 0;
        for (const auto &diag : dStrict.diagnostics()) {
            if (diag.code == "E1090" && diag.severity == Severity::Error) ++e1090Count;
        }
        STAG_CHECK_EQ(e1090Count, 1u);

        DiagnosticEngine dLegacy;
        (void)parseString(indentSrc, dLegacy, /*allowLegacyBlocks=*/true);
        STAG_CHECK(!dLegacy.hasErrors());
        size_t w1001Count = 0;
        for (const auto &diag : dLegacy.diagnostics()) {
            if (diag.code == "W1001") {
                ++w1001Count;
                STAG_CHECK(diag.severity == Severity::Warning);
            }
        }
        STAG_CHECK_EQ(w1001Count, 1u);
    }

    // 3. `end`-terminated blocks are REJECTED with E1090 by default, and emit W1001 under --allow-legacy-blocks.
    {
        const std::string endSrc = R"STAG(
func g(a: i64) -> i64:
    return a + 1
end
)STAG";
        DiagnosticEngine dStrict;
        (void)parseString(endSrc, dStrict, /*allowLegacyBlocks=*/false);
        STAG_CHECK(dStrict.hasErrors());
        size_t e1090Count = 0;
        for (const auto &diag : dStrict.diagnostics()) {
            if (diag.code == "E1090" && diag.severity == Severity::Error) ++e1090Count;
        }
        STAG_CHECK_EQ(e1090Count, 1u);

        DiagnosticEngine dLegacy;
        (void)parseString(endSrc, dLegacy, /*allowLegacyBlocks=*/true);
        STAG_CHECK(!dLegacy.hasErrors());
        size_t w1001Count = 0;
        for (const auto &diag : dLegacy.diagnostics()) {
            if (diag.code == "W1001") {
                ++w1001Count;
                STAG_CHECK(diag.severity == Severity::Warning);
            }
        }
        STAG_CHECK_EQ(w1001Count, 1u);
    }
}

STAG_TEST(hunted_273_root_cause_regressions) {
    // 1. UBSan regression: malformed `@hint(var ...)` inside function body must not dereference empty exprHints.
    {
        const std::string badHintExprs[] = {
            "func f() -> i64 {\n    @hint(var x)\n    return 0\n}\n",
            "func f() -> i64 {\n    @hint()\n    return 0\n}\n",
            "func f() -> i64 {\n    @hint(123)\n    return 0\n}\n",
        };
        for (const std::string &src : badHintExprs) {
            DiagnosticEngine d;
            (void)parseString(src, d);
            STAG_CHECK(d.hasErrors());
            for (const auto &diag : d.diagnostics()) {
                STAG_CHECK(!(diag.code.size() >= 2 && diag.code[0] == 'E' && diag.code[1] == '9'));
            }
        }
    }

    // 2. Optimizer Os/Oz + CodeGen `@inline` + escaping `@critical` block attribute compatibility regression.
    {
        const std::string critSrc = R"STAG(
@critical
func crit_scan(a: []i64) -> i64 {
    var acc: i64 = 0
    for i in 0..a.len {
        acc += a[i]
    }
    return acc
}

@inline
func inline_with_escaping_crit(x: i64) -> i64 {
    @critical {
        if x > 0 {
            return x + 1
        }
    }
    return 0
}

func main() -> i32 {
    arr: [4]i64 := [1, 2, 3, 4]
    var r: i64 = crit_scan(arr[..]) + inline_with_escaping_crit(5)
    @critical {
        r = r + 2
    }
    return r as i32
}
)STAG";
        const OptLevel levels[6] = {
            OptLevel::O0, OptLevel::O1, OptLevel::O2,
            OptLevel::O3, OptLevel::Os, OptLevel::Oz,
        };
        for (OptLevel lvl : levels) {
            SourceManager sm;
            DiagnosticEngine diags;
            ModuleLoader loader(sm, diags, {}, {}, "", false);
            ModuleGraph g = loader.loadFromRootBuffer("<crit_opt_reg.stag>", critSrc);
            STAG_REQUIRE(!diags.hasErrors());
            SemanticAnalyzer sema(diags);
            hir::Program hirProg = sema.analyze(g);
            STAG_REQUIRE(!diags.hasErrors());
            MemoryAnalyzer mem(diags);
            mem.analyze(hirProg, hir::ParMode::Off);
            STAG_REQUIRE(!diags.hasErrors());
            HintAnalyzer ha(diags);
            ha.analyze(hirProg);
            STAG_REQUIRE(!diags.hasErrors());

            llvm::LLVMContext ctx;
            DiagnosticEngine cgDiags;
            CodeGen cg(ctx, cgDiags);
            auto mod = cg.emitModule(hirProg, "crit_opt_reg", "", CodeGenOptions{}, &sm);
            STAG_REQUIRE(mod != nullptr);
            STAG_CHECK(!cgDiags.hasErrors());
            std::string preErr;
            llvm::raw_string_ostream preOs(preErr);
            STAG_CHECK(!llvm::verifyModule(*mod, &preOs));

            DiagnosticEngine optDiags;
            STAG_CHECK(optimizeModule(*mod, lvl, optDiags));
            STAG_CHECK(!optDiags.hasErrors());
            std::string postErr;
            llvm::raw_string_ostream postOs(postErr);
            STAG_CHECK(!llvm::verifyModule(*mod, &postOs));
        }
    }

    // 3. Z3 checkTermArithOverflow arena reallocation UAF regression.
    if (findZ3Executable().has_value()) {
        const std::string z3DeepIdx = R"STAG(
func deep_idx(a: []i64, i: i64, j: i64, k: i64) -> i64 {
    if a.len < 64 {
        return 0
    }
    if i < 0 || i > 4 || j < 0 || j > 4 || k < 0 || k > 4 {
        return 0
    }
    t0 := i + j
    t1 := t0 + k
    t2 := t1 + i + j
    t3 := t2 + k - i
    t4 := t3 + j + 1
    t5 := t4 - 1 + i
    if t5 >= 0 && t5 < a.len {
        return a[t5] + a[(t0 + t1) % 8] + a[(i * 2 + j * 2 + k) % 16]
    }
    return 0
}
func main() -> i32 {
    arr: [64]i64 := [1; 64]
    return deep_idx(arr[..], 1, 2, 3) as i32
}
)STAG";
        SourceManager sm;
        DiagnosticEngine diags;
        ModuleLoader loader(sm, diags, {}, {}, "", false);
        ModuleGraph g = loader.loadFromRootBuffer("<z3_reassoc_reg.stag>", z3DeepIdx);
        STAG_REQUIRE(!diags.hasErrors());
        SemanticAnalyzer sema(diags);
        hir::Program hirProg = sema.analyze(g);
        STAG_REQUIRE(!diags.hasErrors());
        MemoryAnalysisOptions mOpts;
        mOpts.mode = MemoryVerifyMode::Z3;
        mOpts.z3.vcTimeoutMs = 500U;
        mOpts.z3.vcRlimit = 150000U;
        mOpts.z3.totalBudgetMs = 2000U;
        MemoryAnalyzer mem(diags);
        mem.analyze(hirProg, hir::ParMode::Off, mOpts, &sm);
        STAG_CHECK(!diags.hasErrors());
    }

    // 4. Brace-block disambiguation regressions:
    //    (a) `while Tag.A != Tag.B { x: bool := ... } \n (expr)`
    //    (b) `case return Tag.B {}` / `if return (if true then Tag.A else Tag.B) { ... }`
    {
        const std::string braceDisambig = R"STAG(
choice TagChoice {
    A
    B
}
func helper_0() -> f32 {
    @lw0: while TagChoice.A != TagChoice.B {
        v_1: bool := true
        break @lw0
    }
    (8472u32 - 1288u32) as f32
}
func helper_1() -> TagChoice {
    if return (if true then TagChoice.B else TagChoice.A) {
        match {
            case return TagChoice.B {}
        }
    }
    TagChoice.A
}
)STAG";
        DiagnosticEngine d;
        (void)parseString(braceDisambig, d);
        STAG_CHECK(!d.hasErrors());
        DiagnosticEngine fd;
        const auto fr = formatSource(braceDisambig, "<brace_disambig.stag>", fd);
        STAG_CHECK(fr.success);
        STAG_CHECK(!fd.hasErrors());
    }

    // 5. Inline DispatchExpr formatter idempotence regression (hunted by MOpt+RedQueen):
    //    `dispatch` arms formatted inline must not wrap body in nested `do { do { ... } }`.
    {
        const std::string inlineDisp = R"STAG(
func vm(start: i64) -> i64 {
    var acc: i64 = 0 /= (return dispatch start in [@a, @b, @done] { @a { acc += 3; jump 1 } @b { tgt := dispatch_addr(@done); acc += 7; jump_addr(tgt) } @done { break acc } })
    return acc
}
)STAG";
        const BlockStylePolicy styles[3] = {
            BlockStylePolicy::Indent,
            BlockStylePolicy::Braces,
            BlockStylePolicy::End,
        };
        const SemicolonPolicy semis[3] = {
            SemicolonPolicy::Optional,
            SemicolonPolicy::Required,
            SemicolonPolicy::Forbidden,
        };
        for (BlockStylePolicy bs : styles) {
            for (SemicolonPolicy sp : semis) {
                FormatOptions opts;
                opts.blockStyle = bs;
                opts.semicolons = sp;
                DiagnosticEngine d1, d2;
                const auto r1 = formatSource(inlineDisp, "<disp_idem.stag>", d1, opts);
                STAG_REQUIRE(r1.success && !d1.hasErrors());
                const auto r2 = formatSource(r1.formatted, "<disp_idem.stag>", d2, opts);
                STAG_REQUIRE(r2.success && !d2.hasErrors());
                STAG_CHECK_EQ(r2.formatted, r1.formatted);
            }
        }
    }
}
