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
#include "stag/Driver.hpp"
#include "stag/EmbeddedKit.hpp"
#include "stag/FormatConfig.hpp"
#include "stag/Lexer.hpp"
#include "stag/Parser.hpp"
#include "stag/Sema.hpp"
#include "stag/SourceManager.hpp"

#include <llvm/IR/LLVMContext.h>

using namespace stag;

namespace {

hir::Program analyzeString(const std::string &src, DiagnosticEngine &diags,
                           bool allowLegacyBlocks = true) {
    SourceManager sm;
    const FileId fid = sm.addBuffer("<test>", src);
    Lexer lexer(fid, sm.getFile(fid)->content, diags);
    auto tokens = lexer.tokenize();
    Parser parser(tokens, diags, 0, allowLegacyBlocks);
    auto astProg = parser.parseProgram();
    SemanticAnalyzer sema(diags);
    return sema.analyze(astProg);
}

bool hasDiagCode(const DiagnosticEngine &diags, const std::string &code) {
    for (const auto &d : diags.diagnostics()) {
        if (d.code == code) return true;
    }
    return false;
}

} // namespace

STAG_TEST(sema_signed_min_max_bounds) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func ok():
    a: i8 := -128
    b: i8 := 127
    c := -128i8
    d: i16 := -32768
    e: i32 := -2147483648
    f: i64 := -9223372036854775808
    g: u8 := 255
    h: u64 := 18446744073709551615
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad():
    a: i8 := 128
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2011"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad():
    a: i8 := -129
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2011"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad():
    a: u8 := -1
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2012"));
    }
}

STAG_TEST(sema_mutability_and_shadowing) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    x := 1
    x = 2
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(x: i64):
    x = 2
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func f(var x: i64) -> f64:
    x += 10
    x: f64 := x as f64
    x
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
    }
}

STAG_TEST(sema_contextual_literals_and_casts) {
    DiagnosticEngine diags;
    (void)analyzeString(
        R"STAG(
func f(x: u8) -> bool:
    a := 5 + x
    b := 1 + 2 == a
    c := 256 as u8
    d := -1 as u32
    e := d as bool && b && c == 0
    e
)STAG",
        diags);
    STAG_CHECK(!diags.hasErrors());
}

STAG_TEST(sema_invalid_casts) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(x: f64) -> bool = x as bool
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2023"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(x: i64) -> never = x as never
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2023"));
    }
}

STAG_TEST(sema_divergence_and_definite_return) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func f(c: bool) -> i64:
    if c:
        return 1
    else:
        return 2

func g() -> i64:
    loop:
        pass

func h(c: bool) -> i64:
    x: i64 := if c:
        10
    else:
        return 0
    x
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func missing_ret(c: bool) -> i64:
    if c:
        return 1
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2010"));
    }
}

STAG_TEST(sema_when_and_loop_rules) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func bad(c: bool) -> i64:
    match:
        else: 1
        case c: 2
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2036"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func bad(c: bool):
    while c:
        break 42
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2032"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func bad():
    @a: loop:
        @a: loop:
            break @a
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2034"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad():
    break
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2030"));
    }
}

STAG_TEST(sema_mutual_recursion_and_pipe) {
    DiagnosticEngine diags;
    (void)analyzeString(
        R"STAG(
func is_even(n: i64) -> bool = if n == 0 then true else is_odd(n - 1)

func is_odd(n: i64) -> bool = if n == 0 then false else is_even(n - 1)

func inc(x: i64) -> i64 = x + 1

func add(x: i64, y: i64) -> i64 = x + y

func main() -> i32 = if 4 |> inc |> add(1) |> is_even then 0 else 1
)STAG",
        diags);
    STAG_CHECK(!diags.hasErrors());
}

STAG_TEST(sema_shift_warning_and_main_validation) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(x: u8) -> u8 = x << 8
)STAG", diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(hasDiagCode(diags, "W2001"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func main(x: i32) -> i32 = x
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2007"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func main() -> f64 = 0.0
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2008"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
extern func bad(u: unit)
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2004"));
    }
}

STAG_TEST(sema_reallocation_safety_in_assign_and_break) {
    DiagnosticEngine diags;
    (void)analyzeString(
        R"STAG(
func f() -> i64:
    var acc: i64 = 1
    acc += do:
        a := 1
        b := 2
        c := 3
        d := 4
        e := 5
        f := 6
        g := 7
        h := 8
        a + b + c + d + e + f + g + h
    @outer: loop:
        break @outer @l1: loop:
            break @l1 @l2: loop:
                break @l2 @l3: loop:
                    break @l3 acc
)STAG",
        diags);
    STAG_CHECK(!diags.hasErrors());
}

STAG_TEST(sema_typo_suggestions_and_trailing_semicolon_help) {
    auto renderDiags = [&](const std::string &src, DiagnosticEngine &diags) {
        SourceManager sm;
        const FileId fid = sm.addBuffer("<test>", src);
        Lexer lexer(fid, sm.getFile(fid)->content, diags);
        auto toks = lexer.tokenize();
        Parser parser(toks, diags, 0, true);
        auto astProg = parser.parseProgram();
        SemanticAnalyzer sema(diags);
        (void)sema.analyze(astProg);
        return diags.renderToString(sm, false);
    };

    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(
            R"STAG(
func f() -> i64:
    count := 10
    coumt
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2015"));
        STAG_CHECK(out.find("did you mean local variable 'count'?") != std::string::npos);
    }
    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(
            R"STAG(
func square(x: i64) -> i64 = x * x

func f() -> i64 = sqare(5)
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2024"));
        STAG_CHECK(out.find("did you mean function 'square'?") != std::string::npos);
    }
    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(
            R"STAG(
func f():
    @outer: loop:
        break @outr
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2031"));
        STAG_CHECK(out.find("did you mean '@outer'?") != std::string::npos);
    }
    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(
            R"STAG(
func f(x: i64) -> i64:
    x + 1;
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2010"));
        STAG_CHECK(out.find("remove the trailing ';'") != std::string::npos);
    }
    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(
            R"STAG(
func f(var x: i64):
    if x = 1:
        pass
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2028"));
        STAG_CHECK(out.find("did you mean '=='") != std::string::npos);
    }
    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(R"STAG(
func f(x: void):
    pass
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E1002"));
        STAG_CHECK(out.find("unit") != std::string::npos);
    }
    {
        DiagnosticEngine diags;
        const std::string out = renderDiags(R"STAG(
func f(x: i63):
    pass
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E1002"));
        STAG_CHECK(out.find("i64") != std::string::npos);
    }
}

STAG_TEST(sema_static_warnings) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func f(x: i64) -> i64:
    unused_var := 1
    _ok_unused := 2
    var never_mut = x
    c := never_mut as i64
    _d := c / 0
    return c
    dead := 99
    dead
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(hasDiagCode(diags, "W2002"));
        STAG_CHECK(hasDiagCode(diags, "W2003"));
        STAG_CHECK(hasDiagCode(diags, "W2004"));
        STAG_CHECK(hasDiagCode(diags, "W2005"));
        STAG_CHECK(hasDiagCode(diags, "W2006"));
    }
}

STAG_TEST(sema_inline_asm_validation) {
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func ok(a: i64, b: i64) -> i64:
    asm volatile { "nop" }
    asm { "add $0, $$10", "add $0, $2" } in("0"(a), "r"(b)) out("=r": i64) clobber("cc")
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad():
    asm volatile {  }
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2050"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func bad() -> i64 = asm { "nop" } out("=r": i64, "=r": i64)
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2051"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad(b: bool):
    asm { "nop" } in("r"(b))
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2052"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad():
    asm intel att { "nop" }
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2053"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad() -> i64 = asm { "nop" } out("r": i64)
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2054"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad(x: i64) -> i64 = asm { "mov $0, $2" } in("r"(x)) out("=r": i64)
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2055"));
    }
    {
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func bad(x: i64):
    asm { "nop" } in("0"(x))
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2056"));
    }
}

STAG_TEST(sema_records_cycles_and_fields) {
    {
        // Self-reference via pointer is valid; mutual reference via pointer is valid.
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
record A:
    b: *B

record B:
    a: *A
    val: i64

record Empty

func f() -> i64:
    e := Empty {}
    pe: *Empty := &e
    b := B { val: 7, a: null }
    a := A { b: &b }
    if pe != null:
        a.b.val
    else:
        0
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        // Direct value cycle must be rejected (E2065).
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
record A:
    b: B

record B:
    a: [2]A
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2065"));
    }
    {
        // Missing field (E2066), duplicate field init (E2067), unknown field typo (E2068).
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
record P:
    x: i64
    y: i64

func f() -> P = P { x: 1 }
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2066"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
record P:
    x: i64

func f() -> P = P { x: 1, x: 2 }
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2067"));

        SourceManager sm;
        DiagnosticEngine d3;
        const FileId fid = sm.addBuffer("<t>", R"STAG(
record P:
    count: i64

func f(p: P) -> i64 = p.coumt
)STAG");
        Lexer lx(fid, sm.getFile(fid)->content, d3);
        auto toks = lx.tokenize();
        Parser ps(toks, d3, 0, true);
        auto ap = ps.parseProgram();
        SemanticAnalyzer sa(d3);
        (void)sa.analyze(ap);
        STAG_CHECK(hasDiagCode(d3, "E2068"));
        STAG_CHECK(d3.renderToString(sm, false).find("did you mean field 'count'?") !=
                  std::string::npos);
    }
}

STAG_TEST(sema_arrays_pointers_and_mutability) {
    {
        // Constant out-of-bounds array index (E2070)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f() -> i64:
    a := [1, 2, 3]
    a[3]
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2070"));
    }
    {
        // Negative constant array index (E2070)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f() -> i64:
    a := [1, 2, 3]
    a[-1]
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2070"));
    }
    {
        // Writing through read-only pointer `^T` must fail (E2022)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(p: *i64):
    *p = 5
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        // Taking `&stag` of immutable binding must fail (E2022)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    x := 5
    _p := &mut x
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        // Taking address of temporary must fail (E2021)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    _p := &(1 + 2)
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2021"));
    }
    {
        // Unconstrained `null` must fail (E2060)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    _p := null
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2060"));
    }
    {
        // Taking `&stag x` marks `x` as mutated so no false W2003 warning is emitted.
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func inc(p: *mut i64):
    *p += 1

func f() -> i64:
    var x = 1
    inc(&mut x)
    x
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(!hasDiagCode(diags, "W2003"));
    }
    {
        // Zero-length array rejected (E2064)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    _a: [0]i64 := [0; 0]
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2064"));
    }
}

STAG_TEST(sema_const_eval_and_errors) {
    {
        // Valid dependency order, arithmetic, shifts, casts, and array lengths.
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
const B: i64 = A * 2 + 1
const A: i64 = 3
const FLAG: bool = B == 7 && !(A < 0)
const TAG: str = "ok"

func f() -> i64:
    arr: [B]i64 := [A; B]
    if FLAG && TAG == "ok":
        arr[6]
    else:
        0
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        // Constant dependency cycle (E2075)
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
const A: i64 = B + 1
const B: i64 = A + 1

func f() -> i64 = A
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2075"));
    }
    {
        // Constant division by zero (E2076)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
const BAD: i64 = 10 / (3 - 3)

func f() -> i64 = BAD
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2076"));
    }
    {
        // Negative const used as array length (E2064)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
const NEG: i64 = -4

func f():
    _a: [NEG]i64 := [0; 4]
)STAG",
                            diags);
        STAG_CHECK(hasDiagCode(diags, "E2064"));
    }
    {
        // Typo suggestion distinguishes constants
        SourceManager sm;
        DiagnosticEngine diags;
        const FileId fid = sm.addBuffer("<t>", R"STAG(
const MAX_VAL: i64 = 10

func f() -> i64 = MAX_VAl
)STAG");
        Lexer lx(fid, sm.getFile(fid)->content, diags);
        auto toks = lx.tokenize();
        Parser ps(toks, diags, 0, true);
        auto ap = ps.parseProgram();
        SemanticAnalyzer sa(diags);
        (void)sa.analyze(ap);
        STAG_CHECK(hasDiagCode(diags, "E2015"));
        STAG_CHECK(diags.renderToString(sm, false).find("did you mean constant 'MAX_VAL'?") !=
                  std::string::npos);
    }
}

STAG_TEST(sema_slices_and_str_checks) {
    {
        // Mutating through read-only slice `[]i64` must fail (E2022)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(s: []i64):
    s[0] = 1
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        // Mutating into `str` must fail (E2022)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(s: str):
    s[0] = 65u8
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        // Creating `[]stag i64` from immutable array must fail (E2022)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    a := [1, 2, 3]
    _s: []mut i64 := a[..]
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        // Out-of-bounds or inverted constant slice bounds (E2071)
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
func f():
    a := [1, 2, 3]
    _s := a[2..1]
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2071"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
func f():
    a := [1, 2, 3]
    _s := a[0..4]
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2071"));
    }
    {
        // Slicing a temporary array must fail (E2021)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    _s := [1, 2, 3][0..2]
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2021"));
    }
    {
        // Creating `[]stag` from `stag` array marks it mutated (no false W2003)
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func touch(s: []mut i64):
    s[0] = 9

func f() -> i64:
    var a = [1, 2]
    touch(a[..])
    a[0]
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(!hasDiagCode(diags, "W2003"));
    }
}

STAG_TEST(sema_choices_and_when_match) {
    {
        // Direct value cycle through choice must fail (E2065)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
choice Bad:
    Wrap(Bad)
    End

func f():
    pass
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2065"));
    }
    {
        // Mutual record <-> choice value cycle must fail (E2065)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
record A:
    c: B

choice B:
    One(A)

func f():
    pass
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2065"));
    }
    {
        // Non-exhaustive match on choice must fail (E2080)
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
choice C:
    A
    B
    C2

func f(x: C) -> i64:
    match x:
        case C.A: 1
        case C.B: 2
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2080"));
    }
    {
        // Duplicate variant pattern must fail (E2081)
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
choice C:
    A
    B

func f(x: C) -> i64:
    match x:
        case C.A: 1
        case C.A: 2
        case C.B: 3
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2081"));
    }
    {
        // Redundant else arm emits warning W2008
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
choice C:
    A
    B

func f(x: C) -> i64:
    match x:
        case C.A: 1
        case C.B: 2
        else: 3
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(hasDiagCode(diags, "W2008"));
    }
    {
        // Non-exhaustive integer value match without else must fail (E2080)
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f(x: i64) -> i64:
    match x:
        case 1: 10
        case 2: 20
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2080"));
    }
    {
        // Equality on payload-bearing choice is rejected (E2019), tag-only choice is allowed.
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
choice P:
    V(i64)

func f(a: P, b: P) -> bool = a == b
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2019"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
choice T:
    X
    Y

func f(a: T, b: T) -> bool = a == b
)STAG", d2);
        STAG_CHECK(!d2.hasErrors());
    }
}

STAG_TEST(sema_modules_visibility_and_cycles) {
    auto compileVirt = [](const std::string &rootSrc,
                          std::unordered_map<std::string, std::string> vfiles,
                          DiagnosticEngine &diags) {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Hir;
        opts.verifyOnly = true;
        opts.virtualFiles = std::move(vfiles);
        llvm::LLVMContext ctx;
        SourceManager sm;
        return drv.compileBuffer("main.stag", rootSrc, opts, ctx, sm, diags).success;
    };

    {
        // Diamond import + selective import + alias + cross-module choice match & methods.
        DiagnosticEngine diags;
        const bool ok = compileVirt(
            R"STAG(
use a
use b
use shared (BASE)

func main() -> i32 = (a.get() + b.get() + BASE) as i32
)STAG",
            {
                {"shared.stag",
                 R"STAG(
pub const BASE: i64 = 10

pub choice Tag:
    One
    Two(i64)

attach Tag:
    pub func val(in self) -> i64:
        match *self:
            case Tag.One: 1
            case Tag.Two(v): v
)STAG"},
                {"a.stag", R"STAG(
use shared as s

pub func get() -> i64 = s.Tag.Two(5).val()
)STAG"},
                {"b.stag",
                 R"STAG(
use shared

pub func get() -> i64:
    match shared.Tag.One:
        case shared.Tag.One: shared.BASE
        case shared.Tag.Two(x): x
)STAG"},
            },
            diags);
        STAG_CHECK(ok);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        // Import cycle detection (E2090)
        DiagnosticEngine diags;
        (void)compileVirt(R"STAG(
use a

func main() -> i32 = 0
)STAG",
                          {{"a.stag", R"STAG(
use b
)STAG"}, {"b.stag", R"STAG(
use a
)STAG"}}, diags);
        STAG_CHECK(hasDiagCode(diags, "E2090"));
    }
    {
        // Missing module (E2091)
        DiagnosticEngine diags;
        (void)compileVirt(R"STAG(
use nonexistent

func main() -> i32 = 0
)STAG", {}, diags);
        STAG_CHECK(hasDiagCode(diags, "E2091"));
    }
    {
        // Private function, const, record, and private method rejected (E2093)
        DiagnosticEngine d1;
        (void)compileVirt(R"STAG(
use lib

func main() -> i32 = lib.secret() as i32
)STAG",
                          {{"lib.stag", R"STAG(
func secret() -> i64 = 1
)STAG"}}, d1);
        STAG_CHECK(hasDiagCode(d1, "E2093"));

        DiagnosticEngine d2;
        (void)compileVirt(R"STAG(
use lib (SECRET)

func main() -> i32 = SECRET as i32
)STAG",
                          {{"lib.stag", R"STAG(
const SECRET: i64 = 1
)STAG"}}, d2);
        STAG_CHECK(hasDiagCode(d2, "E2093"));

        DiagnosticEngine d3;
        (void)compileVirt(R"STAG(
use lib

func main() -> i32:
    w := lib.W.make()
    w.hidden() as i32
)STAG",
                          {{"lib.stag",
                            R"STAG(
pub record W:
    x: i64

attach W:
    pub func make() -> W = W { x: 1 }

    func hidden(in self) -> i64 = self.x
)STAG"}},
                          d3);
        STAG_CHECK(hasDiagCode(d3, "E2093"));
    }
}

STAG_TEST(sema_on_methods_and_defer_rules) {
    {
        // Calling `&stag self` method on immutable binding fails (E2022).
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
record R:
    x: i64

attach R:
    func bump(mut self):
        self.x += 1

func f():
    r := R { x: 1 }
    r.bump();
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
    {
        // Calling `&stag self` method on temporary fails (E2021).
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
record R:
    x: i64

attach R:
    func bump(mut self):
        self.x += 1

func f():
    R { x: 1 }.bump();
)STAG",
            diags);
        STAG_CHECK(hasDiagCode(diags, "E2021"));
    }
    {
        // Calling `&stag self` method on `stag` local marks it mutated (no W2003).
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
record R:
    x: i64

attach R:
    func bump(mut self):
        self.x += 1

func f() -> i64:
    var r = R { x: 1 }
    r.bump()
    r.x
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(!hasDiagCode(diags, "W2003"));
    }
    {
        // `return` inside `defer` rejected (E2086).
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f() -> i64:
    defer:
        return 1
    0
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2086"));
    }
    {
        // `break` escaping outer loop from inside `defer` rejected (E2087).
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    loop:
        defer:
            break
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2087"));
    }
    {
        // Self-contained loop with `break` inside `defer` IS allowed.
        DiagnosticEngine diags;
        (void)analyzeString(
            R"STAG(
func f():
    var n = 0
    defer:
        loop:
            n += 1
            if n == 3:
                break
)STAG",
            diags);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(!hasDiagCode(diags, "W2003"));
    }
    {
        // Non-unit `defer` body rejected (E2088).
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
func f():
    defer 42
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2088"));
    }
}

STAG_TEST(sema_phase6_fn_pointers_and_c_ffi) {
    {
        // First-class fn pointers, extern fn pointers, record fn fields, pipes, null, sizeof/alignof in const.
        DiagnosticEngine diags;
        const std::string src = R"(
extern record Opaque

extern record PairC:
    a: i32
    b: i64

const PAIR_SZ: i64 = sizeof(PairC)
const PAIR_AL: i64 = alignof(PairC)

extern const c_ro: i32
extern var c_rw: i64

extern func c_var(fmt: *u8, ...) -> i32
extern func c_cb(x: i32) -> i32 = x + 1

record Ops:
    apply: func(i64) -> i64

func inc(x: i64) -> i64 = x + 1

func main() -> i32:
    _buf: [PAIR_SZ]u8 := [0; PAIR_SZ]
    f: func(i64) -> i64 := inc
    g: func(i64) -> i64 := null
    ops := Ops { apply: f }
    p_op: *Opaque := null
    ecb: extern func(i32) -> i32 := c_cb
    c_rw += c_ro as i64 + PAIR_AL
    _ := c_var("%d %f %d".ptr, 1i8, 2.5f32, true)
    v := (5 |> f) + ops.apply(10) + ecb(3) as i64
    if g == null && f != null && p_op == null:
        v as i32
    else:
        0
)";
        (void)analyzeString(src, diags);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        // ABI mismatch: Stag `fn` cannot be assigned to `extern fn` pointer (and vice versa).
        DiagnosticEngine d1;
        (void)analyzeString(
            "fn stag_f(x: i32) -> i32 => x;\n"
            "fn main() { let _p: extern fn(i32) -> i32 = stag_f; }\n",
            d1);
        STAG_CHECK(d1.hasErrors());

        DiagnosticEngine d2;
        (void)analyzeString(
            "extern fn c_f(x: i32) -> i32 => x;\n"
            "fn main() { let _p: fn(i32) -> i32 = c_f; }\n",
            d2);
        STAG_CHECK(d2.hasErrors());
    }
    {
        // Non-C-ABI types rejected in extern record, extern fn, extern global, and variadic calls (E2095).
        DiagnosticEngine d1;
        (void)analyzeString("extern record Bad:\n    s: str\n", d1);
        STAG_CHECK(hasDiagCode(d1, "E2095"));

        DiagnosticEngine d2;
        (void)analyzeString("record WrapRec:\n    x: i64\nextern func f(r: WrapRec)\n", d2);
        STAG_CHECK(hasDiagCode(d2, "E2095"));

        DiagnosticEngine d3;
        (void)analyzeString("extern const bad_g: []i32\n", d3);
        STAG_CHECK(hasDiagCode(d3, "E2095"));

        DiagnosticEngine d4;
        (void)analyzeString("extern func v(a: i32, ...)\nfunc f():\n    v(1, \"nope\")\n", d4);
        STAG_CHECK(hasDiagCode(d4, "E2095"));
    }
    {
        // Empty non-opaque extern record rejected (E2096).
        DiagnosticEngine diags;
        (void)analyzeString("extern record Empty:\n    pass\n", diags);
        STAG_CHECK(hasDiagCode(diags, "E2096"));
    }
    {
        // Opaque extern record by value, deref, literal, slice, array, choice, sizeof/alignof rejected (E2097).
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
extern record O

func f(x: O):
    pass
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2097"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
extern record O

func f(p: *O):
    _ := *p
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2097"));

        DiagnosticEngine d3;
        (void)analyzeString(R"STAG(
extern record O

func f() -> i64 = sizeof(O)
)STAG", d3);
        STAG_CHECK(hasDiagCode(d3, "E2097"));

        DiagnosticEngine d4;
        (void)analyzeString(R"STAG(
extern record O

func f():
    _s: []O := loop:
        pass
)STAG", d4);
        STAG_CHECK(hasDiagCode(d4, "E2097"));

        DiagnosticEngine d5;
        (void)analyzeString(R"STAG(
extern record O

choice C:
    V(O)
)STAG", d5);
        STAG_CHECK(hasDiagCode(d5, "E2097"));
    }
    {
        // Writing to immutable `extern let` global is rejected (E2022).
        DiagnosticEngine diags;
        (void)analyzeString(R"STAG(
extern const ro: i32

func f():
    ro = 5
)STAG", diags);
        STAG_CHECK(hasDiagCode(diags, "E2022"));
    }
}

STAG_TEST(sema_phase6_5_unions_packed_cc_and_audit_fixes) {
    // 1. extern union single-field literal check (E2066), empty union (E2096), valid union usage.
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
extern union U:
    a: i32
    b: f32

func f() -> f32:
    u := U { a: 1065353216 }
    u.b
)STAG",
            d1);
        STAG_CHECK(!d1.hasErrors());

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
extern union U:
    a: i32
    b: f32

func f() -> U = U { a: 1, b: 2.0 }
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2066"));

        DiagnosticEngine d3;
        (void)analyzeString(R"STAG(
extern union Empty
)STAG", d3);
        STAG_CHECK(hasDiagCode(d3, "E2096"));
    }

    // 2. Packed record: taking aligned pointer to align > 1 field rejected (E2094); align == 1 allowed.
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
extern packed record P:
    tag: u8
    val: i64

func f(p: P) -> *i64 = &p.val
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2094"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
extern packed record P:
    tag: u8
    val: i64

func f(p: P) -> i64:
    _pt: *u8 := &p.tag
    _pp: *P := &p
    p.val
)STAG",
            d2);
        STAG_CHECK(!d2.hasErrors());
    }

    // 3. Unsupported C ABI target and mismatched calling conventions rejected (E2098), zero fallback guessing.
    {
        auto analyzeForTarget = [](const std::string &src, const std::string &triple,
                                   DiagnosticEngine &diags) {
            Driver drv;
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::Hir;
            opts.verifyOnly = true;
            opts.targetTriple = triple;
            llvm::LLVMContext ctx;
            SourceManager sm;
            return drv.compileBuffer("t.stag", src, opts, ctx, sm, diags).success;
        };

        DiagnosticEngine d1;
        (void)analyzeForTarget(R"STAG(
extern func c_fn(x: i32) -> i32
)STAG",
                               "powerpc64-unknown-linux-gnu", d1);
        STAG_CHECK(hasDiagCode(d1, "E2098"));

        DiagnosticEngine d2;
        (void)analyzeForTarget(R"STAG(
extern "win64" func f(x: i32) -> i32
)STAG",
                               "aarch64-unknown-linux-gnu", d2);
        STAG_CHECK(hasDiagCode(d2, "E2098"));

        DiagnosticEngine d3;
        (void)analyzeForTarget(R"STAG(
extern "stdcall" func f(x: i32) -> i32
)STAG",
                               "x86_64-w64-windows-gnu", d3);
        STAG_CHECK(hasDiagCode(d3, "E2098"));

        // Mixing extern "win64" fn with extern "sysv64" fn pointer is a type mismatch.
        DiagnosticEngine d4;
        (void)analyzeForTarget(
            R"STAG(
extern "win64" func wf(x: i32) -> i32 = x

func main():
    _p: extern "sysv64" func(i32) -> i32 := wf
)STAG",
            "x86_64-w64-windows-gnu", d4);
        STAG_CHECK(d4.hasErrors());
    }

    // 4. Cross-module conflicting extern fn / extern global declarations rejected (E2099 / E2001).
    {
        auto compileVirt = [](const std::string &rootSrc,
                              std::unordered_map<std::string, std::string> vfiles,
                              DiagnosticEngine &diags) {
            Driver drv;
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::Hir;
            opts.verifyOnly = true;
            opts.virtualFiles = std::move(vfiles);
            llvm::LLVMContext ctx;
            SourceManager sm;
            return drv.compileBuffer("main.stag", rootSrc, opts, ctx, sm, diags).success;
        };

        DiagnosticEngine d1;
        (void)compileVirt(R"STAG(
use a

extern func shared_c(x: i64) -> i64
)STAG",
                          {{"a.stag", R"STAG(
extern func shared_c(x: i32) -> i32
)STAG"}}, d1);
        STAG_CHECK(hasDiagCode(d1, "E2099"));

        DiagnosticEngine d2;
        (void)compileVirt(R"STAG(
use a

extern func dup_def(x: i32) -> i32 = x
)STAG",
                          {{"a.stag", R"STAG(
extern func dup_def(x: i32) -> i32 = x + 1
)STAG"}}, d2);
        STAG_CHECK(hasDiagCode(d2, "E2001"));

        DiagnosticEngine d3;
        (void)compileVirt(R"STAG(
use a

extern const g_sym: f64
)STAG",
                          {{"a.stag", R"STAG(
extern const g_sym: i32
)STAG"}}, d3);
        STAG_CHECK(hasDiagCode(d3, "E2099"));
    }

    // 5. Audit UBSan / cycle fixes: f32 overflow, float->int OOB in const, cyclic sizeof.
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
func f():
    _x: f32 := 1e+100
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2013"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
const X: f32 = 1e+100
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2013"));

        DiagnosticEngine d3;
        (void)analyzeString(R"STAG(
const X: i64 = 1e+30 as i64
const Y: u64 = -1.0 as u64
)STAG", d3);
        STAG_CHECK(hasDiagCode(d3, "E2077"));

        DiagnosticEngine d4;
        (void)analyzeString(R"STAG(
record A:
    a: A

const S: i64 = sizeof(A)
)STAG", d4);
        STAG_CHECK(hasDiagCode(d4, "E2065"));

        DiagnosticEngine d5;
        (void)analyzeString(R"STAG(
const N: i64 = sizeof(Buf)

record Buf:
    data: [N]u8
)STAG", d5);
        STAG_CHECK(hasDiagCode(d5, "E2075"));
    }
}

STAG_TEST(sema_phase7_generics_const_fn_and_static) {
    // 1. Generic arity mismatch (E2101) and uninferrable type parameter (E2102).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
record Wrapped[T]:
    v: T

func f(x: Wrapped[i64, i32]):
    pass
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2101"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
func make_zero[T]() -> i64 = sizeof(T)

func f() -> i64 = make_zero()
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2102"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
func id[T](x: T) -> T = x

func f():
    _g := id
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2102"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
func plain(x: i64) -> i64 = x

func f() -> i64 = plain[i64](1)
)STAG",
            d4);
        STAG_CHECK(hasDiagCode(d4, "E2101"));
    }

    // 2. Generic extern (E2100) and extern const fn (E2110) rejected.
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
extern func bad[T](x: T) -> T
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2100"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
extern record BadRec[T]:
    v: T
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2100"));

        DiagnosticEngine d3;
        (void)analyzeString(R"STAG(
extern const func bad(x: i32) -> i32 = x
)STAG", d3);
        STAG_CHECK(hasDiagCode(d3, "E2110"));
    }

    // 3. Infinite generic instantiation recursion guard (E2105) and cyclic generic record (E2065).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
record Wrap[T]:
    inner: T

func boom[T](x: T) -> i64 = boom(Wrap { inner: x })

func main() -> i32 = boom(1i64) as i32
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2105"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
record Bad[T]:
    self_val: Bad[T]

func f(b: Bad[i64]):
    pass
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2065"));
    }

    // 4. const fn errors: calling non-const (E2078), step limit / infinite loop (E2079),
    //    recursion depth (E2079), overflow / div0 (E2076), escaping local ptr (E2078).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
func runtime_f(x: i64) -> i64 = x + 1

const func cf(x: i64) -> i64 = runtime_f(x)

const C: i64 = cf(5)
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2078"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
const func spin() -> i64:
    loop:
        pass

const C: i64 = spin()
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2079"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
const func inf_rec(n: i64) -> i64 = inf_rec(n + 1)

const C: i64 = inf_rec(0)
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2079"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
const func div0(x: i64) -> i64 = 10 / x

const C: i64 = div0(0)
)STAG",
            d4);
        STAG_CHECK(hasDiagCode(d4, "E2076"));

        DiagnosticEngine d5;
        (void)analyzeString(
            R"STAG(
const func bad_ptr() -> *i64:
    x: i64 := 1
    &x

static P: *i64 = bad_ptr()
)STAG",
            d5);
        STAG_CHECK(hasDiagCode(d5, "E2078"));
    }

    // 5. Immutable static write rejected (E2022); mutable static stag allowed.
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
static RO: i64 = 10

func f():
    RO = 20
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2022"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
static var RW: i64 = 10

func f() -> i64:
    RW += 5
    RW
)STAG",
            d2);
        STAG_CHECK(!d2.hasErrors());
    }

    // 6. Cross-module private generic / static rejected (E2093), pub allowed.
    {
        auto compileVirt = [](const std::string &rootSrc,
                              std::unordered_map<std::string, std::string> vfiles,
                              DiagnosticEngine &diags) {
            Driver drv;
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::Hir;
            opts.verifyOnly = true;
            opts.virtualFiles = std::move(vfiles);
            llvm::LLVMContext ctx;
            SourceManager sm;
            return drv.compileBuffer("main.stag", rootSrc, opts, ctx, sm, diags).success;
        };

        DiagnosticEngine d1;
        (void)compileVirt(R"STAG(
use m

func main() -> i32 = m.secret[i64](1) as i32
)STAG",
                          {{"m.stag", R"STAG(
func secret[T](x: T) -> T = x
)STAG"}}, d1);
        STAG_CHECK(hasDiagCode(d1, "E2093"));

        DiagnosticEngine d2;
        (void)compileVirt(R"STAG(
use m

func main() -> i32 = m.HIDDEN as i32
)STAG",
                          {{"m.stag", R"STAG(
static HIDDEN: i64 = 7
)STAG"}}, d2);
        STAG_CHECK(hasDiagCode(d2, "E2093"));

        DiagnosticEngine d3;
        STAG_CHECK(compileVirt(
            R"STAG(
use m

func main() -> i32:
    o: m.Opt[i64] := m.Opt.Some(m.BASE)
    match o:
        case m.Opt.Some(v): v as i32
        case m.Opt.None: 0
)STAG",
            {{"m.stag",
              R"STAG(
pub choice Opt[T]:
    None
    Some(T)

pub static BASE: i64 = 42
)STAG"}},
            d3));
        STAG_CHECK(!d3.hasErrors());
    }
}

STAG_TEST(sema_phase8_traits_bounds_and_diagnostics) {
    // 1. Unknown trait (E2120) and supertrait cycle (E2126).
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
attach i64 : Missing:
    pass
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2120"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
trait A : B

trait B : A
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2126"));
    }

    // 2. Missing required method (E2121), unknown trait method (E2123), signature mismatch (E2122), duplicate impl (E2124).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
trait T:
    func req(in self) -> i64

attach i64 : T:
    pass
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2121"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
trait T:
    func req(in self) -> i64

attach i64 : T:
    func req(in self) -> i64 = 0

    func extra(in self):
        pass
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2123"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
trait T:
    func req(in self, x: i32) -> i64

attach i64 : T:
    func req(in self, x: i64) -> i32 = 0
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2122"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
trait T:
    func req(in self) -> i64

attach i64 : T:
    func req(in self) -> i64 = 1

attach i64 : T:
    func req(in self) -> i64 = 2
)STAG",
            d4);
        STAG_CHECK(hasDiagCode(d4, "E2124"));
    }

    // 3. Unsatisfied generic bound & missing supertrait (E2125).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
trait Ord:
    func cmp(in self, other: *Self) -> i32

attach i64 : Ord:
    func cmp(in self, other: *Self) -> i32 = 0

func f[T: Ord](a: T, b: T) -> i32 = a.cmp(&b)

func main() -> i32 = f(true, false)
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2125"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
trait Eq:
    func eq(in self, other: *Self) -> bool

trait Ord : Eq:
    func cmp(in self, other: *Self) -> i32

attach i64 : Ord:
    func cmp(in self, other: *Self) -> i32 = 0
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2125"));
    }

    // 4. Ambiguous trait method call (E2127) and clean disambiguation via `Trait::method`.
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
trait A:
    func tag(in self) -> i64

trait B:
    func tag(in self) -> i64

attach i64 : A:
    func tag(in self) -> i64 = 1

attach i64 : B:
    func tag(in self) -> i64 = 2

func main() -> i32:
    x: i64 := 5
    x.tag() as i32
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2127"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
trait A:
    func tag(in self) -> i64

trait B:
    func tag(in self) -> i64

attach i64 : A:
    func tag(in self) -> i64 = 1

attach i64 : B:
    func tag(in self) -> i64 = 2

func main() -> i32:
    x: i64 := 5
    (A.tag(&x) + B.tag(&x)) as i32
)STAG",
            d2);
        STAG_CHECK(!d2.hasErrors());
    }

    // 5. Cross-module private trait rejected (E2093), pub trait allowed.
    {
        auto compileVirt = [](const std::string &rootSrc,
                              std::unordered_map<std::string, std::string> vfiles,
                              DiagnosticEngine &diags) {
            Driver drv;
            CompileOptions opts;
            opts.allowLegacyBlocks = true;
            opts.emit = EmitKind::Hir;
            opts.verifyOnly = true;
            opts.virtualFiles = std::move(vfiles);
            llvm::LLVMContext ctx;
            SourceManager sm;
            return drv.compileBuffer("main.stag", rootSrc, opts, ctx, sm, diags).success;
        };

        DiagnosticEngine d1;
        (void)compileVirt(R"STAG(
use m

attach i64 : m.Hidden:
    func k(in self) -> i64 = 1
)STAG",
                          {{"m.stag", R"STAG(
trait Hidden:
    func k(in self) -> i64
)STAG"}}, d1);
        STAG_CHECK(hasDiagCode(d1, "E2093"));

        DiagnosticEngine d2;
        STAG_CHECK(compileVirt(
            R"STAG(
use m

record R:
    x: i64

attach R : m.Key:
    func key(in self) -> i64 = self.x

func main() -> i32 = m.read_key(R { x: 42 }) as i32
)STAG",
            {{"m.stag",
              R"STAG(
pub trait Key:
    pub func key(in self) -> i64

pub func read_key[T: Key](v: T) -> i64 = v.key()
)STAG"}},
            d2));
        STAG_CHECK(!d2.hasErrors());
    }
}

STAG_TEST(sema_phase9_drop_moves_for_and_closures) {
    // 1. Built-in Drop restrictions (E2131) & explicit Drop::drop rejection (E2132).
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
trait Drop:
    func drop(mut self)
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2131"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
attach i64 : Drop:
    func drop(mut self):
        pass
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2131"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
extern union U:
    x: i64

attach U : Drop:
    func drop(mut self):
        pass
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2131"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func main():
    var h = H { id: 1 }
    h.drop()
)STAG",
            d4);
        STAG_CHECK(hasDiagCode(d4, "E2132"));

        DiagnosticEngine d5;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func main():
    var h = H { id: 1 }
    Drop.drop(&mut h)
)STAG",
            d5);
        STAG_CHECK(hasDiagCode(d5, "E2132"));
    }

    // 2. Move semantics: use-after-move (E2133), conditional move, loop move, re-init allowed, move-out errors (E2134/E2135).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func take(h: H):
    pass

func main() -> i32:
    h := H { id: 1 }
    take(h)
    h.id as i32
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2133"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func take(h: H):
    pass

func f(c: bool) -> i64:
    h := H { id: 1 }
    if c:
        take(h)
    h.id
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2133"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func take(h: H):
    pass

func f():
    h := H { id: 1 }
    for _i in 0..3:
        take(h)
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2133"));

        // Re-initializing a moved `stag` Drop variable is allowed!
        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func take(h: H):
    pass

func f() -> i64:
    var h = H { id: 1 }
    take(h)
    h = H { id: 2 }
    h.id
)STAG",
            d4);
        STAG_CHECK(!d4.hasErrors());

        // Move out of deref / array index / array repeat > 1 rejected (E2134).
        DiagnosticEngine d5;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func bad(p: *H) -> H = *p
)STAG",
            d5);
        STAG_CHECK(hasDiagCode(d5, "E2134"));

        DiagnosticEngine d6;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func bad():
    _a := [H { id: 1 }; 2]
)STAG",
            d6);
        STAG_CHECK(hasDiagCode(d6, "E2134"));
    }

    // 3. Ranges and `for` loop diagnostics (E2138, E2139, E2134).
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
func f():
    _r := 1.0..5.0
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2138"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
func f():
    _r := 0i32..5i64
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2138"));

        DiagnosticEngine d3;
        (void)analyzeString(R"STAG(
func f():
    for _x in 42:
        pass
)STAG", d3);
        STAG_CHECK(hasDiagCode(d3, "E2139"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
record H:
    id: i64

attach H : Drop:
    func drop(mut self):
        pass

func f():
    arr := [H { id: 1 }]
    for _x in arr:
        pass
)STAG",
            d4);
        STAG_CHECK(hasDiagCode(d4, "E2134"));
    }

    // 4. Closure diagnostics: untyped param (E2140), capturing -> fn ptr (E2141), escaping ref capture (E2142), mutating let (E2143).
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
func f():
    _c := func(x) = x + 1
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2140"));

        DiagnosticEngine d2;
        (void)analyzeString(R"STAG(
func f(k: i64):
    _fp: func(i64) -> i64 := func(x) = x + k
)STAG", d2);
        STAG_CHECK(hasDiagCode(d2, "E2141"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
func f() -> i64:
    k := 10
    c := func() = k += 1
    c()
    k
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2143"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
func make_bad() -> func() -> i64:
    var s = 0
    c := func():
        s += 1
        s
    c
)STAG",
            d4);
        STAG_CHECK(d4.hasErrors());
    }
}

STAG_TEST(sema_phase10_assoc_types_ops_try_coercion_and_intrinsics) {
    // 1. Associated types: missing (E2150), unknown (E2151), unknown projection (E2152).
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
trait Gen:
    type Item
    func next(in self) -> Self.Item

record A

attach A : Gen:
    func next(in self) -> i64 = 1
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2150"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
trait Gen:
    type Item

record A

attach A : Gen:
    type Item = i64
    type Bogus = bool
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2151"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
record A

func f(x: A.Missing):
    pass
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2152"));
    }

    // 2. `?` operator diagnostics: non-Option/Result (E2156), wrong return type / err mismatch (E2155), inside defer (E2086).
    {
        DiagnosticEngine d1;
        (void)analyzeString(R"STAG(
func f(x: i64) -> i64 = x?
)STAG", d1);
        STAG_CHECK(hasDiagCode(d1, "E2156"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
choice Option[T]:
    None
    Some(T)

func f(o: Option[i64]) -> i64 = o?
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2155"));

        DiagnosticEngine d3;
        (void)analyzeString(
            R"STAG(
choice Result[T, E]:
    Ok(T)
    Err(E)

func f(r: Result[i64, i32]) -> Result[i64, str]:
    Result.Ok(r?)
)STAG",
            d3);
        STAG_CHECK(hasDiagCode(d3, "E2155"));

        DiagnosticEngine d4;
        (void)analyzeString(
            R"STAG(
choice Option[T]:
    None
    Some(T)

func f(o: Option[i64]) -> Option[i64]:
    defer:
        _ := o?
    Option.Some(1)
)STAG",
            d4);
        STAG_CHECK(hasDiagCode(d4, "E2086"));
    }

    // 3. Auto-coercion: `^stag T -> ^T` and `[]stag T -> []T` succeed; reverse fails with rich help!
    {
        DiagnosticEngine dOk;
        (void)analyzeString(
            R"STAG(
func take_ptr(p: *i64) -> i64 = *p

func take_slice(s: []i64) -> i64 = s.len

func demo(mp: *mut i64, ms: []mut i64, cond: bool) -> i64:
    ro_p: *i64 := mp
    ro_s: []i64 := ms
    pick_p: *i64 := if cond then mp else ro_p
    pick_s: []i64 := if cond then ms else ro_s
    if mp == ro_p:
        take_ptr(mp) + take_slice(ms) + *pick_p + pick_s.len
    else:
        0
)STAG",
            dOk);
        STAG_CHECK(!dOk.hasErrors());

        // Reverse coercion (`^T -> ^stag T`) rejected with helpful hint.
        SourceManager sm;
        DiagnosticEngine dBad;
        const FileId fid = sm.addBuffer("<coer>",
            R"STAG(
func need_mut(p: *mut i64):
    *p = 1

func bad(p: *i64):
    need_mut(p)
)STAG");
        Lexer lex(fid, sm.getFile(fid)->content, dBad);
        auto toks = lex.tokenize();
        Parser parser(toks, dBad, 0, true);
        auto astProg = parser.parseProgram();
        SemanticAnalyzer sema(dBad);
        (void)sema.analyze(astProg);
        STAG_CHECK(hasDiagCode(dBad, "E2026"));
        const std::string rendered = dBad.renderToString(sm, false);
        STAG_CHECK(rendered.find("cannot implicitly upgrade read-only pointer") != std::string::npos);
    }

    // 4. Operator overloading rich error hints when trait is not implemented.
    {
        SourceManager sm;
        DiagnosticEngine dOp;
        const FileId fid = sm.addBuffer("<op>",
            R"STAG(
record P:
    x: i64

func bad(a: P, b: P) -> P = a + b
)STAG");
        Lexer lex(fid, sm.getFile(fid)->content, dOp);
        auto toks = lex.tokenize();
        Parser parser(toks, dOp, 0, true);
        auto astProg = parser.parseProgram();
        SemanticAnalyzer sema(dOp);
        (void)sema.analyze(astProg);
        STAG_CHECK(hasDiagCode(dOp, "E2019"));
        const std::string rendered = dOp.renderToString(sm, false);
        STAG_CHECK(rendered.find("Add") != std::string::npos);
    }

    // 5. Intrinsics reject opaque types & invalid pointer mutability.
    {
        DiagnosticEngine d1;
        (void)analyzeString(
            R"STAG(
extern record Opaque

func bad(p: *Opaque) -> *Opaque = p.add(1)
)STAG",
            d1);
        STAG_CHECK(hasDiagCode(d1, "E2097"));

        DiagnosticEngine d2;
        (void)analyzeString(
            R"STAG(
func bad(p: *i64):
    ptr_write(p, 42)
)STAG",
            d2);
        STAG_CHECK(hasDiagCode(d2, "E2026"));
    }
}

STAG_TEST(sema_phase11_embedded_kit_and_options) {
    // 1. All 11 Standard Kit modules are compiled directly into the compiler binary.
    const char *expectedKit[] = {
        "kit/maybe.stag", "kit/outcome.stag", "kit/mem.stag",    "kit/alloc.stag",
        "kit/hash.stag",  "kit/list.stag",    "kit/text.stag",   "kit/table.stag",
        "kit/scribe.stag","kit/io.stag",      "kit/sys.stag",
    };
    for (const char *path : expectedKit) {
        STAG_CHECK(lookupEmbeddedKitFile(path).has_value());
    }

    // 2. Embedded Kit resolves automatically with zero -I paths or virtual files.
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        const std::string src = R"(
use kit.maybe (Maybe)
use kit.outcome (Outcome)
use kit.list (List)
use kit.text (Text)
use kit.table (Table)
use kit.scribe (Scribe, to_text)
use kit.io (File)
use kit.sys

func main() -> i32:
    var m: Maybe[Text] = Maybe.Some(Text.from_str("ok"))
    if !m.is_some():
        return 1
    var t = Table[Text, List[i64]].new()
    var l = List[i64].new()
    l.push(42)
    _ := t.set(Text.from_str("k"), l)
    probe := Text.from_str("k")
    _ := t.has(&probe)
    _ := sys.env_has("PATH")
    0
)";
        auto res = drv.compileBuffer("<p11_kit>", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
    }

    // 3. `--no-kit` (`enableEmbeddedKit = false`) disables embedded Kit cleanly (E2091).
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<p11_nokit>",
                                     "use kit.list (List)\nfunc main() -> i32 = 0\n", opts, ctx,
                                     sm, diags);
        STAG_CHECK(!res.success);
        STAG_CHECK(hasDiagCode(diags, "E2091"));
    }

    // 4. `ptr.add(i)` works on `^stag Text` (trait `Add`), inherent `c.add(n)` wins on `^stag Counter`,
    //    AND `List<Counter>` works via collision-free `ptr_offset(ptr, n)`!
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        const std::string src = R"(
use kit.list (List)
use kit.text (Text)

record Counter:
    v: i64

attach Counter:
    pub func add(mut self, d: i64):
        self.v += d

func advance(p: *mut Text, n: i64) -> *mut Text = p.add(n)

func main() -> i32:
    var c = Counter { v: 10 }
    cp := &mut c
    cp.add(5)
    var cs = List[Counter].new()
    cs.push(c)
    cs[0].v as i32
)";
        auto res = drv.compileBuffer("<p11_ptr_add>", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
    }
}

STAG_TEST(sema_phase12_fstrings_main_args_and_15_kit_modules) {
    // 1. All 15 Standard Kit modules are embedded inside the compiler binary.
    const char *allKit[] = {
        "kit/maybe.stag",  "kit/outcome.stag", "kit/mem.stag",   "kit/alloc.stag", "kit/hash.stag",
        "kit/list.stag",   "kit/text.stag",    "kit/table.stag", "kit/scribe.stag","kit/io.stag",
        "kit/sys.stag",    "kit/math.stag",    "kit/args.stag",  "kit/path.stag",  "kit/time.stag",
    };
    for (const char *path : allKit) {
        STAG_CHECK(lookupEmbeddedKitFile(path).has_value());
    }
    STAG_CHECK(!lookupEmbeddedKitFile("kit/tests/json_tests.stag").has_value());
    STAG_CHECK(!lookupEmbeddedKitFile("kit/tests/time_tests.stag").has_value());

    // 2. `f"..."` auto-loads `kit::text` without explicit `use`, rejects `--no-kit` (E2161),
    //    rejects non-Show types (E2160), and rejects `const fn` (E2078).
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<p12_fstr_auto>",
                                     "func main() -> i32:\n    s := f\"n={42}\"\n    s.len() as i32\n",
                                     opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<p12_fstr_nokit>",
                                     R"STAG(
func main() -> i32:
    _ := f"n={42}"
    0
)STAG", opts, ctx, sm,
                                     diags);
        STAG_CHECK(!res.success);
        STAG_CHECK(hasDiagCode(diags, "E2161"));
    }
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<p12_fstr_noshow>",
                                     R"STAG(
record Plain:
    x: i64

func main() -> i32:
    p := Plain { x: 1 }
    _ := f"{p}"
    0
)STAG",
                                     opts, ctx, sm, diags);
        STAG_CHECK(!res.success);
        STAG_CHECK(hasDiagCode(diags, "E2160"));
    }
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<p12_fstr_const>",
                                     R"STAG(
const func bad() -> i64:
    _ := f"hi"
    0

func main() -> i32 = 0
)STAG",
                                     opts, ctx, sm, diags);
        STAG_CHECK(!res.success);
        STAG_CHECK(hasDiagCode(diags, "E2078"));
    }

    // 3. `fn main(args: []str) -> i32` accepted; invalid `main(x: i32)` rejected (E2007).
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<p12_main_args>",
                                     R"STAG(
func main(args: []str) -> i32 = args.len as i32
)STAG", opts, ctx,
                                     sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
    }
    {
        DiagnosticEngine dBad;
        (void)analyzeString(R"STAG(
func main(x: i32) -> i32 = x
)STAG", dBad);
        STAG_CHECK(hasDiagCode(dBad, "E2007"));
    }
}

STAG_TEST(sema_phase13_modern_dot_paths_borrowed_match_and_18_kit_modules) {
    // 1. All 18 Standard Kit modules are embedded inside the compiler binary.
    const char *allKit[] = {
        "kit/maybe.stag",  "kit/outcome.stag", "kit/mem.stag",   "kit/alloc.stag", "kit/hash.stag",
        "kit/list.stag",   "kit/text.stag",    "kit/table.stag", "kit/scribe.stag","kit/io.stag",
        "kit/sys.stag",    "kit/math.stag",    "kit/args.stag",  "kit/path.stag",  "kit/time.stag",
        "kit/check.stag",  "kit/rand.stag",    "kit/json.stag",
    };
    for (const char *path : allKit) {
        STAG_CHECK(lookupEmbeddedKitFile(path).has_value());
    }
    STAG_CHECK(!lookupEmbeddedKitFile("kit/tests/json_tests.stag").has_value());
    STAG_CHECK(!lookupEmbeddedKitFile("kit/tests/time_tests.stag").has_value());

    // 2. Pure `#syntax modern`: bracket generics WITHOUT turbofish (`List[Text].new()`,
    //    `List[Maybe[Text]].new()`, `Maybe[Text].None.is_none()`, `id[Text](s)`,
    //    `obj.convert[Text](s)` vs `obj.callbacks[idx](s)`), borrowed `^Choice` matching,
    //    and `Table[Text, i64]` inside a record field compile cleanly with 0 warnings/errors.
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.testMode = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        const std::string src = R"(
use kit.check
use kit.json
use kit.list (List)
use kit.math
use kit.maybe (Maybe)
use kit.rand (Rng)
use kit.table (Table)
use kit.text (Text)

record Holder {
    map: Table[Text, i64]
    callbacks: [2]func(i64) -> i64
}

attach Holder {
    func convert[T](in self, x: T) -> T = x
}

func id[T](x: T) -> T = x

func inc(v: i64) -> i64 = v + 1

func peek_text_len(m: *Maybe[Text]) -> i64 {
    match m {
        case Maybe.Some(t): t.len()
        case Maybe.None: 0
    }
}

test "dot paths, zero-turbofish generics, and borrowed match" {
    m: Maybe[Text] := Maybe.Some(Text.from_str("hello"))
    check.eq_i64(peek_text_len(&m), 5, "len")
    check.ok(Maybe[Text].None.is_none())
    a := -7 |> math.abs_i64
    check.eq_i64(a, 7, "pipe dot")
    var h = Holder { map: Table[Text, i64].new(), callbacks: [inc, inc] }
    _prev := h.map.set(Text.from_str("k"), 1)
    idx := 0
    check.eq_i64(h.callbacks[idx](41), 42, "fn ptr array call")
    t_out := h.convert[Text](Text.from_str("ok"))
    check.eq_text(&t_out, "ok", "generic method bracket call")
    t2 := id[Text](Text.from_str("hi"))
    check.eq_text(&t2, "hi", "generic fn bracket call")
    var nested = List[Maybe[Text]].new()
    nested.push(Maybe.None)
    check.eq_i64(nested.len(), 1, "nested bracket generic")
    var r = Rng.from_seed(1u64)
    _rn := r.next_u64()
    _j := json.parse("null")
}
)";
        auto res = drv.compileBuffer("<p13_modern_sema>", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(diags.diagnostics().empty());
        STAG_CHECK(res.textOutput.find("define i32 @main(") != std::string::npos);
        STAG_CHECK(res.textOutput.find("__stag_test_0") != std::string::npos);
        STAG_CHECK(res.textOutput.find("--stag-test-index") != std::string::npos);
    }

    // 3. Non-unit test body rejected with E2010; duplicate test name rejected with E2165.
    {
        DiagnosticEngine dBad;
        (void)analyzeString("test \"bad\":\n    42\n", dBad);
        STAG_CHECK(hasDiagCode(dBad, "E2010"));
    }
    {
        DiagnosticEngine dDup;
        (void)analyzeString(R"STAG(
test "same":
    pass

test "same":
    pass
)STAG", dDup);
        STAG_CHECK(hasDiagCode(dDup, "E2165"));
    }

    // 4. Syntax-aware W2003: modern file suggests `:=`, legacy file suggests `let`.
    {
        DiagnosticEngine dModW;
        (void)analyzeString(R"STAG(
func f() -> i64:
    var x = 1
    x
)STAG", dModW);
        STAG_CHECK(!dModW.hasErrors());
        bool sawColonEqHelp = false;
        for (const auto &diag : dModW.diagnostics()) {
            if (diag.code == "W2003" && !diag.helps.empty() &&
                diag.helps[0].find("':='") != std::string::npos) {
                sawColonEqHelp = true;
            }
        }
        STAG_CHECK(sawColonEqHelp);
    }
}

STAG_TEST(sema_phase14_szsm_escape_separation_and_zone_safety) {
    Driver drv;
    auto compileMem = [&](const std::string &src, DiagnosticEngine &diags,
                          std::string *memOut = nullptr) -> bool {
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Mem;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        auto res = drv.compileBuffer("<szsm_test>", src, opts, ctx, sm, diags);
        if (memOut) *memOut = res.textOutput;
        return res.success && !diags.hasErrors();
    };

    // 1. E4001: returning pointer to local stack variable
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func bad() -> *i64:
    x := 42
    return &x
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4001"));
    }

    // 2. E4001: interprocedural escape through helper WITHOUT `'a` lifetime annotations!
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func pick(c: bool, a: *i64, b: *i64) -> *i64 = if c then a else b
func bad() -> *i64:
    x := 1
    y := 2
    return pick(true, &x, &y)
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4001"));
    }

    // 3. E4001: zone pointer escaping zone block as tail value or into outer variable
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func bad() -> i64:
    p := zone z:
        z.new(42)
    *p
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4001"));
    }
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func bad() -> i64:
    var out: *i64 = null as *i64
    zone z:
        p := z.new(42)
        out = p
    *out
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4001"));
    }
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
record WrapPtr:
    p: *i64
func bad():
    zone outer:
        zone inner:
            q := inner.new(9)
            _w := outer.new(WrapPtr { p: q })
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4001"));
    }

    // 4. E4004: aliasing conflicts at call sites & overlapping slices & live NLL borrows
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func touch(a: *mut i64, b: *mut i64):
    *a += *b
func bad():
    var x = 1
    touch(&mut x, &mut x)
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4004"));
    }
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func overlap(a: []mut i64, b: []mut i64):
    a[0] = b[0]
func bad():
    var arr: [8]i64 = [0; 8]
    mid := 4
    overlap(arr[0..mid], arr[mid - 1..8])
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4004"));
    }
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func bad() -> i64:
    var x = 10
    r := &mut x
    x = 20
    *r
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4004"));
    }

    // 5. E4005 & E4006: Drop zero-init rejected, zone handle copy/address/capture rejected
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
record Res:
    id: i64
attach Res : Drop:
    func drop(mut self):
        pass
func bad():
    zone z:
        _s := z.alloc[Res](4)
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4005"));
    }
    {
        DiagnosticEngine d;
        STAG_CHECK(!compileMem(R"STAG(
func bad():
    zone z:
        _h := z
)STAG", d));
        STAG_CHECK(hasDiagCode(d, "E4006"));
    }

    // 6. Positive SZSM proofs: disjoint fields, symbolic disjoint slices, NLL release, --emit=mem!
    {
        DiagnosticEngine d;
        std::string report;
        const bool ok = compileMem(R"STAG(
record Pair:
    a: i64
    b: i64

func pure_sq(x: i64) -> i64 = x * x

func add_disjoint(dst: *mut i64, x: *i64, y: *i64):
    *dst = *x + *y

func split_work(left: []mut i64, right: []mut i64):
    for i in 0..left.len:
        left[i] = left[i] + 1
    for j in 0..right.len:
        right[j] = right[j] + 2

func sum_all(s: []i64) -> i64:
    var total: i64 = 0
    for i in 0..s.len:
        total += s[i]
    total

func prefix(s: []mut i64):
    for i in 1..s.len:
        s[i] = s[i] + s[i - 1]

func main() -> i32:
    var p = Pair { a: 3, b: 4 }
    var out: i64 = 0
    add_disjoint(&mut out, &p.a, &p.b)
    // NLL automatic release after last use:
    r := &mut p.a
    *r += 1
    p.a += 2
    // Symbolic disjoint slice split:
    var arr: [8]i64 = [1, 2, 3, 4, 5, 6, 7, 8]
    mid := 4
    split_work(arr[0..mid], arr[mid..8])
    t := sum_all(arr[..])
    prefix(arr[..])
    (pure_sq(out) + t) as i32
)STAG", d, &report);
        STAG_CHECK(ok);
        STAG_CHECK(report.find("effect: Pure [nothrow/no-trap]") != std::string::npos);
        STAG_CHECK(report.find("noalias writeonly nocapture") != std::string::npos);
        STAG_CHECK(report.find("[PAR-PROVED: Independent]") != std::string::npos);
        STAG_CHECK(report.find("[PAR-PROVED: Reduction: total +=]") != std::string::npos);
        STAG_CHECK(report.find("loop-carried dependence on 's'") != std::string::npos);
    }
}

STAG_TEST(sema_phase15_parallel_proofs_strict_monoids_and_emit_par) {
    const std::string src = R"STAG(
func map_work(dst: []mut i64, src: []i64):
    for i in 0..dst.len:
        dst[i] = src[i] * 2 + 1

func int_monoids(s: []i64) -> i64:
    var sum: i64 = 0
    var xacc: i64 = 0
    var oacc: i64 = 0
    for i in 0..s.len:
        sum += s[i]
        xacc ^= s[i]
        oacc |= s[i]
    sum + xacc + oacc

func float_sum(s: []f64) -> f64:
    var total: f64 = 0.0
    for i in 0..s.len:
        total += s[i]
    total

func tiny_const(dst: []mut i64):
    for i in 0..8:
        dst[i] = i

func outer_zone_race(n: i64) -> i64:
    zone shared:
        var s: i64 = 0
        for i in 0..n:
            p := shared.new(i)
            s += *p
        s

func main() -> i32:
    var a: [8]i64 = [1, 2, 3, 4, 5, 6, 7, 8]
    var b: [8]i64 = [0; 8]
    var f: [4]f64 = [1.0, 2.0, 3.0, 4.0]
    map_work(b[..], a[..])
    tiny_const(b[..])
    r := int_monoids(b[..])
    _fs := float_sum(f[..])
    _zr := outer_zone_race(4)
    r as i32
)STAG";

    auto emitParReport = [&](hir::ParMode mode) -> std::string {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Par;
        opts.parMode = mode;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("p15_par.stag", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
        return res.textOutput;
    };

    // 1. Auto mode: proves map_work & int_monoids, keeps tiny_const sequential via cost model,
    //    rejects non-associative IEEE-754 float reduction & outer-zone race!
    {
        const std::string rep = emitParReport(hir::ParMode::Auto);
        STAG_CHECK(rep.find(std::string("=== Stag Auto-Parallelization Report (v") +
                        STAG_VERSION_STRING + ", mode=auto) ===") !=
                  std::string::npos);
        STAG_CHECK(rep.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(rep.find("PAR-PROVED: Reduction (sum +=, xacc ^=, oacc |=)") !=
                  std::string::npos);
        STAG_CHECK(rep.find("IEEE-754 floating-point reduction on 'total' is non-associative") !=
                  std::string::npos);
        STAG_CHECK(rep.find("allocates from outer zone 'shared'") != std::string::npos);
        STAG_CHECK(rep.find("const trips 8 < break-even") != std::string::npos);
    }

    // 2. Force mode: parallelizes tiny_const too (min_trips=2), still rejects float & outer zone!
    {
        const std::string rep = emitParReport(hir::ParMode::Force);
        STAG_CHECK(rep.find("mode=force") != std::string::npos);
        STAG_CHECK(rep.find("const trips 8 < break-even") == std::string::npos);
        STAG_CHECK(rep.find("IEEE-754 floating-point reduction") != std::string::npos);
        STAG_CHECK(rep.find("allocates from outer zone 'shared'") != std::string::npos);
    }

    // 3. Autotune mode: reports live calibrated host dispatch latency!
    {
        const std::string rep = emitParReport(hir::ParMode::Autotune);
        STAG_CHECK(rep.find("mode=autotune, host_wake=") != std::string::npos);
    }
}

STAG_TEST(sema_phase16_complex_parallel_patterns_and_soundness_traps) {
    const std::string src = R"STAG(
record Particle:
    x: i64
    y: i64
    vx: i64

func step_one(p: *mut Particle, dt: i64):
    p.x += p.vx * dt
    p.y += dt

func aos_and_helper(var ps: []mut Particle):
    for i in 0..ps.len:
        ps[i].x += ps[i].vx
    for p in &mut ps:
        p.y += 1
    for i in 0..ps.len:
        step_one(&mut ps[i], 2)

func row_major_2d(grid: []mut i64, rows: i64, cols: i64):
    for i in 0..rows:
        for j in 0..cols:
            grid[i * cols + j] = i * 100 + j

func interleaved_stride(buf: []mut i64, n: i64):
    for i in 0..n:
        buf[2 * i] = i
        buf[2 * i + 1] = i * 3

func non_unit_stride(dst: []mut i64, src: []i64):
    var i: i64 = 0
    while i < dst.len:
        dst[i] = src[i] + 1
        i += 2

func irregular_primes(n: i64) -> i64:
    var count: i64 = 0
    for i in 2..n:
        var is_p = true
        var d: i64 = 2
        while d * d <= i:
            if i % d == 0:
                is_p = false
                break
            d += 1
        if is_p:
            count += 1
    count

func minmax_reduce(s: []i64) -> i64:
    var lo: i64 = 999999
    var hi: i64 = -999999
    for i in 0..s.len:
        v := s[i]
        if v < lo:
            lo = v
        hi = if v > hi then v else hi
    hi - lo

func outer_tiny_inner_heavy(dst: []mut i64, src: []i64):
    for _r in 0..3:
        for i in 0..dst.len:
            dst[i] = src[i] * 2 + 1

// === ADVERSARIAL SOUNDNESS TRAPS (ALL MUST REMAIN SEQUENTIAL!) ===
func trap_outer_struct_field(n: i64) -> i64:
    var p = Particle { x: 0, y: 0, vx: 1 }
    for i in 0..n:
        p.x = i
    p.x

func trap_local_slice_alias() -> i64:
    var arr: [32]i64 = [1; 32]
    p := &mut arr[0]
    s1: []mut i64 := slice_from_raw(p, 32)
    s2: []i64 := slice_from_raw(p, 32)
    for i in 1..32:
        s1[i] = s2[i - 1] + 1
    arr[31]

func trap_stride_cross_dep(buf: []mut i64, n: i64):
    for i in 0..n:
        buf[2 * i] = buf[2 * i + 2] + 1

func trap_float_min(s: []f64) -> f64:
    var lo: f64 = 1000.0
    for i in 0..s.len:
        v := s[i]
        if v < lo:
            lo = v
    lo

func trap_labeled_outer_break(n: i64) -> i64:
    var acc: i64 = 0
    @outer: for i in 0..n:
        for j in 0..10:
            if i + j == 50:
                break @outer
        acc += i
    acc

func main() -> i32:
    var ps: [4]Particle = [Particle { x: 0, y: 0, vx: 1 }; 4]
    var g: [16]i64 = [0; 16]
    var b: [16]i64 = [0; 16]
    var fs: [4]f64 = [1.0, 2.0, 3.0, 4.0]
    aos_and_helper(ps[..])
    row_major_2d(g[..], 4, 4)
    interleaved_stride(g[..], 8)
    non_unit_stride(g[..], b[..])
    outer_tiny_inner_heavy(g[..], b[..])
    _c := irregular_primes(100)
    _mm := minmax_reduce(g[..])
    _t1 := trap_outer_struct_field(10)
    _t2 := trap_local_slice_alias()
    trap_stride_cross_dep(g[..], 6)
    _t4 := trap_float_min(fs[..])
    _t5 := trap_labeled_outer_break(100)
    0i32
)STAG";

    Driver drv;
    CompileOptions opts;
    opts.allowLegacyBlocks = true;
    opts.emit = EmitKind::Par;
    opts.parMode = hir::ParMode::Auto;
    opts.enableEmbeddedKit = false;
    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = drv.compileBuffer("p16_par.stag", src, opts, ctx, sm, diags);
    STAG_CHECK(res.success);
    STAG_CHECK(!diags.hasErrors());
    const std::string &rep = res.textOutput;

    // Extract per-function section helper
    auto fnSection = [&](const std::string &fnHeader) -> std::string {
        const size_t pos = rep.find("func " + fnHeader + ":");
        if (pos == std::string::npos) return "";
        const size_t next = rep.find("\nfunc ", pos + 1);
        return (next == std::string::npos) ? rep.substr(pos) : rep.substr(pos, next - pos);
    };

    // Positive complex patterns ALL proved & parallelized!
    {
        const std::string s = fnSection("aos_and_helper");
        // All 3 loops (ps[i].x, for p in &mut ps, step_one(&mut ps[i])) parallelized!
        size_t count = 0;
        for (size_t p = 0; (p = s.find("[PARALLELIZED site #", p)) != std::string::npos; ++count) {
            p += 20;
        }
        STAG_CHECK_EQ(count, size_t{3});
    }
    STAG_CHECK(fnSection("row_major_2d").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("interleaved_stride").find("[PARALLELIZED site #") != std::string::npos);
    {
        const std::string s = fnSection("non_unit_stride");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("step=2") != std::string::npos);
    }
    {
        const std::string s = fnSection("irregular_primes");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("sched=guided") != std::string::npos);
    }
    {
        const std::string s = fnSection("minmax_reduce");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("lo min") != std::string::npos);
        STAG_CHECK(s.find("hi max") != std::string::npos);
    }
    {
        // Outer `_r in 0..3` stays sequential; INNER `i in 0..dst.len` parallelizes!
        const std::string s = fnSection("outer_tiny_inner_heavy");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
    }

    // Adversarial soundness traps MUST ALL stay SEQUENTIAL!
    STAG_CHECK(fnSection("trap_outer_struct_field").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_outer_struct_field").find("write to field of outer variable 'p'") !=
              std::string::npos);
    STAG_CHECK(fnSection("trap_local_slice_alias").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_local_slice_alias").find("loop-carried dependence") !=
              std::string::npos);
    STAG_CHECK(fnSection("trap_stride_cross_dep").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_float_min").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_labeled_outer_break").find("[PARALLELIZED") == std::string::npos);
}

STAG_TEST(sema_phase17_tuples_named_args_widening_deref_zone_and_format_policy) {
    // 1. Valid combined program: tuples, nested destructuring, Drop tuple destructuring,
    //    named & default args (free fn, method, generic), safe lossless widening,
    //    `case Opt.Some(*v):` on `*Opt`, and borrowed `in z: zone` parameter with caller provenance.
    {
        const std::string okSrc = R"STAG(
record Wrapped:
    v: i64

attach Wrapped : Drop:
    func drop(mut self):
        pass

record Plotter:
    base: i64

    pub func draw(in self, x: i64, y: i64 = 10, scale: i64 = 2) -> (i64, i64):
        (self.base + x * scale, y * scale)

choice Opt[T]:
    None
    Some(T)

func scale_pair[T](x: T, y: T, factor: i64 = 3) -> (T, T, i64) = (x, y, factor)

func make_drop_pair() -> (Wrapped, Wrapped) = (Wrapped { v: 1 }, Wrapped { v: 2 })

func widen_math(a: i8, b: u8, c: i32, f: f32) -> (i64, f64):
    s: i64 := c + a + b
    d: f64 := f + 1.5f64
    (s, d)

func build_in_zone(in z: zone, n: i64) -> []mut i64:
    buf := z.alloc[i64](n)
    for i in 0..n:
        buf[i] = i * 2
    buf

func main() -> i32:
    pl := Plotter { base: 5 }
    (px, py) := pl.draw(scale=3, x=4)
    (a, (b, _)) := (10i64, (20i64, 30i64))
    (g1, g2, gf) := scale_pair(y=2i64, x=1i64)
    (d1, _) := make_drop_pair()
    (ws, wf) := widen_math(1i8, 2u8, 3i32, 0.5f32)
    opt := Opt.Some(px + py + a + b + g1 + g2 + gf + d1.v + ws + (wf as i64))
    pOpt := &opt
    out := match pOpt:
        case Opt.Some(*val): val
        case Opt.None: 0
    zSum := zone scratch:
        xs := build_in_zone(scratch, 4)
        xs[3]
    (out + zSum) as i32
)STAG";
        DiagnosticEngine d;
        auto hirProg = analyzeString(okSrc, d);
        STAG_CHECK(!d.hasErrors());
        STAG_CHECK(hirProg.functions.size() >= 5U);
    }

    // 2. Unsafe narrowing / sign-flip / int->float MUST be rejected without explicit `as`
    const std::vector<std::string> badCoercions = {
        "func f(x: i64) -> i32 = x\nfunc main() -> i32 = 0i32\n",
        "func f(x: u32) -> i32 = x\nfunc main() -> i32 = 0i32\n",
        "func f(x: i32) -> u64 = x\nfunc main() -> i32 = 0i32\n",
        "func f(x: i32) -> f64 = x\nfunc main() -> i32 = 0i32\n",
        "func f(x: f64) -> f32 = x\nfunc main() -> i32 = 0i32\n",
    };
    for (const auto &src : badCoercions) {
        DiagnosticEngine d;
        (void)analyzeString(src, d);
        STAG_CHECK(d.hasErrors());
    }

    // 3. Named / default argument diagnostics: E2170, E2171, E2172, E2173
    const std::vector<std::pair<std::string, std::string>> badNamedCases = {
        {"func f(a: i64, b: i64 = 1) -> i64 = a + b\nfunc main() -> i32 = f(b=2, 1) as i32\n",
         "E2170"},
        {"func f(a: i64, b: i64 = 1) -> i64 = a + b\nfunc main() -> i32 = f(1, z=2) as i32\n",
         "E2171"},
        {"func f(a: i64, b: i64 = 1) -> i64 = a + b\nfunc main() -> i32 = f(1, a=2) as i32\n",
         "E2172"},
        {"func f(a: i64, b: i64) -> i64 = a + b\nfunc main() -> i32 = f(a=1) as i32\n", "E2173"},
    };
    for (const auto &[src, code] : badNamedCases) {
        DiagnosticEngine d;
        (void)analyzeString(src, d);
        STAG_CHECK(d.hasErrors());
        bool found = false;
        for (const auto &diag : d.diagnostics()) {
            if (diag.code == code) found = true;
        }
        STAG_CHECK(found);
    }

    // 4. `case Opt.Some(*v):` MUST reject Drop payloads with E2133
    {
        const std::string src = R"STAG(
record Res:
    id: i64
attach Res : Drop:
    func drop(mut self):
        pass
choice Opt[T]:
    None
    Some(T)
func main() -> i32:
    o := Opt.Some(Res { id: 1 })
    p := &o
    match p:
        case Opt.Some(*r): r.id as i32
        case Opt.None: 0i32
)STAG";
        DiagnosticEngine d;
        (void)analyzeString(src, d);
        STAG_CHECK(d.hasErrors());
        bool hasE2133 = false;
        for (const auto &diag : d.diagnostics()) {
            if (diag.code == "E2133") hasE2133 = true;
        }
        STAG_CHECK(hasE2133);
    }

    // 5. Borrowed `in z: zone` inter-procedural SZSM provenance:
    //    escaping a slice allocated inside `build_in_zone(scratch)` out of `zone scratch:`
    //    MUST STILL trigger E4001! And returning `zone` directly MUST trigger E4006!
    {
        const std::string escSrc = R"STAG(
func build_in_zone(in z: zone, n: i64) -> []mut i64 = z.alloc[i64](n)
func main() -> i32:
    escaped := zone scratch:
        build_in_zone(scratch, 4)
    escaped[0] as i32
)STAG";
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Mem;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine d;
        auto res = drv.compileBuffer("zone_esc.stag", escSrc, opts, ctx, sm, d);
        STAG_CHECK(!res.success);
        bool hasE4001 = false;
        for (const auto &diag : d.diagnostics()) {
            if (diag.code == "E4001") hasE4001 = true;
        }
        STAG_CHECK(hasE4001);
    }
    {
        const std::string retZoneSrc = "func bad(in z: zone) -> zone = z\nfunc main() -> i32 = 0i32\n";
        DiagnosticEngine d;
        (void)analyzeString(retZoneSrc, d);
        STAG_CHECK(d.hasErrors());
        bool hasE4006 = false;
        for (const auto &diag : d.diagnostics()) {
            if (diag.code == "E4006") hasE4006 = true;
        }
        STAG_CHECK(hasE4006);
    }

    // 6. `f"..."` under `--no-kit` emits diagnostic E2161
    {
        const std::string fstrSrc = "func main() -> i32:\n    x := 1\n    _s := f\"{x}\"\n    0i32\n";
        DiagnosticEngine d;
        (void)analyzeString(fstrSrc, d);
        STAG_CHECK(d.hasErrors());
        bool hasE2161 = false;
        for (const auto &diag : d.diagnostics()) {
            if (diag.code == "E2161") hasE2161 = true;
        }
        STAG_CHECK(hasE2161);
    }

    // 7. `format.json` parser & cleanliness policy engine (E5002..E5012)
    {
        // Legacy block_style values ("indent", "end") are rejected in format.json as of v0.2.0.
        {
            FormatConfig badCfg;
            std::string badErr;
            STAG_CHECK(!parseFormatConfigJson(R"({"block_style": "indent"})", badCfg, badErr));
            STAG_CHECK(!badErr.empty());
            badErr.clear();
            STAG_CHECK(!parseFormatConfigJson(R"({"block_style": "end"})", badCfg, badErr));
            STAG_CHECK(!badErr.empty());
        }

        const std::string cfgJson = R"JSON({
            "semicolons": "forbidden",
            "max_line_length": 40,
            "max_fn_statements": 2,
            "max_fn_params": 2,
            "max_nesting_depth": 1,
            "max_file_lines": 5,
            "require_return_type": true,
            "no_trailing_whitespace": true,
            "naming_functions": "snake_case",
            "naming_types": "PascalCase",
            "naming_constants": "UPPER_SNAKE",
            "disallow_unchecked": true,
            "enforce": true
        })JSON";
        FormatConfig cfg;
        std::string err;
        STAG_REQUIRE(parseFormatConfigJson(cfgJson, cfg, err));

        const std::string violatingSrc =
            "const bad_const: i64 = 1\n"
            "record bad_type {\n"
            "\tx: i64\n"
            "}\n"
            "func BadFn(a: i64, b: i64, c: i64) {   \n"
            "    x := a + b + c + 12345678901234567890;\n"
            "    if x > 0 {\n"
            "        if x > 1 {\n"
            "            pass\n"
            "        }\n"
            "    }\n"
            "    y := x;\n"
            "    _ := y;\n"
            "}\n";
        SourceManager sm;
        const FileId fid = sm.addBuffer("style_check.stag", violatingSrc);
        DiagnosticEngine d;
        Lexer lex(fid, sm.getFile(fid)->content, d);
        auto toks = lex.tokenize();
        Parser parser(toks, d, 0, true);
        auto prog = parser.parseProgram();
        STAG_CHECK(!d.hasErrors());
        validateProgramStyle(prog, sm.getFile(fid)->content, fid, cfg, false, d);
        auto hasCode = [&](const char *c) {
            for (const auto &diag : d.diagnostics()) {
                if (diag.code == c) return true;
            }
            return false;
        };
        STAG_CHECK(!hasCode("E5001")); // format.json no longer enforces block style
        STAG_CHECK(hasCode("E5002")); // semicolons when forbidden
        STAG_CHECK(hasCode("E5003")); // line length > 40
        STAG_CHECK(hasCode("E5004")); // trailing whitespace
        STAG_CHECK(hasCode("E5006")); // max_fn_statements
        STAG_CHECK(hasCode("E5007")); // max_fn_params
        STAG_CHECK(hasCode("E5008")); // max_nesting_depth
        STAG_CHECK(hasCode("E5009")); // max_file_lines
        STAG_CHECK(hasCode("E5010")); // require_return_type
        STAG_CHECK(hasCode("E5011")); // naming_functions / naming_types / naming_constants
        STAG_CHECK(hasCode("E5012")); // disallow_unchecked
    }
}

STAG_TEST(sema_phase18_smart_parallelizer_proofs_and_adversarial_traps) {
    const std::string src = R"STAG(
record Particle:
    vx: i64
    mass: i64

union Bits:
    a: i64
    b: i64

func process_row(row: []mut i64, scale: i64):
    for j in 0..row.len:
        row[j] = row[j] * scale + j

// --- 13 POSITIVE PROOFS (ALL MUST PARALLELIZE UNDER --par=force!) ---

func p1_local_affine_temps(grid: []mut i64, rows: i64, cols: i64):
    for i in 0..rows:
        row_base := i * cols
        for j in 0..cols:
            idx := row_base + j
            grid[idx] = i * 100 + j

func p2_tensor_3d(vol: []mut i64, depth: i64, rows: i64, cols: i64):
    for i in 0..depth:
        plane := i * rows * cols
        for j in 0..rows:
            row := plane + j * cols
            for k in 0..cols:
                vol[row + k] = i + j + k

func p3_rgba_2d(rgba: []mut i64, rows: i64, cols: i64):
    for i in 0..rows:
        for j in 0..cols:
            base := (i * cols + j) * 4
            rgba[base] = i
            rgba[base + 1] = j
            rgba[base + 2] = i + j
            rgba[base + 3] = 255

func p4_disjoint_subslice_helper(grid: []mut i64, rows: i64, cols: i64):
    for i in 0..rows:
        process_row(grid[i * cols .. (i + 1) * cols], 3)

func p5_disjoint_subslice_local(grid: []mut i64, rows: i64, cols: i64):
    for i in 0..rows:
        row := grid[i * cols .. (i + 1) * cols]
        for j in 0..row.len:
            row[j] += i

func p6_reverse_index(dst: []mut i64, src: []i64):
    n := dst.len
    for i in 0..n:
        dst[n - 1 - i] = src[i]

func p7_countdown_and_swapped(dst: []mut i64, n: i64) -> i64:
    var acc: i64 = 0
    var i: i64 = n - 1
    while i >= 0:
        dst[i] = i * 2
        acc = acc + i
        i -= 1
    acc

func p8_typed_i32_counter(dst: []mut i64, n: i32) -> i64:
    var sum: i64 = 0
    var i: i32 = 0i32
    while n > i:
        dst[i as i64] = i as i64
        sum -= i as i64
        i += 1i32
    sum

func p9_aos_field_disjoint(ps: []mut Particle):
    n := ps.len
    for i in 0..n:
        ps[i].vx += ps[(i + 1) % n].mass

func p10_gcd_odd_even_and_stride2(a: []mut i64, n: i64):
    for i in 0..n:
        a[2 * i] = a[2 * i + 3] + 1

func p11_preloop_split_slices(buf: []mut i64, mid: i64):
    left := buf[0..mid]
    right := buf[mid..buf.len]
    for i in 0..mid:
        left[i] = right[mid - 1 - i]

func p12_bool_and_sub_reductions(xs: []i64) -> i64:
    var found: bool = false
    var all_pos: bool = true
    var any_big: bool = false
    var net: i64 = 1000
    for i in 0..xs.len:
        v := xs[i]
        if v == 42:
            found = true
        if v <= 0:
            all_pos = false
        any_big = (v > 100) || any_big
        net = net - v
    (if found then 1 else 0) + (if all_pos then 2 else 0) + (if any_big then 4 else 0) + net

func p13_collapse_2d_rect(grid: []mut i64) -> i64:
    var acc: i64 = 0
    for i in 0..4:
        for j in 0..500:
            grid[i * 500 + j] = i + j
            acc += i + j
    acc

func p14_csr_sparse_guided(row_ptr: []i64, vals: []i64, out: []mut i64):
    for i in 0..out.len:
        var s: i64 = 0
        for k in row_ptr[i]..row_ptr[i + 1]:
            s += vals[k]
        out[i] = s

// --- 12 ADVERSARIAL SOUNDNESS TRAPS (ALL MUST STAY SEQUENTIAL!) ---

func trap1_inplace_transpose(a: *mut [16][16]i64):
    for i in 0..16:
        for j in 0..16:
            a[j][i] = a[i][j]

func trap2_inner_slice_alias(xs: []mut i64):
    for i in 0..xs.len:
        s := xs[..]
        s[0] = i

func trap3_inplace_reverse(a: []mut i64):
    n := a.len
    for i in 0..n:
        a[n - 1 - i] = a[i]

func trap4_union_field_alias(us: []mut Bits):
    n := us.len
    for i in 0..n:
        us[i].a = us[(i + 1) % n].b

func trap5_overlapping_subslice(grid: []mut i64, rows: i64, cols: i64):
    for i in 0..rows:
        process_row(grid[i * cols .. i * cols + cols + 1], 2)

func trap6_overlapping_split_slices(buf: []mut i64, mid: i64):
    left := buf[0..mid + 1]
    right := buf[mid..buf.len]
    for i in 0..mid:
        left[i] = right[mid - 1 - i]

func trap7_unsigned_sub_reduction(xs: []u64) -> u64:
    var acc: u64 = 10000u64
    for i in 0..xs.len:
        acc -= xs[i]
    acc

func trap8_conflicting_sticky_bool(xs: []i64) -> bool:
    var f: bool = false
    for i in 0..xs.len:
        if xs[i] == 1:
            f = true
        if xs[i] == 2:
            f = false
    f

func trap9_self_doubling_and_noncomm_sub(xs: []i64) -> i64:
    var a: i64 = 1
    for i in 0..xs.len:
        a = xs[i] - a
    a

func trap10_short_circuit_trap_rhs(xs: []i64) -> bool:
    var ok: bool = true
    for i in 0..xs.len:
        ok = ok && (100 / xs[i] > 0)
    ok

func trap11_gcd_divisible_collide(a: []mut i64, n: i64):
    for i in 0..n:
        a[2 * i] = a[4 * i] + 1

func trap12_2d_inner_dep_no_collapse(grid: []mut i64):
    for i in 0..4:
        for j in 1..500:
            grid[i * 500 + j] = grid[i * 500 + j - 1] + 1

func main() -> i32 = 0i32
)STAG";

    Driver drv;
    CompileOptions opts;
    opts.allowLegacyBlocks = true;
    opts.emit = EmitKind::Par;
    opts.enableEmbeddedKit = false;
    opts.parMode = hir::ParMode::Force;
    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = drv.compileBuffer("p18_smart_par.stag", src, opts, ctx, sm, diags);
    STAG_REQUIRE(res.success);
    STAG_CHECK(!diags.hasErrors());
    const std::string &rep = res.textOutput;
    STAG_CHECK(rep.find(std::string("=== Stag Auto-Parallelization Report (v") +
                        STAG_VERSION_STRING + ", mode=force) ===") !=
              std::string::npos);

    auto fnSection = [&](const std::string &name) -> std::string {
        const std::string header = "func " + name + ":\n";
        const size_t pos = rep.find(header);
        if (pos == std::string::npos) return "";
        size_t next = rep.find("\nfunc ", pos + header.size());
        if (next == std::string::npos) next = rep.find("\nSummary:", pos + header.size());
        return rep.substr(pos, next == std::string::npos ? std::string::npos : (next - pos));
    };

    // ALL 14 positive patterns MUST be parallelized!
    STAG_CHECK(fnSection("p1_local_affine_temps").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p2_tensor_3d").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p3_rgba_2d").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p4_disjoint_subslice_helper").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p5_disjoint_subslice_local").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p6_reverse_index").find("[PARALLELIZED site #") != std::string::npos);
    {
        const std::string s = fnSection("p7_countdown_and_swapped");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("dir=desc") != std::string::npos);
    }
    STAG_CHECK(fnSection("p8_typed_i32_counter").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p9_aos_field_disjoint").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p10_gcd_odd_even_and_stride2").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("p11_preloop_split_slices").find("[PARALLELIZED site #") != std::string::npos);
    {
        const std::string s = fnSection("p12_bool_and_sub_reductions");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("found ||") != std::string::npos);
        STAG_CHECK(s.find("all_pos &&") != std::string::npos);
        STAG_CHECK(s.find("any_big ||") != std::string::npos);
        STAG_CHECK(s.find("net +=") != std::string::npos);
    }
    {
        const std::string s = fnSection("p13_collapse_2d_rect");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("collapsed=2D") != std::string::npos);
    }
    {
        const std::string s = fnSection("p14_csr_sparse_guided");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("sched=guided") != std::string::npos);
    }

    // ALL 11 pure-sequential soundness traps MUST NEVER be parallelized!
    STAG_CHECK(fnSection("trap1_inplace_transpose").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap2_inner_slice_alias").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap3_inplace_reverse").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap4_union_field_alias").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap5_overlapping_subslice").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap6_overlapping_split_slices").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap7_unsigned_sub_reduction").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap8_conflicting_sticky_bool").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap9_self_doubling_and_noncomm_sub").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap10_short_circuit_trap_rhs").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap11_gcd_divisible_collide").find("[PARALLELIZED") == std::string::npos);
    // trap12: outer `i` IS safely parallel, but inner `j` has loop-carried dep -> MUST NOT collapse 2D!
    {
        const std::string s = fnSection("trap12_2d_inner_dep_no_collapse");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("collapsed=2D") == std::string::npos);
    }
}

STAG_TEST(sema_hints_auto_manual_warnings_werror_and_diag_cli) {
    // 1. Auto-hint inference + manual hint validation warnings W6001..W6008
    const std::string src = R"STAG(
@inline
func rec_fib(n: i64) -> i64 {
    if n <= 1 {
        return n
    }
    rec_fib(n - 1) + rec_fib(n - 2)
}

@cold
func loop_helper(x: i64) -> i64 = x * 3 + 1

@hot
func always_abort() -> never {
    trap()
}

@pure
func impure_writer(dst: []mut i64) {
    dst[0] = 42
}

func auto_leaf(x: i64) -> i64 = x + 7

func auto_trap() -> never {
    trap()
}

@inline
@noinline
func conflict_fn(x: i64) -> i64 = x

func driver(xs: []mut i64, p: *i64) -> i64 {
    var total: i64 = 0
    @likely
    if xs.len < 0 {
        trap()
    }
    if p == null {
        return 0
    }
    @vectorize
    @parallel
    for i in 1..xs.len {
        xs[i] = xs[i - 1] + 1
    }
    @unroll(128)
    for j in 0..8 {
        total += loop_helper(j)
    }
    @hint(vectorize, unroll(4))
    for k in 0..16 {
        total += auto_leaf(k)
    }
    total
}

func main() -> i32 {
    var arr: [16]i64 = [0; 16]
    impure_writer(arr[..])
    _r := rec_fib(5) + conflict_fn(1) + driver(arr[..], &arr[0])
    if arr[0] == 999999 {
        always_abort()
    }
    if arr[0] == 888888 {
        auto_trap()
    }
    0i32
}
)STAG";

    // Without --Werror: compiles cleanly AND emits W6001..W6008 warnings + auto hints!
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Hints;
        opts.enableEmbeddedKit = false;
        opts.parMode = hir::ParMode::Auto;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("hints_test.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(diags.warningCount() >= 8);

        auto hasCode = [&](std::string_view code) {
            for (const auto &d : diags.diagnostics()) {
                if (d.code == code) return true;
            }
            return false;
        };
        STAG_CHECK(hasCode("W6001")); // @inline on recursive rec_fib
        STAG_CHECK(hasCode("W6002")); // @cold on loop_helper & @hot on always_abort
        STAG_CHECK(hasCode("W6003")); // @likely on trapping branch
        STAG_CHECK(hasCode("W6004")); // @pure on impure_writer
        STAG_CHECK(hasCode("W6005")); // @vectorize on racy loop
        STAG_CHECK(hasCode("W6006")); // @unroll(128) unusual factor
        STAG_CHECK(hasCode("W6007")); // @parallel on racy loop
        STAG_CHECK(hasCode("W6008")); // @inline + @noinline conflict

        // Check new non-Rust CLI diagnostic format (no `warning[W`, no `-->`)
        const std::string rendered = diags.renderToString(sm, false);
        STAG_CHECK(rendered.find("WARN W6001 (hints_test.stag:") != std::string::npos);
        STAG_CHECK(rendered.find("warning[") == std::string::npos);
        STAG_CHECK(rendered.find("-->") == std::string::npos);
        STAG_CHECK(rendered.find("summary:") != std::string::npos);

        // Check auto-inferred hints report
        const std::string &rep = res.textOutput;
        STAG_CHECK(rep.find(std::string("=== Stag Optimization Hint Report (v") + STAG_VERSION_STRING +
                        ") ===") != std::string::npos);
        STAG_CHECK(rep.find("auto_leaf [func]: @inline (auto)") != std::string::npos);
        STAG_CHECK(rep.find("auto_leaf [func]: @hot (auto)") != std::string::npos);
        STAG_CHECK(rep.find("auto_leaf [func]: @pure (auto)") != std::string::npos);
        STAG_CHECK(rep.find("auto_trap [func]: @cold (auto)") != std::string::npos);
        STAG_CHECK(rep.find("driver [branch]: @unlikely (auto)") != std::string::npos);
    }

    // With --Werror: ALL warnings become errors and compilation fails!
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Hints;
        opts.enableEmbeddedKit = false;
        opts.warningsAsErrors = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("hints_werror.stag", src, opts, ctx, sm, diags);
        STAG_CHECK(!res.success);
        STAG_CHECK(diags.hasErrors());
        const std::string rendered = diags.renderToString(sm, false);
        STAG_CHECK(rendered.find("ERROR W6008 (hints_werror.stag:") != std::string::npos);
        STAG_CHECK(rendered.find("--Werror") != std::string::npos);
    }

    // With --Werror on a HintAnalyzer-only warning (W6001): promotes W6001 to error!
    {
        const std::string w6001Src = R"STAG(
@inline
func rec_only(n: i64) -> i64 {
    if n <= 0 {
        return 0
    }
    rec_only(n - 1)
}
func main() -> i32 = rec_only(3) as i32
)STAG";
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.verifyOnly = true;
        opts.enableEmbeddedKit = false;
        opts.warningsAsErrors = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("w6001_werror.stag", w6001Src, opts, ctx, sm, diags);
        STAG_CHECK(!res.success);
        STAG_CHECK(diags.hasErrors());
        const std::string rendered = diags.renderToString(sm, false);
        STAG_CHECK(rendered.find("ERROR W6001 (w6001_werror.stag:") != std::string::npos);
    }

    // Unknown hint name -> E6001 with suggestion; wrong target -> E6002
    {
        const std::string badHint = R"STAG(
@inlin
func f() -> i64 = 1
@unroll
func g() -> i64 = 2
func main() -> i32 = 0i32
)STAG";
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.verifyOnly = true;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("bad_hints.stag", badHint, opts, ctx, sm, diags);
        STAG_CHECK(!res.success);
        const std::string rendered = diags.renderToString(sm, false);
        STAG_CHECK(rendered.find("ERROR E6001") != std::string::npos);
        STAG_CHECK(rendered.find("did you mean '@inline'?") != std::string::npos);
        STAG_CHECK(rendered.find("ERROR E6002") != std::string::npos);
    }
}

STAG_TEST(sema_advanced_parallelizer_v2_proofs_and_traps) {
    const std::string src = R"STAG(
use kit.math

record SimBuf:
    cur: [64]i64
    next: [64]i64

func fill_scratch(s: []mut i64, v: i64):
    for j in 0..s.len:
        s[j] = v + j

// 1. Hardware kit.math.sqrt + fma inside parallel loop
func par_sqrt_norm(dst: []mut f64, x: []f64, y: []f64):
    for i in 0..dst.len:
        dst[i] = math.sqrt(math.fma_f64(x[i], x[i], y[i] * y[i]))

// 2. Runtime alias-disjointness guard for two mutable slices (stencil!)
func par_runtime_alias_jacobi(dst: []mut f64, src: []mut f64):
    for i in 1..dst.len - 1:
        dst[i] = 0.5 * (src[i - 1] + src[i + 1])

// 3. Inclusive range `for i in 0..=n:` parallel map-reduce!
func par_inclusive_range(dst: []mut i64, hi: i64) -> i64:
    var acc: i64 = 0
    for i in 0..=hi:
        v := i * 3 + 1
        dst[i] = v
        acc += v
    acc

// 4. Raw pointer arithmetic `ptr_offset(dst, i)` and `ptr_write` / `ptr_read`
func par_raw_ptr_ops(dst: *mut i64, src: *i64, n: i64):
    for i in 0..n:
        v := ptr_read(ptr_offset(src, i))
        ptr_write(ptr_offset(dst, i), v * 2 + 1)

// 5. Shifted BlockStrided `(i - 1) * w + j` + interior `1..w - 1` inner bound!
func par_shifted_stencil_2d(dst: []mut i64, src: []i64, h: i64, w: i64):
    for i in 1..h - 1:
        for j in 1..w - 1:
            dst[(i - 1) * w + j] = src[i * w + j - 1] + src[i * w + j + 1]

// 6. Power-of-2 bit-shift & BitOr striding + bitmask bounded offset
func par_bitshift_rgba(img: []mut i64, n: i64):
    for i in 0..n:
        for c in 0..4:
            img[(i << 2) | (c & 3)] = i + c

// 7. Struct-embedded fixed-size array field disjointness (`sim.next` ⊥ `sim.cur`)
func par_struct_array_fields(sim: *mut SimBuf):
    for i in 1..63:
        sim.next[i] = sim.cur[i - 1] + sim.cur[i + 1]

// 8. Function-call `math.max_i64` / `math.min_i64` reduction!
func par_call_minmax(xs: []i64) -> i64:
    var hi: i64 = -1000000
    var lo: i64 = 1000000
    for i in 0..xs.len:
        v := xs[i]
        hi = math.max_i64(hi, v)
        lo = math.min_i64(lo, v)
    hi - lo

// 9. Loop-local stack array slice passed to helper (thread-private!)
func par_local_stack_slice(dst: []mut i64):
    for i in 0..dst.len:
        var tmp: [8]i64 = [0; 8]
        fill_scratch(tmp[..], i)
        dst[i] = tmp[7]

// 10. `@parallel` overrides small const trip break-even; `@noparallel` forces sequential
func par_hint_controls(dst: []mut i64):
    @parallel
    for i in 0..4:
        dst[i] = i * 2
    @noparallel
    for j in 0..dst.len:
        dst[j] = dst[j] + 1

// --- SOUNDNESS TRAPS (MUST STAY SEQUENTIAL!) ---
func trap_same_struct_array_field(sim: *mut SimBuf):
    for i in 1..63:
        sim.cur[i] = sim.cur[i - 1] + 1

func trap_raw_ptr_non_injective(dst: *mut i64, n: i64):
    for i in 0..n:
        ptr_write(ptr_offset(dst, i / 2), i)

func call_dyn_jacobi(buf: []mut f64, lo: i64, hi: i64):
    s1 := buf[lo..buf.len]
    s2 := buf[0..hi]
    par_runtime_alias_jacobi(s1, s2)

func main() -> i32:
    var fa: [8]f64 = [1.0; 8]
    var fb: [8]f64 = [2.0; 8]
    var fc: [8]f64 = [3.0; 8]
    var ia: [64]i64 = [1; 64]
    var ib: [64]i64 = [2; 64]
    var sim = SimBuf { cur: [1; 64], next: [0; 64] }
    par_sqrt_norm(fa[..], fb[..], fc[..])
    par_runtime_alias_jacobi(fa[..], fb[..])
    call_dyn_jacobi(fa[..], 1, 7)
    _r1 := par_inclusive_range(ia[..], 7)
    par_raw_ptr_ops(&mut ia[0], &ib[0], 8)
    par_shifted_stencil_2d(ia[..], ib[..], 8, 8)
    par_bitshift_rgba(ia[..], 8)
    par_struct_array_fields(&mut sim)
    _r2 := par_call_minmax(ia[..])
    par_local_stack_slice(ia[..])
    par_hint_controls(ia[..])
    trap_same_struct_array_field(&mut sim)
    trap_raw_ptr_non_injective(&mut ia[0], 8)
    0i32
)STAG";

    Driver drv;
    CompileOptions opts;
    opts.allowLegacyBlocks = true;
    opts.emit = EmitKind::Par;
    opts.enableEmbeddedKit = true;
    opts.parMode = hir::ParMode::Auto;
    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = drv.compileBuffer("par_v2_test.stag", src, opts, ctx, sm, diags);
    STAG_REQUIRE(res.success);
    STAG_CHECK(!diags.hasErrors());
    const std::string &rep = res.textOutput;

    auto fnSection = [&](const std::string &name) -> std::string {
        const std::string header = "func " + name + ":\n";
        const size_t pos = rep.find(header);
        if (pos == std::string::npos) return "";
        size_t next = rep.find("\nfunc ", pos + header.size());
        if (next == std::string::npos) next = rep.find("\nSummary:", pos + header.size());
        return rep.substr(pos, next == std::string::npos ? std::string::npos : (next - pos));
    };

    STAG_CHECK(fnSection("par_sqrt_norm").find("[PARALLELIZED site #") != std::string::npos);
    {
        const std::string s = fnSection("par_runtime_alias_jacobi");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("alias_guard=1") != std::string::npos);
    }
    STAG_CHECK(fnSection("par_inclusive_range").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("par_raw_ptr_ops").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("par_shifted_stencil_2d").find("[PARALLELIZED site #") !=
              std::string::npos);
    STAG_CHECK(fnSection("par_bitshift_rgba").find("[PARALLELIZED site #") != std::string::npos);
    // Note: par_struct_array_fields has 62 const trips, check in Force OR check PAR-PROVED!
    STAG_CHECK(fnSection("par_struct_array_fields").find("PAR-PROVED: Independent") !=
              std::string::npos);
    {
        const std::string s = fnSection("par_call_minmax");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("hi max") != std::string::npos);
        STAG_CHECK(s.find("lo min") != std::string::npos);
    }
    STAG_CHECK(fnSection("par_local_stack_slice").find("[PARALLELIZED site #") != std::string::npos);
    {
        const std::string s = fnSection("par_hint_controls");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("[hint: @parallel]") != std::string::npos);
        STAG_CHECK(s.find("forced sequential by '@noparallel' hint") != std::string::npos);
    }

    // Soundness traps MUST remain sequential!
    STAG_CHECK(fnSection("trap_same_struct_array_field").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_raw_ptr_non_injective").find("[PARALLELIZED") == std::string::npos);
}

STAG_TEST(sema_dp_wavefront_row_disjointness_guided_callee_and_soundness_traps) {
    const std::string src = R"STAG(
// 1. Valid DP wavefront: outer i is sequential, inner j is mathematically proved parallel-safe!
func dp_wavefront(dp: []mut i64, h: i64, w: i64):
    for i in 1..h:
        for j in 1..w - 1:
            dp[i * w + j] = dp[(i - 1) * w + j - 1] + dp[(i - 1) * w + j] + dp[(i - 1) * w + j + 1]

// 2. Dynamic 2D stencil: outer i parallelizes WITHOUT 2D collapse (preserves inner SIMD)!
func dyn_jacobi(dst: []mut f64, src: []f64, h: i64, w: i64):
    for i in 1..h - 1:
        for j in 1..w - 1:
            dst[i * w + j] = 0.25 * (src[(i - 1) * w + j] + src[(i + 1) * w + j])

// 3. Interprocedural hasLoop -> automatic sched=guided for calling loop!
func is_prime(n: i64) -> bool:
    if n < 2: return false
    var d: i64 = 2
    while d * d <= n:
        if n % d == 0: return false
        d += 1
    true

func count_primes(limit: i64) -> i64:
    var c: i64 = 0
    for n in 2..limit:
        if is_prime(n):
            c += 1
    c

// 4. SOUNDNESS TRAP A: row-boundary overflow (`j = w - 1` -> `(i - 1) * w + w == i * w + 0`!)
func trap_dp_row_overflow(dp: []mut i64, h: i64, w: i64):
    for i in 1..h:
        for j in 0..w:
            dp[i * w + j] = dp[(i - 1) * w + j + 1]

// 5. SOUNDNESS TRAP B: row-boundary underflow (`j = 0` -> `(i - 1) * w - 1`!)
func trap_dp_row_underflow(dp: []mut i64, h: i64, w: i64):
    for i in 1..h:
        for j in 0..w - 1:
            dp[i * w + j] = dp[(i - 1) * w + j - 1]

// 6. SOUNDNESS TRAP C: same-row recurrence (`dp[i*w+j]` reads `dp[i*w+j-1]`)!
//    Outer `i` is independent across rows, while inner `j` MUST stay sequential!
func trap_dp_same_row(dp: []mut i64, h: i64, w: i64):
    for i in 1..h:
        for j in 1..w - 1:
            dp[i * w + j] = dp[i * w + j - 1] + 1

// 7. SOUNDNESS TRAP D: single-row recurrence with invariant row offset -> MUST stay sequential!
func trap_single_row_recurrence(dp: []mut i64, row: i64, w: i64):
    for j in 1..w - 1:
        dp[row * w + j] = dp[row * w + j - 1] + 1

func main() -> i32:
    var buf: [64]i64 = [0; 64]
    var fa: [64]f64 = [0.0; 64]
    var fb: [64]f64 = [1.0; 64]
    dp_wavefront(buf[..], 8, 8)
    dyn_jacobi(fa[..], fb[..], 8, 8)
    _p := count_primes(100)
    trap_dp_row_overflow(buf[..], 8, 8)
    trap_dp_row_underflow(buf[..], 8, 8)
    trap_dp_same_row(buf[..], 8, 8)
    trap_single_row_recurrence(buf[..], 2, 8)
    0i32
)STAG";

    Driver drv;
    CompileOptions opts;
    opts.allowLegacyBlocks = true;
    opts.emit = EmitKind::Par;
    opts.enableEmbeddedKit = false;
    opts.parMode = hir::ParMode::Auto;
    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = drv.compileBuffer("dp_guided_traps.stag", src, opts, ctx, sm, diags);
    STAG_REQUIRE(res.success);
    STAG_CHECK(!diags.hasErrors());
    const std::string &rep = res.textOutput;

    auto fnSection = [&](const std::string &name) -> std::string {
        const std::string header = "func " + name + ":\n";
        const size_t pos = rep.find(header);
        if (pos == std::string::npos) return "";
        size_t next = rep.find("\nfunc ", pos + header.size());
        if (next == std::string::npos) next = rep.find("\nSummary:", pos + header.size());
        return rep.substr(pos, next == std::string::npos ? std::string::npos : (next - pos));
    };

    // DP wavefront: outer loop #0 sequential, inner loop #1 PARALLELIZED!
    {
        const std::string s = fnSection("dp_wavefront");
        STAG_CHECK(s.find("loop #0 (iv=i): [SEQUENTIAL") != std::string::npos);
        STAG_CHECK(s.find("loop #1 (iv=j): [PARALLELIZED site #") != std::string::npos);
    }
    // Dynamic 2D stencil: parallelized outer i WITHOUT 2D collapse!
    {
        const std::string s = fnSection("dyn_jacobi");
        STAG_CHECK(s.find("loop #0 (iv=i): [PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("collapsed=2D") == std::string::npos);
    }
    // Prime counting: interprocedural hasLoop -> sched=guided!
    {
        const std::string s = fnSection("count_primes");
        STAG_CHECK(s.find("[PARALLELIZED site #") != std::string::npos);
        STAG_CHECK(s.find("sched=guided") != std::string::npos);
    }
    // ALL DP row-boundary & same-row soundness traps MUST stay sequential!
    STAG_CHECK(fnSection("trap_dp_row_overflow").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_dp_row_underflow").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_dp_same_row").find("loop #1 (iv=j): [SEQUENTIAL") != std::string::npos);
    STAG_CHECK(fnSection("trap_single_row_recurrence").find("[PARALLELIZED") == std::string::npos);
}

STAG_TEST(SemaErgonomicTextStrZoneAndFullCasePaths) {
    // 1. Text/f"..." implicit borrow to str, zone + f"...", and full kit.outcome.Outcome case path
    const std::string goodSrc = R"STAG(
use kit.io (Console)
use kit.outcome
use kit.text (Text)

record User:
    name: Text

func make_msg_in_zone(n: i64) -> Text:
    zone z:
        buf := z.alloc[i64](4)
        buf[0] = n * 2
        x := buf[0]
        Console.println(f"z={x}")
        return f"val={x}"

func main() -> i32:
    t := f"hello {42}"
    Console.println(t)
    Console.println(t)
    Console.println(&t)
    Console.println(f"inline={1 + 2}")
    u := User { name: f"alice" }
    Console.println(u.name)
    _eq := (t == "hello 42")
    _m := make_msg_in_zone(21)
    r := outcome.Outcome[i64, i32].Ok(99)
    _v := match r:
        case kit.outcome.Outcome.Ok(v): v
        case kit.outcome.Outcome.Err(_e): -1
    0i32
)STAG";
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::LlvmIr;
        opts.enableEmbeddedKit = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("ergonomic_good.stag", goodSrc, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
    }

    // 2. Dangling return of f"..." coerced to `str` MUST still be rejected by SZSM (E4001)!
    const std::string badSrc = R"STAG(
use kit.text (Text)
func bad_str() -> str:
    return f"dangling {1}"
func main() -> i32:
    _ := bad_str()
    0i32
)STAG";
    {
        Driver drv;
        CompileOptions opts;
        opts.allowLegacyBlocks = true;
        opts.emit = EmitKind::Mem;
        opts.enableEmbeddedKit = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("ergonomic_bad.stag", badSrc, opts, ctx, sm, diags);
        STAG_CHECK(!res.success);
        bool sawE4001 = false;
        for (const auto &d : diags.diagnostics()) {
            if (d.code == "E4001") sawE4001 = true;
        }
        STAG_CHECK(sawE4001);
    }
}

STAG_TEST(SemaAutoParUpgradesAndSoundnessTraps) {
    const std::string src = R"STAG(
record Particle:
    px: i64
    py: i64
    vx: i64
    vy: i64

func norm_sq(p: *Particle) -> i64 = p.vx * p.vx + p.vy * p.vy

func bump_pos(pos: *mut i64, delta: i64):
    *pos += delta

func bad_ptr_offset(p: *mut i64):
    q := ptr_offset(p, 1)
    *q = 999

func test_ro_helper(pts: []mut Particle):
    for i in 0..pts.len:
        pts[i].px = norm_sq(&pts[i])

func test_mut_field_helper(pts: []mut Particle):
    for i in 0..pts.len:
        bump_pos(&mut pts[i].px, pts[i].vx)

func test_for_mut_slice(var dst: []mut i64, bias: []i64):
    for p in &mut dst:
        *p = *p * 3 + bias[0]

func test_for_slice_sum(src: []i64) -> i64:
    var acc: i64 = 0
    for x in src:
        acc += x
    return acc

func test_widening_cast(dst: []mut i64, n: i32):
    for i in 0i32..n:
        dst[i as i64] = (i as i64) * 7

func test_gather(dst: []mut i64, lut: []i64, idx: []i64):
    for i in 0..dst.len:
        dst[i] = lut[idx[i]]

func trap_narrowing_cast(dst: []mut i64, n: i64):
    for i in 0..n:
        dst[(i as u8) as i64] = i

func trap_ptr_offset_callee(dst: []mut i64):
    for i in 0..dst.len - 1:
        bad_ptr_offset(&mut dst[i])

func main() -> i32 = 0i32
)STAG";
    Driver drv;
    CompileOptions opts;
    opts.allowLegacyBlocks = true;
    opts.emit = EmitKind::Par;
    opts.enableEmbeddedKit = false;
    opts.parMode = hir::ParMode::Force;
    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = drv.compileBuffer("par_upgrades.stag", src, opts, ctx, sm, diags);
    STAG_REQUIRE(res.success);
    STAG_CHECK(!diags.hasErrors());
    const std::string &rep = res.textOutput;

    auto fnSection = [&](const std::string &name) -> std::string {
        const std::string header = "func " + name + ":\n";
        const size_t pos = rep.find(header);
        if (pos == std::string::npos) return "";
        size_t next = rep.find("\nfunc ", pos + header.size());
        if (next == std::string::npos) next = rep.find("\nSummary:", pos + header.size());
        return rep.substr(pos, next == std::string::npos ? std::string::npos : (next - pos));
    };

    STAG_CHECK(fnSection("test_ro_helper").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("test_mut_field_helper").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("test_for_mut_slice").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("test_for_slice_sum").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("test_widening_cast").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("test_gather").find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(fnSection("trap_narrowing_cast").find("[PARALLELIZED") == std::string::npos);
    STAG_CHECK(fnSection("trap_ptr_offset_callee").find("[PARALLELIZED") == std::string::npos);
}
