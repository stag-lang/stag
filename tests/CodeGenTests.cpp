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
#include "stag/BuildCache.hpp"
#include "stag/CodeGen.hpp"
#include "stag/Driver.hpp"
#include "stag/Formatter.hpp"
#include "stag/ModuleLoader.hpp"
#include "stag/Sema.hpp"

#include <llvm/IR/LLVMContext.h>

#include <filesystem>
#include <functional>

using namespace stag;

namespace {

bool compileAndVerify(const std::string &src, OptLevel opt, std::string *irOut = nullptr) {
    Driver driver;
    CompileOptions opts;
    opts.emit = EmitKind::LlvmIr;
    opts.optLevel = opt;

    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = driver.compileBuffer("<cg_test>", src, opts, ctx, sm, diags);
    if (!res.success || diags.hasErrors() || !res.module) {
        std::cerr << diags.renderToString(sm, false);
        return false;
    }
    if (irOut) {
        *irOut = res.textOutput;
    }
    return true;
}

} // namespace

STAG_TEST(codegen_all_opt_levels_and_types) {
    const std::string src = R"(
func take_unit(a: i32, u: unit, b: u16) -> i64:
    x: i8 := -128
    y: u8 := 255
    z: f32 := 1.5
    w: f64 := z as f64 + x as f64 + y as f64
    eq := u == ()
    ne := () != u
    if eq && !ne:
        a as i64 + b as i64 + w as i64
    else:
        0

func main() -> i32:
    v := take_unit(10, (), 20)
    (v & 127) as i32
)";

    for (OptLevel lvl : {OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::O3, OptLevel::Os, OptLevel::Oz}) {
        std::string ir;
        STAG_CHECK(compileAndVerify(src, lvl, &ir));
        STAG_CHECK(ir.find("define") != std::string::npos);
    }
}

STAG_TEST(codegen_unit_main_wrapper_and_noreturn_extern) {
    const std::string src = R"(
extern func exit(code: i32) -> never

func helper(c: bool) -> i64:
    if c:
        exit(1);
    42

func main():
    _ := helper(false)
)";

    std::string ir;
    STAG_CHECK(compileAndVerify(src, OptLevel::O2, &ir));
    STAG_CHECK(ir.find("@main()") != std::string::npos);
    STAG_CHECK(ir.find("noreturn") != std::string::npos);
}

STAG_TEST(codegen_diverging_control_flow_and_short_circuit) {
    const std::string src = R"(
func tricky(c: bool, x: i64) -> i64:
    _ := c && (return 1)
    _ := c || (return 2)
    a := match:
        case x < 0: return -1
        case x == 0: 10
        else: 20
    b := @outer: loop:
        loop:
            if a > 15:
                break @outer a + 1
            break @outer a + 2
    return b
    dead := b + 99
    dead

func main() -> i32 = tricky(true, 0) as i32
)";

    STAG_CHECK(compileAndVerify(src, OptLevel::O0));
    STAG_CHECK(compileAndVerify(src, OptLevel::O2));
}

STAG_TEST(codegen_masked_shifts_and_compound_assigns) {
    const std::string src = R"(
func ops(var a: i32, var b: u32) -> i32:
    a += 10
    a -= 3
    a *= 2
    a /= 3
    a %= 5
    a &= 7
    a |= 8
    a ^= 1
    a <<= 40
    a >>= 35
    b <<= 64
    b >>= 33
    a + b as i32

func main() -> i32 = ops(5, 16)
)";

    std::string ir;
    STAG_CHECK(compileAndVerify(src, OptLevel::O0, &ir));
    STAG_CHECK(ir.find("ashr") != std::string::npos);
    STAG_CHECK(ir.find("lshr") != std::string::npos);
    STAG_CHECK(compileAndVerify(src, OptLevel::O2));
}

STAG_TEST(codegen_inline_asm_ir_verification) {
    const std::string src = R"(
func add_asm(a: i64, b: i64) -> i64 = asm alignstack intel { "mov $0, $1", "add $0, $2" } in("r"(a), "r"(b)) out("=&r": i64) clobber("cc")

func div_input(c: bool, x: i64) -> i64:
    if c:
        asm { "nop" } in("r"(return x))
    asm volatile { "nop" }
    add_asm(x, 1)

func main() -> i32 = div_input(false, 41) as i32
)";

    std::string ir;
    STAG_CHECK(compileAndVerify(src, OptLevel::O0, &ir));
    STAG_CHECK(ir.find("inteldialect") != std::string::npos);
    STAG_CHECK(ir.find("alignstack") != std::string::npos);
    STAG_CHECK(ir.find("sideeffect") != std::string::npos);
    STAG_CHECK(compileAndVerify(src, OptLevel::O2));
}

STAG_TEST(codegen_records_arrays_pointers_and_zero_sized) {
    const std::string src = R"(
record Empty

record Mixed:
    u: unit
    e: Empty
    x: i64
    arr: [3]i32

func make_mixed(v: i64) -> Mixed = Mixed { arr: [1, 2, 3], x: v, e: Empty {}, u: () }

func main() -> i32:
    e := Empty {}
    pe: *Empty := &e
    var m = make_mixed(10)
    pm: *mut Mixed := &mut m
    pm.x += 5
    pm.arr[2] += 7
    big_zero: [2048]i64 := [0; 2048]
    big_rt: [32]i64 := [m.x; 32]
    rval_elem := [10, 20, 30][1]
    rval_field := make_mixed(9).x
    p_roundtrip := pm as u64 as *Mixed
    if pe != null && p_roundtrip as bool:
        (pm.x + pm.arr[2] as i64 + big_zero[2000] + big_rt[31] + rval_elem + rval_field) as i32
    else:
        0
)";

    std::string ir;
    STAG_CHECK(compileAndVerify(src, OptLevel::O0, &ir));
    STAG_CHECK(ir.find("%Mixed = type") != std::string::npos);
    STAG_CHECK(ir.find("llvm.memset") != std::string::npos);
    STAG_CHECK(compileAndVerify(src, OptLevel::O2));
}

STAG_TEST(codegen_phase4_consts_slices_str_and_choices) {
    const std::string src = R"(
const LEN: i64 = 4
const ZERO: i64 = 0

record Empty

record Outer:
    ch: Nested
    tag: TagOnly

choice TagOnly:
    Alpha
    Beta
    Gamma

choice ZstChoice:
    U
    E(Empty)
    R { u: unit }

choice Nested:
    UnitVar
    Num(i64)
    Pair { x: i64, y: str, z: Empty }

func test_diverging_match(c: TagOnly) -> i64:
    match c:
        case TagOnly.Alpha: return 1
        case TagOnly.Beta: return 2
        case TagOnly.Gamma: return 3

func inspect_nested(n: Nested) -> i64:
    match n:
        case Nested.UnitVar: 0
        case Nested.Num(var v):
            v += 1
            v
        case Nested.Pair { x, y, z }:
            _ez: Empty := z
            if y == "hi":
                x + y.len
            else:
                x

func main() -> i32:
    var arr: [LEN]i64 = [1, 2, 3, 4]
    s: []mut i64 := arr[1..3]
    s[0] = 20
    ro: []i64 := s[..]
    st: str := "hello\0world"
    sub_st := st[0..5]
    o := Outer { ch: Nested.Pair { x: ro[0], y: sub_st, z: Empty {} }, tag: TagOnly.Beta }
    zc := ZstChoice.E(Empty {})
    z_res := match zc:
        case ZstChoice.U: 1
        case ZstChoice.E(_): 2
        case ZstChoice.R { u: _ }: 3
    int_res := match ro[0]:
        case ZERO: 0
        case 20: 1
        else: 2
    _ := match st:
        case "a": pass
        case "b": pass
    (inspect_nested(o.ch) + test_diverging_match(o.tag) + z_res + int_res) as i32
)";

    std::string ir;
    STAG_CHECK(compileAndVerify(src, OptLevel::O0, &ir));
    STAG_CHECK(ir.find("%Nested = type") != std::string::npos);
    STAG_CHECK(ir.find("%Outer = type") != std::string::npos);
    STAG_CHECK(ir.find("@.str.") != std::string::npos);
    STAG_CHECK(compileAndVerify(src, OptLevel::O2));
}

STAG_TEST(codegen_phase5_modules_methods_and_defer_cfg) {
    // Two modules both define `record Node` and both declare `extern fn puts`, plus
    // `on Type` methods, rvalue `&self`, nested `defer`, and `defer if` across break/continue/return.
    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.virtualFiles = {
            {"other.stag",
             R"STAG(
extern func puts(s: *u8) -> i32

pub record Node:
    k: i64

    pub func make(k: i64) -> Node = Node { k: k }
    pub func get(in self) -> i64 = self.k

pub func greet():
    _ := puts("ok".ptr)
)STAG"},
        };

        const std::string rootSrc = R"(
use other

extern func puts(s: *u8) -> i32

record Node:
    a: i64
    b: i64

func complex_defer(flag: bool) -> i64:
    var x: i64 = 0
    defer:
        defer:
            x += 1
        x += 2
    defer if flag then x += 10
    @outer: loop:
        defer:
            x += 100
        if flag:
            break @outer do:
                defer:
                    x += 5
                other.Node.make(7).get()
        return 42

func main() -> i32:
    other.greet()
    _ := puts("root".ptr)
    n := Node { a: 1, b: 2 }
    (complex_defer(true) + complex_defer(false) + n.a + n.b) as i32
)";

        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("root.stag", rootSrc, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
        if (opt == OptLevel::O0) {
            STAG_CHECK(res.textOutput.find("%Node = type") != std::string::npos);
            STAG_CHECK(res.textOutput.find("other$Node") != std::string::npos);
        }
    }
}

STAG_TEST(codegen_phase6_multi_abi_c_lowering) {
    const std::string src = R"(
extern record S3:
    a: u8
    b: u8
    c: u8

extern record S8F:
    x: f32
    y: f32

extern record S16Mix:
    a: i64
    b: f64

extern record S24:
    x: i64
    y: i64
    z: i64

extern func pass_s3(v: S3) -> S3 = v
extern func pass_s8f(v: S8F) -> S8F = v
extern func pass_s16(v: S16Mix) -> S16Mix = v
extern func pass_s24(v: S24) -> S24 = v

func main() -> i32:
    r3 := pass_s3(S3 { a: 1, b: 2, c: 3 })
    r8 := pass_s8f(S8F { x: 1.0, y: 2.0 })
    r16 := pass_s16(S16Mix { a: 7, b: 3.5 })
    r24 := pass_s24(S24 { x: 1, y: 2, z: 3 })
    r3.a as i32 + r8.x as i32 + r16.a as i32 + r24.z as i32
)";

    auto emitForTriple = [&](const std::string &triple, OptLevel opt, std::string &irOut) -> bool {
        Driver driver;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.targetTriple = triple;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("abi_test.stag", src, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors()) {
            std::cerr << "Target " << triple << " failed:\n" << diags.renderToString(sm, false);
            return false;
        }
        irOut = res.textOutput;
        return true;
    };

    // 1. Windows x64 ABI
    {
        std::string ir;
        STAG_REQUIRE(emitForTriple("x86_64-w64-windows-gnu", OptLevel::O0, ir));
        // S3 (3 bytes) -> sret + indirect ptr (no byval)
        STAG_CHECK(ir.find("define void @pass_s3(ptr noalias sret(%S3) align 1") != std::string::npos);
        STAG_CHECK(ir.find("byval(%S3)") == std::string::npos);
        // S8F (8 bytes) -> coerced i64
        STAG_CHECK(ir.find("define i64 @pass_s8f(i64") != std::string::npos);
        // S16Mix (16 bytes) -> sret + indirect ptr (no byval)
        STAG_CHECK(ir.find("define void @pass_s16(ptr noalias sret(%S16Mix) align 8") != std::string::npos);
        // S24 (24 bytes) -> sret + indirect ptr
        STAG_CHECK(ir.find("define void @pass_s24(ptr noalias sret(%S24) align 8") != std::string::npos);
        std::string irO2;
        STAG_CHECK(emitForTriple("x86_64-w64-windows-gnu", OptLevel::O2, irO2));
    }

    // 2. System V AMD64 ABI (Linux x86_64)
    {
        std::string ir;
        STAG_REQUIRE(emitForTriple("x86_64-unknown-linux-gnu", OptLevel::O0, ir));
        // S3 -> i24
        STAG_CHECK(ir.find("define i24 @pass_s3(i24") != std::string::npos);
        // S8F -> <2 x float>
        STAG_CHECK(ir.find("define <2 x float> @pass_s8f(<2 x float>") != std::string::npos);
        // S16Mix -> return { i64, double }, params (i64, double)
        STAG_CHECK(ir.find("define { i64, double } @pass_s16(i64") != std::string::npos);
        STAG_CHECK(ir.find(", double") != std::string::npos);
        // S24 -> sret + byval(%S24) align 8
        STAG_CHECK(ir.find("define void @pass_s24(ptr noalias sret(%S24) align 8") != std::string::npos);
        STAG_CHECK(ir.find("byval(%S24) align 8") != std::string::npos);
        std::string irO2;
        STAG_CHECK(emitForTriple("x86_64-unknown-linux-gnu", OptLevel::O2, irO2));
    }

    // 3. AArch64 AAPCS64 ABI
    {
        std::string ir;
        STAG_REQUIRE(emitForTriple("aarch64-unknown-linux-gnu", OptLevel::O0, ir));
        // S3 -> return i24, param i64
        STAG_CHECK(ir.find("define i24 @pass_s3(i64") != std::string::npos);
        // S8F (HFA) -> [2 x float]
        STAG_CHECK(ir.find("define [2 x float] @pass_s8f([2 x float]") != std::string::npos);
        // S16Mix -> [2 x i64]
        STAG_CHECK(ir.find("define [2 x i64] @pass_s16([2 x i64]") != std::string::npos);
        // S24 -> sret + indirect ptr (no byval)
        STAG_CHECK(ir.find("define void @pass_s24(ptr noalias sret(%S24) align 8") != std::string::npos);
        STAG_CHECK(ir.find("byval(%S24)") == std::string::npos);
        std::string irO2;
        STAG_CHECK(emitForTriple("aarch64-unknown-linux-gnu", OptLevel::O2, irO2));
    }
}

STAG_TEST(codegen_phase6_fn_pointers_variadic_and_globals) {
    const std::string src = R"(
extern record Handle

extern record Big:
    a: i64
    b: i64
    c: i64

extern const g_ro: i32
extern var g_rw: i64

extern func var_log(fmt: *u8, ...) -> i32
extern func big_echo(x: Big) -> Big = x

record Dispatch:
    op: func(i64, i64) -> i64

func add(a: i64, b: i64) -> i64 = a + b

func mul(a: i64, b: i64) -> i64 = a * b

func main() -> i32:
    tbl: [2]func(i64, i64) -> i64 := [add, mul]
    d := Dispatch { op: tbl[1] }
    f_var: extern func(*u8, ...) -> i32 := var_log
    f_big: extern func(Big) -> Big := big_echo
    b_res := f_big(Big { a: 1, b: 2, c: 3 })
    _h: *Handle := null
    g_rw += g_ro as i64 + b_res.c
    _ := f_var("%d %f".ptr, 1i8, 2.5f32)
    (tbl[0](3, 4) + d.op(5, 6)) as i32
)";

    std::string ir;
    STAG_CHECK(compileAndVerify(src, OptLevel::O0, &ir));
    STAG_CHECK(ir.find("@g_ro = external global i32") != std::string::npos);
    STAG_CHECK(ir.find("@g_rw = external global i64") != std::string::npos);
    STAG_CHECK(ir.find("declare i32 @var_log(ptr, ...)") != std::string::npos);
    STAG_CHECK(compileAndVerify(src, OptLevel::O2));
}

STAG_TEST(codegen_phase6_5_all_seven_c_abis_and_object_emission) {
    const std::string src = R"(
extern record S3:
    a: u8
    b: u8
    c: u8

extern record S4F:
    x: f32

extern record WrapS4F:
    inner: S4F

extern record S8I:
    a: i32
    b: i32

extern record S8IF:
    a: i32
    b: f32

extern record S8F:
    x: f32
    y: f32

extern record S8D:
    x: f64

extern record S16ID:
    a: i64
    b: f64

extern record S16FD:
    a: f32
    b: f64

extern record S16DF:
    a: f64
    b: f32

extern record S16II:
    a: i64
    b: i64

extern record S16I8I4:
    a: i64
    b: i32

extern record S16I4I8:
    a: i32
    b: i64

extern record S16PI:
    p: *i32
    b: i64

extern record S16D2:
    a: f64
    b: f64

extern record S24:
    x: i64
    y: i64
    z: i64

extern record S32D4:
    a: f64
    b: f64
    c: f64
    d: f64

extern packed record S9Packed:
    tag: u8
    val: i64

extern packed record P9Float:
    tag: u8
    val: f64

extern packed record S8IFPacked:
    a: i32
    b: f32

extern union U4IF:
    i: i32
    f: f32

extern union U8ID:
    i: i64
    d: f64

extern union U16ID:
    a: S16II
    b: S16D2

extern union U24:
    a: S24
    b: i64

extern union U8F2:
    v: S8F
    arr: [2]f32

extern func f_scalars(a: i8, b: u8, c: i16, d: u16, e: bool, f: i32, g: u32) -> i8 = a
extern func f_u16(x: u16) -> u16 = x
extern func f_bool(x: bool) -> bool = x
extern func f_s3(v: S3) -> S3 = v
extern func f_s4f(v: S4F) -> S4F = v
extern func f_wrap(v: WrapS4F) -> WrapS4F = v
extern func f_s8i(v: S8I) -> S8I = v
extern func f_s8if(v: S8IF) -> S8IF = v
extern func f_s8f(v: S8F) -> S8F = v
extern func f_s8d(v: S8D) -> S8D = v
extern func f_s16id(v: S16ID) -> S16ID = v
extern func f_s16fd(v: S16FD) -> S16FD = v
extern func f_s16df(v: S16DF) -> S16DF = v
extern func f_s16i8i4(v: S16I8I4) -> S16I8I4 = v
extern func f_s16i4i8(v: S16I4I8) -> S16I4I8 = v
extern func f_s16pi(v: S16PI) -> S16PI = v
extern func f_s24(v: S24) -> S24 = v
extern func f_s32d4(v: S32D4) -> S32D4 = v
extern func f_s9p(v: S9Packed) -> S9Packed = v
extern func f_p9f(v: P9Float) -> P9Float = v
extern func f_s8ifp(v: S8IFPacked) -> S8IFPacked = v
extern func f_u4(v: U4IF) -> U4IF = v
extern func f_u8(v: U8ID) -> U8ID = v
extern func f_u16u(v: U16ID) -> U16ID = v
extern func f_u24(v: U24) -> U24 = v
extern func f_u8f2(v: U8F2) -> U8F2 = v
extern func f_exhaust_int(a: i64, b: i64, c: i64, d: i64, e: i64, s: S16II) -> i64 = a + b + c + d + e + s.a + s.b
extern func f_exhaust_int6_s8i(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, s: S8I) -> i64 = a + b + c + d + e + f + s.a as i64 + s.b as i64
extern func f_exhaust_fp(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, s: S16D2) -> f64 = a + b + c + d + e + f + g + s.a + s.b
extern func f_exhaust_fp8_s8f(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, h: f64, s: S8F) -> f64 = a + b + c + d + e + f + g + h + s.x as f64 + s.y as f64
extern func f_sret_exhaust(a: i64, b: i64, c: i64, d: i64, s: S16II) -> S24 = S24 { x: a + s.a, y: b + s.b, z: c + d }
extern func f_var_exhaust(a: i64, b: i64, c: i64, d: i64, e: i64, ...) -> i64

func main() -> i32:
    _ := f_scalars(1, 2, 3, 4, true, 5, 6)
    _ := f_u16(7)
    _ := f_bool(false)
    _ := f_s3(S3 { a: 1, b: 2, c: 3 })
    _ := f_s4f(S4F { x: 1.0 })
    _ := f_wrap(WrapS4F { inner: S4F { x: 2.0 } })
    _ := f_s8i(S8I { a: 1, b: 2 })
    _ := f_s8if(S8IF { a: 1, b: 2.0 })
    _ := f_s8f(S8F { x: 1.0, y: 2.0 })
    _ := f_s8d(S8D { x: 3.0 })
    _ := f_s16id(S16ID { a: 1, b: 2.0 })
    _ := f_s16fd(S16FD { a: 1.0, b: 2.0 })
    _ := f_s16df(S16DF { a: 1.0, b: 2.0 })
    _ := f_s16i8i4(S16I8I4 { a: 1, b: 2 })
    _ := f_s16i4i8(S16I4I8 { a: 1, b: 2 })
    _ := f_s16pi(S16PI { p: null, b: 2 })
    _ := f_s24(S24 { x: 1, y: 2, z: 3 })
    _ := f_s32d4(S32D4 { a: 1.0, b: 2.0, c: 3.0, d: 4.0 })
    p9 := f_s9p(S9Packed { tag: 9, val: 99 })
    _ := f_p9f(P9Float { tag: 1, val: 2.5 })
    _ := f_s8ifp(S8IFPacked { a: 3, b: 4.0 })
    u4 := f_u4(U4IF { i: 42 })
    _ := f_u8(U8ID { d: 1.5 })
    _ := f_u16u(U16ID { a: S16II { a: 1, b: 2 } })
    _ := f_u24(U24 { b: 9 })
    _ := f_u8f2(U8F2 { v: S8F { x: 1.0, y: 2.0 } })
    _ := f_exhaust_int(1, 2, 3, 4, 5, S16II { a: 6, b: 7 })
    _ := f_exhaust_int6_s8i(1, 2, 3, 4, 5, 6, S8I { a: 7, b: 8 })
    _ := f_exhaust_fp(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, S16D2 { a: 8.0, b: 9.0 })
    _ := f_exhaust_fp8_s8f(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, S8F { x: 9.0, y: 10.0 })
    _ := f_sret_exhaust(1, 2, 3, 4, S16II { a: 5, b: 6 })
    _ := f_var_exhaust(1, 2, 3, 4, 5, S16II { a: 6, b: 7 })
    p9.tag as i32 + u4.i + sizeof(S16ID) as i32 + alignof(S16ID) as i32
)";

    auto compileTarget = [&](const std::string &triple, std::string &irOut,
                             bool emitAsm = false) -> bool {
        Driver driver;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O0;
        opts.targetTriple = triple;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("multi_abi.stag", src, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors() || !res.module) {
            std::cerr << "Target " << triple << " failed:\n" << diags.renderToString(sm, false);
            return false;
        }
        irOut = res.textOutput;
        if (emitAsm) {
            // Also verify real LLVM backend machine code / assembly emission succeeds for this target!
            const std::string tmpAsm =
                (std::filesystem::temp_directory_path() / ("stag_abi_check_" + std::to_string(std::hash<std::string>{}(triple)) + ".s")).string();
            const bool okAsm =
                emitTargetFile(*res.module, triple, OptLevel::O2, OutputKind::AssemblyFile, tmpAsm, diags);
            std::error_code ec;
            std::filesystem::remove(tmpAsm, ec);
            if (!okAsm) {
                std::cerr << "Asm emission failed for " << triple << ":\n"
                          << diags.renderToString(sm, false);
                return false;
            }
        }
        return true;
    };

    // 1. System V AMD64 (Linux x86_64)
    {
        std::string ir;
        STAG_REQUIRE(compileTarget("x86_64-unknown-linux-gnu", ir, true));
        STAG_CHECK(ir.find("define signext i8 @f_scalars(i8 signext") != std::string::npos);
        STAG_CHECK(ir.find("define zeroext i16 @f_u16(i16 zeroext") != std::string::npos);
        STAG_CHECK(ir.find("define zeroext i1 @f_bool(i1 zeroext") != std::string::npos);
        STAG_CHECK(ir.find("define { float, double } @f_s16fd(float") != std::string::npos);
        STAG_CHECK(ir.find("define { double, float } @f_s16df(double") != std::string::npos);
        // Exact single-field eightbyte width & pointer coercion (matches Clang X86_64ABIInfo)
        STAG_CHECK(ir.find("define { i64, i32 } @f_s16i8i4(i64") != std::string::npos);
        STAG_CHECK(ir.find("define { i32, i64 } @f_s16i4i8(i32") != std::string::npos);
        STAG_CHECK(ir.find("define { ptr, i64 } @f_s16pi(ptr") != std::string::npos);
        // Misaligned packed S9Packed -> sret + byval align 8; naturally aligned S8IFPacked -> i64
        STAG_CHECK(ir.find("define void @f_s9p(ptr noalias sret(%S9Packed) align 1") != std::string::npos);
        STAG_CHECK(ir.find("byval(%S9Packed) align 8") != std::string::npos);
        STAG_CHECK(ir.find("define i64 @f_s8ifp(i64") != std::string::npos);
        // Unions merge eightbytes: U4IF->i32, U8ID->i64, U16ID->{i64,i64}, U24->sret+byval
        STAG_CHECK(ir.find("define i32 @f_u4(i32") != std::string::npos);
        STAG_CHECK(ir.find("define i64 @f_u8(i64") != std::string::npos);
        STAG_CHECK(ir.find("define { i64, i64 } @f_u16u(i64") != std::string::npos);
        STAG_CHECK(ir.find("byval(%U24) align 8") != std::string::npos);
        // Register exhaustion: 1-eightbyte INT stays coerced i64; 1-eightbyte SSE & 2-eightbyte demote to byval
        STAG_CHECK(ir.find("define i64 @f_exhaust_int(i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, ptr byval(%S16II) align 8") != std::string::npos);
        STAG_CHECK(ir.find("define i64 @f_exhaust_int6_s8i(i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %f, i64") != std::string::npos);
        STAG_CHECK(ir.find("define double @f_exhaust_fp(double %a, double %b, double %c, double %d, double %e, double %f, double %g, ptr byval(%S16D2) align 8") != std::string::npos);
        STAG_CHECK(ir.find("define double @f_exhaust_fp8_s8f(double %a, double %b, double %c, double %d, double %e, double %f, double %g, double %h, ptr byval(%S8F) align 8") != std::string::npos);
        STAG_CHECK(ir.find("define void @f_sret_exhaust(ptr noalias sret(%S24) align 8 %agg.result, i64 %a, i64 %b, i64 %c, i64 %d, ptr byval(%S16II) align 8") != std::string::npos);
        STAG_CHECK(ir.find("call i64 (i64, i64, i64, i64, i64, ...) @f_var_exhaust(i64 1, i64 2, i64 3, i64 4, i64 5, ptr byval(%S16II) align 8") != std::string::npos);
    }

    // 2. Windows x64
    {
        std::string ir;
        STAG_REQUIRE(compileTarget("x86_64-w64-windows-gnu", ir, true));
        STAG_CHECK(ir.find("define i8 @f_scalars(i8 %a, i8 %b, i16 %c, i16 %d, i1 zeroext %e, i32 %f, i32 %g)") != std::string::npos);
        STAG_CHECK(ir.find("define zeroext i1 @f_bool(i1 zeroext") != std::string::npos);
        STAG_CHECK(ir.find("define i32 @f_u4(i32") != std::string::npos);
        STAG_CHECK(ir.find("define i64 @f_u8(i64") != std::string::npos);
        STAG_CHECK(ir.find("define void @f_s9p(ptr noalias sret(%S9Packed) align 1") != std::string::npos);
        STAG_CHECK(ir.find("byval(") == std::string::npos);
    }

    // 3. AArch64 Linux vs Darwin (macOS) vs Windows
    {
        std::string irLinux;
        STAG_REQUIRE(compileTarget("aarch64-unknown-linux-gnu", irLinux, true));
        STAG_CHECK(irLinux.find("define i8 @f_scalars(i8 %a") != std::string::npos);
        STAG_CHECK(irLinux.find("define [4 x double] @f_s32d4([4 x double] alignstack(8)") != std::string::npos);
        STAG_CHECK(irLinux.find("define [2 x float] @f_u8f2([2 x float] alignstack(8)") != std::string::npos);
        STAG_CHECK(irLinux.find("define [2 x i64] @f_s9p([2 x i64]") != std::string::npos);

        std::string irDarwin;
        STAG_REQUIRE(compileTarget("aarch64-apple-darwin", irDarwin, true));
        STAG_CHECK(irDarwin.find("define signext i8 @f_scalars(i8 signext %a, i8 zeroext %b, i16 signext %c, i16 zeroext %d, i1 zeroext %e") != std::string::npos);
        STAG_CHECK(irDarwin.find("define [4 x double] @f_s32d4([4 x double] %v") != std::string::npos);

        std::string irWinArm;
        STAG_REQUIRE(compileTarget("aarch64-w64-windows-gnu", irWinArm, true));
        STAG_CHECK(irWinArm.find("define [4 x double] @f_s32d4([4 x double] %v") != std::string::npos);
    }

    // 4. RISC-V 64 LP64D
    {
        std::string ir;
        STAG_REQUIRE(compileTarget("riscv64-unknown-linux-gnu", ir, true));
        // RV64 sign-extends i8, i16, i32, AND u32!
        STAG_CHECK(ir.find("define signext i8 @f_scalars(i8 signext %a, i8 zeroext %b, i16 signext %c, i16 zeroext %d, i1 zeroext %e, i32 signext %f, i32 signext %g)") != std::string::npos);
        STAG_CHECK(ir.find("define { i32, float } @f_s8if(i32") != std::string::npos);
        STAG_CHECK(ir.find("define { float, float } @f_s8f(float") != std::string::npos);
        STAG_CHECK(ir.find("define { i64, double } @f_s16id(i64") != std::string::npos);
        STAG_CHECK(ir.find("define { float, double } @f_s16fd(float") != std::string::npos);
        // Packed {u8, f64} on RV64 uses packed hardware-FP return <{ i8, double }>
        STAG_CHECK(ir.find("define <{ i8, double }> @f_p9f(i8") != std::string::npos);
        // Unions use integer convention on RV64
        STAG_CHECK(ir.find("define i64 @f_u8(i64") != std::string::npos);
        STAG_CHECK(ir.find("define [2 x i64] @f_u16u([2 x i64]") != std::string::npos);
        // FPR exhaustion (7 doubles + S16D2) -> falls back to [2 x i64]
        STAG_CHECK(ir.find("define double @f_exhaust_fp(double %a, double %b, double %c, double %d, double %e, double %f, double %g, [2 x i64]") != std::string::npos);
        // >16B S32D4 -> sret + indirect ptr (no byval)
        STAG_CHECK(ir.find("define void @f_s32d4(ptr noalias sret(%S32D4) align 8") != std::string::npos);
    }

    // 5. x86-32 (Windows GNU vs Windows MSVC vs Linux SysV)
    {
        std::string irWinGnu;
        STAG_REQUIRE(compileTarget("i686-pc-windows-gnu", irWinGnu, true));
        STAG_CHECK(irWinGnu.find("define float @f_s4f(ptr byval(%S4F) align 4") != std::string::npos);
        STAG_CHECK(irWinGnu.find("define double @f_s8d(ptr byval(%S8D) align 4") != std::string::npos);
        STAG_CHECK(irWinGnu.find("define i64 @f_s8i(ptr byval(%S8I) align 4") != std::string::npos);
        STAG_CHECK(irWinGnu.find("define void @f_s16id(ptr noalias sret(%S16ID) align 8") != std::string::npos);

        std::string irWinMsvc;
        STAG_REQUIRE(compileTarget("i686-pc-windows-msvc", irWinMsvc, true));
        STAG_CHECK(irWinMsvc.find("define i32 @f_s4f(ptr byval(%S4F) align 4") != std::string::npos);
        STAG_CHECK(irWinMsvc.find("define i64 @f_s8d(ptr byval(%S8D) align 4") != std::string::npos);
        STAG_CHECK(irWinMsvc.find("load %S8D, ptr %v.ptr, align 4") != std::string::npos);

        std::string irLinux32;
        STAG_REQUIRE(compileTarget("i686-unknown-linux-gnu", irLinux32, true));
        STAG_CHECK(irLinux32.find("define void @f_s4f(ptr noalias sret(%S4F) align 4") != std::string::npos);
        STAG_CHECK(irLinux32.find("define void @f_s16id(ptr noalias sret(%S16ID) align 4") != std::string::npos);
    }

    // 6. ARM32 hard-float (armv7-unknown-linux-gnueabihf)
    {
        std::string ir;
        STAG_REQUIRE(compileTarget("armv7-unknown-linux-gnueabihf", ir, true));
        STAG_CHECK(ir.find("define i32 @f_s3([1 x i32]") != std::string::npos);
        STAG_CHECK(ir.find("define [4 x double] @f_s32d4([4 x double]") != std::string::npos);
        STAG_CHECK(ir.find("define void @f_s8i(ptr noalias sret(%S8I) align 4 %agg.result, [2 x i32]") != std::string::npos);
        STAG_CHECK(ir.find("define void @f_s16id(ptr noalias sret(%S16ID) align 8 %agg.result, [2 x i64]") != std::string::npos);
    }

    // 7. WebAssembly 32 (wasm32-unknown-unknown)
    {
        std::string ir;
        STAG_REQUIRE(compileTarget("wasm32-unknown-unknown", ir, true));
        STAG_CHECK(ir.find("define float @f_s4f(float") != std::string::npos);
        STAG_CHECK(ir.find("define float @f_wrap(float") != std::string::npos);
        STAG_CHECK(ir.find("define double @f_s8d(double") != std::string::npos);
        STAG_CHECK(ir.find("define void @f_s8i(ptr noalias sret(%S8I) align 4 %agg.result, ptr byval(%S8I) align 4") != std::string::npos);
        STAG_CHECK(ir.find("define void @f_u4(ptr noalias sret(%U4IF) align 4 %agg.result, ptr byval(%U4IF) align 4") != std::string::npos);
    }

    // 8. Explicit cross-ABI calling conventions (win64 on Linux, sysv64 on Windows, stdcall/fastcall on i686)
    {
        Driver driver;
        const std::string ccSrc64 = R"(
extern record S16ID:
    a: i64
    b: f64

extern "win64" func w_fn(v: S16ID) -> S16ID = v
extern "sysv64" func s_fn(v: S16ID) -> S16ID = v

func main() -> i32:
    a := w_fn(S16ID { a: 1, b: 2.0 })
    b := s_fn(a)
    b.a as i32
)";
        for (const std::string &t : {std::string("x86_64-w64-windows-gnu"),
                                     std::string("x86_64-unknown-linux-gnu")}) {
            CompileOptions opts;
            opts.emit = EmitKind::LlvmIr;
            opts.targetTriple = t;
            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            auto res = driver.compileBuffer("cc64.stag", ccSrc64, opts, ctx, sm, diags);
            STAG_REQUIRE(res.success);
            if (t == "x86_64-w64-windows-gnu") {
                STAG_CHECK(res.textOutput.find("define x86_64_sysvcc { i64, double } @s_fn(i64") != std::string::npos);
                STAG_CHECK(res.textOutput.find("define void @w_fn(ptr noalias sret(%S16ID) align 8") != std::string::npos);
            } else {
                STAG_CHECK(res.textOutput.find("define win64cc void @w_fn(ptr noalias sret(%S16ID) align 8") != std::string::npos);
                STAG_CHECK(res.textOutput.find("define { i64, double } @s_fn(i64") != std::string::npos);
            }
        }

        const std::string ccSrc32 = R"(
extern record S4:
    a: i32

extern record S8I:
    a: i32
    b: i32

extern "stdcall" func sc_add(a: i32, b: i32) -> i32 = a + b
extern "fastcall" func fc_add(a: i32, b: i32, c: i32) -> i32 = a + b + c
extern "fastcall" func fc_s4(x: S4, y: i32, z: i32) -> i32 = x.a + y + z
extern "fastcall" func fc_s8i(x: S8I, y: i32, z: i32) -> i32 = x.a + x.b + y + z

func main() -> i32 = sc_add(1, 2) + fc_add(3, 4, 5) + fc_s4(S4 { a: 6 }, 7, 8) + fc_s8i(S8I { a: 9, b: 10 }, 11, 12)
)";
        {
            CompileOptions optsGnu;
            optsGnu.emit = EmitKind::LlvmIr;
            optsGnu.targetTriple = "i686-pc-windows-gnu";
            llvm::LLVMContext ctxGnu;
            SourceManager smGnu;
            DiagnosticEngine diagsGnu;
            auto resGnu = driver.compileBuffer("cc32_gnu.stag", ccSrc32, optsGnu, ctxGnu, smGnu, diagsGnu);
            STAG_REQUIRE(resGnu.success);
            STAG_CHECK(resGnu.textOutput.find("define x86_stdcallcc i32 @sc_add(i32") != std::string::npos);
            STAG_CHECK(resGnu.textOutput.find("define x86_fastcallcc i32 @fc_add(i32 inreg %a, i32 inreg %b, i32 %c)") != std::string::npos);
            // GCC/MinGW fastcall: 4-byte struct consumes ECX (inreg pad), leaving EDX for `y`
            STAG_CHECK(resGnu.textOutput.find("define x86_fastcallcc i32 @fc_s4(i32 inreg %inreg.pad, ptr byval(%S4) align 4 %x.ptr, i32 inreg %y, i32 %z)") != std::string::npos);
            // GCC/MinGW fastcall: 8-byte struct consumes both ECX and EDX
            STAG_CHECK(resGnu.textOutput.find("define x86_fastcallcc i32 @fc_s8i(ptr byval(%S8I) align 4 %x.ptr, i32 %y, i32 %z)") != std::string::npos);
        }
        {
            CompileOptions optsMsvc;
            optsMsvc.emit = EmitKind::LlvmIr;
            optsMsvc.targetTriple = "i686-pc-windows-msvc";
            llvm::LLVMContext ctxMsvc;
            SourceManager smMsvc;
            DiagnosticEngine diagsMsvc;
            auto resMsvc = driver.compileBuffer("cc32_msvc.stag", ccSrc32, optsMsvc, ctxMsvc, smMsvc, diagsMsvc);
            STAG_REQUIRE(resMsvc.success);
            // MSVC fastcall: stack-passed structs do NOT consume ECX/EDX
            STAG_CHECK(resMsvc.textOutput.find("define x86_fastcallcc i32 @fc_s4(ptr byval(%S4) align 4 %x.ptr, i32 inreg %y, i32 inreg %z)") != std::string::npos);
            STAG_CHECK(resMsvc.textOutput.find("define x86_fastcallcc i32 @fc_s8i(ptr byval(%S8I) align 4 %x.ptr, i32 inreg %y, i32 inreg %z)") != std::string::npos);
        }
    }
}

STAG_TEST(codegen_phase7_generics_const_fn_and_static) {
    const std::string src = R"(
choice Option[T]:
    None
    Some(T)

attach[T] Option[T]:
    func map[U](in self, f: func(T) -> U) -> Option[U]:
        match *self:
            case Option.None: Option.None
            case Option.Some(v): Option.Some(f(v))

const func fib(n: i64) -> i64:
    if n <= 1:
        n
    else:
        fib(n - 1) + fib(n - 2)

func dbl(x: i64) -> i64 = x * 2

static MSG_OPT: Option[str] = Option.Some("stag")
static FN_TBL: [2]func(i64) -> i64 = [dbl, dbl]
static var ACC: i64 = fib(6)

func main() -> i32:
    arr: [fib(5)]i64 := [1; fib(5)]
    o: Option[i64] := Option.Some(arr[0] + ACC)
    mapped := o.map(dbl)
    s_len := match MSG_OPT:
        case Option.Some(s): s.len
        case Option.None: 0
    v := match mapped:
        case Option.Some(n): FN_TBL[0](n)
        case Option.None: 0
    (v + s_len) as i32
)";

    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p7.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        if (opt == OptLevel::O0) {
            STAG_CHECK(res.textOutput.find("__stag_static$MSG_OPT\" = internal constant") !=
                      std::string::npos);
            STAG_CHECK(res.textOutput.find("__stag_static$FN_TBL\" = internal constant") !=
                      std::string::npos);
            STAG_CHECK(res.textOutput.find("__stag_static$ACC\" = internal global i64 8") !=
                      std::string::npos);
            STAG_CHECK(res.textOutput.find("[5 x i64]") != std::string::npos);
        }
    }

    // Verify HIR dump prints Static, StaticMut, and ConstFn cleanly.
    {
        CompileOptions opts;
        opts.emit = EmitKind::Hir;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p7.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(res.textOutput.find("Static @MSG_OPT") != std::string::npos);
        STAG_CHECK(res.textOutput.find("StaticMut @ACC") != std::string::npos);
        STAG_CHECK(res.textOutput.find("ConstFn @fib") != std::string::npos);
    }
}

STAG_TEST(codegen_phase8_debug_info_and_runtime_checks) {
    const std::string src = R"(
record Node:
    val: i64
    next: *Node

choice Opt[T]:
    None
    Some(T)

trait Score:
    func score(in self) -> i64

attach i64 : Score:
    func score(in self) -> i64 = *self * 2

func eval[T: Score](x: T, a: [4]i64, idx: i64, d: i64) -> i64:
    s := a[0..idx]
    v := s[0] / d
    x.score() + v

func main() -> i32:
    n := Node { val: 7, next: null }
    o: Opt[i64] := Opt.Some(n.val)
    k := match o:
        case Opt.Some(v): v
        case Opt.None: 0
    arr: [4]i64 := [10, 20, 30, 40]
    eval(k, arr, 2, 2) as i32
)";

    Driver driver;

    // 1. DWARF (-g) on MinGW/Linux & CodeView (-g) on MSVC, verified at -O0 and -O2 + real object emission.
    for (const std::string &triple : {std::string("x86_64-w64-windows-gnu"),
                                      std::string("x86_64-unknown-linux-gnu"),
                                      std::string("x86_64-pc-windows-msvc")}) {
        for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
            CompileOptions opts;
            opts.emit = EmitKind::LlvmIr;
            opts.optLevel = opt;
            opts.targetTriple = triple;
            opts.debugInfo = true;
            llvm::LLVMContext ctx;
            SourceManager sm;
            DiagnosticEngine diags;
            auto res = driver.compileBuffer("dbg_p8.stag", src, opts, ctx, sm, diags);
            STAG_REQUIRE(res.success);
            STAG_CHECK(!diags.hasErrors());
            STAG_CHECK(res.textOutput.find("!DICompileUnit(") != std::string::npos);
            STAG_CHECK(res.textOutput.find("!DISubprogram(") != std::string::npos);
            if (triple == "x86_64-pc-windows-msvc") {
                STAG_CHECK(res.textOutput.find("\"CodeView\"") != std::string::npos);
            } else {
                STAG_CHECK(res.textOutput.find("\"Dwarf Version\"") != std::string::npos);
            }
            if (opt == OptLevel::O0) {
                STAG_CHECK(res.textOutput.find("!DILocalVariable(") != std::string::npos);
                STAG_CHECK(res.textOutput.find("!DILexicalBlock(") != std::string::npos);
            }
            if (opt == OptLevel::O0 && triple == "x86_64-w64-windows-gnu") {
                const auto objPath =
                    (std::filesystem::temp_directory_path() / "stag_p8_dbg.o").string();
                STAG_CHECK(emitTargetFile(*res.module, triple, opt, OutputKind::ObjectFile, objPath,
                                         diags));
                std::error_code ec;
                std::filesystem::remove(objPath, ec);
            }
        }
    }

    // 2. Runtime safety checks ON by default vs OFF under --unchecked.
    {
        CompileOptions checkedOpts;
        checkedOpts.emit = EmitKind::LlvmIr;
        checkedOpts.optLevel = OptLevel::O0;
        checkedOpts.runtimeChecks = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("chk.stag", src, checkedOpts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(res.textOutput.find("llvm.trap") != std::string::npos);
        STAG_CHECK(res.textOutput.find("llvm.sadd.with.overflow") != std::string::npos);
        STAG_CHECK(res.textOutput.find("slice.range.trap") != std::string::npos);
        STAG_CHECK(res.textOutput.find("slice.bounds.trap") != std::string::npos);
        STAG_CHECK(res.textOutput.find("div.check.trap") != std::string::npos);
    }
    {
        CompileOptions uncheckedOpts;
        uncheckedOpts.emit = EmitKind::LlvmIr;
        uncheckedOpts.optLevel = OptLevel::O0;
        uncheckedOpts.runtimeChecks = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("unchk.stag", src, uncheckedOpts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(res.textOutput.find("llvm.trap") == std::string::npos);
        STAG_CHECK(res.textOutput.find("with.overflow") == std::string::npos);
    }
}

STAG_TEST(codegen_phase9_drop_glue_for_and_closures) {
    const std::string src = R"(
static var LOG: i64 = 0

record Res:
    id: i64

attach Res : Drop:
    func drop(mut self):
        LOG += self.id

record Wrap:
    a: Res
    b: Res

func apply[F](xs: []i64, f: F):
    for x in xs:
        f(x)

func main() -> i32:
    w := Wrap { a: Res { id: 1 }, b: Res { id: 2 } }
    arr := [10, 20, 12]
    var sum = 0
    apply(arr[..], func(v: i64) = sum += v)
    cb: extern func(i32) -> i32 := func(n) = n + 1
    _ := cb(w.a.id as i32)
    sum as i32
)";

    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.debugInfo = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p9_cg.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        STAG_CHECK(res.textOutput.find(std::string("\"stagc ") + STAG_VERSION_STRING + "\"") != std::string::npos);
        if (opt == OptLevel::O0) {
            STAG_CHECK(res.textOutput.find("__stag_drop_glue_") != std::string::npos);
            STAG_CHECK(res.textOutput.find("__stag_closure_call_") != std::string::npos);
        }
    }
}

STAG_TEST(codegen_phase10_ops_try_ptr_math_and_intrinsics) {
    const std::string src = R"(
choice Option[T]:
    None
    Some(T)

record Vec2:
    x: i64
    y: i64

attach Vec2 : Add:
    type Output = Vec2

    func add(in self, rhs: Self) -> Self.Output = Vec2 { x: self.x + rhs.x, y: self.y + rhs.y }

attach Vec2 : Eq:
    func eq(in self, other: *Self) -> bool = self.x == other.x && self.y == other.y

func try_add(a: Option[Vec2], b: Option[Vec2]) -> Option[Vec2]:
    v1 := a?
    v2 := b?
    Option.Some(v1 + v2)

func mem_ops(dst: *mut i64, src: *i64, buf: *mut u8) -> []i64:
    p2 := dst.add(1)
    ptr_write(p2, ptr_read(src))
    mem_copy(dst, src, 1)
    mem_move(dst, src, 1)
    mem_set(buf, 0u8, 4)
    s: []mut i64 := slice_from_raw(dst, 2)
    s

func main() -> i32:
    var a = [1, 2]
    var b = [0u8; 4]
    sl := mem_ops(&mut a[0], &a[1], &mut b[0])
    r := try_add(Option.Some(Vec2 { x: 10, y: 20 }), Option.Some(Vec2 { x: 30, y: 2 }))
    match r:
        case Option.Some(v): (v.x + sl.len) as i32
        case Option.None: 0i32
)";

    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.debugInfo = true;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p10_cg.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        if (opt == OptLevel::O0) {
            STAG_CHECK(res.textOutput.find("getelementptr") != std::string::npos);
            STAG_CHECK(res.textOutput.find("llvm.memcpy") != std::string::npos);
            STAG_CHECK(res.textOutput.find("llvm.memmove") != std::string::npos);
            STAG_CHECK(res.textOutput.find("llvm.memset") != std::string::npos);
        }
    }
}

STAG_TEST(codegen_phase14_zone_llvm23_attrs_drop_elision_and_parallel_loop) {
    const std::string src = R"STAG(
record Guard:
    id: i64

attach Guard : Drop:
    func drop(mut self):
        pass

func pure_mul(a: i64, b: i64) -> i64 = a * b

func add_into(dst: *mut i64, a: *i64, b: *i64):
    *dst = *a + *b

func par_scale(dst: []mut i64, src: []i64):
    for i in 0..dst.len:
        dst[i] = src[i] * 2

func main() -> i32:
    g := Guard { id: 1 }
    var x: i64 = 10
    y: i64 := 20
    var out: i64 = 0
    add_into(&mut out, &x, &y)
    var a: [4]i64 = [1, 2, 3, 4]
    var b: [4]i64 = [0; 4]
    par_scale(b[..], a[..])
    zval := zone scratch:
        p := scratch.new(pure_mul(g.id, 42))
        *p
    (out + b[0] + zval) as i32
)STAG";
    Driver driver;
    CompileOptions opts;
    opts.emit = EmitKind::LlvmIr;
    opts.optLevel = OptLevel::O0;
    opts.enableEmbeddedKit = false;
    opts.debugInfo = true;
    llvm::LLVMContext ctx;
    SourceManager sm;
    DiagnosticEngine diags;
    auto res = driver.compileBuffer("p14_cg.stag", src, opts, ctx, sm, diags);
    STAG_REQUIRE(res.success);
    STAG_CHECK(!diags.hasErrors());
    const std::string &ir = res.textOutput;
    // 1. DWARF producer updated to stagc 0.1.0
    STAG_CHECK(ir.find(std::string("\"stagc ") + STAG_VERSION_STRING + "\"") != std::string::npos);
    // 2. Proven LLVM 23 attributes: noalias, readonly, writeonly, captures(none), memory(...)
    STAG_CHECK(ir.find("noalias") != std::string::npos);
    STAG_CHECK(ir.find("writeonly") != std::string::npos);
    STAG_CHECK(ir.find("readonly") != std::string::npos);
    STAG_CHECK(ir.find("captures(none)") != std::string::npos ||
              ir.find("nocapture") != std::string::npos);
    STAG_CHECK(ir.find("memory(none)") != std::string::npos);
    STAG_CHECK(ir.find("memory(argmem: readwrite)") != std::string::npos);
    // 3. Static drop-flag elision: `g` is AlwaysLive -> no `g.dropflag` alloca!
    STAG_CHECK(ir.find("g.dropflag") == std::string::npos);
    // 4. Bernstein-proved Independent loop -> LLVM parallel_accesses metadata!
    STAG_CHECK(ir.find("llvm.loop.parallel_accesses") != std::string::npos);
    STAG_CHECK(ir.find("llvm.access.group") != std::string::npos);
    // 5. Lexical zone inline-slab IR
    STAG_CHECK(ir.find("%stag.zone = type") != std::string::npos);
    STAG_CHECK(ir.find("@__stag_zone_alloc") != std::string::npos);
    STAG_CHECK(ir.find("@__stag_zone_destroy") != std::string::npos);

    // Also verify -O2 passes LLVM verifyModule cleanly
    opts.optLevel = OptLevel::O2;
    llvm::LLVMContext ctx2;
    SourceManager sm2;
    DiagnosticEngine diags2;
    auto res2 = driver.compileBuffer("p14_cg.stag", src, opts, ctx2, sm2, diags2);
    STAG_CHECK(res2.success);
    STAG_CHECK(!diags2.hasErrors());
}

STAG_TEST(codegen_phase15_auto_parallel_outlining_and_cost_model) {
    const std::string src = R"STAG(
func heavy_map(dst: []mut i64, src: []i64):
    for i in 0..dst.len:
        dst[i] = src[i] * 3 + i

func sum_reduce(s: []i64) -> i64:
    var total: i64 = 0
    var xacc: i64 = 0
    for i in 0..s.len:
        total += s[i]
        xacc ^= s[i]
    total ^ xacc

func tiny_const(dst: []mut i64):
    for i in 0..8:
        dst[i] = i + 1

func seq_prefix(s: []mut i64):
    for i in 1..s.len:
        s[i] = s[i] + s[i - 1]

func seq_float(n: i64) -> f64:
    var acc: f64 = 0.0
    for i in 0..n:
        acc += (i as f64) * 0.5
    acc

func main() -> i32:
    var a: [16]i64 = [1; 16]
    var b: [16]i64 = [0; 16]
    heavy_map(b[..], a[..])
    tiny_const(b[..])
    r := sum_reduce(b[..])
    seq_prefix(b[..])
    _f := seq_float(16)
    r as i32
)STAG";

    Driver driver;
    auto compileIr = [&](hir::ParMode mode, int32_t threads, OptLevel opt, bool dbg) -> std::string {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.debugInfo = dbg;
        opts.enableEmbeddedKit = false;
        opts.parMode = mode;
        opts.parThreads = threads;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p15_cg.stag", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
        return res.textOutput;
    };

    // 1. ParMode::Off -> NEVER outlines or references __stag_par_for
    {
        const std::string ir = compileIr(hir::ParMode::Off, 0, OptLevel::O0, true);
        STAG_CHECK(ir.find("__stag_par_for") == std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_") == std::string::npos);
    }

    // 2. ParMode::Auto -> outlines dynamic heavy_map & sum_reduce, skips tiny_const (8 < break-even),
    //    and NEVER outlines seq_prefix or seq_float!
    {
        const std::string ir = compileIr(hir::ParMode::Auto, 4, OptLevel::O0, true);
        STAG_CHECK(ir.find("declare i32 @__stag_par_for(") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_heavy_map_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_sum_reduce_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_tiny_const_") == std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_seq_prefix_") == std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_seq_float_") == std::string::npos);
        // -O2 + debug info also passes LLVM & DWARF verification cleanly!
        const std::string irO2 = compileIr(hir::ParMode::Auto, 4, OptLevel::O2, true);
        STAG_CHECK(irO2.find("__stag_par_for") != std::string::npos);
    }

    // 3. ParMode::Force -> outlines tiny_const too, while STILL refusing seq_prefix & seq_float!
    {
        const std::string ir = compileIr(hir::ParMode::Force, 2, OptLevel::O0, false);
        STAG_CHECK(ir.find("__stag_par_worker_heavy_map_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_sum_reduce_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_tiny_const_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_seq_prefix_") == std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_seq_float_") == std::string::npos);
    }

    // 4. ParMode::Autotune -> outlines and passes mode=3 to __stag_par_for
    {
        const std::string ir = compileIr(hir::ParMode::Autotune, 0, OptLevel::O0, true);
        STAG_CHECK(ir.find("__stag_par_worker_heavy_map_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_sum_reduce_") != std::string::npos);
        STAG_CHECK(ir.find(", i32 3,") != std::string::npos);
    }
}

STAG_TEST(codegen_phase16_guided_strides_minmax_aos_and_traps) {
    const std::string src = R"STAG(
record Particle:
    x: i64
    vx: i64

func guided_primes(n: i64) -> i64:
    var count: i64 = 0
    for i in 2..n:
        var ok = true
        var d: i64 = 2
        while d * d <= i:
            if i % d == 0:
                ok = false
                break
            d += 1
        if ok:
            count += 1
    count

func stride3_minmax(src: []i64, dst: []mut i64) -> i64:
    var lo: i32 = 100000i32
    var hi: u32 = 0u32
    var i: i64 = 0
    while i < dst.len:
        v := src[i]
        dst[i] = v * 2
        v32 := v as i32
        if v32 < lo:
            lo = v32
        u32v := (v & 65535) as u32
        hi = if u32v > hi then u32v else hi
        i += 3
    (lo as i64) + (hi as i64)

func trap_outer_field(n: i64) -> i64:
    var p = Particle { x: 0, vx: 1 }
    for i in 0..n:
        p.x = i
    p.x

func main() -> i32:
    var a: [16]i64 = [1; 16]
    var b: [16]i64 = [0; 16]
    _p := guided_primes(50)
    _m := stride3_minmax(a[..], b[..])
    _t := trap_outer_field(16)
    0i32
)STAG";

    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.debugInfo = true;
        opts.enableEmbeddedKit = false;
        opts.parMode = hir::ParMode::Auto;
        opts.parThreads = 4;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p16_cg.stag", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
        const std::string &ir = res.textOutput;
        STAG_CHECK(ir.find(std::string("\"stagc ") + STAG_VERSION_STRING + "\"") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_guided_primes_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_stride3_minmax_") != std::string::npos);
        // Soundness: trap_outer_field MUST NEVER be outlined!
        STAG_CHECK(ir.find("__stag_par_worker_trap_outer_field_") == std::string::npos);
        if (opt == OptLevel::O0) {
            // Guided chunk resume branch & min/max fold blocks present
            STAG_CHECK(ir.find("par.red.resume") != std::string::npos);
            STAG_CHECK(ir.find("par.stride.n") != std::string::npos);
            STAG_CHECK(ir.find("par.fold.min") != std::string::npos);
            STAG_CHECK(ir.find("par.fold.max") != std::string::npos);
        }
    }
}

STAG_TEST(codegen_phase17_tuples_drop_and_borrowed_zone_param) {
    const std::string src = R"STAG(
record Tracked:
    id: i64

attach Tracked : Drop:
    func drop(mut self):
        pass

choice Opt[T]:
    None
    Some(T)

func fill_in_zone(in z: zone, n: i64) -> []mut i64:
    buf := z.alloc[i64](n)
    var i: i64 = 0
    while i < n:
        buf[i] = i
        i += 1
    buf

func make_pair(a: i64, b: i64 = 7) -> (Tracked, i64) = (Tracked { id: a }, b)

func main() -> i32:
    (t, v) := make_pair(b=10, a=3)
    o := Opt.Some(v)
    po := &o
    x := match po:
        case Opt.Some(*n): n
        case Opt.None: 0
    zRes := zone scratch:
        xs := fill_in_zone(scratch, 4)
        xs[3]
    (t.id + x + zRes) as i32
)STAG";
    Driver driver;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.debugInfo = true;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = driver.compileBuffer("p17_cg.stag", src, opts, ctx, sm, diags);
        STAG_CHECK(res.success);
        STAG_CHECK(!diags.hasErrors());
        const std::string &ir = res.textOutput;
        STAG_CHECK(ir.find(std::string("\"stagc ") + STAG_VERSION_STRING + "\"") != std::string::npos);
        // Borrowed `zone` parameter lowers to LLVM `ptr` directly (no 4KB stack zone copy in callee).
        STAG_CHECK(ir.find("define { ptr, i64 } @fill_in_zone(ptr") != std::string::npos);
        // Tuple return type lowers to anonymous LLVM struct `{ %Tracked, i64 }`.
        STAG_CHECK(ir.find("make_pair") != std::string::npos);
    }
}

STAG_TEST(codegen_phase18_countdown_typed_iv_bool_sub_red_and_collapse2d) {
    const std::string src = R"STAG(
func countdown_i32(dst: []mut i64, n: i32) -> i64:
    var found: bool = false
    var net: i64 = 500
    var i: i32 = n - 1i32
    while i >= 0i32:
        dst[i as i64] = (i as i64) * 3
        if i == 7i32:
            found = true
        net -= i as i64
        i -= 1i32
    net + (if found then 1 else 0)

func collapse_grid(g: []mut i64) -> i64:
    var total: i64 = 0
    for i in 0..4:
        for j in 0..256:
            g[i * 256 + j] = i * 1000 + j
            total += i + j
    total

func trap_transpose(a: *mut [8][8]i64):
    for i in 0..8:
        for j in 0..8:
            a[j][i] = a[i][j]

func main() -> i32:
    var d: [16]i64 = [0; 16]
    var g: [1024]i64 = [0; 1024]
    var m: [8][8]i64 = [[0; 8]; 8]
    _a := countdown_i32(d[..], 16i32)
    _b := collapse_grid(g[..])
    trap_transpose(&mut m)
    0i32
)STAG";
    Driver drv;
    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.debugInfo = true;
        opts.enableEmbeddedKit = false;
        opts.parMode = hir::ParMode::Force;
        opts.parThreads = 4;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("p18_cg.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        const std::string &ir = res.textOutput;
        STAG_CHECK(ir.find(std::string("\"stagc ") + STAG_VERSION_STRING + "\"") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_countdown_i32_") != std::string::npos);
        STAG_CHECK(ir.find("__stag_par_worker_collapse_grid_") != std::string::npos);
        // Soundness: in-place transpose MUST NEVER outline!
        STAG_CHECK(ir.find("__stag_par_worker_trap_transpose_") == std::string::npos);
        if (opt == OptLevel::O0) {
            STAG_CHECK(ir.find("par.2d.prep") != std::string::npos);
            STAG_CHECK(ir.find("par.2d.wrap") != std::string::npos);
            STAG_CHECK(ir.find("[1024 x i64], align 128") != std::string::npos);
        }
    }
}

STAG_TEST(codegen_native_cpu_vectorization_math_sqrt_and_hints) {
    const std::string src = R"STAG(
use kit.math

@inline
func add_scaled(a: f64, b: f64) -> f64 = a + b * 2.0

@noinline
@cold
func cold_path(x: i64) -> i64 = x + 1

@hot
func vec_sqrt_kernel(dst: []mut f64, src: []f64, n: i64):
    for i in 0..n:
        dst[i] = math.sqrt(add_scaled(src[i], 1.0))

func guarded_stencil(dst: []mut f64, src: []mut f64):
    for i in 1..dst.len - 1:
        dst[i] = 0.5 * (src[i - 1] + src[i + 1])

func hint_branch_and_loop(xs: []mut i64, flag: bool) -> i64:
    @unlikely
    if flag:
        return cold_path(10)
    var s: i64 = 0
    @novectorize
    @unroll(4)
    for i in 0..xs.len:
        s += xs[i]
    s

func call_dyn_stencil(buf: []mut f64, lo: i64, hi: i64):
    s1 := buf[lo..buf.len]
    s2 := buf[0..hi]
    guarded_stencil(s1, s2)

func main() -> i32:
    var a: [64]f64 = [4.0; 64]
    var b: [64]f64 = [4.0; 64]
    var xi: [16]i64 = [1; 16]
    vec_sqrt_kernel(a[..], b[..], 64)
    guarded_stencil(a[..], b[..])
    call_dyn_stencil(a[..], 1, 63)
    _r := hint_branch_and_loop(xi[..], false)
    0i32
)STAG";

    // 1. O0 IR: verify hints, LLVM math intrinsic, and runtime alias guard blocks
    {
        Driver drv;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O0;
        opts.parMode = hir::ParMode::Force;
        opts.targetCpu = "native";
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("cg_native_hints.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        const std::string &ir = res.textOutput;
        STAG_CHECK(ir.find("\"target-cpu\"") != std::string::npos);
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
        STAG_CHECK(ir.find("\"target-features\"") != std::string::npos);
#endif
        // Also verify explicit --features propagates "target-features" on every host architecture.
        {
            CompileOptions featOpts = opts;
#if defined(__aarch64__) || defined(_M_ARM64)
            featOpts.targetFeatures = "+neon";
#else
            featOpts.targetFeatures = "+sse2";
#endif
            llvm::LLVMContext fctx;
            SourceManager fsm;
            DiagnosticEngine fdiags;
            auto fres = drv.compileBuffer("cg_native_feats.stag", src, featOpts, fctx, fsm, fdiags);
            STAG_REQUIRE(fres.success);
            STAG_CHECK(fres.textOutput.find("\"target-features\"") != std::string::npos);
        }
        STAG_CHECK(ir.find("alwaysinline") != std::string::npos);
        STAG_CHECK(ir.find("noinline") != std::string::npos);
        STAG_CHECK(ir.find("cold") != std::string::npos);
        STAG_CHECK(ir.find("hot") != std::string::npos);
        STAG_CHECK(ir.find("branch_weights") != std::string::npos);
        STAG_CHECK(ir.find("llvm.loop.unroll.count") != std::string::npos);
        STAG_CHECK(ir.find("llvm.loop.vectorize.enable") != std::string::npos);
        STAG_CHECK(ir.find("llvm.sqrt.f64") != std::string::npos);
        STAG_CHECK(ir.find("par.alias.ok") != std::string::npos);
        STAG_CHECK(ir.find("par.alias.seq") != std::string::npos);
    }

    // 2. O3 --cpu=native --unchecked: verify LLVM vectorizes sqrt kernel into SIMD vector ops!
    {
        Driver drv;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O3;
        opts.runtimeChecks = false;
        opts.parMode = hir::ParMode::Off;
        opts.targetCpu = "native";
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("cg_native_vec.stag", src, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        const std::string &ir = res.textOutput;
        // Under -O3 --cpu=native --unchecked, LLVM LoopVectorize emits SIMD vector sqrt
        // (fixed <2/4/8 x double> on SSE/AVX/NEON or scalable <vscale x 2/4 x double> on SVE).
        const bool vectorizedSqrt = (ir.find("llvm.sqrt.v2f64") != std::string::npos) ||
                                    (ir.find("llvm.sqrt.v4f64") != std::string::npos) ||
                                    (ir.find("llvm.sqrt.v8f64") != std::string::npos) ||
                                    (ir.find("llvm.sqrt.nxv2f64") != std::string::npos) ||
                                    (ir.find("llvm.sqrt.nxv4f64") != std::string::npos);
        STAG_CHECK(vectorizedSqrt);
    }

    // 3. O3 --cpu=native --unchecked --par=force: verify parallel workers promote captured slices
    //    into SSA registers and auto-vectorize inner matmul & jacobi loops!
    {
        const std::string parSrc = R"STAG(
func matmul_ikj(c: []mut f64, a: []f64, b: []f64, n: i64):
    for i in 0..n:
        for k in 0..n:
            aik := a[i * n + k]
            for j in 0..n:
                c[i * n + j] += aik * b[k * n + j]

func jacobi_2d(dst: []mut f64, src: []f64, h: i64, w: i64):
    for i in 1..h - 1:
        for j in 1..w - 1:
            dst[i * w + j] = 0.25 * (src[(i - 1) * w + j] + src[(i + 1) * w + j] + src[i * w + j - 1] + src[i * w + j + 1])

func main() -> i32:
    var a: [16]f64 = [1.0; 16]
    var b: [16]f64 = [2.0; 16]
    var c: [16]f64 = [0.0; 16]
    matmul_ikj(c[..], a[..], b[..], 4)
    jacobi_2d(c[..], a[..], 4, 4)
    0i32
)STAG";
        Driver drv;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O3;
        opts.runtimeChecks = false;
        opts.parMode = hir::ParMode::Force;
        opts.targetCpu = "native";
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("cg_par_worker_simd.stag", parSrc, opts, ctx, sm, diags);
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        const std::string &ir = res.textOutput;

        auto extractFn = [&](const std::string &prefix) -> std::string {
            const size_t pos = ir.find("define internal void @" + prefix);
            if (pos == std::string::npos) return "";
            const size_t end = ir.find("\n}\n", pos);
            return ir.substr(pos, end == std::string::npos ? std::string::npos : (end - pos + 3));
        };
        const std::string mmIr = extractFn("__stag_par_worker_matmul_ikj_");
        const std::string jcIr = extractFn("__stag_par_worker_jacobi_2d_");
        STAG_CHECK(!mmIr.empty());
        STAG_CHECK(!jcIr.empty());
        auto hasVectorDouble = [](const std::string &fnIr) {
            return fnIr.find("<2 x double>") != std::string::npos ||
                   fnIr.find("<4 x double>") != std::string::npos ||
                   fnIr.find("<8 x double>") != std::string::npos ||
                   fnIr.find("<vscale x 2 x double>") != std::string::npos ||
                   fnIr.find("<vscale x 4 x double>") != std::string::npos ||
                   fnIr.find("<vscale x 8 x double>") != std::string::npos;
        };
        STAG_CHECK(hasVectorDouble(mmIr));
        STAG_CHECK(hasVectorDouble(jcIr));
    }
}

STAG_TEST(build_cache_sha256_nist_vectors) {
    STAG_CHECK_EQ(Sha256::hashString(""),
                  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    STAG_CHECK_EQ(Sha256::hashString("abc"),
                  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    Sha256 h1;
    h1.updateField("a", "bc");
    Sha256 h2;
    h2.updateField("ab", "c");
    STAG_CHECK(h1.finalHex() != h2.finalHex());
}

STAG_TEST(codegen_large_aggregate_sret_and_indirect_params) {
    const std::string src = R"STAG(
record Big:
    tag: i64
    regs: [1024]i64

func make_big(t: i64) -> Big:
    Big { tag: t, regs: [0; 1024] }

func read_big(b: Big) -> i64 = b.tag + b.regs[1023]

func main() -> i32:
    var b = make_big(42)
    b.regs[1023] = 7
    read_big(b) as i32
)STAG";

    std::string ir;
    STAG_REQUIRE(compileAndVerify(src, OptLevel::O0, &ir));
    STAG_CHECK(ir.find("sret(%Big)") != std::string::npos);
    STAG_CHECK(ir.find("llvm.memset") != std::string::npos);
    STAG_CHECK(ir.find("llvm.memcpy") != std::string::npos);
    // Soundness: an sret function writes to argument memory and must never be marked memory(none).
    const size_t mkPos = ir.find("@make_big(");
    STAG_REQUIRE(mkPos != std::string::npos);
    const size_t mkLineEnd = ir.find('\n', mkPos);
    const std::string mkDecl = ir.substr(mkPos, mkLineEnd - mkPos);
    STAG_CHECK(mkDecl.find("memory(none)") == std::string::npos);
    STAG_CHECK(compileAndVerify(src, OptLevel::O3));
}

STAG_TEST(codegen_lowlevel_gate_and_static_safety_invariants) {
    auto compileExpectDiag = [](const std::string &src, bool allowLowLevel,
                                const std::string &expectedCode) -> bool {
        Driver drv;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O0;
        opts.allowUnsafeLowLevel = allowLowLevel;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<ll_gate>", src, opts, ctx, sm, diags);
        if (res.success || !diags.hasErrors()) {
            std::cerr << "Expected failure with " << expectedCode << " but compilation succeeded.\n";
            return false;
        }
        for (const auto &d : diags.diagnostics()) {
            if (d.code == expectedCode) return true;
        }
        std::cerr << "Expected diagnostic " << expectedCode << ", got:\n"
                  << diags.renderToString(sm, false);
        return false;
    };

    const std::vector<std::string> gatedSnippets = {
        "func main() -> i32:\n    var v: vec[4]f32 = simd_splat[vec[4]f32](1.0f32)\n    v[0] as i32\n",
        "func main() -> i32:\n    dispatch 0 in [@a]:\n        @a:\n            break 0i32\n",
        "func f(@noalias p: *mut i64):\n    *p = 1\nfunc main() -> i32 = 0i32\n",
        "func f(n: i64) -> i64:\n    if n <= 0:\n        return 0\n    @musttail return f(n - 1)\nfunc main() -> i32 = 0i32\n",
        "func main() -> i32:\n    x: u32 := 16u32\n    bit_clz(x) as i32\n",
        "func main() -> i32:\n    x: f32 := 1.0f32\n    bit_cast[u32](x) as i32\n",
        "func main() -> i32:\n    var x: i64 = 1\n    ptr_read_unaligned(&x) as i32\n",
        "func main() -> i32:\n    var x: i64 = 1\n    prefetch_read(&x, 3)\n    0i32\n",
        "func main() -> i32:\n    assume(true)\n    0i32\n",
        "func main() -> i32:\n    select_branchless(true, 1i32, 2i32)\n",
        "func main() -> i32:\n    ct_select(true, 1i32, 2i32)\n",
        "func main() -> i32:\n    black_box(42i32)\n",
        "func main() -> i32:\n    var buf: [8]u8 = [1u8; 8]\n    mem_zero_secure(&mut buf[0], 8)\n    0i32\n",
        "func main() -> i32:\n    var x: i64 = 0\n    atomic_load(&x) as i32\n",
        "func main() -> i32:\n    var x: u64 = 5u64\n    r := asm { \"add $0, $1\" } inout(\"+r\"(x)) in(\"r\"(1u64))\n    r as i32\n",
        "func main() -> i32:\n    r := asm pure { \"mov $0, $1\" } out(\"=r\": u64) in(\"r\"(1u64))\n    r as i32\n",
    };
    for (const auto &snip : gatedSnippets) {
        STAG_CHECK(compileExpectDiag(snip, false, "E7001"));
    }

    STAG_CHECK(compileExpectDiag("func f(@noalias x: i64) -> i64 = x\nfunc main() -> i32 = 0i32\n",
                                 true, "E7002"));
    STAG_CHECK(compileExpectDiag(R"STAG(
func saxpy(@noalias dst: *mut i64, @noalias src: *i64):
    *dst = *dst + *src
func main() -> i32:
    var x: i64 = 1
    saxpy(&mut x, &x)
    0i32
)STAG",
                                 true, "E7003"));
    STAG_CHECK(compileExpectDiag(R"STAG(
func g(a: i64, b: i64) -> i64 = a + b
func f(a: i64) -> i64:
    @musttail return g(a, 1)
func main() -> i32 = 0i32
)STAG",
                                 true, "E7004"));
    STAG_CHECK(compileExpectDiag(R"STAG(
func f(n: i64) -> i64:
    var k: i64 = 0
    defer: k += 1
    if n <= 0:
        return k
    @musttail return f(n - 1)
func main() -> i32 = 0i32
)STAG",
                                 true, "E7004"));
    STAG_CHECK(compileExpectDiag(R"STAG(
record Guard:
    v: i64
attach Guard : Drop:
    func drop(mut self):
        _ := self.v
func f(n: i64) -> i64:
    g := Guard { v: n }
    if n <= 0:
        return g.v
    @musttail return f(n - 1)
func main() -> i32 = 0i32
)STAG",
                                 true, "E7004"));
    STAG_CHECK(compileExpectDiag("func main() -> i32:\n    bit_cast[u64](1.0f32) as i32\n", true,
                                 "E7005"));
    STAG_CHECK(compileExpectDiag(
        "func main() -> i32:\n    var v: vec[3]f32 = simd_splat[vec[3]f32](1.0f32)\n    0i32\n",
        true, "E7005"));
    STAG_CHECK(compileExpectDiag(
        "func main() -> i32:\n    var x: i64 = 0\n    prefetch_read(&x, 9)\n    0i32\n", true,
        "E7005"));
    STAG_CHECK(compileExpectDiag(
        "func main() -> i32:\n    var x: i64 = 0\n    _ := assume_aligned(&x, 3)\n    0i32\n",
        true, "E7005"));
    STAG_CHECK(compileExpectDiag(R"STAG(
func main() -> i32:
    dispatch 0 in [@a, @b]:
        @a:
            break 0i32
)STAG",
                                 true, "E7006"));
}

STAG_TEST(codegen_lowlevel_llvm_ir_lowering) {
    const std::string src = R"STAG(
func kernel_noalias(@noalias dst: *mut f32, @noalias src: *f32):
    p := assume_aligned(src, 16)
    prefetch_read(p, 3)
    a := simd_load[vec[4]f32](p)
    b := simd_splat[vec[4]f32](2.0f32)
    c := simd_fma(a, b, a)
    simd_store_nontemporal(dst, c)

func tail_loop(n: i64, acc: i64) -> i64:
    if unlikely(n <= 0):
        return acc
    @musttail return tail_loop(n - 1, acc + n)

func vm_ir(op: i64) -> i64:
    var x: i64 = op
    dispatch x in [@done, @step]:
        @done:
            break x
        @step:
            x = x - 1
            jump x

func lowlevel_ir(p: *mut i64, buf: *mut u8, idx: vec[4]i32, base: *mut i32) -> i64:
    assume(*p >= 0)
    assume_range(*p, 0, 1000)
    u := ptr_read_unaligned(p)
    ptr_write_unaligned(p, u + 1)
    v := ptr_read_volatile(p)
    ptr_write_volatile(p, v + 1)
    nt := ptr_read_nontemporal(p)
    ptr_write_nontemporal(p, nt)
    mem_zero_secure(buf, 16)
    memory_fence()
    compiler_fence()
    cpu_pause()

    s1 := select_branchless(u > 0, u, v)
    s2 := ct_select(u > 0, s1, nt)
    b0 := bit_clz(s2 as u64) + bit_ctz(s2 as u64) + bit_popcnt(s2 as u64)
    b1 := bit_bswap(b0) ^ bit_reverse(b0) ^ bit_rotl(b0, 3u32) ^ bit_rotr(b0, 5u32)

    va := simd_splat[vec[4]i32](10i32)
    vb := simd_splat[vec[4]i32](20i32)
    vs := simd_add_sat(va, vb)
    sh := simd_shuffle(va, vb, [0, 4, 1, 5])
    m := simd_gt(vs, sh)
    g := simd_gather(base, idx, m, va)
    simd_scatter(base, idx, m, g)

    old := atomic_fetch_add(p, 1)
    (prev, ok) := atomic_cas(p, old + 1, old + 2)
    al := atomic_load_acquire(p)
    atomic_store_release(p, al + prev)
    black_box(b1 as i64 + (if ok: 1 else: 0))

func main() -> i32:
    var a: [4]f32 = [1.0f32, 2.0f32, 3.0f32, 4.0f32]
    var b: [4]f32 = [0.0f32; 4]
    kernel_noalias(&mut b[0], &a[0])
    var val: i64 = 5
    var zbuf: [16]u8 = [1u8; 16]
    var arr: [4]i32 = [1i32, 2i32, 3i32, 4i32]
    iv := simd_from_array([0i32, 1i32, 2i32, 3i32])
    r := lowlevel_ir(&mut val, &mut zbuf[0], iv, &mut arr[0])
    (tail_loop(10, 0) + vm_ir(1) + r) as i32
)STAG";

    for (OptLevel opt : {OptLevel::O0, OptLevel::O2}) {
        Driver drv;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = opt;
        opts.allowUnsafeLowLevel = true;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        auto res = drv.compileBuffer("<ll_ir>", src, opts, ctx, sm, diags);
        if (!res.success || diags.hasErrors()) {
            std::cerr << diags.renderToString(sm, false);
        }
        STAG_REQUIRE(res.success);
        STAG_CHECK(!diags.hasErrors());
        if (opt == OptLevel::O0) {
            const std::string &ir = res.textOutput;
            STAG_CHECK(ir.find("blockaddress(") != std::string::npos);
            STAG_CHECK(ir.find("indirectbr ptr") != std::string::npos);
            STAG_CHECK(ir.find("musttail call") != std::string::npos);
            STAG_CHECK(ir.find("noalias") != std::string::npos);
            STAG_CHECK(ir.find("<4 x float>") != std::string::npos);
            STAG_CHECK(ir.find("llvm.fma.v4f32") != std::string::npos);
            STAG_CHECK(ir.find("llvm.sadd.sat.v4i32") != std::string::npos);
            STAG_CHECK(ir.find("shufflevector") != std::string::npos);
            STAG_CHECK(ir.find("llvm.masked.gather") != std::string::npos);
            STAG_CHECK(ir.find("llvm.masked.scatter") != std::string::npos);
            STAG_CHECK(ir.find("llvm.prefetch") != std::string::npos);
            STAG_CHECK(ir.find("llvm.assume") != std::string::npos);
            STAG_CHECK(ir.find("llvm.expect.i1") != std::string::npos);
            STAG_CHECK(ir.find("!unpredictable") != std::string::npos);
            STAG_CHECK(ir.find("!nontemporal") != std::string::npos);
            STAG_CHECK(ir.find("load volatile") != std::string::npos);
            STAG_CHECK(ir.find("store volatile") != std::string::npos);
            STAG_CHECK(ir.find("align 1") != std::string::npos);
            STAG_CHECK(ir.find("fence seq_cst") != std::string::npos);
            STAG_CHECK(ir.find("atomicrmw add") != std::string::npos);
            STAG_CHECK(ir.find("cmpxchg") != std::string::npos);
            STAG_CHECK(ir.find("load atomic") != std::string::npos);
            STAG_CHECK(ir.find("store atomic") != std::string::npos);
            STAG_CHECK(ir.find("llvm.ctlz") != std::string::npos);
            STAG_CHECK(ir.find("llvm.cttz") != std::string::npos);
            STAG_CHECK(ir.find("llvm.ctpop") != std::string::npos);
            STAG_CHECK(ir.find("llvm.bswap") != std::string::npos);
            STAG_CHECK(ir.find("llvm.bitreverse") != std::string::npos);
            STAG_CHECK(ir.find("llvm.fshl") != std::string::npos);
            STAG_CHECK(ir.find("llvm.fshr") != std::string::npos);
        }
    }
}

STAG_TEST(lowlevel_formatter_roundtrip_all_styles) {
    const std::string src = R"STAG(
func kernel(@noalias dst: *mut f32, @restrict src: *f32):
    v := simd_load[vec[4]f32](src)
    simd_store(dst, v)

func tail_step(n: i64, acc: i64) -> i64:
    if n <= 0:
        return acc
    @musttail return tail_step(n - 1, acc + n)

func vm_run(start: i64) -> i64:
    var acc: i64 = 0
    return dispatch start in [@a, @b, @done]:
        @a:
            acc += 10
            jump 1
        @b:
            next := dispatch_addr(@done)
            jump_addr(next)
        @done:
            break acc

func main() -> i32:
    x: u64 := 7u64
    y: u64 := 3u64
    r := asm intel pure { "add {acc}, {inc}" } inout(acc: "+r"(x)) in(inc: "r"(y)) clobber("cc")
    (tail_step(4, vm_run(0)) + r as i64) as i32
)STAG";

    for (BlockStylePolicy style :
         {BlockStylePolicy::Indent, BlockStylePolicy::Braces, BlockStylePolicy::End}) {
        DiagnosticEngine d1;
        FormatOptions opts;
        opts.blockStyle = style;
        auto f1 = formatSource(src, "<ll_fmt.stag>", d1, opts);
        STAG_REQUIRE(f1.success && !d1.hasErrors());
        STAG_CHECK(f1.formatted.find("{ ... }") == std::string::npos);
        STAG_CHECK(f1.formatted.find("@noalias") != std::string::npos);
        STAG_CHECK(f1.formatted.find("@musttail") != std::string::npos);
        STAG_CHECK(f1.formatted.find("dispatch") != std::string::npos);
        STAG_CHECK(f1.formatted.find("jump_addr") != std::string::npos);

        // Strict idempotence: fmt(fmt(src)) == fmt(src)
        DiagnosticEngine d2;
        auto f2 = formatSource(f1.formatted, "<ll_fmt2.stag>", d2, opts);
        STAG_REQUIRE(f2.success && !d2.hasErrors());
        STAG_CHECK_EQ(f2.formatted, f1.formatted);

        // Semantic equivalence: formatted output compiles cleanly under --allow-unsafe-lowlevel!
        Driver drv;
        CompileOptions cOpts;
        cOpts.emit = EmitKind::LlvmIr;
        cOpts.optLevel = OptLevel::O0;
        cOpts.allowUnsafeLowLevel = true;
        cOpts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine cDiags;
        auto cRes = drv.compileBuffer("<ll_fmt_cg.stag>", f1.formatted, cOpts, ctx, sm, cDiags);
        if (!cRes.success || cDiags.hasErrors()) {
            std::cerr << cDiags.renderToString(sm, false) << "\nFormatted:\n" << f1.formatted << "\n";
        }
        STAG_CHECK(cRes.success && !cDiags.hasErrors());
    }
}

STAG_TEST(codegen_whole_program_tree_shaking) {
    const std::string src = R"STAG(
record Guard:
    id: i64

attach Guard : Drop:
    func drop(mut self):
        _ := keep_from_drop(self.id)

func keep_from_drop(v: i64) -> i64 = v + 1
func keep_via_fnptr(x: i64) -> i64 = x * 2
func dead_helper_a(x: i64) -> i64 = x + 100
func dead_helper_b(x: i64) -> i64 = dead_helper_a(x) * 3

static CALLBACK: func(i64) -> i64 = keep_via_fnptr

extern "C" func exported_symbol(x: i64) -> i64 = x + 7

func main() -> i32:
    g := Guard { id: 5 }
    f := CALLBACK
    return (f(g.id) & 127) as i32
)STAG";

    SourceManager sm;
    DiagnosticEngine diags;
    ModuleLoader loader(sm, diags, {}, {}, "", /*enableEmbeddedKit=*/false);
    ModuleGraph graph = loader.loadFromRootBuffer("<tree_shake.stag>", src);
    STAG_REQUIRE(!diags.hasErrors());
    SemanticAnalyzer sema(diags);
    hir::Program prog = sema.analyze(graph);
    STAG_REQUIRE(!diags.hasErrors());

    llvm::LLVMContext ctx;
    CodeGen cg(ctx, diags);
    CodeGenOptions cgOpts;
    cgOpts.wholeProgramExecutable = true;
    auto mod = cg.emitModule(prog, "tree_shake", "", cgOpts, &sm);
    STAG_REQUIRE(mod != nullptr && !diags.hasErrors());

    // Dead helpers must be completely absent; reachable + drop + static fnptr + extern must remain.
    STAG_CHECK(mod->getFunction("dead_helper_a") == nullptr);
    STAG_CHECK(mod->getFunction("dead_helper_b") == nullptr);
    STAG_CHECK(mod->getFunction("keep_from_drop") != nullptr);
    STAG_CHECK(mod->getFunction("keep_via_fnptr") != nullptr);
    STAG_CHECK(mod->getFunction("exported_symbol") != nullptr);
    // Non-extern reachable helpers must be internalized for LLVM IPO.
    STAG_CHECK(mod->getFunction("keep_from_drop")->hasInternalLinkage());
    STAG_CHECK(mod->getFunction("exported_symbol")->hasExternalLinkage());
}

STAG_TEST(lowlevel_adversarial_negative_diagnostics) {
    auto expectDiagCode = [](const std::string &src, const std::string &expectedCode) -> bool {
        Driver drv;
        CompileOptions opts;
        opts.emit = EmitKind::LlvmIr;
        opts.optLevel = OptLevel::O0;
        opts.allowUnsafeLowLevel = true;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        SourceManager sm;
        DiagnosticEngine diags;
        (void)drv.compileBuffer("<neg_ll.stag>", src, opts, ctx, sm, diags);
        for (const auto &d : diags.diagnostics()) {
            if (d.severity == Severity::Error && d.code == expectedCode) {
                return true;
            }
        }
        std::cerr << "Expected diagnostic " << expectedCode << ", got:\n"
                  << diags.renderToString(sm, false) << "\n";
        return false;
    };

    // 1. @musttail with >64-byte aggregate parameter by value -> E7004
    STAG_CHECK(expectDiagCode(R"STAG(
record Big128:
    data: [16]i64
func f(n: i64, x: Big128) -> i64:
    if n <= 0:
        return x.data[0]
    @musttail return f(n - 1, x)
func main() -> i32 = 0
)STAG",
                              "E7004"));

    // 2. @musttail passing address of caller local -> E7004
    STAG_CHECK(expectDiagCode(R"STAG(
func g(p: *i64) -> i64:
    x: i64 := 42
    if *p > 0:
        return *p
    @musttail return g(&x)
func main() -> i32 = 0
)STAG",
                              "E7004"));

    // 3. @musttail indirect fn-ptr signature mismatch -> E7004
    STAG_CHECK(expectDiagCode(R"STAG(
func h(x: i64) -> i64 = x
func f(a: i64, b: i64) -> i64:
    fp: func(i64) -> i64 := h
    @musttail return fp(a + b)
func main() -> i32 = 0
)STAG",
                              "E7004"));

    // 4. jump inside defer -> E2087
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    dispatch 0 in [@a, @b]:
        @a:
            defer jump 1
            break
        @b:
            break
    0
)STAG",
                              "E2087"));

    // 5. dispatch_addr unknown label -> E7006
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    dispatch 0 in [@a]:
        @a:
            _ := dispatch_addr(@missing)
            break
    0
)STAG",
                              "E7006"));

    // 6. @noalias aliasing through ptr_offset -> E7003
    STAG_CHECK(expectDiagCode(R"STAG(
func touch(@noalias a: *mut i64, @noalias b: *i64):
    *a = *b
func main() -> i32:
    var arr: [4]i64 = [1, 2, 3, 4]
    p := &mut arr[0]
    touch(p, ptr_offset(p, 1))
    0
)STAG",
                              "E7003"));

    // 7. simd_shuffle out-of-range lane index -> E7005
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    a := simd_splat[vec[4]i32](1i32)
    b := simd_splat[vec[4]i32](2i32)
    _ := simd_shuffle(a, b, [0, 1, 2, 9])
    0
)STAG",
                              "E7005"));

    // 8. simd_shuffle non-power-of-2 mask length -> E7005
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    a := simd_splat[vec[4]i32](1i32)
    b := simd_splat[vec[4]i32](2i32)
    _ := simd_shuffle(a, b, [0, 1, 2])
    0
)STAG",
                              "E7005"));

    // 9. bit_bswap on 8-bit integer -> E7005
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    _ := bit_bswap(7u8)
    0
)STAG",
                              "E7005"));

    // 10. bit_cast on Drop record -> E7005
    STAG_CHECK(expectDiagCode(R"STAG(
record Owned:
    v: i64
attach Owned : Drop:
    func drop(mut self):
        _ := self.v
func main() -> i32:
    o := Owned { v: 1 }
    _ := bit_cast[i64](o)
    0
)STAG",
                              "E7005"));

    // 11. Address of SIMD vector lane -> E7005
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    v := simd_splat[vec[4]i32](1i32)
    _ := &v[0]
    0
)STAG",
                              "E7005"));

    // 12. asm pure with "memory" clobber -> E2053
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    asm pure { "nop" } clobber("memory")
    0
)STAG",
                              "E2053"));

    // 13. asm duplicate named operand -> E2055
    STAG_CHECK(expectDiagCode(R"STAG(
func main() -> i32:
    x: u64 := 1u64
    _ := asm pure { "mov {a}, {a}" } out(a: "=r": u64) in(a: "r"(x))
    0
)STAG",
                              "E2055"));
}
