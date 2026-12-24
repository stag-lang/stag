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

// Autonomous Zero-Corpus Stag Grammar & Semantic Program Synthesizer.
// Decodes arbitrary evolutionary byte streams (magic prefix 0x01) from libFuzzer,
// Honggfuzz, or AFL++ into rich valid and near-valid Stag programs exercising EVERY
// compiler subsystem: Lexer, Parser, Ast, Formatter, ModuleLoader, ConstEval,
// CAbi, Sema, Hir, SZSM MemoryAnalysis, Auto-Parallelizer, HintAnalysis,
// CodeGen (incl. DWARF debug info), Optimizer, and Backend.
#pragma once

#include <cstddef>
#include <cstdint>
#include <sstream>
#include <string>

namespace stag::fuzz {

struct ByteStream {
    const uint8_t *data = nullptr;
    size_t size = 0;
    size_t pos = 0;

    uint8_t nextU8() noexcept {
        if (pos >= size) return 0;
        return data[pos++];
    }
    uint32_t range(uint32_t n) noexcept {
        if (n <= 1) return 0;
        return static_cast<uint32_t>(nextU8()) % n;
    }
    bool coin(uint32_t num = 1, uint32_t den = 2) noexcept {
        return range(den) < num;
    }
};

inline std::string synthesizeStagProgram(const uint8_t *data, size_t size) {
    ByteStream bs{data, size, (size > 0 && data[0] == 0x01) ? size_t{1} : size_t{0}};
    std::ostringstream out;

    // Keep kit imports at ~3% so 97% of runs execute in <0.15ms while still deeply
    // exercising Standard Kit integration, f"..." in zone, and full Outcome case paths!
    const bool useKit = bs.coin(1, 32);
    const bool useOutcome = useKit && bs.coin(2, 3);
    const bool useText = useKit && bs.coin(2, 3);

    // Feature toggles driven by the evolutionary byte stream
    const bool genConstEval = bs.coin(1, 2);
    const bool genCAbi = bs.coin(1, 2);
    const bool genGenerics = bs.coin(1, 2);
    const bool genChoice = bs.coin(2, 3);
    const bool genTrait = bs.coin(1, 2);
    const bool genDrop = bs.coin(1, 3);
    const bool genParKernel = bs.coin(3, 4);
    const bool genZone = bs.coin(2, 3);
    const bool genClosure = bs.coin(1, 2);
    const bool genTuplesPipe = bs.coin(1, 2);
    const bool genStaticsMethods = bs.coin(1, 2);
    const bool genArraysAndPrim = bs.coin(1, 2);
    const bool genAsmAndTest = bs.coin(1, 4);
    const bool genLowLevel = bs.coin(1, 2);
    const uint32_t llKind = genLowLevel ? bs.range(7) : 0;
    const bool genContractsAndCrit = bs.coin(2, 3);
    const uint32_t z3Kind = genContractsAndCrit ? bs.range(10) : 0;
    const bool genErrHandling = bs.coin(1, 2);
    const bool genMetaReflect = bs.coin(1, 2);
    const bool genErrorEdge = bs.coin(1, 8); // intentional semantic/const/escape/contract traps!

    // Official Stag syntax is brace-delimited `{ ... }` blocks.
    const char *semi = bs.coin(1, 5) ? ";" : "";

    auto openBlk = [&]() -> const char * {
        return " {\n";
    };
    auto closeBlk = [&](const char *ind) -> std::string {
        return std::string(ind) + "}\n";
    };

    static constexpr const char *kFnHints[] = {"", "@inline\n", "@noinline\n", "@hot\n",
                                               "@cold\n", "@pure\n", "@critical\n",
                                               "@hint(noinline, hot)\n"};
    static constexpr const char *kLoopHints[] = {"", "@parallel\n", "@noparallel\n",
                                                 "@vectorize\n", "@novectorize\n",
                                                 "@unroll(4)\n", "@unroll(full)\n",
                                                 "@nounroll\n"};

    if (useOutcome) out << "use kit.outcome\n";
    if (useText) out << "use kit.text (Text)\n";

    // =========================================================================
    // 1. ConstEval (CTFE) subsystem stress generator: const func, loops, recursion, arrays,
    //    bitwise/shifts, structs, tuples, sizeof/alignof, match const patterns!
    // =========================================================================
    if (genConstEval) {
        const uint32_t ctKind = bs.range(7);
        out << "const CT_BASE: i64 = " << (2 + bs.range(10)) << semi << "\n";
        out << "const CT_FLAG: bool = " << (bs.coin() ? "true" : "false") << semi << "\n";
        if (ctKind == 0) {
            out << "const func ct_sum(n: i64) -> i64" << openBlk();
            out << "    var s: i64 = 0\n    var i: i64 = 0\n";
            out << "    while i < n" << openBlk();
            out << "        s += i * 2 + 1\n        i += 1\n";
            out << closeBlk("    ");
            out << "    return s\n";
            out << closeBlk("");
            out << "const CT_RES: i64 = ct_sum(CT_BASE)\n";
        } else if (ctKind == 1) {
            out << "const func ct_fib(n: i64) -> i64" << openBlk();
            out << "    if n <= 1 {\n        return n\n    }\n";
            out << "    return ct_fib(n - 1) + ct_fib(n - 2)\n";
            out << closeBlk("");
            out << "const CT_RES: i64 = ct_fib(" << (1 + bs.range(8)) << ")\n";
        } else if (ctKind == 2) {
            out << "const func ct_bits(a: u64, b: u64) -> u64" << openBlk();
            out << "    var x = (a << 2u64) ^ (b >> 1u64)\n";
            out << "    x = (x | 3u64) & 0xFFu64\n";
            out << "    return x\n";
            out << closeBlk("");
            out << "const CT_RES: i64 = ct_bits(17u64, 9u64) as i64\n";
        } else if (ctKind == 3) {
            out << "const func ct_match(v: i64) -> i64" << openBlk();
            out << "    match v" << openBlk();
            out << "        case 0: 10\n        case 1: 20\n        else: v + 3\n";
            out << closeBlk("    ");
            out << closeBlk("");
            out << "const CT_RES: i64 = ct_match(CT_BASE)\n";
        } else if (ctKind == 4) {
            out << "const func ct_for(n: i64) -> i64" << openBlk();
            out << "    var acc: i64 = 0\n";
            out << "    for i in 0..n" << openBlk();
            out << "        if i == 3 {\n            continue\n        }\n";
            out << "        acc += i * 3 - (i % 2)\n";
            out << closeBlk("    ");
            out << "    return acc\n";
            out << closeBlk("");
            out << "const CT_RES: i64 = ct_for(CT_BASE)\n";
        } else if (ctKind == 5) {
            out << "const CT_ARR: [4]i64 = [3, 5, 7, 11]\n";
            out << "const CT_TUP: (i64, bool) = (CT_ARR[2], !CT_FLAG)\n";
            out << "const CT_RES: i64 = if CT_TUP.1 then CT_TUP.0 + CT_ARR[0] else CT_ARR[1]\n";
        } else {
            out << "const CT_LEN: i64 = " << (2 + bs.range(6)) << "\n";
            out << "const CT_FLT: f64 = 3.5 * 2.0 - 1.5\n";
            out << "const CT_RES: i64 = (sizeof(i64) + alignof(f64)) as i64 + (CT_FLT as i64)\n";
        }
        if (genErrorEdge && bs.coin(1, 3)) {
            switch (bs.range(4)) {
            case 0: out << "const CT_BAD: i64 = 10 / 0\n"; break;
            case 1: out << "const CT_BAD: i64 = 10 % 0\n"; break;
            case 2: out << "const CT_BAD: i64 = 1 << 99\n"; break;
            default: out << "const CT_BAD_A: [2]i64 = [1, 2]\nconst CT_BAD: i64 = CT_BAD_A[9]\n"; break;
            }
        }
    }

    // =========================================================================
    // 2. CAbi, Direct C Header Import (`use c`), & FFI stress generator
    // =========================================================================
    if (genCAbi) {
        const uint32_t abiKind = bs.range(5);
        if (abiKind == 4) {
            out << "use c <math.h> as cmath\n";
            out << "use c <string.h> as cstr\n";
            out << "use c <stdint.h> as cstdint\n";
            out << "func use_c_hdr(x: f64) -> i64" << openBlk();
            out << "    r := cmath.sqrt(cmath.fabs(x) + 1.0)\n";
            out << "    n := cstr.strlen(\"stag\".ptr)\n";
            out << "    v: cstdint.uint32_t := 7u32\n";
            out << "    return (r as i64) + (n as i64) + (v as i64)\n";
            out << closeBlk("");
        } else if (abiKind == 0) {
            out << "extern record CSmall" << openBlk();
            out << "    a: i32\n    b: f32\n";
            out << closeBlk("");
            out << "extern record CMix16" << openBlk();
            out << "    a: i64\n    b: f64\n";
            out << closeBlk("");
            out << "extern record CBig" << openBlk();
            out << "    x: i64\n    y: i64\n    z: i64\n    w: f64\n";
            out << closeBlk("");
            out << "extern \"C\" func ext_small(s: CSmall) -> CSmall\n";
            out << "extern \"C\" func ext_big(b: CBig, n: i32) -> CBig\n";
            out << "extern \"C\" func stag_c_small(s: CSmall) -> CSmall = s\n";
            out << "extern \"C\" func stag_c_mix16(m: CMix16, a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: f64, h: f64) -> CMix16 = m\n";
            out << "extern \"C\" func stag_c_big(b: CBig) -> CBig = b\n";
            out << "func use_cabi(flag: bool) -> i64" << openBlk();
            out << "    s := stag_c_small(CSmall { a: 1i32, b: 2.0f32 })\n";
            out << "    m := stag_c_mix16(CMix16 { a: 7, b: 1.5 }, 1, 2, 3, 4, 5, 6, 1.0, 2.0)\n";
            out << "    b := stag_c_big(CBig { x: 1, y: 2, z: 3, w: 4.0 })\n";
            out << "    if flag {\n        _ := ext_small(s)\n        _ := ext_big(b, 3i32)\n    }\n";
            out << "    return (s.a as i64) + m.a + b.x\n";
            out << closeBlk("");
        } else if (abiKind == 1) {
            out << "extern union CUnion" << openBlk();
            out << "    as_i64: i64\n    as_f64: f64\n    as_u8: [8]u8\n";
            out << closeBlk("");
            out << "extern \"C\" func ext_union(u: CUnion) -> i64\n";
            out << "extern \"C\" func stag_c_union(u: CUnion) -> CUnion = u\n";
            out << "func use_cunion(u: CUnion, flag: bool) -> i64" << openBlk();
            out << "    u2 := stag_c_union(u)\n";
            out << "    if flag {\n        return ext_union(u2)\n    }\n";
            out << "    return 0\n";
            out << closeBlk("");
        } else if (abiKind == 2) {
            out << "extern record CHfa" << openBlk();
            out << "    r: f32\n    g: f32\n    b: f32\n    a: f32\n";
            out << closeBlk("");
            out << "extern \"C\" func ext_hfa(c: CHfa, ...) -> f64\n";
            out << "extern \"C\" func stag_c_hfa(c: CHfa) -> CHfa = c\n";
            out << "func use_chfa(flag: bool) -> f64" << openBlk();
            out << "    c := stag_c_hfa(CHfa { r: 1.0f32, g: 2.0f32, b: 3.0f32, a: 4.0f32 })\n";
            out << "    if flag {\n        return ext_hfa(c, 1i32, 2.0)\n    }\n";
            out << "    return c.r as f64\n";
            out << closeBlk("");
        } else {
            out << "extern record CWrap" << openBlk();
            out << "    tag: u8\n    val: i64\n    arr: [3]i32\n";
            out << closeBlk("");
            out << "extern \"C\" func ext_cb(f: func(i64, f64) -> i64, p: *CWrap) -> i64\n";
            out << "extern \"C\" func stag_c_wrap(w: CWrap) -> CWrap = w\n";
            out << "func c_cb_fn(a: i64, b: f64) -> i64 = a + (b as i64)\n";
            out << "func use_cwrap(flag: bool) -> i64" << openBlk();
            out << "    w := stag_c_wrap(CWrap { tag: 1u8, val: 9, arr: [1i32, 2i32, 3i32] })\n";
            out << "    if flag {\n        return ext_cb(c_cb_fn, &w)\n    }\n";
            out << "    return w.val\n";
            out << closeBlk("");
        }
    }

    if (genStaticsMethods) {
        out << "static G_RO: i64 = 42\n";
        out << "static var G_RW: i64 = 7\n";
        out << "func cfg_calc(a: i64, b: i64 = 10, scale: i64 = 2) -> i64 = (a + b) * scale\n";
        out << "func pipe_inc(x: i64) -> i64 = x + 1\n";
        out << "record Counter" << openBlk();
        out << "    val: i64\n";
        out << "    pub func make(v: i64) -> Counter = Counter { val: v }\n";
        out << "    pub func get(in self) -> i64 = self.val\n";
        out << "    pub func bump(mut self, d: i64)" << openBlk();
        out << "        self.val += d\n";
        out << closeBlk("    ");
        out << closeBlk("");
    }
    if (genCAbi && bs.coin(1, 2)) {
        out << "extern packed record CPack9" << openBlk();
        out << "    tag: u8\n    val: i64\n";
        out << closeBlk("");
        out << "extern record COpaque\n";
        out << "extern \"C\" func stag_c_pack9(p: CPack9) -> CPack9 = p\n";
    }
    if (genAsmAndTest) {
        out << "func do_nop() -> i64" << openBlk();
        out << "    asm volatile { \"nop\" }\n";
        out << "    return 1\n";
        out << closeBlk("");
        out << "test \"synth_check\"" << openBlk();
        out << "    _ := 1 + 2\n";
        out << closeBlk("");
    }

    // =========================================================================
    // 3. Records, Traits, Associated Types, Drop, Generics, Choices
    // =========================================================================
    out << "record Vec2" << openBlk();
    out << "    x: i64\n    y: i64\n";
    out << closeBlk("");
    out << kFnHints[bs.range(8)];
    out << "func vec_norm(p: *Vec2) -> i64" << openBlk();
    out << "    return p.x * p.x + p.y * p.y" << semi << "\n";
    out << closeBlk("");
    out << "func vec_bump(px: *mut i64, d: i64)" << openBlk();
    out << "    *px += d" << semi << "\n";
    out << closeBlk("");

    if (genTrait) {
        out << "trait Metric" << openBlk();
        out << "    type Out\n    func score(in self) -> Self.Out\n";
        out << closeBlk("");
        out << "attach Vec2 : Metric" << openBlk();
        out << "    type Out = i64\n";
        out << "    func score(in self) -> i64 = self.x + self.y\n";
        out << closeBlk("");
        out << "func eval_metric[T: Metric](v: T) -> T.Out = v.score()\n";
    }

    if (genDrop) {
        out << "record Guard" << openBlk();
        out << "    id: i64\n";
        out << closeBlk("");
        out << "attach Guard : Drop" << openBlk();
        out << "    func drop(mut self)" << openBlk();
        out << "        self.id = 0\n";
        out << closeBlk("    ");
        out << closeBlk("");
    }

    if (genGenerics) {
        out << "record Pair[T, U]" << openBlk();
        out << "    first: T\n    second: U\n";
        out << closeBlk("");
        out << "func swap_pair[A, B](p: Pair[A, B]) -> Pair[B, A] = Pair[B, A] { first: p.second, second: p.first }\n";
        out << "choice Opt[T]" << openBlk();
        out << "    None\n    Some(T)\n";
        out << closeBlk("");
        out << "func unwrap_opt[T](o: Opt[T], def: T) -> T" << openBlk();
        out << "    match o" << openBlk();
        out << "        case Opt.Some(v): v\n        case Opt.None: def\n";
        out << closeBlk("    ");
        out << closeBlk("");
    }

    if (genChoice) {
        out << "choice Msg" << openBlk();
        out << "    Empty\n    Val(i64)\n    Pair { a: i64, b: i64 }\n";
        out << closeBlk("");
    }

    // =========================================================================
    // 4. Auto-Parallelizer Deep Stress Kernels (14 distinct patterns!)
    // =========================================================================
    if (genParKernel) {
        const uint32_t k = bs.range(14);
        out << kFnHints[bs.range(8)];
        switch (k) {
        case 0: // 1D transform (exclusive/inclusive, forward/reversed)
            out << "func k_map(dst: []mut i64, src: []i64, n: i64)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            out << (bs.coin() ? "    for i in 0..n" : "    for i in 0..=n") << openBlk();
            if (bs.coin()) {
                out << "        dst[i] = src[i] * " << (1 + bs.range(7)) << " + " << bs.range(9) << "\n";
            } else {
                out << "        dst[n - 1 - i] = src[i] + i\n";
            }
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 1: // Multi-monoid reduction (+=, *=, ^=, &=, |=, min, max)
            out << "func k_red(xs: []i64) -> i64" << openBlk();
            out << "    var acc: i64 = " << (bs.coin() ? "0" : "1") << "\n";
            out << "    " << kLoopHints[bs.range(8)];
            if (bs.coin()) {
                out << "    for x in xs" << openBlk();
            } else {
                out << "    for i in 0..xs.len" << openBlk();
                out << "        x := xs[i]\n";
            }
            switch (bs.range(7)) {
            case 0: out << "        acc += x\n"; break;
            case 1: out << "        acc *= x\n"; break;
            case 2: out << "        acc ^= x\n"; break;
            case 3: out << "        acc &= x\n"; break;
            case 4: out << "        acc |= x\n"; break;
            case 5: out << "        if x > acc {\n            acc = x\n        }\n"; break;
            default: out << "        acc = if x < acc then x else acc\n"; break;
            }
            out << closeBlk("    ");
            out << "    return acc\n";
            out << closeBlk("");
            break;
        case 2: // Widening vs narrowing casts in subscripts
            out << "func k_cast(dst: []mut i64, n: i32)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            if (bs.coin()) {
                out << "    for i in 0i32..n" << openBlk();
                out << "        dst[i as i64] = (i as i64) * 3\n";
            } else {
                out << "    for i in 0..(n as i64)" << openBlk();
                out << "        dst[(i as u8) as i64] = i\n";
            }
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 3: // Indirect gather read + runtime alias check
            out << "func k_gather(dst: []mut i64, lut: []i64, idx: []i64)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            out << "    for i in 0..dst.len" << openBlk();
            out << "        dst[i] = lut[idx[i]] + i\n";
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 4: // Idiomatic `for p in &mut dst`
            out << "func k_for_mut(var dst: []mut i64, bias: []i64)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            out << "    for p in &mut dst" << openBlk();
            out << "        *p = *p * 2 + bias[0]\n";
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 5: // 2D nested / collapse + stencil
            out << "func k_2d(grid: []mut i64, rows: i64, cols: i64)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            out << "    for i in 0.." << (bs.coin() ? "8" : "rows") << openBlk();
            out << "        for j in 0..cols" << openBlk();
            out << "            grid[i * cols + j] = i * 10 + j\n";
            out << closeBlk("        ");
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 6: // Split slices `buf[0..mid]` vs `buf[mid..n]`
            out << "func k_split(buf: []mut i64, mid: i64)" << openBlk();
            out << "    left := buf[0..mid]\n    right := buf[mid..buf.len]\n";
            out << "    for i in 0..mid" << openBlk();
            out << "        left[i] = right[i] + 1\n";
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 7: // AoS read-only & mutating field helpers
            out << "func k_aos(pts: []mut Vec2)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            out << "    for i in 0..pts.len" << openBlk();
            out << "        v := vec_norm(&pts[i])\n        vec_bump(&mut pts[i].x, v)\n";
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 8: // Descending / strided while loop
            out << "func k_stride(dst: []mut i64, n: i64)" << openBlk();
            if (bs.coin()) {
                out << "    var i: i64 = 0\n    while i < n" << openBlk();
                out << "        dst[i] = i * 5\n        i += " << (1 + bs.range(4)) << "\n";
            } else {
                out << "    var i: i64 = n\n    while i > 0" << openBlk();
                out << "        i -= 1\n        dst[i] = i * 2\n";
            }
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 9: // Loop-private zone + sticky bool reduction
            out << "func k_pzone(src: []i64) -> bool" << openBlk();
            out << "    var found = false\n";
            out << "    for i in 0..src.len" << openBlk();
            out << "        zone lz {\n            t := lz.alloc[i64](4)\n";
            out << "            t[0] = src[i]\n            if t[0] > 42 {\n                found = true\n            }\n        }\n";
            out << closeBlk("    ");
            out << "    return found\n";
            out << closeBlk("");
            break;
        case 10: // DP wavefront (outer sequential, inner parallel!)
            out << "func k_dp(dp: []mut i64, h: i64, w: i64)" << openBlk();
            out << "    for i in 1..h" << openBlk();
            out << "        for j in 0..w" << openBlk();
            out << "            dp[i * w + j] = dp[(i - 1) * w + j] + 1\n";
            out << closeBlk("        ");
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 11: // ptr_offset soundness trap
            out << "func bad_off(p: *mut i64)" << openBlk();
            out << "    q := ptr_offset(p, 1)\n    *q = 7\n";
            out << closeBlk("");
            out << "func k_trap_off(dst: []mut i64)" << openBlk();
            out << "    for i in 0..dst.len - 1" << openBlk();
            out << "        bad_off(&mut dst[i])\n";
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        case 12: // Fixed 2D stack array + SIMD math intrinsics
            out << "func k_math(dst: []mut f64, src: []f64)" << openBlk();
            out << "    " << kLoopHints[bs.range(8)];
            out << "    for i in 0..dst.len" << openBlk();
            out << "        dst[i] = src[i] * 2.5 + 1.0\n";
            out << closeBlk("    ");
            out << closeBlk("");
            break;
        default: // Multi-variable simultaneous reduction + conditional continue
            out << "func k_multi_red(xs: []i64) -> (i64, i64)" << openBlk();
            out << "    var s: i64 = 0\n    var mx: i64 = -1000\n";
            out << "    for i in 0..xs.len" << openBlk();
            out << "        @unlikely if xs[i] == 0 {\n            continue\n        }\n";
            out << "        s += xs[i]\n        if xs[i] > mx {\n            mx = xs[i]\n        }\n";
            out << closeBlk("    ");
            out << "    return (s, mx)\n";
            out << closeBlk("");
            break;
        }
    }

    // Optional named & default parameter function
    if (bs.coin(1, 3)) {
        out << "func with_defs(a: i64, b: i64 = 10, c: i64 = 20) -> i64 = a + b * 2 + c\n";
    }

    // =========================================================================
    // 4b. Opt-in Low-Level Systems Extensions (--unsafe)
    // =========================================================================
    if (genLowLevel) {
        if (llKind == 0) {
            out << "func ll_vm(start: i64) -> i64" << openBlk();
            out << "    var acc: i64 = 0\n";
            out << "    return dispatch start in [@a, @b, @done]" << openBlk();
            out << "        @a" << openBlk();
            out << "            acc += 3\n";
            out << "            jump 1\n";
            out << closeBlk("        ");
            out << "        @b" << openBlk();
            out << "            tgt := dispatch_addr(@done)\n";
            out << "            acc += 7\n";
            out << "            jump_addr(tgt)\n";
            out << closeBlk("        ");
            out << "        @done" << openBlk();
            out << "            break acc\n";
            out << closeBlk("        ");
            out << closeBlk("    ");
            out << closeBlk("");
        } else if (llKind == 1) {
            out << "func ll_simd(x: i32) -> i64" << openBlk();
            out << "    a := simd_splat[vec[4]i32](x)\n";
            out << "    b := simd_from_array([1i32, 2i32, 3i32, 4i32])\n";
            out << "    c := simd_add_sat(a, b)\n";
            out << "    sh := simd_shuffle(c, b, [0, 4, 1, 5])\n";
            out << "    m := simd_gt(c, sh)\n";
            out << "    sel := simd_select(m, c, sh)\n";
            out << "    bm := simd_bitmask(m)\n";
            out << "    return (simd_reduce_add(sel) as i64) + (bm as i64)\n";
            out << closeBlk("");
        } else if (llKind == 2) {
            out << "func ll_bits(v: u64, c: bool) -> i64" << openBlk();
            out << "    r := bit_clz(v) + bit_ctz(v) + bit_popcnt(v)\n";
            out << "    r2 := bit_bswap(v) ^ bit_reverse(v) ^ bit_rotl(v, 5u64) ^ bit_rotr(v, 3u64)\n";
            out << "    r3 := bit_pdep(v, 0x5555u64) ^ bit_pext(v, 0xAAAAu64)\n";
            out << "    f := bit_cast[f64](v)\n";
            out << "    b := bit_cast[u64](f)\n";
            out << "    s := ct_select(c, r ^ r2, r3 ^ b)\n";
            out << "    return select_branchless(c, s, r) as i64\n";
            out << closeBlk("");
        } else if (llKind == 3) {
            out << "func ll_tail(n: i64, acc: i64) -> i64" << openBlk();
            out << "    if unlikely(n <= 0)" << openBlk();
            out << "        return acc\n";
            out << closeBlk("    ");
            out << "    @musttail return ll_tail(n - 1, acc + n)\n";
            out << closeBlk("");
            out << "func ll_noalias(@noalias dst: *mut i64, @restrict src: *i64) -> i64" << openBlk();
            out << "    assume(*src >= 0)\n";
            out << "    prefetch_read(src, 3)\n";
            out << "    u := ptr_read_unaligned(src)\n";
            out << "    ptr_write_unaligned(dst, u + 1)\n";
            out << "    return ptr_read_volatile(dst)\n";
            out << closeBlk("");
        } else if (llKind == 4) {
            out << "func ll_atomics() -> i64" << openBlk();
            out << "    var a: i64 = 10\n";
            out << "    var flg: bool = false\n";
            out << "    _ := atomic_fetch_add(&mut a, 5)\n";
            out << "    _ := atomic_fetch_sub(&mut a, 1)\n";
            out << "    _ := atomic_fetch_and(&mut a, 0xFF)\n";
            out << "    _ := atomic_fetch_or(&mut a, 1)\n";
            out << "    _ := atomic_fetch_xor(&mut a, 2)\n";
            out << "    _ := atomic_xchg(&mut a, 15)\n";
            out << "    (prev, ok) := atomic_cas(&mut a, 15, 25)\n";
            out << "    (_, okb) := atomic_cas(&mut flg, false, true)\n";
            out << "    memory_fence()\n";
            out << "    compiler_fence()\n";
            out << "    cpu_pause()\n";
            out << "    var buf: [8]u8 = [1u8; 8]\n";
            out << "    mem_zero_secure(&mut buf[0], 8)\n";
            out << "    return prev + (if ok && okb then atomic_load_acquire(&a) else 0)\n";
            out << closeBlk("");
        } else if (llKind == 5) {
            out << "func ll_simd_ext(v: f32) -> i64" << openBlk();
            out << "    var fb: [4]f32 = [v, v + 1.0f32, v + 2.0f32, v + 3.0f32]\n";
            out << "    var ib: [4]i32 = [0i32, 1i32, 2i32, 3i32]\n";
            out << "    va := simd_load_unaligned[vec[4]f32](&fb[0])\n";
            out << "    vb := simd_splat[vec[4]f32](1.5f32)\n";
            out << "    vf := simd_fma(va, vb, va)\n";
            out << "    vs := simd_sqrt(simd_abs(simd_floor(simd_ceil(simd_min(simd_max(vf, va), vb)))))\n";
            out << "    simd_store_nontemporal(&mut fb[0], vs)\n";
            out << "    m := simd_ge(vs, vb)\n";
            out << "    iv := simd_load_unaligned[vec[4]i32](&ib[0])\n";
            out << "    gv := simd_gather(&fb[0], iv, m, vb)\n";
            out << "    simd_scatter(&mut fb[0], iv, m, gv)\n";
            out << "    bc := simd_bitcast[vec[4]i32](gv)\n";
            out << "    arr4 := simd_to_array(bc)\n";
            out << "    return (arr4[0] as i64) + (if simd_any(m) || simd_all(m) then 1 else 0)\n";
            out << closeBlk("");
        } else {
            out << "func ll_hints_io(@noalias dst: *mut i64, @restrict src: *i64) -> i64" << openBlk();
            out << "    assume_aligned(src, 8)\n";
            out << "    assume_range(*src, 0, 1024)\n";
            out << "    prefetch_write(dst, 2)\n";
            out << "    v := ptr_read_nontemporal(src)\n";
            out << "    ptr_write_nontemporal(dst, v + 1)\n";
            out << "    if likely(v >= 0)" << openBlk();
            out << "        return ptr_read_volatile(dst)\n";
            out << closeBlk("    ");
            out << "    return v\n";
            out << closeBlk("");
        }
    }

    // =========================================================================
    // 4c. Formal Contracts, @trusted, @critical, Recursive Shapes & Z3 Kernels
    // =========================================================================
    if (genContractsAndCrit) {
        if (z3Kind == 0) {
            out << "@requires(n > 0)\n";
            out << "@ensures(result >= 0 && result < n)\n";
            out << "func z3_clamp(x: i64, n: i64) -> i64" << openBlk();
            out << "    if x < 0 {\n        return 0\n    }\n";
            out << "    if x >= n {\n        return n - 1\n    }\n";
            out << "    return x\n";
            out << closeBlk("");
        } else if (z3Kind == 1) {
            out << "record ZNode" << openBlk();
            out << "    val: i64\n    next: *mut ZNode\n";
            out << closeBlk("");
            out << "func z3_list_sum() -> i64" << openBlk();
            out << "    var s: i64 = 0\n";
            out << "    zone lz" << openBlk();
            out << "        n1 := lz.new(ZNode { val: 5, next: null })\n";
            out << "        n2 := lz.new(ZNode { val: 7, next: n1 })\n";
            out << "        var cur: *mut ZNode = n2\n";
            out << "        while cur != null" << openBlk();
            out << "            s = s + cur.val\n            cur = cur.next\n";
            out << closeBlk("        ");
            out << closeBlk("    ");
            out << "    return s\n";
            out << closeBlk("");
        } else if (z3Kind == 2) {
            out << "@critical\n";
            out << "func z3_crit_scan(a: []i64) -> i64" << openBlk();
            out << "    var unused_pad: i64 = a.len\n";
            out << "    var i: i64 = 0\n    var acc: i64 = 0\n";
            out << "    @invariant(i >= 0 && i <= a.len)\n";
            out << "    @decreases(a.len - i)\n";
            out << "    while i < a.len" << openBlk();
            out << "        acc = acc + a[i]\n        i = i + 1\n";
            out << closeBlk("    ");
            out << "    return acc\n";
            out << closeBlk("");
        } else if (z3Kind == 3) {
            out << "@trusted\n";
            out << "@requires(n > 0)\n";
            out << "@ensures(result >= 0 && result < n)\n";
            out << "func z3_trusted_slot(k: i64, n: i64) -> i64" << openBlk();
            out << "    return 0\n";
            out << closeBlk("");
            out << "func z3_ring(buf: []i64, h: i64, cap: i64) -> i64" << openBlk();
            out << "    if cap <= 0 || cap > buf.len {\n        return 0\n    }\n";
            out << "    s := h & (cap - 1)\n";
            out << "    return buf[s]\n";
            out << closeBlk("");
        } else if (z3Kind == 4) {
            out << "func z3_bsearch(a: []i64, key: i64) -> i64" << openBlk();
            out << "    var lo: i64 = 0\n    var hi: i64 = a.len\n";
            out << "    while lo < hi" << openBlk();
            out << "        mid := lo + (hi - lo) / 2\n";
            out << "        if a[mid] == key { return mid }\n";
            out << "        if a[mid] < key { lo = mid + 1 } else { hi = mid }\n";
            out << closeBlk("    ");
            out << "    return -1\n";
            out << closeBlk("");
        } else if (z3Kind == 5) {
            // Implicational loop invariant (`found => 0 <= best < a.len`)
            out << "func z3_find_best(a: []i64, target: i64) -> i64" << openBlk();
            out << "    var found: bool = false\n    var best: i64 = 0\n    var i: i64 = 0\n";
            out << "    while i < a.len" << openBlk();
            out << "        if a[i] == target { found = true; best = i }\n";
            out << "        i += 1\n";
            out << closeBlk("    ");
            out << "    if found { return a[best] }\n";
            out << "    return 0\n";
            out << closeBlk("");
        } else if (z3Kind == 6) {
            // 3-variable merge loop (`k == i + j`) + merge termination
            out << "func z3_merge_sum(a: []i64, b: []i64, dst: []mut i64) -> i64" << openBlk();
            out << "    if dst.len < a.len + b.len { return 0 }\n";
            out << "    var i: i64 = 0\n    var j: i64 = 0\n    var k: i64 = 0\n";
            out << "    while i < a.len && j < b.len" << openBlk();
            out << "        if a[i] <= b[j] { dst[k] = a[i]; i += 1 } else { dst[k] = b[j]; j += 1 }\n";
            out << "        k += 1\n";
            out << closeBlk("    ");
            out << "    return k\n";
            out << closeBlk("");
        } else if (z3Kind == 7) {
            // Quantified array content range invariant (`forall k: 0 <= lut[k] < buf.len`)
            out << "func z3_lut_read(buf: []i64, idx: i64) -> i64" << openBlk();
            out << "    if buf.len <= 0 { return 0 }\n";
            out << "    var res: i64 = 0\n";
            out << "    zone lz" << openBlk();
            out << "        lut := lz.alloc[i64](4)\n";
            out << "        var i: i64 = 0\n";
            out << "        while i < 4" << openBlk();
            out << "            lut[i] = i % buf.len\n";
            out << "            i += 1\n";
            out << closeBlk("        ");
            out << "        if idx >= 0 && idx < 4 { res = buf[lut[idx]] }\n";
            out << closeBlk("    ");
            out << "    return res\n";
            out << closeBlk("");
        } else if (z3Kind == 8) {
            // Sub-slice `a[1..3]` + `loop { if i >= sub.len { break } }` termination
            out << "func z3_subslice_loop(a: []i64) -> i64" << openBlk();
            out << "    if a.len < 4 { return 0 }\n";
            out << "    sub := a[1..3]\n";
            out << "    var i: i64 = 0\n    var sum: i64 = 0\n";
            out << "    loop" << openBlk();
            out << "        if i >= sub.len { break }\n";
            out << "        sum += *ptr_offset(sub.ptr, i)\n";
            out << "        i += 1\n";
            out << closeBlk("    ");
            out << "    return sum\n";
            out << closeBlk("");
        } else {
            // Two-pointer converging window (`lo`, `hi`) with `hi - lo` termination
            out << "func z3_two_ptr(a: []i64) -> i64" << openBlk();
            out << "    if a.len <= 0 { return 0 }\n";
            out << "    var lo: i64 = 0\n    var hi: i64 = a.len - 1\n    var acc: i64 = 0\n";
            out << "    while lo < hi" << openBlk();
            out << "        acc += a[lo] + a[hi]\n";
            out << "        lo += 1\n        hi -= 1\n";
            out << closeBlk("    ");
            out << "    return acc\n";
            out << closeBlk("");
        }
    }

    // =========================================================================
    // 4d. Low-Level Error Handling (??, or, errdefer, E1 | E2, From in ?)
    // =========================================================================
    if (genErrHandling) {
        out << "choice FuzzRes[T, E] {\n    Ok(T)\n    Err(E)\n}\n";
        out << "record FuzzIoErr { code: i64 }\n";
        out << "record FuzzParseErr { line: i64 }\n";
        out << "func fuzz_step_io(x: i64) -> FuzzRes[i64, FuzzIoErr] {\n";
        out << "    if x < 0 { return FuzzRes.Err(FuzzIoErr { code: -x }) }\n";
        out << "    FuzzRes.Ok(x + 1)\n}\n";
        out << "func fuzz_step_parse(x: i64) -> FuzzRes[i64, FuzzParseErr] {\n";
        out << "    if x == 0 { return FuzzRes.Err(FuzzParseErr { line: 42 }) }\n";
        out << "    FuzzRes.Ok(x * 2)\n}\n";
        out << "func fuzz_err_union(x: i64) -> FuzzRes[i64, FuzzIoErr | FuzzParseErr] {\n";
        out << "    var cleaned: i64 = 0\n";
        out << "    errdefer { cleaned += 1 }\n";
        out << "    a := fuzz_step_io(x)?\n";
        out << "    b := fuzz_step_parse(a)?\n";
        out << "    FuzzRes.Ok(b + cleaned)\n}\n";
        out << "func fuzz_run_errs(x: i64) -> i64 {\n";
        out << "    v1 := fuzz_step_io(x) ?? 10\n";
        out << "    v2 := fuzz_err_union(x) or |e| {\n";
        out << "        match e {\n            case FuzzIoErr(ie): ie.code\n            case FuzzParseErr(pe): pe.line\n        }\n    }\n";
        out << "    v1 + v2\n}\n";
    }

    // =========================================================================
    // 4e. Typed Structural Metaprogramming (static_assert, if const, const for)
    // =========================================================================
    if (genMetaReflect) {
        out << "static_assert(TARGET_PTR_BITS == 64 || TARGET_PTR_BITS == 32, \"ptr width\")\n";
        out << "record MetaRec { a: i64, b: i32, flag: bool }\n";
        out << "static_assert(field_count[MetaRec]() == 3 && has_field[MetaRec](\"a\"))\n";
        out << "func meta_sum[T](obj: *T) -> i64 {\n";
        out << "    var total: i64 = 0\n";
        out << "    const for f in fields_of[T] {\n";
        out << "        if const is_int[f.type]() {\n";
        out << "            total += (obj.(f) as i64) + f.index\n";
        out << "        } elif const is_bool[f.type]() {\n";
        out << "            if obj.(f) { total += 1 }\n";
        out << "        }\n";
        out << "    }\n";
        out << "    total\n}\n";
    }

    // =========================================================================
    // 5. Main body wiring everything together
    // =========================================================================
    out << "func main() -> i32" << openBlk();
    out << "    var acc: i64 = " << (genConstEval ? "CT_RES" : std::to_string(bs.range(50))) << semi
        << "\n";
    out << "    defer acc += 1\n";

    if (genDrop) {
        out << "    g := Guard { id: acc }\n    acc += g.id\n";
    }
    if (genTrait) {
        out << "    acc += eval_metric(Vec2 { x: acc, y: 3 })\n";
    }
    if (genGenerics) {
        out << "    p := swap_pair[i64, bool](Pair[i64, bool] { first: acc, second: true })\n";
        out << "    @likely if p.first {\n        acc += p.second\n    }\n";
        out << "    o := Opt[i64].Some(acc)\n    acc += unwrap_opt(o, 0)\n";
    }
    if (genChoice) {
        out << "    m := ";
        switch (bs.range(3)) {
        case 0: out << "Msg.Empty\n"; break;
        case 1: out << "Msg.Val(acc)\n"; break;
        default: out << "Msg.Pair { a: acc, b: 7 }\n"; break;
        }
        out << "    acc += match m" << openBlk();
        out << "        case Msg.Empty: 0\n";
        out << "        case Msg.Val(v): v * 2\n";
        out << "        case Msg.Pair { a, b }: a + b\n";
        out << closeBlk("    ");
    }
    if (useOutcome) {
        out << "    res := outcome.Outcome[i64, i32].Ok(acc)\n";
        out << "    acc += match res" << openBlk();
        if (bs.coin()) {
            out << "        case kit.outcome.Outcome.Ok(v): v\n";
            out << "        case kit.outcome.Outcome.Err(_e): 0\n";
        } else {
            out << "        case outcome.Outcome.Ok(v): v\n";
            out << "        case outcome.Outcome.Err(_e): 0\n";
        }
        out << closeBlk("    ");
    }
    if (genZone) {
        out << "    zone z" << openBlk();
        out << "        arr := z.alloc[i64](16)\n";
        out << "        for i in 0..16" << openBlk();
        out << "            arr[i] = i + acc\n";
        out << closeBlk("        ");
        out << "        acc += arr[3]\n";
        if (useText) {
            out << "        s := f\"v={arr[0]}\"\n";
            out << "        if s == \"v=0\" {\n            acc += 1\n        }\n";
        }
        if (genErrorEdge && bs.coin(1, 3)) {
            // Intentional zone escape trap (exercises SZSM E4001 error paths!)
            out << "        var esc: *i64 = null\n        esc = &arr[0]\n        _ := esc\n";
        }
        out << closeBlk("    ");
    }
    if (genClosure) {
        out << "    k := acc\n";
        out << "    f := |x: i64| -> i64: x * 2 + k\n";
        out << "    acc += f(3)\n";
    }
    if (genStaticsMethods) {
        out << "    var ctr = Counter.make(G_RO + G_RW)\n";
        out << "    ctr.bump(3)\n";
        out << "    acc += ctr.get() + cfg_calc(acc, scale=3)\n";
        out << "    defer if acc > 0 {\n        acc += 0\n    }\n";
    }
    if (genTuplesPipe) {
        out << "    tup := (acc, (acc + 1, true))\n";
        out << "    (t0, (t1, t2)) := tup\n";
        out << "    acc += if t2 then (t0 + t1 + tup.1.0) else (do { tmp := t0 ^ 3; tmp })\n";
        if (genStaticsMethods) {
            out << "    acc = acc |> pipe_inc |> cfg_calc(5)\n";
        }
        out << "    lv := @blk: loop" << openBlk();
        out << "        break @blk (acc & 15) + 1\n";
        out << closeBlk("    ");
        out << "    acc += lv\n";
    }
    if (genArraysAndPrim) {
        out << "    var fa: [4]i64 = [1, 2, 3, 4]\n";
        out << "    sl := fa[1..3]\n";
        out << "    var u8v: u8 = 0x1Fu8\n";
        out << "    var u16v: u16 = 0b1010u16 + 0o17u16\n";
        out << "    var u32v: u32 = (~(u8v as u32)) & 0xFFu32\n";
        out << "    var f32v: f32 = 1.5f32 + 2.25f32\n";
        out << "    acc += sl[0] + (u16v as i64) + (u32v as i64) + (f32v as i64) + (fa.len as i64)\n";
        if (genStaticsMethods) {
            out << "    var fp: func(i64) -> i64 = pipe_inc\n";
            out << "    acc += fp(acc)\n";
        }
        out << "    acc += match (acc & 7)" << openBlk();
        out << "        case 0: 10\n        case 1: 20\n        case 2: 30\n        else: 40\n";
        out << closeBlk("    ");
    }
    if (genErrorEdge) {
        // Targeted Sema / Memory / Const / Hint diagnostic branch probes (~12% of synth runs)
        switch (bs.range(14)) {
        case 0: out << "    var bad_ty: i64 = true\n"; break;
        case 1: out << "    immut_v := 5\n    immut_v = 6\n"; break;
        case 2: out << "    _ := undeclared_ident_xyz + 1\n"; break;
        case 3: out << "    _ := vec_norm(123)\n"; break;
        case 4: out << "    acc += match acc {\n        case 1: 2\n    }\n"; break;
        case 5: out << "    var fbad: f64 = 1.0\n    _ := fbad & 1.0\n"; break;
        case 6: out << "    @unroll(999999) for i in 0..4 {\n        acc += i\n    }\n"; break;
        case 7: out << "    break\n"; break;
        case 8: out << "    continue @missing_lbl\n"; break;
        case 9: out << "    _ := Vec2 { x: 1 }\n"; break;
        case 10: out << "    _ := vec_norm()\n"; break;
        case 11: out << "    var pnull: *i64 = null\n    _ := *pnull + 1\n"; break;
        case 12: out << "    acc += if true then 1 else false\n"; break;
        default: break;
        }
    }
    if (genLowLevel) {
        if (llKind == 0) {
            out << "    acc += ll_vm(0)\n";
        } else if (llKind == 1) {
            out << "    acc += ll_simd(acc as i32)\n";
        } else if (llKind == 2) {
            out << "    acc += ll_bits(black_box(acc as u64), acc > 0)\n";
        } else if (llKind == 3) {
            out << "    var ll_d: i64 = 0\n    ll_s: i64 := 7\n";
            out << "    acc += ll_tail(5, 0) + ll_noalias(&mut ll_d, &ll_s)\n";
        } else if (llKind == 4) {
            out << "    acc += ll_atomics()\n";
        } else if (llKind == 5) {
            out << "    acc += ll_simd_ext(2.0f32)\n";
        } else {
            out << "    var ll_d2: i64 = 0\n    ll_s2: i64 := 9\n";
            out << "    acc += ll_hints_io(&mut ll_d2, &ll_s2)\n";
        }
    }
    if (genContractsAndCrit) {
        out << "    z3_arr: [4]i64 := [1, 2, 3, 4]\n";
        if (z3Kind == 0) {
            out << "    acc += z3_arr[z3_clamp(acc, 4)]\n";
        } else if (z3Kind == 1) {
            out << "    acc += z3_list_sum()\n";
        } else if (z3Kind == 2) {
            out << "    acc += z3_crit_scan(z3_arr[..])\n";
            out << "    @critical" << openBlk();
            out << "        var pad_c: i64 = acc\n        acc = pad_c + 1\n";
            out << closeBlk("    ");
        } else if (z3Kind == 3) {
            out << "    sl_i := z3_trusted_slot(acc, 4)\n";
            out << "    acc += z3_arr[sl_i] + z3_ring(z3_arr[..], acc, 4)\n";
            out << "    @trusted" << openBlk();
            out << "        acc = acc + z3_arr[0]\n";
            out << closeBlk("    ");
        } else if (z3Kind == 4) {
            out << "    bi := z3_bsearch(z3_arr[..], 3)\n";
            out << "    if bi >= 0 && bi < 4 { acc += z3_arr[bi] }\n";
        } else if (z3Kind == 5) {
            out << "    acc += z3_find_best(z3_arr[..], 3)\n";
        } else if (z3Kind == 6) {
            out << "    var z3_dst: [8]i64 = [0, 0, 0, 0, 0, 0, 0, 0]\n";
            out << "    acc += z3_merge_sum(z3_arr[..], z3_arr[..], z3_dst[..])\n";
        } else if (z3Kind == 7) {
            out << "    acc += z3_lut_read(z3_arr[..], acc & 3)\n";
        } else if (z3Kind == 8) {
            out << "    acc += z3_subslice_loop(z3_arr[..])\n";
        } else {
            out << "    acc += z3_two_ptr(z3_arr[..])\n";
        }
    }

    // Guarded match (`match:`) + labeled loop
    if (bs.coin(1, 3)) {
        out << "    acc += match" << openBlk();
        out << "        case acc > 10: 1\n        case acc < 0: -1\n        else: 0\n";
        out << closeBlk("    ");
    }
    if (genErrHandling) {
        out << "    acc += fuzz_run_errs(acc)\n";
    }
    if (genMetaReflect) {
        out << "    mr := MetaRec { a: acc, b: 3i32, flag: true }\n";
        out << "    acc += meta_sum(&mr)\n";
    }
    if (bs.coin(1, 4)) {
        out << "    @outer: for i in 0..4" << openBlk();
        out << "        for j in 0..4" << openBlk();
        out << "            if i + j > 4 {\n                break @outer\n            }\n";
        out << "            acc += j\n";
        out << closeBlk("        ");
        out << closeBlk("    ");
    }
    out << "    return (acc & 127) as i32" << semi << "\n";
    out << closeBlk("");
    return out.str();
}

} // namespace stag::fuzz
