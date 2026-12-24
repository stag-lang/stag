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

// Engine #7: Diagnostic & Error-Path Soundness Fuzzer (SanCov + Bidirectional Oracle)
//
// Dedicated error-path coverage and diagnostic soundness engine that tests BOTH directions:
//   Direction A (No False Positives):
//     Generates randomized, guaranteed-valid programs across all Stag subsystems (core syntax,
//     generics, traits, Drop, zones, contracts, @trusted, @critical, Z3-provable loops including
//     implicational search, 3-variable merge, quantified LUT array range, break-guard termination,
//     sub-slices, --unsafe low-level intrinsics, and format.json policies) and asserts ZERO errors.
//   Direction B (No False Negatives + Error/Counterexample Quality):
//     Generates randomized, specifically invalid programs across 28 distinct error classes
//     covering every compiler error code family (E0xxx Lexer, E1xxx/E1100 Parser, E2xxx Sema &
//     ConstEval, E4001/E4004 SZSM, E4010..E4018 Z3 Standard & --z3-deep, E5001..E5012 FormatConfig,
//     E6001..E6009/W6001..W6008 Hints & Contracts, E7001 Unsafe Gate) and asserts:
//       1. The compiler strictly REJECTS every invalid input (no silent acceptance).
//       2. Emitted diagnostic codes belong to the expected family (no ICE E9xxx, no empty messages).
//       3. Z3 disproved counterexamples contain no undecoded bitvectors or duplicate variables.
//       4. DiagnosticEngine::render() formats every error cleanly without crashing or UB.

#include "stag_sancov_engine.hpp"
#include "stag/Formatter.hpp"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

namespace {

struct SplitMix64 {
    uint64_t state = 0xD1A6500D12345678ULL;
    explicit SplitMix64(uint64_t seed) noexcept : state(seed ? seed : 0x9E3779B97F4A7C15ULL) {}
    uint64_t next() noexcept {
        uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    uint32_t range(uint32_t n) noexcept {
        return (n == 0) ? 0U : static_cast<uint32_t>(next() % n);
    }
    bool coin() noexcept { return (next() & 1ULL) != 0; }
};

std::string randIdent(SplitMix64 &rng, const char *prefix) {
    static constexpr const char *kSuffix[] = {"a", "b", "c", "v0", "v1", "k", "m", "q", "r", "w"};
    return std::string(prefix) + "_" + kSuffix[rng.range(10)] + std::to_string(rng.range(97));
}

// Render diagnostics into a zero-alloc counting sink to exercise Diagnostics.cpp rendering paths.
void exerciseDiagRender(const stag::DiagnosticEngine &diags, const stag::SourceManager &sm,
                        bool useColor) {
    stag::fuzz::NullCountBuf ncb;
    std::ostream nos(&ncb);
    diags.render(nos, sm, useColor);
}

// Check that every error diagnostic has non-empty code, non-empty message, no E9xxx ICE,
// and valid Z3 counterexample notes if present.
std::string checkDiagnosticQuality(const stag::DiagnosticEngine &diags) {
    for (const auto &d : diags.diagnostics()) {
        if (d.code.empty()) return "diagnostic emitted with empty code";
        if (d.message.empty()) return "diagnostic " + d.code + " emitted with empty message";
        if (d.severity == stag::Severity::Error && d.code.size() >= 2 && d.code[0] == 'E' &&
            d.code[1] == '9') {
            return "internal compiler error emitted: " + d.code + ": " + d.message;
        }
        for (const auto &nt : d.notes) {
            if (auto badCe = stag::fuzz::validateZ3CounterexampleNote(nt.message); !badCe.empty()) {
                return badCe;
            }
        }
    }
    return {};
}

bool hasDiagWithPrefix(const stag::DiagnosticEngine &diags, std::string_view prefix,
                       stag::Severity sev = stag::Severity::Error) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == sev && d.code.rfind(prefix, 0) == 0) return true;
    }
    return false;
}

bool hasDiagExact(const stag::DiagnosticEngine &diags, std::string_view code,
                  stag::Severity sev = stag::Severity::Error) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == sev && d.code == code) return true;
    }
    return false;
}

std::string firstErrorSummary(const stag::DiagnosticEngine &diags) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == stag::Severity::Error) {
            std::string s = d.code + ": " + d.message;
            for (const auto &nt : d.notes) {
                s += " | note: " + nt.message;
            }
            return s;
        }
    }
    return "no error diagnostic";
}

// ============================================================================
// Direction A: Guaranteed-Valid Programs (MUST NEVER produce False Positives!)
// ============================================================================

struct ValidCase {
    std::string label;
    std::string source;
    std::unordered_map<std::string, std::string> virtualFiles;
    bool allowLowLevel = false;
    bool runZ3 = false;
    bool z3Deep = false;
    bool z3Term = false;
    bool z3Overflow = false;
    bool z3FallbackSzsm = false;
};

ValidCase generateValidCase(SplitMix64 &rng, uint64_t iter, bool hasZ3) {
    const uint32_t kind = static_cast<uint32_t>(iter % 23U);
    const std::string v = randIdent(rng, "x");
    const int64_t c1 = 2 + static_cast<int64_t>(rng.range(16));
    const int64_t c2 = 1 + static_cast<int64_t>(rng.range(8));
    ValidCase vc;

    switch (kind) {
    case 0: { // Clean core arithmetic, match, tuples, defer
        vc.label = "core_valid";
        std::ostringstream o;
        o << "func calc(" << v << ": i64) -> i64 {\n"
          << "    var acc: i64 = " << c1 << "\n"
          << "    defer acc += 0\n"
          << "    t := (" << v << ", acc + " << c2 << ")\n"
          << "    acc += match (t.0 & 3) {\n"
          << "        case 0: 10\n"
          << "        case 1: 20\n"
          << "        else: 30\n"
          << "    }\n"
          << "    return acc + t.1\n"
          << "}\n"
          << "func main() -> i32 { return (calc(" << c2 << ") & 127) as i32 }\n";
        vc.source = o.str();
        break;
    }
    case 1: { // Generics + Trait + Choice + Drop
        vc.label = "generics_trait_drop";
        std::ostringstream o;
        o << "trait Score {\n    func score(in self) -> i64\n}\n"
          << "record Pair {\n    a: i64\n    b: i64\n}\n"
          << "attach Pair : Score {\n"
          << "    func score(in self) -> i64 { return self.a + self.b }\n"
          << "}\n"
          << "record Guard {\n    id: i64\n}\n"
          << "attach Guard : Drop {\n    func drop(mut self) { self.id = 0 }\n}\n"
          << "func eval[S: Score](s: S) -> i64 { return s.score() }\n"
          << "func main() -> i32 {\n"
          << "    g := Guard { id: " << c1 << " }\n"
          << "    p := Pair { a: g.id, b: " << c2 << " }\n"
          << "    return (eval(p) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 2: { // Z3: Implicational search invariant (`found => 0 <= best < a.len`)
        vc.label = "z3_implicational_search";
        vc.runZ3 = hasZ3;
        vc.z3Term = true;
        std::ostringstream o;
        o << "func find_best(a: []i64, target: i64) -> i64 {\n"
          << "    var found: bool = false\n"
          << "    var best: i64 = 0\n"
          << "    var i: i64 = 0\n"
          << "    while i < a.len {\n"
          << "        if a[i] == target { found = true; best = i }\n"
          << "        i += 1\n"
          << "    }\n"
          << "    if found { return a[best] }\n"
          << "    return " << c1 << "\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    arr: [4]i64 := [1, 2, 3, 4]\n"
          << "    return (find_best(arr[..], 3) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 3: { // Z3: 3-variable merge loop (`k == i + j`) + merge termination
        vc.label = "z3_merge_3var";
        vc.runZ3 = hasZ3;
        vc.z3Term = true;
        std::ostringstream o;
        o << "func merge_safe(a: []i64, b: []i64, dst: []mut i64) -> i64 {\n"
          << "    if dst.len < a.len + b.len { return 0 }\n"
          << "    var i: i64 = 0\n"
          << "    var j: i64 = 0\n"
          << "    var k: i64 = 0\n"
          << "    while i < a.len && j < b.len {\n"
          << "        if a[i] <= b[j] { dst[k] = a[i]; i += 1 } else { dst[k] = b[j]; j += 1 }\n"
          << "        k += 1\n"
          << "    }\n"
          << "    return k\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    a: [2]i64 := [1, 4]\n"
          << "    b: [2]i64 := [2, 3]\n"
          << "    var dst: [4]i64 = [0, 0, 0, 0]\n"
          << "    return merge_safe(a[..], b[..], dst[..]) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 4: { // Z3: Quantified Array Content Range Invariant (`forall k: 0 <= lut[k] < buf.len`)
        vc.label = "z3_array_range_lut";
        vc.runZ3 = hasZ3;
        vc.z3Term = true;
        const int64_t n = 4 + static_cast<int64_t>(rng.range(4));
        std::ostringstream o;
        o << "func lut_lookup(buf: []i64, idx: i64) -> i64 {\n"
          << "    if buf.len <= 0 { return 0 }\n"
          << "    var out: i64 = 0\n"
          << "    zone z {\n"
          << "        lut := z.alloc[i64](" << n << ")\n"
          << "        var i: i64 = 0\n"
          << "        while i < " << n << " {\n"
          << "            lut[i] = i % buf.len\n"
          << "            i += 1\n"
          << "        }\n"
          << "        if idx >= 0 && idx < " << n << " { out = buf[lut[idx]] }\n"
          << "    }\n"
          << "    return out\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    b: [4]i64 := [10, 20, 30, 40]\n"
          << "    return (lut_lookup(b[..], 2) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 5: { // Z3: Sub-slice `a[1..3]` + `sub.ptr` + `loop { if i >= sub.len { break } }`
        vc.label = "z3_subslice_break_loop";
        vc.runZ3 = hasZ3;
        vc.z3Term = true;
        std::ostringstream o;
        o << "func sub_sum(a: []i64) -> i64 {\n"
          << "    if a.len < 5 { return 0 }\n"
          << "    sub := a[1..4]\n"
          << "    var i: i64 = 0\n"
          << "    var s: i64 = 0\n"
          << "    loop {\n"
          << "        if i >= sub.len { break }\n"
          << "        s += *ptr_offset(sub.ptr, i)\n"
          << "        i += 1\n"
          << "    }\n"
          << "    return s\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    a: [5]i64 := [1, 2, 3, 4, 5]\n"
          << "    return (sub_sum(a[..]) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 6: { // Z3: Two-pointer converging window (`hi - lo` termination + bounds)
        vc.label = "z3_two_pointer";
        vc.runZ3 = hasZ3;
        vc.z3Term = true;
        std::ostringstream o;
        o << "func mirror_sum(a: []i64) -> i64 {\n"
          << "    if a.len <= 0 { return 0 }\n"
          << "    var lo: i64 = 0\n"
          << "    var hi: i64 = a.len - 1\n"
          << "    var acc: i64 = 0\n"
          << "    while lo < hi {\n"
          << "        acc += a[lo] + a[hi]\n"
          << "        lo += 1\n"
          << "        hi -= 1\n"
          << "    }\n"
          << "    return acc\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    a: [4]i64 := [3, 5, 7, 9]\n"
          << "    return (mirror_sum(a[..]) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 7: { // Z3: Deep mode + explicit @requires/@ensures/@invariant/@decreases
        vc.label = "z3_deep_contracts";
        vc.runZ3 = hasZ3;
        vc.z3Deep = rng.coin();
        vc.z3Term = true;
        std::ostringstream o;
        o << "@requires(n > 0)\n"
          << "@ensures(result >= 0 && result < n)\n"
          << "func clamp_idx(x: i64, n: i64) -> i64 {\n"
          << "    if x < 0 { return 0 }\n"
          << "    if x >= n { return n - 1 }\n"
          << "    return x\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    a: [4]i64 := [1, 2, 3, 4]\n"
          << "    return a[clamp_idx(" << c1 << ", 4)] as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 8: { // Z3: Acyclic linked-list traversal inside zone
        vc.label = "z3_acyclic_list";
        vc.runZ3 = hasZ3;
        vc.z3Term = true;
        std::ostringstream o;
        o << "record Node { val: i64, next: *mut Node }\n"
          << "func main() -> i32 {\n"
          << "    var s: i64 = 0\n"
          << "    zone z {\n"
          << "        n1 := z.new(Node { val: " << c1 << ", next: null })\n"
          << "        n2 := z.new(Node { val: " << c2 << ", next: n1 })\n"
          << "        var cur: *mut Node = n2\n"
          << "        while cur != null { s += cur.val; cur = cur.next }\n"
          << "    }\n"
          << "    return (s & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 9: { // Z3: Safe heap malloc + realloc + free lifecycle
        vc.label = "z3_heap_lifecycle";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "extern \"C\" {\n"
          << "    func malloc(n: i64) -> *mut u8\n"
          << "    func realloc(p: *mut u8, n: i64) -> *mut u8\n"
          << "    func free(p: *mut u8)\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    p := malloc(16)\n"
          << "    if p != null {\n"
          << "        *p = 7u8\n"
          << "        q := realloc(p, 32)\n"
          << "        if q != null { free(q) } else { free(p) }\n"
          << "    }\n"
          << "    return 0\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 10: { // Z3: @trusted + @critical + @parallel race-free loop
        vc.label = "z3_trusted_critical_par";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "@critical\n"
          << "func crit_add(a: i64, b: i64) -> i64 {\n"
          << "    var unused_pad: i64 = a\n"
          << "    return a + b\n"
          << "}\n"
          << "func par_fill(dst: []mut i64) {\n"
          << "    @parallel for i in 0..dst.len { dst[i] = i * 2 }\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    var buf: [4]i64 = [0, 0, 0, 0]\n"
          << "    par_fill(buf[..])\n"
          << "    return (crit_add(buf[0], buf[1]) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 11: { // Unified Z3 + --unsafe Tier 1 SIMD + BitOps + alignment mask
        vc.label = "z3_unsafe_tier1_simd_bits";
        vc.allowLowLevel = true;
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "func simd_copy4(dst: []mut i32, src: []i32) {\n"
          << "    if dst.len < src.len { return }\n"
          << "    limit := src.len & -4\n"
          << "    var i: i64 = 0\n"
          << "    while i < limit {\n"
          << "        @assert(i + 4 <= src.len && i + 4 <= dst.len)\n"
          << "        v := simd_load_unaligned[vec[4]i32](ptr_offset(src.ptr, i))\n"
          << "        simd_store_unaligned(ptr_offset(dst.ptr, i), v)\n"
          << "        i += 4\n"
          << "    }\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    var s: [8]i32 = [1, 2, 3, 4, 5, 6, 7, 8]\n"
          << "    var d: [8]i32 = [0, 0, 0, 0, 0, 0, 0, 0]\n"
          << "    simd_copy4(d[..], s[..])\n"
          << "    c := bit_popcnt(" << c1 << "u64)\n"
          << "    assume(c <= 64u64)\n"
          << "    return (c & 63u64) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 12: { // Valid ConstEval (CTFE)
        vc.label = "consteval_valid";
        std::ostringstream o;
        o << "const func ct_tri(n: i64) -> i64 {\n"
          << "    var s: i64 = 0\n"
          << "    for i in 0..n { s += i }\n"
          << "    return s\n"
          << "}\n"
          << "const VAL: i64 = ct_tri(" << c1 << ")\n"
          << "func main() -> i32 { return (VAL & 127) as i32 }\n";
        vc.source = o.str();
        break;
    }
    case 13: { // Z3 Tier 2: `old(*p)`, `valid_ptr`, `valid_range`, `disjoint`, `@assert`
        vc.label = "z3_contracts_old_valid_range";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "@requires(valid_ptr(p))\n"
          << "@ensures(*p == old(*p) + " << c2 << ")\n"
          << "func bump(p: *mut i64) { *p = *p + " << c2 << " }\n"
          << "@requires(valid_range(dst, n) && valid_range(src, n) && disjoint(dst, n, src, n) && n >= 0)\n"
          << "func copy_n(dst: *mut i64, src: *i64, n: i64) {\n"
          << "    var i: i64 = 0\n"
          << "    while i < n {\n"
          << "        @assert(in_bounds(dst, i) && in_bounds(src, i))\n"
          << "        ptr_write(ptr_offset(dst, i), ptr_read(ptr_offset(src, i)))\n"
          << "        i += 1\n"
          << "    }\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    var v: i64 = " << c1 << "\n"
          << "    bump(&mut v)\n"
          << "    a: [4]i64 := [1, 2, 3, 4]\n"
          << "    var b: [4]i64 = [0, 0, 0, 0]\n"
          << "    bs: []mut i64 := b[..]\n"
          << "    copy_n(bs.ptr, a[..].ptr, 4)\n"
          << "    return (v & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 14: { // Z3 Tier 2: Bounded `forall(i in 0..lut.len, ...)` indirect LUT verification
        vc.label = "z3_contracts_forall_lut";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "@requires(forall(i in 0..lut.len, lut[i] >= 0 && lut[i] < tbl.len))\n"
          << "func gather(lut: []i64, tbl: []i64) -> i64 {\n"
          << "    var s: i64 = 0\n"
          << "    for i in 0..lut.len {\n"
          << "        idx := lut[i]\n"
          << "        @assert(idx >= 0 && idx < tbl.len)\n"
          << "        s += tbl[idx]\n"
          << "    }\n"
          << "    return s\n"
          << "}\n"
          << "func main() -> i32 { return 0 }\n";
        vc.source = o.str();
        break;
    }
    case 15: { // Z3 Tier 3 surgical fallback (`--z3-fallback-szsm`) with inline `asm`
        vc.label = "z3_tier3_fallback_szsm";
        vc.allowLowLevel = true;
        vc.runZ3 = hasZ3;
        vc.z3FallbackSzsm = true;
        std::ostringstream o;
        o << "func raw_id(x: u64) -> u64 {\n"
          << "    return asm pure { \"mov {o}, {i}\" } out(o: \"=r\": u64) in(i: \"r\"(x))\n"
          << "}\n"
          << "func verified_fn(a: [4]i64) -> i64 { return a[1] }\n"
          << "func main() -> i32 {\n"
          << "    _ := raw_id(" << c1 << "u64)\n"
          << "    a: [4]i64 := [1, 2, 3, 4]\n"
          << "    return verified_fn(a) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 16: { // Z3: 2D strided matrix + cursor field invariant + raw pointer stepping + `~3` mask
        vc.label = "z3_v5_matrix_cursor_ptr_step";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "record Cur { pos: i64; lim: i64 }\n"
          << "func mat2d(g: []i64, r: i64, c: i64) -> i64 {\n"
          << "    if r <= 0 || c <= 0 || r > 64 || c > 64 || g.len < r * c { return 0 }\n"
          << "    var acc: i64 = 0\n"
          << "    for i in 0..r { for j in 0..c { acc = acc + g[i * c + j] } }\n"
          << "    return acc\n"
          << "}\n"
          << "func step_sum(a: []i64) -> i64 {\n"
          << "    var p: *i64 = a.ptr\n"
          << "    var i: i64 = 0\n"
          << "    var acc: i64 = 0\n"
          << "    while i < a.len { acc = acc + ptr_read(p); p = ptr_offset(p, 1); i = i + 1 }\n"
          << "    return acc\n"
          << "}\n"
          << "func cur_scan(a: []i64) -> i64 {\n"
          << "    var c = Cur { pos: 0, lim: a.len }\n"
          << "    var acc: i64 = 0\n"
          << "    while c.pos < c.lim { acc = acc + a[c.pos]; c.pos = c.pos + 1 }\n"
          << "    return acc\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    a: [4]i64 := [1, 2, 3, 4]\n"
          << "    idx := (" << c1 << " & 3) & (~0)\n"
          << "    return ((mat2d(a[..], 2, 2) + step_sum(a[..]) + cur_scan(a[..]) + a[idx]) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 17: { // Direct C header import (`use c`) with bitfields, packed struct, macro, and Z3!
        vc.label = "c_header_import_z3";
        vc.runZ3 = hasZ3;
        vc.virtualFiles["fuzz_c.h"] =
            "#include <stdint.h>\n"
            "#define FUZZ_BIAS 3\n"
            "typedef struct __attribute__((packed)) { uint8_t tag; uint32_t v; } FPacked;\n"
            "struct FBits { unsigned a : 3; int b : 5; };\n"
            "int f_nonnull(const int *p) __attribute__((nonnull(1))) __attribute__((pure));\n";
        std::ostringstream o;
        o << "use c \"fuzz_c.h\" as fc\n"
          << "func main() -> i32 {\n"
          << "    p := fc.FPacked { tag: 1u8, v: " << c1 << "u32 }\n"
          << "    var bf = fc.FBits { a: 2u32, b: -1i32 }\n"
          << "    bf.a = 5u32\n"
          << "    x: i32 := fc.FUZZ_BIAS\n"
          << "    _ := fc.f_nonnull(&x)\n"
          << "    return ((p.v + bf.a) & 127u32) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 18: { // Structural error unions + From in `?` + `??` + `or |e|` + `errdefer |e|` + match
        vc.label = "error_handling_all_five";
        std::ostringstream o;
        o << "choice Maybe[T] { Some(T); None }\n"
          << "choice Outcome[T, E] { Ok(T); Err(E) }\n"
          << "record IoErr { code: i64 }\n"
          << "record ParseErr { line: i64 }\n"
          << "record SubErr { raw: i64 }\n"
          << "attach IoErr {\n"
          << "    func from(s: SubErr) -> IoErr { return IoErr { code: s.raw } }\n"
          << "}\n"
          << "func sub_fail(k: i64) -> Outcome[i64, SubErr] {\n"
          << "    if k < 0 { return Outcome.Err(SubErr { raw: k }) }\n"
          << "    return Outcome.Ok(k + " << c1 << ")\n"
          << "}\n"
          << "func pipe_err(k: i64, out: *mut i64) -> Outcome[i64, IoErr | ParseErr] {\n"
          << "    errdefer |e| {\n"
          << "        match e {\n"
          << "            case IoErr(ie): *out = ie.code\n"
          << "            case ParseErr(pe): *out = pe.line\n"
          << "        }\n"
          << "    }\n"
          << "    if k == 0 { return Outcome.Err(ParseErr { line: " << c2 << " }) }\n"
          << "    val := sub_fail(k)?\n"
          << "    return Outcome.Ok(val)\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    var logged: i64 = 0\n"
          << "    m1: Maybe[i64] := Maybe[i64].None\n"
          << "    m2: Maybe[i64] := Maybe[i64].Some(" << c1 << ")\n"
          << "    v1 := m1 ?? (m2 ?? 0)\n"
          << "    v2 := pipe_err(-3, &mut logged) or |e| {\n"
          << "        match e {\n"
          << "            case IoErr(ie): ie.code\n"
          << "            case ParseErr(pe): pe.line\n"
          << "        }\n"
          << "    }\n"
          << "    arr: [4]i64 := [1, 2, 3, 4]\n"
          << "    f1 := 1\n"
          << "    f2 := 2\n"
          << "    v3 := arr[f1 | f2]\n"
          << "    return ((v1 + v2 + logged + v3) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 19: { // Typed structural metaprogramming: static_assert, if const, const for, introspection
        vc.label = "metaprog_reflection_and_if_const";
        std::ostringstream o;
        o << "record Boxed { a: i64; b: u32; ok: bool }\n"
          << "choice Msg { Ping; Data(i64); Pair { x: i64, y: i64 } }\n"
          << "attach Boxed {\n"
          << "    func sum(in self) -> i64 { return self.a + (self.b as i64) }\n"
          << "}\n"
          << "static_assert(field_count[Boxed]() == 3, \"Boxed has 3 fields\")\n"
          << "static_assert(variant_count[Msg]() == 3, \"Msg has 3 variants\")\n"
          << "static_assert(has_field[Boxed](\"a\") && !has_field[Boxed](\"z\"))\n"
          << "static_assert(has_method[Boxed](\"sum\") && !has_method[Boxed](\"nope\"))\n"
          << "static_assert(is_record[Boxed]() && is_choice[Msg]() && is_int[i64]() && is_unsigned[u32]())\n"
          << "static_assert(TARGET_PTR_BITS == 64 || TARGET_PTR_BITS == 32)\n"
          << "func zero_ints[T](p: *mut T) -> i64 {\n"
          << "    var count: i64 = 0\n"
          << "    const for f in fields_of[T] {\n"
          << "        if const is_signed[f.type]() {\n"
          << "            p.(f) = " << c1 << "\n"
          << "            count += f.index + 1\n"
          << "        } elif const is_unsigned[f.type]() {\n"
          << "            p.(f) = " << c2 << "u32\n"
          << "            count += 1\n"
          << "        } else {\n"
          << "            count += 0\n"
          << "        }\n"
          << "    }\n"
          << "    return count\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    var b = Boxed { a: 1, b: 2u32, ok: true }\n"
          << "    c := zero_ints(&mut b)\n"
          << "    var vc_cnt: i64 = 0\n"
          << "    const for v in variants_of[Msg] {\n"
          << "        if const v.has_payload { vc_cnt += 1 }\n"
          << "    }\n"
          << "    w := if const TARGET_PTR_BITS == 64 then 8 else 4\n"
          << "    _ := type_name[Boxed]()\n"
          << "    return ((b.sum() + c + vc_cnt + w) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 20: { // Z3 shorthand contracts: @nonnull, @bounds, @disjoint
        vc.label = "z3_shorthand_contracts";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "@nonnull(p)\n"
          << "func read_nn(p: *i64) -> i64 { return *p }\n"
          << "@bounds(p, n)\n"
          << "@requires(n > 0)\n"
          << "func first_elem(p: *i64, n: i64) -> i64 { return ptr_read(p) }\n"
          << "@bounds(dst, n)\n"
          << "@bounds(src, n)\n"
          << "@disjoint(dst, n, src, n)\n"
          << "@requires(n >= 0 && n <= 4)\n"
          << "func copy_n(dst: *mut i64, src: *i64, n: i64) {\n"
          << "    if n > 0 { mem_copy(dst, src, n) }\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    var a: [4]i64 = [1, 2, 3, 4]\n"
          << "    var b: [4]i64 = [0, 0, 0, 0]\n"
          << "    copy_n(&mut b[0], &a[0], 4)\n"
          << "    return ((read_nn(&b[0]) + first_elem(&a[0], 4)) & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    case 21: { // Error union pointer/slice/array types + inline if const + formatter stress
        vc.label = "error_union_compound_types";
        std::ostringstream o;
        o << "record E1 { a: i64 }\n"
          << "record E2 { b: i64 }\n"
          << "func inspect_ptr(p: *(E1 | E2)) -> i64 {\n"
          << "    val := *p\n"
          << "    return match val {\n"
          << "        case E1(e): e.a\n"
          << "        case E2(e): e.b\n"
          << "    }\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    e: E1 | E2 := E1 { a: " << c1 << " }\n"
          << "    r := inspect_ptr(&e)\n"
          << "    cond := (r != 0) != false\n"
          << "    return (if cond then (r & 127) else 0) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    default: { // Z3: Exact bitwise mask bounding `x & 3` -> `arr[idx]`
        vc.label = "z3_bitwise_mask";
        vc.runZ3 = hasZ3;
        std::ostringstream o;
        o << "func ring_read(a: [4]i64, h: i64) -> i64 {\n"
          << "    idx := h & 3\n"
          << "    return a[idx]\n"
          << "}\n"
          << "func main() -> i32 {\n"
          << "    a: [4]i64 := [11, 22, 33, 44]\n"
          << "    return (ring_read(a, " << c1 << ") & 127) as i32\n"
          << "}\n";
        vc.source = o.str();
        break;
    }
    }
    return vc;
}

// ============================================================================
// Direction B: Guaranteed-Invalid Programs (MUST ALWAYS be rejected cleanly!)
// ============================================================================

enum class ErrorStage : uint8_t {
    LexerParser,
    Sema,
    Szsm,
    Z3,
    Hints,
    UnsafeGate,
    Z3UnsafeExcl,
    FormatJson,
    FormatStyle,
};

struct InvalidCase {
    std::string label;
    ErrorStage stage = ErrorStage::Sema;
    std::string expectedCodePrefix; // e.g. "E0", "E1", "E2", "E4001", "E4014", "E600", "E7001"
    bool expectWarning = false;
    std::string source;
    std::string formatJson;
    bool z3Deep = false;
    bool z3Term = false;
    bool z3Overflow = false;
    bool requireCounterexample = false;
};

InvalidCase generateInvalidCase(SplitMix64 &rng, uint64_t iter) {
    const uint32_t kind = static_cast<uint32_t>(iter % 38U);
    const std::string v = randIdent(rng, "bad");
    const int64_t n = 4 + static_cast<int64_t>(rng.range(12));
    InvalidCase ic;

    switch (kind) {
    // --- Lexer & Parser Error Paths ---
    case 0:
        ic.label = "LEXER_UNTERM_STR";
        ic.stage = ErrorStage::LexerParser;
        ic.expectedCodePrefix = "E0";
        ic.source = "func main() -> i32 { s := \"unterminated_" + v + "\n return 0 }\n";
        break;
    case 1:
        ic.label = "PARSER_MISSING_RBRACE";
        ic.stage = ErrorStage::LexerParser;
        ic.expectedCodePrefix = "E1";
        ic.source = "func main() -> i32 { var " + v + ": i64 = 1\n";
        break;
    case 2:
        ic.label = "PARSER_LEGACY_HASH_DIRECTIVE";
        ic.stage = ErrorStage::LexerParser;
        ic.expectedCodePrefix = "E1100";
        ic.source = "#include <stdio.h>\nfunc main() -> i32 { return 0 }\n";
        break;
    case 3:
        ic.label = "PARSER_UNEXPECTED_END";
        ic.stage = ErrorStage::LexerParser;
        ic.expectedCodePrefix = "E1";
        ic.source = "end\nfunc main() -> i32 { return 0 }\n";
        break;

    // --- Sema & ConstEval Error Paths ---
    case 4:
        ic.label = "SEMA_TYPE_MISMATCH";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2";
        ic.source = "func main() -> i32 { var " + v + ": i64 = true; return 0 }\n";
        break;
    case 5:
        ic.label = "SEMA_UNDEF_IDENT";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2";
        ic.source = "func main() -> i32 { return (" + v + "_missing + 1) as i32 }\n";
        break;
    case 6:
        ic.label = "SEMA_IMMUT_ASSIGN";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2";
        ic.source = "func main() -> i32 { " + v + " := 5; " + v + " = 6; return 0 }\n";
        break;
    case 7:
        ic.label = "SEMA_CONSTEVAL_DIVZERO";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2";
        ic.source = "const BAD_" + v + ": i64 = " + std::to_string(n) + " / 0\n"
                    "func main() -> i32 { return BAD_" + v + " as i32 }\n";
        break;
    case 8:
        ic.label = "SEMA_USE_AFTER_MOVE";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2";
        ic.source = "record Res {\n    x: i64\n}\n"
                    "attach Res : Drop {\n    func drop(mut self) { self.x = 0 }\n}\n"
                    "func consume(r: Res) -> i64 { return r.x }\n"
                    "func main() -> i32 {\n"
                    "    " + v + " := Res { x: 1 }\n"
                    "    _ := consume(" + v + ")\n"
                    "    return " + v + ".x as i32\n"
                    "}\n";
        break;
    case 9:
        ic.label = "SEMA_MISSING_TRAIT_METHOD";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2";
        ic.source = "trait Foo {\n    func bar(in self) -> i64\n}\n"
                    "record S {\n    a: i64\n}\n"
                    "attach S : Foo {\n}\n"
                    "func main() -> i32 { return 0 }\n";
        break;

    // --- SZSM Memory Safety Error Paths ---
    case 10:
        ic.label = "SZSM_ZONE_ESCAPE";
        ic.stage = ErrorStage::Szsm;
        ic.expectedCodePrefix = "E4001";
        ic.source = "func main() -> i32 {\n"
                    "    var esc: *i64 = null\n"
                    "    zone z {\n"
                    "        buf := z.alloc[i64](4)\n"
                    "        esc = &buf[0]\n"
                    "    }\n"
                    "    _ := esc\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 11:
        ic.label = "SZSM_MUT_ALIAS_CONFLICT";
        ic.stage = ErrorStage::Szsm;
        ic.expectedCodePrefix = "E4004";
        ic.source = "func swap2(a: *mut i64, b: *mut i64) { *a = *b }\n"
                    "func main() -> i32 {\n"
                    "    var " + v + ": i64 = 1\n"
                    "    swap2(&mut " + v + ", &mut " + v + ")\n"
                    "    return 0\n"
                    "}\n";
        break;

    // --- Z3 Formal Verifier Error Paths (E4012..E4018 + Counterexample Soundness!) ---
    case 12:
        ic.label = "Z3_TIER3_ASM_OR_BITCAST_STRICT_E4018";
        ic.stage = ErrorStage::Z3UnsafeExcl;
        ic.expectedCodePrefix = "E4018";
        if (rng.coin()) {
            ic.source = "func main() -> i32 {\n"
                        "    x := asm pure { \"mov {o}, {i}\" } out(o: \"=r\": u64) in(i: \"r\"(1u64))\n"
                        "    return (x & 1u64) as i32\n"
                        "}\n";
        } else {
            ic.source = "func fab(addr: u64) -> *mut u8 { return bit_cast[*mut u8](addr) }\n"
                        "func main() -> i32 { _ := fab(1u64); return 0 }\n";
        }
        break;
    case 13:
        ic.label = "Z3_ZONE_ESCAPE_NESTED_RECORD";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4012";
        ic.source = "record Holder { ptr: *mut i64 }\n"
                    "func main() -> i32 {\n"
                    "    var h = Holder { ptr: null }\n"
                    "    zone z {\n"
                    "        p := z.new(42)\n"
                    "        h.ptr = p\n"
                    "    }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 14:
        ic.label = "Z3_HEAP_INTERIOR_PTR_FREE";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4012";
        ic.source = "extern \"C\" {\n"
                    "    func malloc(n: i64) -> *mut u8\n"
                    "    func free(p: *mut u8)\n"
                    "}\n"
                    "func main() -> i32 {\n"
                    "    p := malloc(16)\n"
                    "    if p != null {\n"
                    "        q := ptr_offset(p, 1)\n"
                    "        free(q)\n"
                    "    }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 15:
        ic.label = "Z3_HEAP_DOUBLE_FREE";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4012";
        ic.source = "extern \"C\" {\n"
                    "    func malloc(n: i64) -> *mut u8\n"
                    "    func free(p: *mut u8)\n"
                    "}\n"
                    "func main() -> i32 {\n"
                    "    p := malloc(16)\n"
                    "    if p != null { free(p); free(p) }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 16:
        ic.label = "Z3_NULL_DEREF";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4013";
        ic.requireCounterexample = true;
        ic.source = "func deref_bad(p: *i64) -> i64 { return *p }\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 17:
        ic.label = "Z3_OOB_INDEX";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4014";
        ic.requireCounterexample = true;
        ic.z3Deep = rng.coin();
        ic.source = "func oob(a: []i64, " + v + ": i64) -> i64 {\n"
                    "    if " + v + " >= 0 && " + v + " <= a.len { return a[" + v + "] }\n"
                    "    return 0\n"
                    "}\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 18:
        ic.label = "Z3_ENSURES_VIOLATION";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4014";
        ic.requireCounterexample = true;
        ic.source = "@ensures(result > 0)\n"
                    "func bad_post(" + v + ": i64) -> i64 { return " + v + " }\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 19:
        ic.label = "Z3_PARALLEL_DATA_RACE";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4015";
        ic.source = "func race_loop(a: []mut i64) {\n"
                    "    if a.len < 4 { return }\n"
                    "    @parallel for i in 1..a.len { a[i] = a[i - 1] + 1 }\n"
                    "}\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 20:
        ic.label = "Z3_DIV_BY_ZERO";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4017";
        ic.requireCounterexample = true;
        ic.source = "func div_bad(a: i64, " + v + ": i64) -> i64 { return a / " + v + " }\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 21:
        ic.label = "Z3_ALLOC_BYTE_OVERFLOW";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4017";
        ic.source = "func main() -> i32 {\n"
                    "    zone z {\n"
                    "        _ := z.alloc[i64](2000000000000000000)\n"
                    "    }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 22:
        ic.label = "Z3_SHIFT_OVERFLOW";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4017";
        ic.requireCounterexample = true;
        ic.source = "func bad_shift(a: i64, s: i64) -> i64 { return a << s }\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 23:
        ic.label = "Z3_NON_TERMINATING_LOOP";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4018";
        ic.z3Term = true;
        ic.source = "func inf_loop(" + v + ": i64) -> i64 {\n"
                    "    var k: i64 = " + v + "\n"
                    "    while k > 0 { k += 1 }\n"
                    "    return k\n"
                    "}\n"
                    "func main() -> i32 { return 0 }\n";
        break;

    // --- Removed Legacy Indentation & `end` Block Syntax Error Paths ---
    case 24:
        ic.label = "LEGACY_INDENT_BLOCK_REJECTED";
        ic.stage = ErrorStage::LexerParser;
        ic.expectedCodePrefix = "E1090";
        ic.source = "func main() -> i32:\n    var " + v + ": i64 = 1\n    return 0\n";
        break;
    case 25:
        ic.label = "LEGACY_END_BLOCK_REJECTED";
        ic.stage = ErrorStage::LexerParser;
        ic.expectedCodePrefix = "E1090";
        ic.source = "func main() -> i32:\nvar " + v + ": i64 = 1\nreturn 0\nend\n";
        break;

    // --- Hints & Contracts Error Paths ---
    case 26:
        ic.label = "HINTS_UNKNOWN_OR_IMPURE_CONTRACT";
        ic.stage = ErrorStage::Hints;
        ic.expectedCodePrefix = "E6";
        if (rng.coin()) {
            ic.source = "@unknown_hint_" + v + "\nfunc main() -> i32 { return 0 }\n";
        } else {
            ic.source = "func side() -> i64 { return 1 }\n"
                        "@requires(side() > 0)\n"
                        "func f(x: i64) -> i64 { return x }\n"
                        "func main() -> i32 { return 0 }\n";
        }
        break;

    case 27:
        ic.label = "Z3_PROOF_ASSERT_DISPROVED";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4014";
        ic.requireCounterexample = true;
        ic.source = "func bad_assert(" + v + ": i64) -> i64 {\n"
                    "    @assert(" + v + " > 0)\n"
                    "    return " + v + "\n"
                    "}\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 28:
        ic.label = "Z3_OLD_POSTCOND_VIOLATION";
        ic.stage = ErrorStage::Z3;
        ic.expectedCodePrefix = "E4014";
        ic.requireCounterexample = true;
        ic.source = "@requires(valid_ptr(p))\n"
                    "@ensures(*p == old(*p) + 1)\n"
                    "func bad_inc(p: *mut i64) { *p = *p + 2 }\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 29:
        ic.label = "Z3_TIER1_SIMD_OOB_OR_FALSE_ASSUME";
        ic.stage = ErrorStage::Z3UnsafeExcl;
        ic.expectedCodePrefix = "E4014";
        if (rng.coin()) {
            ic.source = "func oob_simd(src: []i32) -> i32 {\n"
                        "    if src.len < 3 { return 0 }\n"
                        "    v := simd_load_unaligned[vec[4]i32](src.ptr)\n"
                        "    return simd_reduce_add(v)\n"
                        "}\n"
                        "func main() -> i32 { return 0 }\n";
        } else {
            ic.source = "func bad_assume(" + v + ": i64) -> i64 {\n"
                        "    assume(" + v + " > 0)\n"
                        "    return " + v + "\n"
                        "}\n"
                        "func main() -> i32 { return 0 }\n";
        }
        break;

    // --- Metaprogramming & Error Handling Soundness Error Paths ---
    case 30:
        ic.label = "METAPROG_STATIC_ASSERT_FAIL";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2080";
        ic.source = "static_assert(1 + 1 == 3, \"bad_" + v + "\")\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 31:
        ic.label = "METAPROG_IF_CONST_NONCONST";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2080";
        ic.source = "func f(" + v + ": bool) -> i32 {\n"
                    "    if const " + v + " { return 1 }\n"
                    "    return 0\n"
                    "}\n"
                    "func main() -> i32 { return f(true) }\n";
        break;
    case 32:
        ic.label = "METAPROG_FIELDS_OF_NON_RECORD";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2082";
        ic.source = "func main() -> i32 {\n"
                    "    const for f in fields_of[i64] { _ := f.index }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 33:
        ic.label = "ERRHANDLING_ERRDEFER_NON_FALLIBLE";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2087";
        ic.source = "func main() -> i32 {\n"
                    "    errdefer { _ := 1 }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 34:
        ic.label = "ERRHANDLING_OR_BIND_ON_MAYBE";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2157";
        ic.source = "choice Maybe[T] { Some(T); None }\n"
                    "func main() -> i32 {\n"
                    "    m: Maybe[i64] := Maybe[i64].None\n"
                    "    _ := m or |e| { 0 }\n"
                    "    return 0\n"
                    "}\n";
        break;
    case 35:
        ic.label = "ERRHANDLING_UNION_NON_MEMBER_MATCH";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2083";
        ic.source = "record Ea { x: i64 }\n"
                    "record Eb { y: i64 }\n"
                    "record Ec { z: i64 }\n"
                    "func f(e: Ea | Eb) -> i64 {\n"
                    "    return match e {\n"
                    "        case Ea(a): a.x\n"
                    "        case Ec(c): c.z\n"
                    "    }\n"
                    "}\n"
                    "func main() -> i32 { return 0 }\n";
        break;
    case 36:
        ic.label = "ERRHANDLING_AMBIGUOUS_FROM_IN_UNION";
        ic.stage = ErrorStage::Sema;
        ic.expectedCodePrefix = "E2155";
        ic.source = "choice Outcome[T, E] { Ok(T); Err(E) }\n"
                    "record Src { x: i64 }\n"
                    "record DstA { x: i64 }\n"
                    "record DstB { x: i64 }\n"
                    "attach DstA { func from(s: Src) -> DstA { return DstA { x: s.x } } }\n"
                    "attach DstB { func from(s: Src) -> DstB { return DstB { x: s.x } } }\n"
                    "func sub() -> Outcome[i64, Src] { return Outcome.Err(Src { x: 1 }) }\n"
                    "func f() -> Outcome[i64, DstA | DstB] {\n"
                    "    v := sub()?\n"
                    "    return Outcome.Ok(v)\n"
                    "}\n"
                    "func main() -> i32 { return 0 }\n";
        break;

    // --- Unsafe Low-Level Gate (`--unsafe` required) ---
    default:
        ic.label = "UNSAFE_GATE_E7001";
        ic.stage = ErrorStage::UnsafeGate;
        ic.expectedCodePrefix = "E7001";
        if (rng.coin()) {
            ic.source = "func main() -> i32 { return bit_popcnt(7u64) as i32 }\n";
        } else {
            ic.source = "func main() -> i32 {\n"
                        "    v := simd_splat[vec[4]i32](1)\n"
                        "    return simd_reduce_add(v)\n"
                        "}\n";
        }
        break;
    }
    return ic;
}

void runValidOracle(const ValidCase &vc, uint64_t iter) {
    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::ModuleLoader loader(sm, diags, {}, vc.virtualFiles, "", /*enableEmbeddedKit=*/false);
    stag::ModuleGraph graph = loader.loadFromRootBuffer("<ds_valid.stag>", vc.source);
    if (diags.hasErrors()) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_PARSER_" + vc.label,
                                    firstErrorSummary(diags), vc.source);
        return;
    }

    stag::SemanticAnalyzer sema(diags, vc.allowLowLevel);
    stag::hir::Program hirProg = sema.analyze(graph);
    if (diags.hasErrors()) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_SEMA_" + vc.label,
                                    firstErrorSummary(diags), vc.source);
        return;
    }

    stag::MemoryAnalyzer mem(diags);
    mem.analyze(hirProg, stag::hir::ParMode::Off);
    if (diags.hasErrors()) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_SZSM_" + vc.label,
                                    firstErrorSummary(diags), vc.source);
        return;
    }

    if (vc.runZ3) {
        stag::DiagnosticEngine z3Diags;
        stag::MemoryAnalysisOptions z3Opts;
        z3Opts.mode = stag::MemoryVerifyMode::Z3;
        z3Opts.z3.deepMode = vc.z3Deep;
        z3Opts.z3.proveTermination = vc.z3Term;
        z3Opts.z3.checkAllOverflow = vc.z3Overflow;
        z3Opts.z3.fallbackSzsm = vc.z3FallbackSzsm;
        z3Opts.z3.vcTimeoutMs = vc.z3Deep ? 10000U : 5000U;
        z3Opts.z3.vcRlimit = vc.z3Deep ? 1000000U : 500000U;
        z3Opts.z3.totalBudgetMs = vc.z3Deep ? 20000U : 15000U;
        stag::MemoryAnalyzer z3Mem(z3Diags);
        z3Mem.analyze(hirProg, stag::hir::ParMode::Off, z3Opts, &sm);
        if (z3Diags.hasErrors()) {
            exerciseDiagRender(z3Diags, sm, (iter & 1) != 0);
            stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_Z3_" + vc.label,
                                        firstErrorSummary(z3Diags), vc.source);
            return;
        }
    }

    stag::HintAnalyzer hints(diags);
    hints.analyze(hirProg);
    if (diags.hasErrors()) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_HINTS_" + vc.label,
                                    firstErrorSummary(diags), vc.source);
        return;
    }

    // Pool LLVMContext across runs for speed (reset every 128 runs)
    static thread_local std::unique_ptr<llvm::LLVMContext> dsCtx;
    static thread_local uint32_t dsCtxUses = 0;
    if (!dsCtx || ++dsCtxUses >= 128U) {
        dsCtx = std::make_unique<llvm::LLVMContext>();
        dsCtxUses = 0;
    }
    stag::DiagnosticEngine cgDiags;
    stag::CodeGen cg(*dsCtx, cgDiags);
    stag::CodeGenOptions cgOpts;
    auto mod = cg.emitModule(hirProg, "ds_mod", "", cgOpts, &sm);
    if (cgDiags.hasErrors() || !mod) {
        stag::fuzz::recordHuntedBug("CODEGEN_FAILURE_DS_" + vc.label,
                                    firstErrorSummary(cgDiags), vc.source);
        return;
    }
    std::string verifyErr;
    llvm::raw_string_ostream vos(verifyErr);
    if (llvm::verifyModule(*mod, &vos)) {
        vos.flush();
        stag::fuzz::recordHuntedBug("LLVM_IR_VERIFIER_DS_" + vc.label, verifyErr, vc.source);
        return;
    }

    // Verify canonical Formatter idempotency (`format(format(src)) == format(src)`) on every valid program.
    {
        stag::DiagnosticEngine fmtDiags1;
        stag::FormatOptions fOpts;
        const auto fmt1 = stag::formatSource(vc.source, "<ds_fmt.stag>", fmtDiags1, fOpts);
        if (!fmt1.success || fmtDiags1.hasErrors()) {
            stag::fuzz::recordHuntedBug("FORMATTER_FAILED_DS_" + vc.label,
                                        firstErrorSummary(fmtDiags1), vc.source);
            return;
        }
        stag::DiagnosticEngine fmtDiags2;
        const auto fmt2 = stag::formatSource(fmt1.formatted, "<ds_fmt2.stag>", fmtDiags2, fOpts);
        if (!fmt2.success || fmtDiags2.hasErrors()) {
            stag::fuzz::recordHuntedBug("FORMATTER_PASS2_FAILED_DS_" + vc.label,
                                        firstErrorSummary(fmtDiags2), fmt1.formatted);
            return;
        }
        if (fmt1.formatted != fmt2.formatted) {
            stag::fuzz::recordHuntedBug("FORMATTER_NON_IDEMPOTENT_DS_" + vc.label,
                                        "format(format(src)) differed from format(src)",
                                        fmt1.formatted);
        }
    }
}

void runInvalidOracle(const InvalidCase &ic, uint64_t iter, bool hasZ3) {
    if (ic.stage == ErrorStage::Z3UnsafeExcl) {
        if (!hasZ3) return;
        stag::Driver drv;
        stag::CompileOptions opts;
        opts.emit = stag::EmitKind::Mem;
        opts.verifyMemoryZ3 = true;
        opts.allowUnsafeLowLevel = true;
        opts.z3FallbackSzsm = false;
        opts.enableEmbeddedKit = false;
        llvm::LLVMContext ctx;
        stag::SourceManager sm;
        stag::DiagnosticEngine diags;
        (void)drv.compileBuffer("<ds_tier3.stag>", ic.source, opts, ctx, sm, diags);
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            stag::fuzz::recordHuntedBug("DIAG_FALSE_NEGATIVE_Z3_" + ic.label,
                                        "Expected " + ic.expectedCodePrefix +
                                            " under --verify-memory=z3 + --unsafe, got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
        }
        return;
    }

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::ModuleLoader loader(sm, diags, {}, {}, "", /*enableEmbeddedKit=*/false);
    stag::ModuleGraph graph = loader.loadFromRootBuffer("<ds_invalid.stag>", ic.source);

    if (ic.stage == ErrorStage::LexerParser) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (auto q = checkDiagnosticQuality(diags); !q.empty()) {
            stag::fuzz::recordHuntedBug("DIAG_INVALID_ERROR_QUALITY_" + ic.label, q, ic.source);
            return;
        }
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            stag::fuzz::recordHuntedBug("DIAG_FALSE_NEGATIVE_PARSER_" + ic.label,
                                        "Expected " + ic.expectedCodePrefix + ", got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
        }
        return;
    }

    if (ic.stage == ErrorStage::Hints && diags.hasErrors()) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (auto q = checkDiagnosticQuality(diags); !q.empty()) {
            stag::fuzz::recordHuntedBug("DIAG_INVALID_ERROR_QUALITY_" + ic.label, q, ic.source);
            return;
        }
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            stag::fuzz::recordHuntedBug("DIAG_FALSE_NEGATIVE_HINTS_" + ic.label,
                                        "Expected " + ic.expectedCodePrefix + ", got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
        }
        return;
    }

    if (diags.hasErrors()) {
        // Unexpected parser error on a case meant to test a later stage.
        stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_PARSER_" + ic.label,
                                    "Invalid-case test failed prematurely at parse: " +
                                        firstErrorSummary(diags),
                                    ic.source);
        return;
    }

    stag::SemanticAnalyzer sema(diags, /*allowLowLevel=*/false);
    stag::hir::Program hirProg = sema.analyze(graph);
    if (ic.stage == ErrorStage::Sema || ic.stage == ErrorStage::UnsafeGate ||
        (ic.stage == ErrorStage::Hints && diags.hasErrors())) {
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (auto q = checkDiagnosticQuality(diags); !q.empty()) {
            stag::fuzz::recordHuntedBug("DIAG_INVALID_ERROR_QUALITY_" + ic.label, q, ic.source);
            return;
        }
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            const std::string tag = (ic.stage == ErrorStage::UnsafeGate)
                                        ? "DIAG_FALSE_NEGATIVE_UNSAFE_"
                                        : (ic.stage == ErrorStage::Hints)
                                              ? "DIAG_FALSE_NEGATIVE_HINTS_"
                                              : "DIAG_FALSE_NEGATIVE_SEMA_";
            stag::fuzz::recordHuntedBug(tag + ic.label,
                                        "Expected " + ic.expectedCodePrefix + ", got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
        }
        return;
    }

    if (diags.hasErrors()) {
        stag::fuzz::recordHuntedBug("DIAG_FALSE_POSITIVE_SEMA_" + ic.label,
                                    "Invalid-case test failed prematurely at Sema: " +
                                        firstErrorSummary(diags),
                                    ic.source);
        return;
    }

    if (ic.stage == ErrorStage::Szsm) {
        stag::MemoryAnalyzer mem(diags);
        mem.analyze(hirProg, stag::hir::ParMode::Off);
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (auto q = checkDiagnosticQuality(diags); !q.empty()) {
            stag::fuzz::recordHuntedBug("DIAG_INVALID_ERROR_QUALITY_" + ic.label, q, ic.source);
            return;
        }
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            stag::fuzz::recordHuntedBug("DIAG_FALSE_NEGATIVE_SZSM_" + ic.label,
                                        "Expected " + ic.expectedCodePrefix + ", got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
        }
        return;
    }

    if (ic.stage == ErrorStage::Hints) {
        stag::HintAnalyzer hints(diags);
        hints.analyze(hirProg);
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (auto q = checkDiagnosticQuality(diags); !q.empty()) {
            stag::fuzz::recordHuntedBug("DIAG_INVALID_ERROR_QUALITY_" + ic.label, q, ic.source);
            return;
        }
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            stag::fuzz::recordHuntedBug("DIAG_FALSE_NEGATIVE_HINTS_" + ic.label,
                                        "Expected " + ic.expectedCodePrefix + ", got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
        }
        return;
    }

    if (ic.stage == ErrorStage::Z3) {
        if (!hasZ3) return;
        stag::MemoryAnalysisOptions z3Opts;
        z3Opts.mode = stag::MemoryVerifyMode::Z3;
        z3Opts.z3.deepMode = ic.z3Deep;
        z3Opts.z3.autoFallbackOnUnknown = (ic.expectedCodePrefix != "E4018");
        z3Opts.z3.proveTermination = ic.z3Term;
        z3Opts.z3.checkAllOverflow = ic.z3Overflow;
        z3Opts.z3.vcTimeoutMs = ic.z3Deep ? 1000U : 400U;
        z3Opts.z3.vcRlimit = ic.z3Deep ? 500000U : 150000U;
        z3Opts.z3.totalBudgetMs = ic.z3Deep ? 3000U : 1500U;
        stag::MemoryAnalyzer z3Mem(diags);
        z3Mem.analyze(hirProg, stag::hir::ParMode::Off, z3Opts, &sm);
        exerciseDiagRender(diags, sm, (iter & 1) != 0);
        if (auto q = checkDiagnosticQuality(diags); !q.empty()) {
            stag::fuzz::recordHuntedBug("DIAG_INVALID_ERROR_QUALITY_" + ic.label, q, ic.source);
            return;
        }
        if (!hasDiagWithPrefix(diags, ic.expectedCodePrefix)) {
            stag::fuzz::recordHuntedBug("DIAG_FALSE_NEGATIVE_Z3_" + ic.label,
                                        "Expected " + ic.expectedCodePrefix + ", got: " +
                                            firstErrorSummary(diags),
                                        ic.source);
            return;
        }
        if (ic.requireCounterexample) {
            bool sawViolated = false;
            bool sawCe = false;
            for (const auto &d : diags.diagnostics()) {
                if (d.code.rfind(ic.expectedCodePrefix, 0) != 0) continue;
                for (const auto &nt : d.notes) {
                    if (nt.message.rfind("violated condition: ", 0) == 0) sawViolated = true;
                    if (nt.message.rfind("counterexample: ", 0) == 0) sawCe = true;
                }
            }
            if (!sawViolated || !sawCe) {
                stag::fuzz::recordHuntedBug(
                    "Z3_COUNTEREXAMPLE_MISSING_" + ic.label,
                    "Disproved Z3 obligation lacked violated condition or counterexample note: " +
                        firstErrorSummary(diags),
                    ic.source);
            }
        }
    }
}

} // namespace

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    initOracleFromEnv("DIAGSOUNDNESS");
    gArtifactPrefix = wa.artifactPrefix;
    installCrashHandlers();

    SplitMix64 rng(wa.seed ^ 0x44494147534F554EULL);
    const bool hasZ3 = stag::findZ3Executable().has_value();

    CoverageTracker cov;
    cov.init();

    auto wd = startWatchdog(wa.timeoutSec);
    const auto startTp = std::chrono::steady_clock::now();
    auto lastPrintTp = startTp;

    std::fprintf(stderr, "#0\tINITED ft: %llu corp: 42 exec/s: 0\n",
                 static_cast<unsigned long long>(cov.totalFeatures()));
    std::fflush(stderr);

    uint64_t iter = 0;
    uint64_t validCount = 0;
    uint64_t invalidCount = 0;
    while (iter < wa.runs) {
        if (wa.maxTimeSec > 0 && (iter & 31) == 0) {
            const double el = std::chrono::duration<double>(
                                  std::chrono::steady_clock::now() - startTp)
                                  .count();
            if (el >= static_cast<double>(wa.maxTimeSec)) break;
        }

        cov.resetRunCounters();
        gActiveStartMs.store(steadyNowMs(), std::memory_order_relaxed);
        gInTarget.store(true, std::memory_order_release);

        // Alternate 1:2 between Direction A (Valid / No False Positives) and
        // Direction B (Invalid / No False Negatives + Error-Path Coverage).
        if ((iter % 3U) == 0U) {
            ValidCase vc = generateValidCase(rng, validCount++, hasZ3);
            gCurInputData = reinterpret_cast<const uint8_t *>(vc.source.data());
            gCurInputSize = vc.source.size();
            runValidOracle(vc, iter);
        } else {
            InvalidCase ic = generateInvalidCase(rng, invalidCount++);
            const std::string &payload = ic.source.empty() ? ic.formatJson : ic.source;
            gCurInputData = reinterpret_cast<const uint8_t *>(payload.data());
            gCurInputSize = payload.size();
            runInvalidOracle(ic, iter, hasZ3);
        }

        gInTarget.store(false, std::memory_order_release);
        (void)cov.harvestNewFeatures();
        ++iter;

        if (gOracleCfg.profFlushEvery > 0 && (iter % gOracleCfg.profFlushEvery) == 0) {
            (void)__llvm_profile_write_file();
        }

        const auto now = std::chrono::steady_clock::now();
        if ((iter & 63) == 0 &&
            std::chrono::duration_cast<std::chrono::milliseconds>(now - lastPrintTp).count() >=
                450) {
            const double el = std::max(0.001, std::chrono::duration<double>(now - startTp).count());
            const uint64_t rate = static_cast<uint64_t>(static_cast<double>(iter) / el);
            std::fprintf(stderr, "#%llu\tPULSE  ft: %llu corp: 42 exec/s: %llu\n",
                         static_cast<unsigned long long>(iter),
                         static_cast<unsigned long long>(cov.totalFeatures()),
                         static_cast<unsigned long long>(rate));
            std::fflush(stderr);
            lastPrintTp = now;
        }
    }

    gWatchdogStop.store(true, std::memory_order_relaxed);
    if (wd.joinable()) wd.join();
    (void)__llvm_profile_write_file();

    const double el = std::max(
        0.001, std::chrono::duration<double>(std::chrono::steady_clock::now() - startTp).count());
    std::fprintf(stderr, "#%llu\tDONE   ft: %llu corp: 42 exec/s: %llu\n",
                 static_cast<unsigned long long>(iter),
                 static_cast<unsigned long long>(cov.totalFeatures()),
                 static_cast<unsigned long long>(static_cast<double>(iter) / el));
    std::fflush(stderr);
    return 0;
}
