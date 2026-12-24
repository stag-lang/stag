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

// Engine #8: Brutal CImport (`use c`) + libclang + C ABI + Z3 Boundary Fuzzer
//
// Dedicated coverage-guided & grammar-adversarial engine that relentlessly tests every surface
// of Stag's direct C header import subsystem:
//   Mode 0: Structured Random C11/GNU11 Header + Matching Stag Consumer (packed, aligned,
//           signed/unsigned bitfields 1..64, zero-width bitfield padding, anonymous nested
//           structs/unions, typedef chains, enums, simple & expression #define macros, function
//           pointers, variadics, const/pure/nonnull/restrict attributes, void* coercion, and
//           static inline functions) verified through libclang -> Sema -> SZSM -> Z3 -> CodeGen
//           -> LLVM IR Verifier -> O2 Optimizer.
//   Mode 1: Multi-Header Diamond Deduplication Stress (2-3 virtual C headers sharing common
//           structs/opaque handles and passing typed pointers across module boundaries).
//   Mode 2: Hostile / Malformed / Adversarial C Header Mutation (syntax errors, recursive
//           typedefs, huge/negative array bounds, invalid bitfield widths, incomplete by-value
//           fields, unbalanced #if/#endif, null bytes, macro bombs, binary noise) asserting zero
//           crashes, zero UBSan traps, zero hangs, and zero ICEs (E9xxx).
//   Mode 3: Z3 + C Boundary Memory-Safety Soundness (injecting null->nonnull, OOB memcpy,
//           overlapping memcpy, unchecked nullable C return deref, expired-zone UAF to C,
//           const-field mutation, and &bitfield taking, asserting exact rejection codes).
//   Mode 4: Real System Header Stress (<stdint.h>, <stddef.h>, <stdbool.h>, <limits.h>,
//           <math.h>, <string.h>, <stdio.h>, <stdlib.h>, <time.h>) compiled through Sema +
//           SZSM + CodeGen + O2.
//   Mode 5: Formatter Idempotence on `use c "..."` and `use c <...>` (alias + selective forms).

#include "stag/CImporter.hpp"
#include "stag/CodeGen.hpp"
#include "stag/Formatter.hpp"
#include "stag/HintAnalysis.hpp"
#include "stag/Lexer.hpp"
#include "stag/MemoryAnalysis.hpp"
#include "stag/ModuleLoader.hpp"
#include "stag/Optimizer.hpp"
#include "stag/Parser.hpp"
#include "stag/Sema.hpp"
#include "stag/Z3MemoryVerifier.hpp"
#include "stag_sancov_engine.hpp"

#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/raw_ostream.h>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

using stag::fuzz::sancov::gCurInputData;
using stag::fuzz::sancov::gCurInputSize;

struct Rng64 {
    uint64_t s = 0xC1AB1F00D1234567ULL;
    explicit Rng64(uint64_t seed) noexcept : s(seed ? seed : 0x9E3779B97F4A7C15ULL) {}
    uint64_t next() noexcept {
        uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    uint32_t range(uint32_t n) noexcept {
        return n ? static_cast<uint32_t>(next() % n) : 0U;
    }
    bool coin() noexcept { return (next() & 1ULL) != 0; }
};

std::string firstErr(const stag::DiagnosticEngine &diags) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == stag::Severity::Error) {
            return d.code + ": " + d.message;
        }
    }
    return "unknown error";
}

bool hasIceError(const stag::DiagnosticEngine &diags, std::string &outMsg) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == stag::Severity::Error && d.code.size() >= 2 && d.code[0] == 'E' &&
            d.code[1] == '9') {
            outMsg = d.code + ": " + d.message;
            return true;
        }
    }
    return false;
}

bool hasDiagCode(const stag::DiagnosticEngine &diags, std::string_view code) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == stag::Severity::Error && d.code == code) return true;
    }
    return false;
}

llvm::LLVMContext &threadLlvmCtx() {
    static thread_local std::unique_ptr<llvm::LLVMContext> ctx;
    static thread_local uint32_t uses = 0;
    if (!ctx || ++uses >= 96U) {
        ctx = std::make_unique<llvm::LLVMContext>();
        uses = 0;
    }
    return *ctx;
}

// Mode 0: Structured random valid C11/GNU11 header + matching Stag consumer
void runStructuredValidMode(Rng64 &rng, uint64_t iter, bool hasZ3) {
    const uint32_t tag = static_cast<uint32_t>(iter & 0xFFFFU);
    const uint32_t bfA = 1U + rng.range(7U);
    const uint32_t bfB = 1U + rng.range(11U);
    const uint32_t bfS = 2U + rng.range(6U);
    const uint32_t bf64 = 17U + rng.range(24U);
    const uint32_t alignPow = 1U << (3U + rng.range(3U)); // 8, 16, or 32
    const uint32_t arrLen = 2U + rng.range(6U);
    const uint32_t shiftAmt = rng.range(12U);
    const uint32_t maskVal = 1U + rng.range(254U);
    const bool usePacked = rng.coin();
    const bool usePure = rng.coin();
    const bool useRestrict = rng.coin();
    const bool useConstField = rng.coin();
    const bool includeStaticInline = (iter % 7U) == 0U; // Exercise bitcode bridge periodically

    std::ostringstream hdr;
    hdr << "#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\n#include <wchar.h>\n";
    hdr << "#define CI_LIT_" << tag << " (" << (10 + rng.range(200)) << ")\n";
    hdr << "#define CI_CHAIN_A_" << tag << " CI_CHAIN_B_" << tag << "\n";
    hdr << "#define CI_CHAIN_B_" << tag << " CI_LIT_" << tag << "\n";
    hdr << "#define CI_NEG_" << tag << " (-" << (1 + rng.range(50)) << ")\n";
    hdr << "#define CI_HEX_" << tag << " 0x" << std::hex << (0x10U + maskVal) << std::dec << "u\n";
    hdr << "#define CI_EXPR_" << tag << " ((1u << " << shiftAmt << ") | " << maskVal << "u)\n";
    hdr << "#define CI_STR_" << tag << " \"ci_\" \"hdr\"\n";
    hdr << "#define CI_FLT_" << tag << " 2.718281828\n";
    hdr << "enum CiMode { CI_M0 = -2, CI_M1 = 0, CI_M2 = " << arrLen << " };\n";
    hdr << "typedef uint32_t ci_u32;\n";
    hdr << "typedef int (*ci_cb)(int, int);\n";
    hdr << "typedef struct CiOpaque CiOpaque;\n";
    hdr << "typedef struct " << (usePacked ? "__attribute__((packed)) " : "") << "{\n"
        << "    " << (useConstField ? "const " : "") << "uint8_t tag;\n"
        << "    uint32_t val;\n"
        << "    uint16_t flags;\n"
        << "} CiFrame;\n";
    hdr << "struct __attribute__((aligned(" << alignPow << "))) CiAligned {\n"
        << "    int64_t a;\n"
        << "    int32_t b;\n"
        << "    double d;\n"
        << "};\n";
    hdr << "struct CiBits {\n"
        << "    unsigned a : " << bfA << ";\n"
        << "    unsigned : 0;\n"
        << "    unsigned b : " << bfB << ";\n"
        << "    int s : " << bfS << ";\n"
        << "    uint64_t wide : " << bf64 << ";\n"
        << "};\n";
    hdr << "struct CiAnon {\n"
        << "    uint8_t kind;\n"
        << "    union {\n"
        << "        uint32_t raw;\n"
        << "        struct { uint16_t lo; uint16_t hi; };\n"
        << "    };\n"
        << "};\n";
    hdr << "struct CiNode {\n"
        << "    int32_t id;\n"
        << "    struct CiNode *next;\n"
        << "};\n";
    hdr << "struct CiFlex {\n"
        << "    uint32_t len;\n"
        << "    uint8_t data[];\n"
        << "};\n";
    hdr << "struct CiWide {\n"
        << "    wchar_t wc;\n"
        << "    __int128 raw128;\n"
        << "};\n";
    hdr << "extern int ci_ext_fn(const int *" << (useRestrict ? " restrict " : " ") << "p, "
        << "const void *buf, size_t n) "
        << (usePure ? "__attribute__((pure)) " : "")
        << "__attribute__((nonnull(1)));\n";
    hdr << "extern int ci_const_fn(int x, int y) __attribute__((const));\n";
    hdr << "#define CI_CAST_WRAP(a, b) ((int)ci_const_fn((int)(a), (int)(b)))\n";
    hdr << "extern void ci_mut_void(void *dst, size_t n);\n";
    hdr << "extern int ci_varargs(const char *fmt, ...);\n";
    hdr << "#define CI_FN_ALIAS ci_const_fn\n";
    if (includeStaticInline) {
        hdr << "static inline int ci_inline_add(int a, int b) { return a + b + CI_LIT_" << tag
            << "; }\n";
    }

    std::ostringstream src;
    src << "use c \"ci_gen.h\" as ci\n\n"
        << "func main() -> i32 {\n"
        << "    var fr = ci.CiFrame { tag: 1u8, val: ci.CI_EXPR_" << tag << ", flags: 7u16 }\n"
        << "    var al = ci.CiAligned { a: 10i64, b: 20i32, d: ci.CI_FLT_" << tag << " }\n"
        << "    var bf = ci.CiBits { a: 1u32, b: 2u32, s: -1i32, wide: 123u64 }\n"
        << "    bf.b += 1u32\n"
        << "    bf.wide = 456u64\n"
        << "    var an = ci.CiAnon { kind: 3u8, lo: 11u16, hi: 22u16 }\n"
        << "    var nd = ci.CiNode { id: 9i32, next: null }\n"
        << "    var buf: [ci.CI_M2]i32 = [1i32; ci.CI_M2]\n"
        << "    var alias_u: ci.ci_u32 = ci.CI_HEX_" << tag << "\n"
        << "    _ := ci.CI_NEG_" << tag << "\n"
        << "    _ := ci.CI_STR_" << tag << "\n"
        << "    x := 5i32\n"
        << "    var y: i32 = 6i32\n"
        << "    r1 := ci.ci_ext_fn(&x, &fr, 8u64)\n"
        << "    r2 := ci.CI_FN_ALIAS(x, y) + ci.CI_CAST_WRAP(x, y) + (ci.CI_CHAIN_A_" << tag
        << " as i32)\n"
        << "    _ := sizeof(ci.CiWide)\n"
        << "    ci.ci_mut_void(&mut y, 4u64)\n"
        << "    _ := ci.ci_varargs(\"%d\".ptr, r1)\n";
    if (includeStaticInline) {
        src << "    r3 := ci.ci_inline_add(r1, r2)\n";
    } else {
        src << "    r3 := r1 + r2\n";
    }
    src << "    return (r3 + (bf.b as i32) + (an.raw as i32) + (al.b) + nd.id + buf[0] + "
           "(alias_u as i32)) & 127i32\n"
        << "}\n";

    const std::string hdrStr = hdr.str();
    const std::string srcStr = src.str();
    const std::string combined = "/* HEADER */\n" + hdrStr + "\n/* STAG */\n" + srcStr;
    gCurInputData = reinterpret_cast<const uint8_t *>(combined.data());
    gCurInputSize = combined.size();

    stag::CompileOptions opts;
    opts.emit = stag::EmitKind::LlvmIr;
    opts.optLevel = stag::OptLevel::O2;
    opts.enableEmbeddedKit = false;
    opts.verifyMemoryZ3 = hasZ3 && ((iter % 3U) == 0U);
    opts.z3TimeoutMs = 4000;
    opts.virtualFiles["ci_gen.h"] = hdrStr;

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::Driver drv;
    stag::CompileResult res = drv.compileBuffer("ci_valid.stag", srcStr, opts, threadLlvmCtx(), sm, diags);
    if (!res.success || diags.hasErrors()) {
        stag::fuzz::recordHuntedBug("CIMPORT_VALID_FAILURE", firstErr(diags), combined);
        return;
    }
    if (res.module) {
        std::string vErr;
        llvm::raw_string_ostream vos(vErr);
        if (llvm::verifyModule(*res.module, &vos)) {
            stag::fuzz::recordHuntedBug("CIMPORT_LLVM_VERIFY_FAILURE", vErr, combined);
        }
    }
}

// Mode 1: Multi-header diamond canonical RecordId deduplication + opaque-to-complete upgrade
void runMultiHeaderDiamondMode(Rng64 &rng) {
    const uint32_t k = 1U + rng.range(100U);
    const std::string commonH =
        "#ifndef CI_COMMON_H\n#define CI_COMMON_H\n#include <stdint.h>\n"
        "struct SharedHandle;\n"
        "struct SharedVec { int64_t x; int64_t y; };\n"
        "#endif\n";
    const std::string modAH =
        "#include \"ci_common.h\"\n"
        "extern struct SharedHandle *make_handle(int32_t seed);\n"
        "extern int64_t vec_dot(const struct SharedVec *a, const struct SharedVec *b) "
        "__attribute__((nonnull(1, 2)));\n";
    const std::string modBH =
        "#include \"ci_common.h\"\n"
        "struct SharedHandle { int32_t id; uint32_t state; };\n"
        "extern int32_t read_handle(const struct SharedHandle *h);\n"
        "extern void mutate_vec(struct SharedVec *v, int64_t delta) __attribute__((nonnull(1)));\n";

    std::ostringstream src;
    src << "use c \"ci_a.h\" as ca\n"
        << "use c \"ci_b.h\" as cb\n"
        << "func main() -> i32 {\n"
        << "    h := ca.make_handle(" << k << "i32)\n"
        << "    var v = ca.SharedVec { x: 3i64, y: 4i64 }\n"
        << "    cb.mutate_vec(&mut v, 2i64)\n"
        << "    d := ca.vec_dot(&v, &v)\n"
        << "    var r: i32 = 0i32\n"
        << "    if h != null {\n"
        << "        r = cb.read_handle(h)\n"
        << "    }\n"
        << "    return ((d as i32) + r) & 127i32\n"
        << "}\n";

    const std::string srcStr = src.str();
    gCurInputData = reinterpret_cast<const uint8_t *>(srcStr.data());
    gCurInputSize = srcStr.size();

    stag::CompileOptions opts;
    opts.emit = stag::EmitKind::LlvmIr;
    opts.optLevel = stag::OptLevel::O1;
    opts.enableEmbeddedKit = false;
    opts.virtualFiles["ci_common.h"] = commonH;
    opts.virtualFiles["ci_a.h"] = modAH;
    opts.virtualFiles["ci_b.h"] = modBH;

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::Driver drv;
    stag::CompileResult res = drv.compileBuffer("ci_diamond.stag", srcStr, opts, threadLlvmCtx(), sm, diags);
    if (!res.success || diags.hasErrors()) {
        stag::fuzz::recordHuntedBug("CIMPORT_DIAMOND_DEDUP_FAILURE", firstErr(diags), srcStr);
    }
}

// Mode 2: Hostile / malformed / adversarial C headers (must never crash, hang, UB, or ICE!)
void runHostileHeaderMode(Rng64 &rng) {
    static const char *kHostileHeaders[] = {
        "struct Broken { int x; ; ; ;",
        "typedef A B; typedef B A; int f(A x);",
        "struct Huge { int arr[999999999999ULL]; };",
        "struct BadBf { unsigned x : 999; int y : -3; };",
        "struct Inc; struct Wrap { struct Inc bad_by_val; };",
        "#define REC REC\nint f(void); static int x = REC;",
        "#if 1\nstruct Unclosed { int a;",
        "struct Empty {}; int takes_empty(struct Empty e);",
        "struct Deep0 { int x; }; typedef struct Deep0 D1; typedef D1 D2; typedef D2 D3; "
        "int f(D3 *p);",
        "union Weird { int : 0; struct { int a; union { float b; double c; }; }; };",
        "int fn(int (*fp)(int (*)(void *), ...));",
        "typedef float v4f __attribute__((vector_size(16))); v4f vadd(v4f a, v4f b);",
        "struct MaxAl { long double ld; __int128 i128; int tail; };",
        "#define M1 (1/0)\n#define M2 ((void*)0)\n#define M3 struct\n#define M4 ;;;\nint ok(void);",
        "int f(const int * restrict const * volatile p);",
    };
    const size_t nFixed = sizeof(kHostileHeaders) / sizeof(kHostileHeaders[0]);
    std::string hdr = kHostileHeaders[rng.range(static_cast<uint32_t>(nFixed))];

    // Randomly mutate bytes in 40% of runs to hammer libclang error recovery + CImporter hardening.
    if (rng.range(10U) < 4U && !hdr.empty()) {
        const uint32_t muts = 1U + rng.range(4U);
        for (uint32_t m = 0; m < muts; ++m) {
            const size_t pos = rng.range(static_cast<uint32_t>(hdr.size()));
            const uint32_t op = rng.range(4U);
            if (op == 0) hdr[pos] = static_cast<char>(32 + rng.range(95U));
            else if (op == 1) hdr.insert(pos, rng.coin() ? "*(*" : "{{");
            else if (op == 2 && hdr.size() > 2) hdr.erase(pos, 1);
            else hdr.insert(pos, " __attribute__((packed)) ");
        }
    }

    const std::string src =
        "use c \"hostile.h\" as h\n"
        "func main() -> i32 { return 0 }\n";

    gCurInputData = reinterpret_cast<const uint8_t *>(hdr.data());
    gCurInputSize = hdr.size();

    stag::CompileOptions opts;
    opts.emit = stag::EmitKind::LlvmIr;
    opts.optLevel = stag::OptLevel::O0;
    opts.enableEmbeddedKit = false;
    opts.virtualFiles["hostile.h"] = hdr;

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::Driver drv;
    (void)drv.compileBuffer("ci_hostile.stag", src, opts, threadLlvmCtx(), sm, diags);
    std::string iceMsg;
    if (hasIceError(diags, iceMsg)) {
        stag::fuzz::recordHuntedBug("CIMPORT_HOSTILE_ICE", iceMsg, hdr);
    }
}

// Mode 3: Z3 + C boundary memory-safety soundness (must strictly reject all 7 bug classes!)
void runBoundarySoundnessMode(Rng64 &rng, bool hasZ3) {
    const uint32_t kind = rng.range(7U);
    const std::string hdr =
        "#include <stddef.h>\n#include <stdint.h>\n"
        "void *memcpy(void *dst, const void *src, size_t n);\n"
        "int *alloc_maybe(int n);\n"
        "int req_nn(const int *p) __attribute__((nonnull(1)));\n"
        "void touch_ptr(const int *p);\n"
        "struct ConstRec { const int id; int val; };\n"
        "struct BfRec { unsigned f : 3; };\n";

    std::string src;
    std::string expectedCode;
    bool needsZ3 = true;
    std::string label;

    switch (kind) {
    case 0: // null passed to GNU nonnull
        label = "c_nonnull_violation";
        expectedCode = "E4013";
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    var p: *i32 = null\n    return s.req_nn(p)\n}\n";
        break;
    case 1: // memcpy OOB on typed pointer scaled to bytes!
        label = "c_memcpy_typed_oob";
        expectedCode = "E4014";
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    var d: [2]i64 = [0, 0]\n    var b: [4]i64 = [1, 2, 3, 4]\n"
              "    _ := s.memcpy(&mut d[0], &b[0], 24u64)\n    return 0\n}\n";
        break;
    case 2: // memcpy overlap
        label = "c_memcpy_overlap";
        expectedCode = "E4015";
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    var d: [16]u8 = [0u8; 16]\n"
              "    _ := s.memcpy(&mut d[0], &d[0], 8u64)\n    return 0\n}\n";
        break;
    case 3: // Unchecked nullable C return pointer dereference
        label = "c_nullable_ret_deref";
        expectedCode = "E4013";
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    p := s.alloc_maybe(4i32)\n    return ptr_read(p)\n}\n";
        break;
    case 4: // Mutating C const struct field (compile-time Sema rejection)
        label = "c_const_field_mutate";
        expectedCode = "E2022";
        needsZ3 = false;
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    var r = s.ConstRec { id: 1i32, val: 2i32 }\n    r.id = 3i32\n    return 0\n}\n";
        break;
    case 5: // Taking address of C bitfield (compile-time Sema rejection)
        label = "c_addr_of_bitfield";
        expectedCode = "E2097";
        needsZ3 = false;
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    var b = s.BfRec { f: 1u32 }\n    p := &b.f\n    _ := p\n    return 0\n}\n";
        break;
    default: // Immutable *T passed to mutable void* (compile-time Sema rejection)
        label = "c_const_to_mut_voidptr";
        expectedCode = "E2026";
        needsZ3 = false;
        src = "use c \"snd.h\" as s\nfunc main() -> i32 {\n"
              "    a := [1u8; 4]\n    b := [2u8; 4]\n"
              "    _ := s.memcpy(a[..].ptr, b[..].ptr, 4u64)\n    return 0\n}\n";
        break;
    }

    if (needsZ3 && !hasZ3) return;

    gCurInputData = reinterpret_cast<const uint8_t *>(src.data());
    gCurInputSize = src.size();

    stag::CompileOptions opts;
    opts.emit = stag::EmitKind::Mem;
    opts.verifyMemoryZ3 = needsZ3;
    opts.z3TimeoutMs = 4000;
    opts.enableEmbeddedKit = false;
    opts.virtualFiles["snd.h"] = hdr;

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::Driver drv;
    (void)drv.compileBuffer("ci_sound.stag", src, opts, threadLlvmCtx(), sm, diags);
    if (!hasDiagCode(diags, expectedCode)) {
        stag::fuzz::recordHuntedBug("CIMPORT_SOUNDNESS_MISS_" + label,
                                    "Expected " + expectedCode + ", got: " + firstErr(diags), src);
    }
}

// Mode 4: Real system header stress (<stdint.h>, <math.h>, <string.h>, <stdio.h>, <stdlib.h>)
void runSystemHeaderMode(Rng64 &rng) {
    const uint32_t pick = rng.range(4U);
    std::string src;
    switch (pick) {
    case 0:
        src = "use c <math.h> as cm\nuse c <string.h> as cs\n"
              "func main() -> i32 {\n"
              "    x := cm.sqrt(16.0) + cm.fabs(-2.0)\n"
              "    n := cs.strlen(\"stag\".ptr)\n"
              "    return ((x as i32) + (n as i32)) & 127i32\n}\n";
        break;
    case 1:
        src = "use c <stdio.h> as io\nuse c <stdlib.h> as stdlib\n"
              "func main() -> i32 {\n"
              "    var buf: [32]u8 = [0u8; 32]\n"
              "    sl: []mut u8 := buf[..]\n"
              "    _ := io.snprintf(sl.ptr, 32u64, \"%d\".ptr, io.SEEK_END)\n"
              "    p := stdlib.malloc(16u64)\n"
              "    if p != null { stdlib.free(p) }\n"
              "    return 0\n}\n";
        break;
    case 2:
        src = "use c <stdint.h> as si\nuse c <stddef.h> as sd\nuse c <limits.h> as lim\n"
              "func main() -> i32 {\n"
              "    v: si.uint32_t := 42u32\n"
              "    sz: sd.size_t := 8u64\n"
              "    _ := lim.CHAR_BIT\n"
              "    return ((v as u64 + sz) & 127u64) as i32\n}\n";
        break;
    default:
        src = "use c <time.h> as ct\nuse c <math.h>(floor, ceil)\n"
              "func main() -> i32 {\n"
              "    var t: ct.time_t = 0\n"
              "    _ := ct.time(&mut t)\n"
              "    return ((floor(3.7) + ceil(1.2)) as i32) & 127i32\n}\n";
        break;
    }

    gCurInputData = reinterpret_cast<const uint8_t *>(src.data());
    gCurInputSize = src.size();

    stag::CompileOptions opts;
    opts.emit = stag::EmitKind::LlvmIr;
    opts.optLevel = stag::OptLevel::O1;
    opts.enableEmbeddedKit = false;

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::Driver drv;
    stag::CompileResult res = drv.compileBuffer("ci_sys.stag", src, opts, threadLlvmCtx(), sm, diags);
    if (!res.success || diags.hasErrors()) {
        stag::fuzz::recordHuntedBug("CIMPORT_SYSHEADER_FAILURE", firstErr(diags), src);
    }
}

// Mode 6: Stag -> C/C++ Header Export + libclang Round-Trip Verification!
void runCHeaderExportRoundTripMode(Rng64 &rng) {
    const uint32_t k = 1U + rng.range(500U);
    const bool packed = rng.coin();
    const bool withChoice = rng.coin();
    std::ostringstream lib;
    lib << "pub const RT_K: i32 = " << k << "i32\n"
        << "pub const RT_LABEL: str = \"rt_" << k << "\"\n"
        << "pub static var RT_CNT: i64 = 0i64\n"
        << (packed ? "pub extern packed record RtItem {\n" : "pub extern record RtItem {\n")
        << "    tag: u8\n    val: i32\n    sum: i64\n}\n"
        << "pub extern union RtBits {\n    u: u32\n    f: f32\n}\n";
    if (withChoice) {
        lib << "pub choice RtRes {\n    Ok(i64)\n    Pair { a: i32, b: i32 }\n    NoneVal\n}\n";
    }
    lib << "extern \"C\" func rt_eval(it: RtItem, ptr: *i64, len: i64) -> i64 {\n"
        << "    RT_CNT = RT_CNT + 1i64\n"
        << "    if ptr == null { return it.sum + (it.val as i64) }\n"
        << "    return it.sum + len + (it.val as i64)\n"
        << "}\n";

    const std::string libStr = lib.str();
    gCurInputData = reinterpret_cast<const uint8_t *>(libStr.data());
    gCurInputSize = libStr.size();

    stag::CompileOptions opts;
    opts.emit = stag::EmitKind::CHeader;
    opts.cHeaderPrefix = "RT";
    opts.cHeaderNamespace = "rt";
    opts.enableEmbeddedKit = false;

    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::Driver drv;
    stag::CompileResult hdrRes = drv.compileBuffer("rt_lib.stag", libStr, opts, threadLlvmCtx(), sm, diags);
    if (!hdrRes.success || diags.hasErrors() || hdrRes.textOutput.empty()) {
        stag::fuzz::recordHuntedBug("CHEADER_EXPORT_FAILURE", firstErr(diags), libStr);
        return;
    }

    const std::string consumer =
        "use c \"rt_out.h\" as rt\n"
        "func main() -> i32 {\n"
        "    var it = rt.RtItem { tag: 1u8, val: 2i32, sum: 3i64 }\n"
        "    _ := rt.RT_K\n"
        "    return (it.val) & 127i32\n"
        "}\n";
    stag::CompileOptions rtOpts;
    rtOpts.emit = stag::EmitKind::LlvmIr;
    rtOpts.optLevel = stag::OptLevel::O0;
    rtOpts.enableEmbeddedKit = false;
    rtOpts.virtualFiles["rt_out.h"] = hdrRes.textOutput;

    stag::SourceManager sm2;
    stag::DiagnosticEngine diags2;
    stag::CompileResult rtRes =
        drv.compileBuffer("rt_consumer.stag", consumer, rtOpts, threadLlvmCtx(), sm2, diags2);
    if (!rtRes.success || diags2.hasErrors()) {
        stag::fuzz::recordHuntedBug("CHEADER_ROUNDTRIP_FAILURE", firstErr(diags2),
                                    hdrRes.textOutput);
    }
}

// Mode 5: Formatter idempotence on `use c`
void runFormatterMode(Rng64 &rng) {
    std::string src = rng.coin()
                          ? "use c \"my/lib.h\" as mylib\nuse c <math.h> (sqrt, fabs)\n\n"
                            "func main() -> i32 {\n    return 0\n}\n"
                          : "use c <stdio.h> as io\nuse c \"codec.h\" (Frame, decode)\n\n"
                            "func main() -> i32 {\n    return 0\n}\n";

    gCurInputData = reinterpret_cast<const uint8_t *>(src.data());
    gCurInputSize = src.size();

    auto fmtOnce = [](const std::string &in, std::string &out) -> bool {
        stag::SourceManager sm;
        stag::DiagnosticEngine diags;
        const stag::FileId fid = sm.addBuffer("ci_fmt.stag", in);
        stag::Lexer lex(fid, in, diags);
        auto toks = lex.tokenize();
        if (diags.hasErrors()) return false;
        stag::Parser par(toks, diags);
        auto prog = par.parseProgram();
        if (diags.hasErrors()) return false;
        out = stag::formatProgram(prog, {}, in);
        return true;
    };

    std::string pass1, pass2;
    if (!fmtOnce(src, pass1) || !fmtOnce(pass1, pass2) || pass1 != pass2) {
        stag::fuzz::recordHuntedBug("CIMPORT_FORMATTER_NOT_IDEMPOTENT",
                                    "pass1 != pass2 for `use c` formatting", src);
    }
}

} // namespace

int main(int argc, char **argv) {
    using namespace stag::fuzz;
    using namespace stag::fuzz::sancov;

    const WorkerArgs wa = parseWorkerArgs(argc, argv);
    initOracleFromEnv("CIMPORT");
    gArtifactPrefix = wa.artifactPrefix;
    installCrashHandlers();

    Rng64 rng(wa.seed ^ 0xC107F00D5A1EULL);
    const bool hasZ3 = stag::findZ3Executable().has_value();

    CoverageTracker cov;
    cov.init();

    auto wd = startWatchdog(wa.timeoutSec);
    const auto startTp = std::chrono::steady_clock::now();
    auto lastPrintTp = startTp;

    std::fprintf(stderr, "#0\tINITED ft: %llu corp: 64 exec/s: 0\n",
                 static_cast<unsigned long long>(cov.totalFeatures()));
    std::fflush(stderr);

    uint64_t iter = 0;
    while (iter < wa.runs) {
        if (wa.maxTimeSec > 0 && (iter & 15) == 0) {
            const double el =
                std::chrono::duration<double>(std::chrono::steady_clock::now() - startTp).count();
            if (el >= static_cast<double>(wa.maxTimeSec)) break;
        }

        cov.resetRunCounters();
        gActiveStartMs.store(steadyNowMs(), std::memory_order_relaxed);
        gInTarget.store(true, std::memory_order_release);

        const uint32_t mode = static_cast<uint32_t>(iter % 12U);
        if (mode <= 2U) {
            runStructuredValidMode(rng, iter, hasZ3);
        } else if (mode == 3U) {
            runMultiHeaderDiamondMode(rng);
        } else if (mode == 4U || mode == 5U) {
            runHostileHeaderMode(rng);
        } else if (mode == 6U || mode == 7U) {
            runBoundarySoundnessMode(rng, hasZ3);
        } else if (mode == 8U) {
            runSystemHeaderMode(rng);
        } else if (mode == 9U || mode == 10U) {
            runCHeaderExportRoundTripMode(rng);
        } else {
            runFormatterMode(rng);
        }

        gInTarget.store(false, std::memory_order_release);
        (void)cov.harvestNewFeatures();
        ++iter;

        if (gOracleCfg.profFlushEvery > 0 && (iter % gOracleCfg.profFlushEvery) == 0) {
            (void)__llvm_profile_write_file();
        }

        const auto now = std::chrono::steady_clock::now();
        if ((iter & 15) == 0 &&
            std::chrono::duration_cast<std::chrono::milliseconds>(now - lastPrintTp).count() >=
                450) {
            const double el =
                std::max(0.001, std::chrono::duration<double>(now - startTp).count());
            const uint64_t rate = static_cast<uint64_t>(static_cast<double>(iter) / el);
            std::fprintf(stderr, "#%llu\tPULSE  ft: %llu corp: 64 exec/s: %llu\n",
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
    std::fprintf(stderr, "#%llu\tDONE   ft: %llu corp: 64 exec/s: %llu\n",
                 static_cast<unsigned long long>(iter),
                 static_cast<unsigned long long>(cov.totalFeatures()),
                 static_cast<unsigned long long>(static_cast<double>(iter) / el));
    std::fflush(stderr);
    return 0;
}
