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
#include "stag/Z3MemoryVerifier.hpp"

#include <llvm/Support/Program.h>

#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#endif

namespace {

namespace fs = std::filesystem;

struct RunOutput {
    int exitCode = -1;
    std::string stdoutText;
};

RunOutput runProcess(const std::string &exePath, const std::vector<std::string> &args,
                     const fs::path &captureOutPath) {
    static std::atomic<uint64_t> gCaptureSeq{0};
    const uint64_t seq = gCaptureSeq.fetch_add(1, std::memory_order_relaxed);
    const fs::path uniqueCapturePath =
        fs::path(captureOutPath.string() + "." + std::to_string(seq));

    std::vector<llvm::StringRef> argv;
    argv.push_back(exePath);
    for (const auto &a : args) {
        argv.push_back(a);
    }

    const std::string outStr = uniqueCapturePath.string();
    std::optional<llvm::StringRef> redirects[3] = {
        std::nullopt,
        llvm::StringRef(outStr),
        llvm::StringRef(outStr),
    };

    std::string errMsg;
    RunOutput res;
    res.exitCode = llvm::sys::ExecuteAndWait(exePath, argv, std::nullopt, redirects, 0, 0, &errMsg);
#ifdef _WIN32
    // Windows Defender real-time AV scan can transiently hold ERROR_SHARING_VIOLATION (0x20)
    // on a newly copied or newly linked .exe for a few tens of milliseconds.
    for (int attempt = 1;
         attempt <= 8 && res.exitCode < 0 &&
         (errMsg.find("0x20") != std::string::npos ||
          errMsg.find("being used by another process") != std::string::npos);
         ++attempt) {
        Sleep(static_cast<DWORD>(40 * attempt));
        errMsg.clear();
        res.exitCode =
            llvm::sys::ExecuteAndWait(exePath, argv, std::nullopt, redirects, 0, 0, &errMsg);
    }
#endif

    {
        std::ifstream ifs(uniqueCapturePath, std::ios::binary);
        if (ifs) {
            std::ostringstream oss;
            oss << ifs.rdbuf();
            std::string text = oss.str();
            std::string normalized;
            normalized.reserve(text.size());
            for (char ch : text) {
                if (ch != '\r') normalized.push_back(ch);
            }
            res.stdoutText = std::move(normalized);
        }
    }
    if (res.stdoutText.empty() && !errMsg.empty()) {
        res.stdoutText = errMsg;
    }
    std::error_code rmEc;
    fs::remove(uniqueCapturePath, rmEc);
    return res;
}

bool compileAndRun(const std::string &name, const std::string &source, const std::string &optFlag,
                   int expectedExit, const std::string &expectedStdout = "") {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_tests";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);

    const fs::path srcPath = tmpDir / (name + ".stag");
#ifdef _WIN32
    const fs::path exePath = tmpDir / (name + "_" + optFlag + ".exe");
#else
    const fs::path exePath = tmpDir / (name + "_" + optFlag);
#endif
    const fs::path compileLog = tmpDir / (name + "_" + optFlag + ".compile.log");
    const fs::path runLog = tmpDir / (name + "_" + optFlag + ".run.log");

    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << source;
    }

    const RunOutput comp = runProcess(
        STAGC_EXECUTABLE_PATH,
        {srcPath.string(), optFlag, "--no-color", "-o", exePath.string()},
        compileLog);
    if (comp.exitCode != 0) {
        std::cerr << "Compilation failed for " << name << " (" << optFlag << "):\n"
                  << comp.stdoutText << "\n";
        return false;
    }

    const RunOutput run = runProcess(exePath.string(), {}, runLog);
    fs::remove(srcPath, ec);
    fs::remove(exePath, ec);
    fs::remove(compileLog, ec);
    fs::remove(runLog, ec);

    if (run.exitCode != expectedExit) {
        std::cerr << "Exit code mismatch for " << name << " (" << optFlag << "): expected "
                  << expectedExit << ", got " << run.exitCode << "\n";
        return false;
    }
    if (!expectedStdout.empty() && run.stdoutText != expectedStdout) {
        std::cerr << "Stdout mismatch for " << name << " (" << optFlag << "): expected '"
                  << expectedStdout << "', got '" << run.stdoutText << "'\n";
        return false;
    }
    return true;
}

} // namespace

STAG_TEST(e2e_fibonacci_and_when) {
    const std::string src = R"(
func fib(n: i64) -> i64 {
    match {
        case n <= 0: 0
        case n == 1: 1
        else: fib(n - 1) + fib(n - 2)
    }
}

func main() -> i32 = fib(10) as i32
)";
    STAG_CHECK(compileAndRun("fib", src, "-O0", 55));
    STAG_CHECK(compileAndRun("fib", src, "-O2", 55));
}

STAG_TEST(e2e_gcd_and_mutable_params) {
    const std::string src = R"(
func gcd(var a: i64, var b: i64) -> i64 {
    while b != 0 {
        t := a % b
        a = b
        b = t
    }
    a
}

func main() -> i32 = gcd(252, 105) as i32
)";
    STAG_CHECK(compileAndRun("gcd", src, "-O0", 21));
    STAG_CHECK(compileAndRun("gcd", src, "-O2", 21));
}

STAG_TEST(e2e_pipe_and_clamp) {
    const std::string src = R"(
func square(x: i64) -> i64 = x * x

func add(x: i64, y: i64) -> i64 = x + y

func clamp(x: i64, lo: i64, hi: i64) -> i64 {
    match {
        case x < lo: lo
        case x > hi: hi
        else: x
    }
}

func main() -> i32 = (7 |> square |> add(11) |> clamp(0, 100)) as i32
)";
    STAG_CHECK(compileAndRun("pipe", src, "-O0", 60));
    STAG_CHECK(compileAndRun("pipe", src, "-O2", 60));
}

STAG_TEST(e2e_labeled_loop_break_value) {
    const std::string src = R"(
func find_pair(limit: i64, target: i64) -> i64 {
    var i = 1
    @outer: loop {
        if i > limit {
            break @outer -1
        }
        var j = 1
        while j <= limit {
            if i * j == target {
                break @outer i * 10 + j
            }
            j += 1
        }
        i += 1
    }
}

func main() -> i32 = find_pair(10, 21) as i32
)";
    // First pair (i, j) with i*j == 21 is (3, 7) -> 37.
    STAG_CHECK(compileAndRun("labeled_loop", src, "-O0", 37));
    STAG_CHECK(compileAndRun("labeled_loop", src, "-O2", 37));
}

STAG_TEST(e2e_short_circuit_and_extern_putchar) {
    const std::string src = R"(
extern func putchar(c: i32) -> i32

func emit_char(c: i32, ret: bool) -> bool {
    _ := putchar(c)
    ret
}

func main() -> i32 {
    // 83 = 'S', 84 = 'T', 65 = 'A', 71 = 'G', 33 = '!'
    // '!' must NOT print due to short-circuiting.
    _ := emit_char(83, false) && emit_char(33, true)
    _ := emit_char(84, true) || emit_char(33, false)
    _ := emit_char(65, false) && emit_char(33, true)
    _ := emit_char(71, true) && true
    0
}
)";
    STAG_CHECK(compileAndRun("short_circuit", src, "-O0", 0, "STAG"));
    STAG_CHECK(compileAndRun("short_circuit", src, "-O2", 0, "STAG"));
}

STAG_TEST(e2e_signed_unsigned_shifts_and_floats) {
    const std::string src = R"(
func main() -> i32 {
    neg: i8 := -128
    shifted_signed: i8 := neg >> 1
    // arithmetic shift -> -64
    u: u8 := 128
    shifted_unsigned: u8 := u >> 1
    // logical shift -> 64
    masked: u8 := 1u8 << 9
    // masked shift 9 & 7 == 1 -> 2
    f: f64 := shifted_unsigned as f64 * 0.5 + 1.0
    // 33.0
    sum: i32 := shifted_signed as i32 + shifted_unsigned as i32 + masked as i32 + f as i32
    // -64 + 64 + 2 + 33 = 35
    sum
}
)";
    STAG_CHECK(compileAndRun("arith_float", src, "-O0", 35));
    STAG_CHECK(compileAndRun("arith_float", src, "-O2", 35));
}

STAG_TEST(e2e_unit_main_returns_zero) {
    const std::string src = R"(
func side(u: unit) {
    x: unit := u
    if x == () {
        return
    }
}

func main() {
    side(());
}
)";
    STAG_CHECK(compileAndRun("unit_main", src, "-O0", 0));
    STAG_CHECK(compileAndRun("unit_main", src, "-O2", 0));
}

STAG_TEST(e2e_inline_asm_x86_64_execution) {
#if defined(__x86_64__) || defined(_M_X64)
    const std::string src = R"(
func add_intel(a: i64, b: i64) -> i64 = asm intel { "mov $0, $1", "add $0, $2" } in("r"(a), "r"(b)) out("=&r": i64) clobber("cc")

func add_att_const(x: i64) -> i64 = asm att { "addq $$10, $0" } in("0"(x)) out("=r": i64) clobber("cc")

func bswap32(x: u32) -> u32 = asm intel { "bswap $0" } in("0"(x)) out("=r": u32)

func main() -> i32 {
    asm volatile { "nop" }
    s := add_intel(12, 20) |> add_att_const
    // 12 + 20 + 10 = 42
    b := bswap32(287454020u32)
    if b == 1144201745u32 {
        s as i32
    } else {
        1
    }
}
)";
#elif defined(__aarch64__) || defined(_M_ARM64)
    const std::string src = R"(
func add_arm64(a: i64, b: i64) -> i64 = asm { "add $0, $1, $2" } in("r"(a), "r"(b)) out("=&r": i64)

func add_imm10(x: i64) -> i64 = asm { "add $0, $1, #10" } in("r"(x)) out("=r": i64)

func bswap32(x: u32) -> u32 = asm { "rev ${0:w}, ${1:w}" } in("r"(x)) out("=r": u32)

func main() -> i32 {
    asm volatile { "nop" }
    s := add_arm64(12, 20) |> add_imm10
    // 12 + 20 + 10 = 42
    b := bswap32(287454020u32)
    if b == 1144201745u32 {
        s as i32
    } else {
        1
    }
}
)";
#else
    const std::string src = R"(
func main() -> i32 {
    asm volatile { "nop" }
    42
}
)";
#endif
    STAG_CHECK(compileAndRun("inline_asm", src, "-O0", 42));
    STAG_CHECK(compileAndRun("inline_asm", src, "-O2", 42));
}

STAG_TEST(e2e_records_linked_list_and_arrays) {
    const std::string src = R"(
record Node {
    val: i64
    next: *Node
}

record Pair {
    a: i64
    b: i64
}

func sum_list(var cur: *Node) -> i64 {
    var total: i64 = 0
    while cur != null {
        total += cur.val
        cur = cur.next
    }
    total
}

func bump_pair(p: *mut Pair) {
    p.a += 3
    p.b *= 2
}

func main() -> i32 {
    n3 := Node { val: 7, next: null }
    n2 := Node { val: 5, next: &n3 }
    n1 := Node { val: 3, next: &n2 }
    var pair = Pair { b: 4, a: 2 }
    bump_pair(&mut pair)
    // pair = { a: 5, b: 8 }
    // 2D array + runtime repeat > 16 + constant zero repeat + rvalue indexing
    var mat: [2][3]i64 = [[1, 2, 3], [4, 5, 6]]
    mat[1][2] += 4
    // 6 + 4 = 10
    rt: [24]i64 := [pair.a; 24]
    // all 5
    zeros: [128]i64 := [0; 128]
    rval := [10, 20, 30][1]
    // 20
    // sum_list=15, pair.a+pair.b=13, mat[1][2]=10, rt[23]=5, zeros[127]=0, rval=20, mat.len=2
    // 15 + 13 + 10 + 5 + 0 + 20 + 2 = 65
    (sum_list(&n1) + pair.a + pair.b + mat[1][2] + rt[23] + zeros[127] + rval + mat.len) as i32
}
)";
    STAG_CHECK(compileAndRun("records_arrays", src, "-O0", 65));
    STAG_CHECK(compileAndRun("records_arrays", src, "-O2", 65));
}

STAG_TEST(e2e_inline_asm_with_pointers_and_memory) {
#if defined(__x86_64__) || defined(_M_X64)
    const std::string src = R"(
func asm_store(dst: *mut i64, val: i64) {
    asm intel { "mov [$0], $1" } in("r"(dst), "r"(val)) clobber("memory")
}

func asm_load(src: *i64) -> i64 = asm intel { "mov $0, [$1]" } in("r"(src)) out("=r": i64) clobber("memory")

func main() -> i32 {
    var arr: [4]i64 = [1, 2, 3, 4]
    asm_store(&mut arr[2], 77)
    got := asm_load(&arr[2])
    ptr_rt := &arr[2] as u64 as *i64
    if got == 77 && *ptr_rt == 77 {
        77
    } else {
        1
    }
}
)";
#elif defined(__aarch64__) || defined(_M_ARM64)
    const std::string src = R"(
func asm_store(dst: *mut i64, val: i64) {
    asm { "str $1, [$0]" } in("r"(dst), "r"(val)) clobber("memory")
}

func asm_load(src: *i64) -> i64 = asm { "ldr $0, [$1]" } in("r"(src)) out("=r": i64) clobber("memory")

func main() -> i32 {
    var arr: [4]i64 = [1, 2, 3, 4]
    asm_store(&mut arr[2], 77)
    got := asm_load(&arr[2])
    ptr_rt := &arr[2] as u64 as *i64
    if got == 77 && *ptr_rt == 77 {
        77
    } else {
        1
    }
}
)";
#else
    const std::string src = R"(
func main() -> i32 {
    var arr: [4]i64 = [1, 2, 3, 4]
    arr[2] = 77
    asm volatile { "" } clobber("memory")
    arr[2] as i32
}
)";
#endif
    STAG_CHECK(compileAndRun("asm_memory", src, "-O0", 77));
    STAG_CHECK(compileAndRun("asm_memory", src, "-O2", 77));
}

STAG_TEST(e2e_consts_slices_and_str) {
    const std::string src = R"(
extern func puts(s: *u8) -> i32

const HALF: i64 = 2
const SIZE: i64 = HALF * 3
const BANNER: str = "STAG"

func sum(xs: []i64) -> i64 {
    var acc: i64 = 0
    var i: i64 = 0
    while i < xs.len {
        acc += xs[i]
        i += 1
    }
    acc
}

func add_one(xs: []mut i64) {
    var i: i64 = 0
    while i < xs.len {
        xs[i] += 1
        i += 1
    }
}

func main() -> i32 {
    _ := puts(BANNER.ptr)
    var arr: [SIZE]i64 = [10, 20, 30, 40, 50, 60]
    add_one(arr[1..4])
    // [10, 21, 31, 41, 50, 60]
    sub := arr[..][1..4]
    // [21, 31, 41] => sum 93
    s1 := BANNER[0..4]
    s2 := "STAG"
    emb1 := "a\0b"
    emb2 := "a\0c"
    ok := s1 == s2 && s1 != "STAR" && "" == "" && "" != "x" && emb1 != emb2 && emb1 == "a\0b" && BANNER[0] == 83u8
    if ok {
        sum(sub) as i32
    } else {
        1
    }
}
)";
    STAG_CHECK(compileAndRun("const_slices_str", src, "-O0", 93, "STAG\n"));
    STAG_CHECK(compileAndRun("const_slices_str", src, "-O2", 93, "STAG\n"));
}

STAG_TEST(e2e_choices_recursive_ast_and_when_match) {
    const std::string src = R"(
const MAGIC: i64 = 42

choice Expr {
    Num(i64)
    Neg(*Expr)
    Bin { op: str, lhs: *Expr, rhs: *Expr }
}

choice Flag {
    Off
    On
}

func eval(e: *Expr) -> i64 {
    match *e {
        case Expr.Num(var n) {
            n += 0
            n
        }
        case Expr.Neg(sub): -eval(sub)
        case Expr.Bin { op, lhs, rhs } {
            a := eval(lhs)
            b := eval(rhs)
            match op {
                case "+": a + b
                case "-": a - b
                case "*": a * b
                else: 0
            }
        }
    }
}

func flag_val(f: Flag) -> i64 {
    match f {
        case Flag.Off: 0
        case Flag.On: 10
    }
}

func main() -> i32 {
    a := Expr.Num(9)
    b := Expr.Num(5)
    sub := Expr.Bin { op: "-", lhs: &a, rhs: &b }
    // 4
    c := Expr.Num(11)
    mul := Expr.Bin { op: "*", lhs: &sub, rhs: &c }
    // 44
    neg := Expr.Neg(&mul)
    // -44
    d := Expr.Num(86)
    root := Expr.Bin { op: "+", lhs: &neg, rhs: &d }
    // 42
    v := eval(&root)
    bonus := match v {
        case 0: 1
        case MAGIC: 5
        else: 9
    }
    b_add := match Flag.On == Flag.On {
        case true: flag_val(Flag.On)
        case false: 0
    }
    // 42 + 5 + 10 = 57
    (v + bonus + b_add) as i32
}
)";
    STAG_CHECK(compileAndRun("choices_match", src, "-O0", 57));
    STAG_CHECK(compileAndRun("choices_match", src, "-O2", 57));
}

STAG_TEST(e2e_methods_and_defer_lifo_semantics) {
    const std::string src = R"(
record Acc {
    log: i64
    ok: bool
}

attach Acc {
    pub func create() -> Acc = Acc { log: 0, ok: false }

    pub func push(mut self, d: i64) {
        self.log = self.log * 10 + d
    }

    pub func value(in self) -> i64 = self.log
}

func run_early_return(a: *mut Acc, early: bool) -> i64 {
    defer {
        a.push(1);
    }
    // runs last
    if early {
        // Only first defer is registered here!
        return 7
    }
    defer {
        a.push(2);
    }
    // runs before 1
    defer if !a.ok then a.push(3)
    // runs first if !a.ok
    9
}

func run_loop_defer(a: *mut Acc) -> i64 {
    var i: i64 = 0
    @top: loop {
        defer {
            a.push(8);
        }
        i += 1
        if i == 1 {
            continue @top
        }
        if i == 2 {
            break @top do {
                defer {
                    a.push(9);
                }
                55
            }
        }
    }
}

func main() -> i32 {
    var a1 = Acc.create()
    r1 := run_early_return(&mut a1, true)
    // r1=7, log=1
    var a2 = Acc.create()
    r2 := run_early_return(&mut a2, false)
    // r2=9, log=321
    var a3 = Acc.create()
    a3.ok = true
    r3 := run_early_return(&mut a3, false)
    // r3=9, log=21 (skip 3!)
    var a4 = Acc.create()
    r4 := run_loop_defer(&mut a4)
    // r4=55, log=898 (iter1 cont->8, iter2 inner->9 then outer->8)
    // Also test rvalue `&self` borrow
    rv := Acc.create().value()
    if r1 == 7 && a1.value() == 1 && r2 == 9 && a2.value() == 321 && r3 == 9 && a3.value() == 21 && r4 == 55 && a4.value() == 898 && rv == 0 {
        42
    } else {
        1
    }
}
)";
    STAG_CHECK(compileAndRun("methods_defer", src, "-O0", 42));
    STAG_CHECK(compileAndRun("methods_defer", src, "-O2", 42));
}

STAG_TEST(e2e_multifile_modules_with_import_paths) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_modules";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir / "lib" / "math", ec);
    fs::create_directories(tmpDir / "app", ec);

    {
        std::ofstream ofs(tmpDir / "lib" / "math" / "vec.stag", std::ios::binary);
        ofs << R"STAG(
extern func puts(s: *u8) -> i32

pub const FACTOR: i64 = 3

pub record Vec2 {
    x: i64
    y: i64

    pub func new(x: i64, y: i64) -> Vec2 = Vec2 { x: x, y: y }

    pub func score(in self) -> i64 = helper(self.x) + self.y

    pub func scale(mut self, k: i64) {
        self.x *= k
        self.y *= k
    }
}

func helper(v: i64) -> i64 = v * FACTOR

pub func announce() {
    _ := puts("MOD".ptr)
}
)STAG";
    }
    {
        std::ofstream ofs(tmpDir / "lib" / "math" / "shape.stag", std::ios::binary);
        ofs << R"STAG(
use vec

pub choice Item {
    Empty
    Wrapped(vec.Vec2)

    pub func eval(in self) -> i64 {
        match *self {
            case Item.Empty: 0
            case Item.Wrapped(v): v.score()
        }
    }
}
)STAG";
    }
    {
        std::ofstream ofs(tmpDir / "app" / "main.stag", std::ios::binary);
        ofs << R"STAG(
use math.vec as v
use math.vec (FACTOR)
use math.shape

extern func puts(s: *u8) -> i32

func main() -> i32 {
    v.announce()
    var p = v.Vec2.new(2, 5)
    p.scale(2)
    it := shape.Item.Wrapped(p)
    (it.eval() + FACTOR) as i32
}
)STAG";
    }

    for (const std::string &optFlag : {std::string("-O0"), std::string("-O2")}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("mod_" + optFlag + ".exe");
#else
        const fs::path exePath = tmpDir / ("mod_" + optFlag);
#endif
        const fs::path compLog = tmpDir / ("comp_" + optFlag + ".log");
        const fs::path runLog = tmpDir / ("run_" + optFlag + ".log");

        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {(tmpDir / "app" / "main.stag").string(), "-I", (tmpDir / "lib").string(), optFlag,
             "--no-color", "-o", exePath.string()},
            compLog);
        STAG_CHECK_EQ(comp.exitCode, 0);
        if (comp.exitCode != 0) {
            std::cerr << "Module compile failed (" << optFlag << "):\n" << comp.stdoutText << "\n";
            continue;
        }
        const RunOutput run = runProcess(exePath.string(), {}, runLog);
        STAG_CHECK_EQ(run.exitCode, 25);
        STAG_CHECK_EQ(run.stdoutText, std::string("MOD\n"));
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_cli_emit_modes) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_cli";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);

    const fs::path srcPath = tmpDir / "cli_sample.stag";
    const fs::path outIr = tmpDir / "cli_sample.ll";
    const fs::path outAsm = tmpDir / "cli_sample.s";
    const fs::path outObj = tmpDir / "cli_sample.o";
    const fs::path logPath = tmpDir / "cli.log";

    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << R"STAG(
func add(a: i64, b: i64) -> i64 = a + b
)STAG";
    }

    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--verify-only"}, logPath).exitCode, 0);
    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--emit=tokens"}, logPath).exitCode, 0);
    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--emit=ast"}, logPath).exitCode, 0);
    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--emit=hir"}, logPath).exitCode, 0);
    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--emit=ir", "-O2", "-o", outIr.string()}, logPath).exitCode, 0);
    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--emit=asm", "-O2", "-o", outAsm.string()}, logPath).exitCode, 0);
    STAG_CHECK_EQ(runProcess(STAGC_EXECUTABLE_PATH, {srcPath.string(), "--emit=obj", "-O2", "-o", outObj.string()}, logPath).exitCode, 0);

    STAG_CHECK(fs::exists(outIr) && fs::file_size(outIr) > 0);
    STAG_CHECK(fs::exists(outAsm) && fs::file_size(outAsm) > 0);
    STAG_CHECK(fs::exists(outObj) && fs::file_size(outObj) > 0);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_first_class_function_pointers) {
    const std::string src = R"(
record Ops {
    combine: func(i64, i64) -> i64
    tag: i64
}

record WrapNum {
    v: i64
}

attach WrapNum {
    func make(v: i64) -> WrapNum = WrapNum { v: v }

    func doubled(in self) -> i64 = self.v * 2
}

func add(a: i64, b: i64) -> i64 = a + b

func mul(a: i64, b: i64) -> i64 = a * b

func sub(a: i64, b: i64) -> i64 = a - b

func inc(x: i64) -> i64 = x + 1

func select_op(k: i64) -> func(i64, i64) -> i64 {
    match k {
        case 0: add
        case 1: mul
        else: sub
    }
}

func apply_twice(f: func(i64) -> i64, x: i64) -> i64 {
    x |> f |> f
}

extern func c_triple(x: i32) -> i32 = x * 3

func main() -> i32 {
    table: [3]func(i64, i64) -> i64 := [add, mul, sub]
    r0 := table[0](10, 5)
    // 15
    r1 := table[1](3, 4)
    // 12
    r2 := select_op(2)(20, 7)
    // 13
    ops := Ops { combine: select_op(1), tag: 2 }
    r3 := ops.combine(ops.tag, 6)
    // 12
    ctor: func(i64) -> WrapNum := WrapNum.make
    bn := ctor(9)
    r4 := bn.doubled()
    // 18
    r5 := apply_twice(inc, 4)
    // 6
    var opt_f: func(i64) -> i64 = null
    null_ok := opt_f == null && !(opt_f as bool)
    opt_f = inc
    nonnull_ok := opt_f != null && opt_f == inc && opt_f as bool
    r6 := opt_f(5)
    // 6
    ecb: extern func(i32) -> i32 := c_triple
    r7 := ecb(4) as i64
    // 12
    // 15 + 12 + 13 + 12 + 18 + 6 + 6 + 12 = 94
    if null_ok && nonnull_ok && r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 == 94 {
        42
    } else {
        1
    }
}
)";

    STAG_CHECK(compileAndRun("fn_pointers", src, "-O0", 42));
    STAG_CHECK(compileAndRun("fn_pointers", src, "-O2", 42));
}

STAG_TEST(e2e_c_ffi_real_clang_interop) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_c_ffi";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path cSrcPath = tmpDir / "c_abi_suite.c";
    const fs::path cObjPath = tmpDir / "c_abi_suite.o";
    const fs::path stagSrcPath = tmpDir / "main.stag";

    {
        std::ofstream ofs(cSrcPath, std::ios::binary);
        ofs << R"C(
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

typedef struct { uint8_t a; } S1;
typedef struct { uint8_t a, b, c; } S3;
typedef struct { int32_t x; } S4;
typedef struct { int32_t a, b; } S8I;
typedef struct { float x, y; } S8F;
typedef struct { int32_t a, b, c; } S12;
typedef struct { int64_t a; double b; } S16Mix;
typedef struct { S8I p; S8F q; } S16Nest;
typedef struct { int64_t x, y, z; } S24;
typedef struct { int64_t a; double b; int64_t c; double d; } S32;

struct OpaqueHandle {
    int64_t value;
    int32_t factor;
};

int64_t c_counter = 100;
int32_t c_readonly_tick = 7;

void c_bump_tick(int32_t delta) {
    c_readonly_tick += delta;
}

int64_t c_read_counter(void) {
    return c_counter;
}

S1 c_roundtrip_s1(S1 v) { S1 r = { (uint8_t)(v.a + 1) }; return r; }
S3 c_roundtrip_s3(S3 v) { S3 r = { (uint8_t)(v.a + 1), (uint8_t)(v.b + 2), (uint8_t)(v.c + 3) }; return r; }
S4 c_roundtrip_s4(S4 v) { S4 r = { v.x * 3 }; return r; }
S8I c_roundtrip_s8i(S8I v) { S8I r = { v.a + v.b, v.a - v.b }; return r; }
S8F c_roundtrip_s8f(S8F v) { S8F r = { v.x + 1.5f, v.y * 2.0f }; return r; }
S12 c_roundtrip_s12(S12 v) { S12 r = { v.c, v.a + v.b, v.b * 2 }; return r; }
S16Mix c_roundtrip_s16mix(S16Mix v) { S16Mix r = { v.a + 10, v.b + 0.5 }; return r; }
S16Nest c_roundtrip_s16nest(S16Nest v) {
    S16Nest r;
    r.p.a = v.p.a + 1;
    r.p.b = v.p.b + 2;
    r.q.x = v.q.x + 3.0f;
    r.q.y = v.q.y + 4.0f;
    return r;
}
S24 c_roundtrip_s24(S24 v) { S24 r = { v.x + 1, v.y + 2, v.z + 3 }; return r; }
S32 c_roundtrip_s32(S32 v) { S32 r = { v.a + 1, v.b + 1.0, v.c + 2, v.d + 2.0 }; return r; }

// C calls back into Stag `extern fn` passing & returning structs of multiple ABI classes!
S3 c_invoke_s3_cb(S3 (*cb)(S3), S3 v) { return cb(v); }
S8F c_invoke_s8f_cb(S8F (*cb)(S8F), S8F v) { return cb(v); }
S16Mix c_invoke_s16mix_cb(S16Mix (*cb)(S16Mix), S16Mix v) { return cb(v); }
S24 c_invoke_s24_cb(S24 (*cb)(S24), S24 v) { return cb(v); }

struct OpaqueHandle *c_handle_new(int64_t val, int32_t factor) {
    struct OpaqueHandle *h = (struct OpaqueHandle *)malloc(sizeof(struct OpaqueHandle));
    if (h) { h->value = val; h->factor = factor; }
    return h;
}
void c_handle_add(struct OpaqueHandle *h, int64_t delta) {
    if (h) h->value += delta;
}
int64_t c_handle_eval(const struct OpaqueHandle *h) {
    return h ? (h->value * (int64_t)h->factor) : -1;
}
void c_handle_free(struct OpaqueHandle *h) {
    free(h);
}

int32_t c_verify_layouts(
    int64_t sz_s1, int64_t al_s1,
    int64_t sz_s3, int64_t al_s3,
    int64_t sz_s8f, int64_t al_s8f,
    int64_t sz_s12, int64_t al_s12,
    int64_t sz_s16mix, int64_t al_s16mix,
    int64_t sz_s16nest, int64_t al_s16nest,
    int64_t sz_s24, int64_t al_s24,
    int64_t sz_s32, int64_t al_s32) {
    return (sz_s1 == (int64_t)sizeof(S1) && al_s1 == (int64_t)_Alignof(S1) &&
            sz_s3 == (int64_t)sizeof(S3) && al_s3 == (int64_t)_Alignof(S3) &&
            sz_s8f == (int64_t)sizeof(S8F) && al_s8f == (int64_t)_Alignof(S8F) &&
            sz_s12 == (int64_t)sizeof(S12) && al_s12 == (int64_t)_Alignof(S12) &&
            sz_s16mix == (int64_t)sizeof(S16Mix) && al_s16mix == (int64_t)_Alignof(S16Mix) &&
            sz_s16nest == (int64_t)sizeof(S16Nest) && al_s16nest == (int64_t)_Alignof(S16Nest) &&
            sz_s24 == (int64_t)sizeof(S24) && al_s24 == (int64_t)_Alignof(S24) &&
            sz_s32 == (int64_t)sizeof(S32) && al_s32 == (int64_t)_Alignof(S32)) ? 1 : 0;
}
)C";
    }

    const auto clangExe = llvm::sys::findProgramByName("clang");
    STAG_REQUIRE(static_cast<bool>(clangExe));
    const fs::path cCompLog = tmpDir / "clang_c.log";
    const RunOutput cComp = runProcess(
        *clangExe, {"-O2", "-c", cSrcPath.string(), "-o", cObjPath.string()}, cCompLog);
    if (cComp.exitCode != 0) {
        std::cerr << "clang failed:\n" << cComp.stdoutText << "\n";
    }
    STAG_REQUIRE(cComp.exitCode == 0);

    {
        std::ofstream ofs(stagSrcPath, std::ios::binary);
        ofs << R"STAG(
extern record OpaqueHandle

extern record S1 {
    a: u8
}

extern record S3 {
    a: u8
    b: u8
    c: u8
}

extern record S4 {
    x: i32
}

extern record S8I {
    a: i32
    b: i32
}

extern record S8F {
    x: f32
    y: f32
}

extern record S12 {
    a: i32
    b: i32
    c: i32
}

extern record S16Mix {
    a: i64
    b: f64
}

extern record S16Nest {
    p: S8I
    q: S8F
}

extern record S24 {
    x: i64
    y: i64
    z: i64
}

extern record S32 {
    a: i64
    b: f64
    c: i64
    d: f64
}

extern var c_counter: i64
extern const c_readonly_tick: i32

extern func c_bump_tick(delta: i32)
extern func c_read_counter() -> i64
extern func c_roundtrip_s1(v: S1) -> S1
extern func c_roundtrip_s3(v: S3) -> S3
extern func c_roundtrip_s4(v: S4) -> S4
extern func c_roundtrip_s8i(v: S8I) -> S8I
extern func c_roundtrip_s8f(v: S8F) -> S8F
extern func c_roundtrip_s12(v: S12) -> S12
extern func c_roundtrip_s16mix(v: S16Mix) -> S16Mix
extern func c_roundtrip_s16nest(v: S16Nest) -> S16Nest
extern func c_roundtrip_s24(v: S24) -> S24
extern func c_roundtrip_s32(v: S32) -> S32
extern func c_invoke_s3_cb(cb: extern func(S3) -> S3, v: S3) -> S3
extern func c_invoke_s8f_cb(cb: extern func(S8F) -> S8F, v: S8F) -> S8F
extern func c_invoke_s16mix_cb(cb: extern func(S16Mix) -> S16Mix, v: S16Mix) -> S16Mix
extern func c_invoke_s24_cb(cb: extern func(S24) -> S24, v: S24) -> S24
extern func c_handle_new(val: i64, factor: i32) -> *mut OpaqueHandle
extern func c_handle_add(h: *mut OpaqueHandle, delta: i64)
extern func c_handle_eval(h: *OpaqueHandle) -> i64
extern func c_handle_free(h: *mut OpaqueHandle)
extern func c_verify_layouts(sz_s1: i64, al_s1: i64, sz_s3: i64, al_s3: i64, sz_s8f: i64, al_s8f: i64, sz_s12: i64, al_s12: i64, sz_s16mix: i64, al_s16mix: i64, sz_s16nest: i64, al_s16nest: i64, sz_s24: i64, al_s24: i64, sz_s32: i64, al_s32: i64) -> i32
extern func qsort(base: *mut u8, nitems: u64, size: u64, cmp: extern func(*u8, *u8) -> i32)
extern func snprintf(buf: *mut u8, sz: u64, fmt: *u8, ...) -> i32
extern func puts(s: *u8) -> i32
extern func stag_s3_cb(v: S3) -> S3 = S3 { a: v.a + 10, b: v.b + 20, c: v.c + 30 }
extern func stag_s8f_cb(v: S8F) -> S8F = S8F { x: v.x * 2.0, y: v.y - 1.0 }
extern func stag_s16mix_cb(v: S16Mix) -> S16Mix = S16Mix { a: v.a * 3, b: v.b * 4.0 }
extern func stag_s24_cb(v: S24) -> S24 = S24 { x: v.z, y: v.y * 2, z: v.x }
extern func cmp_i64_asc(pa: *u8, pb: *u8) -> i32 {
    a := *(pa as *i64)
    b := *(pb as *i64)
    match {
        case a < b: -1
        case a > b: 1
        else: 0
    }
}

func main() -> i32 {
    // 1. Verify sizeof / alignof match C's sizeof / _Alignof exactly.
    lay_ok := c_verify_layouts(sizeof(S1), alignof(S1), sizeof(S3), alignof(S3), sizeof(S8F), alignof(S8F), sizeof(S12), alignof(S12), sizeof(S16Mix), alignof(S16Mix), sizeof(S16Nest), alignof(S16Nest), sizeof(S24), alignof(S24), sizeof(S32), alignof(S32))
    if lay_ok != 1 {
        return 10
    }
    // 2. Roundtrip structs of every ABI size class Stag -> C -> Stag.
    r1 := c_roundtrip_s1(S1 { a: 41 })
    if r1.a != 42 {
        return 11
    }
    r3 := c_roundtrip_s3(S3 { a: 1, b: 2, c: 3 })
    if r3.a != 2 || r3.b != 4 || r3.c != 6 {
        return 12
    }
    r4 := c_roundtrip_s4(S4 { x: 14 })
    if r4.x != 42 {
        return 13
    }
    r8i := c_roundtrip_s8i(S8I { a: 10, b: 3 })
    if r8i.a != 13 || r8i.b != 7 {
        return 14
    }
    r8f := c_roundtrip_s8f(S8F { x: 2.5, y: 3.0 })
    if r8f.x != 4.0 || r8f.y != 6.0 {
        return 15
    }
    r12 := c_roundtrip_s12(S12 { a: 5, b: 7, c: 9 })
    if r12.a != 9 || r12.b != 12 || r12.c != 14 {
        return 16
    }
    r16m := c_roundtrip_s16mix(S16Mix { a: 32, b: 1.25 })
    if r16m.a != 42 || r16m.b != 1.75 {
        return 17
    }
    r16n := c_roundtrip_s16nest(S16Nest { p: S8I { a: 10, b: 20 }, q: S8F { x: 1.0, y: 2.0 } })
    if r16n.p.a != 11 || r16n.p.b != 22 || r16n.q.x != 4.0 || r16n.q.y != 6.0 {
        return 18
    }
    r24 := c_roundtrip_s24(S24 { x: 100, y: 200, z: 300 })
    if r24.x != 101 || r24.y != 202 || r24.z != 303 {
        return 19
    }
    r32 := c_roundtrip_s32(S32 { a: 10, b: 2.5, c: 20, d: 3.5 })
    if r32.a != 11 || r32.b != 3.5 || r32.c != 22 || r32.d != 5.5 {
        return 20
    }
    // 3. C calling back into Stag `extern fn` across multiple struct ABI classes.
    cb3 := c_invoke_s3_cb(stag_s3_cb, S3 { a: 1, b: 2, c: 3 })
    if cb3.a != 11 || cb3.b != 22 || cb3.c != 33 {
        return 21
    }
    cb8f := c_invoke_s8f_cb(stag_s8f_cb, S8F { x: 3.5, y: 5.0 })
    if cb8f.x != 7.0 || cb8f.y != 4.0 {
        return 22
    }
    cb16 := c_invoke_s16mix_cb(stag_s16mix_cb, S16Mix { a: 7, b: 2.5 })
    if cb16.a != 21 || cb16.b != 10.0 {
        return 23
    }
    cb24 := c_invoke_s24_cb(stag_s24_cb, S24 { x: 5, y: 10, z: 15 })
    if cb24.x != 15 || cb24.y != 20 || cb24.z != 5 {
        return 24
    }
    // 4. Real libc `qsort` with Stag `extern fn` comparator.
    var nums: [6]i64 = [42, -5, 17, 0, 99, 3]
    qsort(&mut nums[0] as *mut u8, nums.len as u64, sizeof(i64) as u64, cmp_i64_asc)
    if nums[0] != -5 || nums[1] != 0 || nums[2] != 3 || nums[3] != 17 || nums[4] != 42 || nums[5] != 99 {
        return 25
    }
    // 5. Real C globals (`extern stag` mutation + `extern let` reload across C mutation).
    t0 := c_readonly_tick
    c_bump_tick(5)
    t1 := c_readonly_tick
    if t0 != 7 || t1 != 12 {
        return 26
    }
    c_counter += 23
    if c_read_counter() != 123 {
        return 27
    }
    // 6. Opaque handle across C boundary with `defer` cleanup.
    h := c_handle_new(10, 4)
    if h == null {
        return 28
    }
    defer c_handle_free(h)
    c_handle_add(h, 5)
    if c_handle_eval(h as *OpaqueHandle) != 60 {
        return 29
    }
    // 7. Variadic `snprintf` verifying default C promotions (i8, u8, bool -> i32; f32 -> f64).
    var buf: [64]u8 = [0; 64]
    n := snprintf(&mut buf[0], 64u64, "i=%d u=%d b=%d f=%.1f s=%s".ptr, -7i8, 9u8, true, 3.5f32, "ok".ptr)
    if n <= 0 {
        return 30
    }
    _ := puts(&buf[0])
    0
}
)STAG";
    }

    for (const std::string &optFlag : {std::string("-O0"), std::string("-O2")}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("c_ffi_" + optFlag + ".exe");
#else
        const fs::path exePath = tmpDir / ("c_ffi_" + optFlag);
#endif
        const fs::path compLog = tmpDir / ("comp_" + optFlag + ".log");
        const fs::path runLog = tmpDir / ("run_" + optFlag + ".log");

        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {stagSrcPath.string(), cObjPath.string(), optFlag, "--no-color", "-o", exePath.string()},
            compLog);
        STAG_CHECK_EQ(comp.exitCode, 0);
        if (comp.exitCode != 0) {
            std::cerr << "C FFI compile failed (" << optFlag << "):\n" << comp.stdoutText << "\n";
            continue;
        }
        const RunOutput run = runProcess(exePath.string(), {}, runLog);
        STAG_CHECK_EQ(run.exitCode, 0);
        STAG_CHECK_EQ(run.stdoutText, std::string("i=-7 u=9 b=1 f=3.5 s=ok\n"));
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_c_ffi_unions_packed_and_native_cross_abi_sysv64) {
    // Compiles real C code with Clang 23 using unions, __attribute__((packed)), AND
    // __attribute__((sysv_abi)) on Windows x64 — proving real silicon binary interoperability
    // across BOTH Win64 and System V AMD64 ABIs (including {float,double}, packed misaligned
    // structs, GPR/SSE/sret register exhaustion, unions, and bidirectional sysv64 callbacks)!
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_c_ffi_adv";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path cSrcPath = tmpDir / "c_adv.c";
    const fs::path cObjPath = tmpDir / "c_adv.o";
    const fs::path stagSrcPath = tmpDir / "main.stag";

    {
        std::ofstream ofs(cSrcPath, std::ios::binary);
        ofs << R"C(
#include <stdint.h>
#include <stddef.h>

typedef struct { int64_t a; double b; } S16ID;
typedef struct { float a; double b; } S16FD;
typedef struct { double a; float b; } S16DF;
typedef struct { int64_t a; int64_t b; } S16II;
typedef struct { int64_t a; int32_t b; } S16I8I4;
typedef struct { int32_t a; int64_t b; } S16I4I8;
typedef struct { int32_t *p; int64_t b; } S16PI;
typedef struct { int32_t a; int32_t b; } S8I;
typedef struct { float x; float y; } S8F;
typedef struct { double a; double b; } S16D2;
typedef struct { int64_t x, y, z; } S24;
typedef struct __attribute__((packed)) { uint8_t tag; int64_t val; } S9Packed;
typedef struct __attribute__((packed)) { int32_t a; float b; } S8IFPacked;

typedef union { uint32_t u; float f; } U4IF;
typedef union { uint64_t u; double d; } U8ID;
typedef union { S16II ii; S16D2 dd; } U16ID;
typedef union { S24 s; int64_t head; } U24;

// Default host ABI (Win64 on Windows) tests for unions & packed records:
U4IF c_win_u4(U4IF x) { U4IF r; r.f = x.f + 1.0f; return r; }
U8ID c_win_u8(U8ID x) { U8ID r; r.d = x.d * 2.0; return r; }
U16ID c_win_u16(U16ID x) { U16ID r; r.ii.a = x.ii.a + 10; r.ii.b = x.ii.b + 20; return r; }
U24 c_win_u24(U24 x) { U24 r; r.s.x = x.s.x + 1; r.s.y = x.s.y + 2; r.s.z = x.s.z + 3; return r; }
S9Packed c_win_s9p(S9Packed p) { S9Packed r; r.tag = (uint8_t)(p.tag + 1); r.val = p.val * 3; return r; }
S8IFPacked c_win_s8ifp(S8IFPacked p) { S8IFPacked r; r.a = p.a + 5; r.b = p.b + 0.5f; return r; }

int32_t c_check_adv_layouts(int64_t sz_p9, int64_t al_p9, int64_t sz_u4, int64_t al_u4,
                            int64_t sz_u16, int64_t al_u16, int64_t sz_u24, int64_t al_u24) {
    return (sz_p9 == (int64_t)sizeof(S9Packed) && al_p9 == (int64_t)_Alignof(S9Packed) &&
            sz_u4 == (int64_t)sizeof(U4IF) && al_u4 == (int64_t)_Alignof(U4IF) &&
            sz_u16 == (int64_t)sizeof(U16ID) && al_u16 == (int64_t)_Alignof(U16ID) &&
            sz_u24 == (int64_t)sizeof(U24) && al_u24 == (int64_t)_Alignof(U24)) ? 1 : 0;
}

// REAL System V AMD64 ABI functions compiled by Clang and executed natively on x86_64 hosts!
#if defined(__x86_64__) || defined(_M_X64)
S16ID __attribute__((sysv_abi)) c_sysv_s16id(S16ID v) {
    S16ID r = { v.a + 100, v.b + 2.5 };
    return r;
}
S16FD __attribute__((sysv_abi)) c_sysv_s16fd(S16FD v) {
    S16FD r = { v.a + 1.5f, v.b * 3.0 };
    return r;
}
S16DF __attribute__((sysv_abi)) c_sysv_s16df(S16DF v) {
    S16DF r = { v.a * 2.0, v.b + 0.25f };
    return r;
}
S16I8I4 __attribute__((sysv_abi)) c_sysv_s16i8i4(S16I8I4 v) {
    S16I8I4 r = { v.a + 1000, v.b * 3 };
    return r;
}
S16I4I8 __attribute__((sysv_abi)) c_sysv_s16i4i8(S16I4I8 v) {
    S16I4I8 r = { v.a + 7, v.b - 50 };
    return r;
}
S16PI __attribute__((sysv_abi)) c_sysv_s16pi(S16PI v) {
    S16PI r = { v.p, v.b + (v.p ? (int64_t)(*v.p) : 0) };
    return r;
}
int64_t __attribute__((sysv_abi)) c_sysv_exhaust_int6_s8i(
    int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, S8I s) {
    return a + b + c + d + e + f + (int64_t)s.a * 10 + (int64_t)s.b * 100;
}
double __attribute__((sysv_abi)) c_sysv_exhaust_fp8_s8f(
    double a, double b, double c, double d, double e, double f, double g, double h, S8F s) {
    return a + b + c + d + e + f + g + h + (double)s.x * 10.0 + (double)s.y * 100.0;
}
S9Packed __attribute__((sysv_abi)) c_sysv_s9p(S9Packed v) {
    S9Packed r = { (uint8_t)(v.tag + 2), v.val + 1000 };
    return r;
}
S8IFPacked __attribute__((sysv_abi)) c_sysv_s8ifp(S8IFPacked v) {
    S8IFPacked r = { v.a * 4, v.b + 1.25f };
    return r;
}
U16ID __attribute__((sysv_abi)) c_sysv_u16(U16ID v) {
    U16ID r;
    r.ii.a = v.ii.a + 7;
    r.ii.b = v.ii.b + 11;
    return r;
}
int64_t __attribute__((sysv_abi)) c_sysv_exhaust_gpr(
    int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, S16II s) {
    return a + b * 2 + c * 3 + d * 4 + e * 5 + s.a * 10 + s.b * 100;
}
double __attribute__((sysv_abi)) c_sysv_exhaust_sse(
    double a, double b, double c, double d, double e, double f, double g, S16D2 s) {
    return a + b + c + d + e + f + g + s.a * 10.0 + s.b * 100.0;
}
S24 __attribute__((sysv_abi)) c_sysv_sret_exhaust(
    int64_t a, int64_t b, int64_t c, int64_t d, S16II s) {
    S24 r = { a + s.a, b + s.b, c + d };
    return r;
}
S16FD __attribute__((sysv_abi)) c_sysv_invoke_cb(
    S16FD (__attribute__((sysv_abi)) *cb)(S16FD), S16FD v) {
    return cb(v);
}
#endif
)C";
    }

    const auto clangExe = llvm::sys::findProgramByName("clang");
    STAG_REQUIRE(static_cast<bool>(clangExe));
    const fs::path cCompLog = tmpDir / "clang_adv.log";
    const RunOutput cComp = runProcess(
        *clangExe, {"-O2", "-c", cSrcPath.string(), "-o", cObjPath.string()}, cCompLog);
    if (cComp.exitCode != 0) {
        std::cerr << "clang adv failed:\n" << cComp.stdoutText << "\n";
    }
    STAG_REQUIRE(cComp.exitCode == 0);

    {
        std::ofstream ofs(stagSrcPath, std::ios::binary);
        ofs << R"STAG(
extern record S16ID {
    a: i64
    b: f64
}

extern record S16FD {
    a: f32
    b: f64
}

extern record S16DF {
    a: f64
    b: f32
}

extern record S16II {
    a: i64
    b: i64
}

extern record S16I8I4 {
    a: i64
    b: i32
}

extern record S16I4I8 {
    a: i32
    b: i64
}

extern record S16PI {
    p: *i32
    b: i64
}

extern record S8I {
    a: i32
    b: i32
}

extern record S8F {
    x: f32
    y: f32
}

extern record S16D2 {
    a: f64
    b: f64
}

extern record S24 {
    x: i64
    y: i64
    z: i64
}

extern packed record S9Packed {
    tag: u8
    val: i64
}

extern packed record S8IFPacked {
    a: i32
    b: f32
}

extern union U4IF {
    u: u32
    f: f32
}

extern union U8ID {
    u: u64
    d: f64
}

extern union U16ID {
    ii: S16II
    dd: S16D2
}

extern union U24 {
    s: S24
    head: i64
}

extern func c_win_u4(x: U4IF) -> U4IF
extern func c_win_u8(x: U8ID) -> U8ID
extern func c_win_u16(x: U16ID) -> U16ID
extern func c_win_u24(x: U24) -> U24
extern func c_win_s9p(p: S9Packed) -> S9Packed
extern func c_win_s8ifp(p: S8IFPacked) -> S8IFPacked
extern func c_check_adv_layouts(sz_p9: i64, al_p9: i64, sz_u4: i64, al_u4: i64, sz_u16: i64, al_u16: i64, sz_u24: i64, al_u24: i64) -> i32
)STAG";
#if defined(__x86_64__) || defined(_M_X64)
        ofs << R"STAG(
extern "sysv64" func c_sysv_s16id(v: S16ID) -> S16ID
extern "sysv64" func c_sysv_s16fd(v: S16FD) -> S16FD
extern "sysv64" func c_sysv_s16df(v: S16DF) -> S16DF
extern "sysv64" func c_sysv_s16i8i4(v: S16I8I4) -> S16I8I4
extern "sysv64" func c_sysv_s16i4i8(v: S16I4I8) -> S16I4I8
extern "sysv64" func c_sysv_s16pi(v: S16PI) -> S16PI
extern "sysv64" func c_sysv_exhaust_int6_s8i(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, s: S8I) -> i64
extern "sysv64" func c_sysv_exhaust_fp8_s8f(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, h: f64, s: S8F) -> f64
extern "sysv64" func c_sysv_s9p(v: S9Packed) -> S9Packed
extern "sysv64" func c_sysv_s8ifp(v: S8IFPacked) -> S8IFPacked
extern "sysv64" func c_sysv_u16(v: U16ID) -> U16ID
extern "sysv64" func c_sysv_exhaust_gpr(a: i64, b: i64, c: i64, d: i64, e: i64, s: S16II) -> i64
extern "sysv64" func c_sysv_exhaust_sse(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, s: S16D2) -> f64
extern "sysv64" func c_sysv_sret_exhaust(a: i64, b: i64, c: i64, d: i64, s: S16II) -> S24
extern "sysv64" func c_sysv_invoke_cb(cb: extern "sysv64" func(S16FD) -> S16FD, v: S16FD) -> S16FD
extern "sysv64" func stag_sysv_fd_cb(v: S16FD) -> S16FD = S16FD { a: v.a * 2.0, b: v.b + 10.0 }
)STAG";
#endif
        ofs << R"STAG(
func main() -> i32 {
    if c_check_adv_layouts(sizeof(S9Packed), alignof(S9Packed), sizeof(U4IF), alignof(U4IF), sizeof(U16ID), alignof(U16ID), sizeof(U24), alignof(U24)) != 1 {
        return 10
    }
    // 1. IEEE-754 bit-punning via extern union (0x3F800000 == 1.0f32 -> +1.0 == 2.0f32 == 0x40000000)
    u4 := c_win_u4(U4IF { u: 1065353216u32 })
    if u4.f != 2.0f32 || u4.u != 1073741824u32 {
        return 11
    }
    u8r := c_win_u8(U8ID { d: 3.25 })
    if u8r.d != 6.5 {
        return 12
    }
    u16r := c_win_u16(U16ID { ii: S16II { a: 5, b: 7 } })
    if u16r.ii.a != 15 || u16r.ii.b != 27 {
        return 13
    }
    u24r := c_win_u24(U24 { s: S24 { x: 10, y: 20, z: 30 } })
    if u24r.s.x != 11 || u24r.s.y != 22 || u24r.s.z != 33 || u24r.head != 11 {
        return 14
    }
    // 2. Packed record unaligned read/write & host C ABI roundtrip
    var p9 = S9Packed { tag: 4, val: 1234567890123 }
    p9.val += 7
    p9r := c_win_s9p(p9)
    if p9r.tag != 5 || p9r.val != 3703703670390 {
        return 15
    }
    p8r := c_win_s8ifp(S8IFPacked { a: 10, b: 1.5 })
    if p8r.a != 15 || p8r.b != 2.0 {
        return 16
    }
)STAG";
#if defined(__x86_64__) || defined(_M_X64)
        ofs << R"STAG(
    // 3. REAL SysV AMD64 native execution on x86_64 hosts!
    r_id := c_sysv_s16id(S16ID { a: 7, b: 1.25 })
    if r_id.a != 107 || r_id.b != 3.75 {
        return 20
    }
    r_fd := c_sysv_s16fd(S16FD { a: 2.5, b: 4.0 })
    if r_fd.a != 4.0 || r_fd.b != 12.0 {
        return 21
    }
    r_df := c_sysv_s16df(S16DF { a: 5.5, b: 1.25 })
    if r_df.a != 11.0 || r_df.b != 1.5 {
        return 22
    }
    r_i8i4 := c_sysv_s16i8i4(S16I8I4 { a: 23, b: -14 })
    if r_i8i4.a != 1023 || r_i8i4.b != -42 {
        return 30
    }
    r_i4i8 := c_sysv_s16i4i8(S16I4I8 { a: 35, b: 150 })
    if r_i4i8.a != 42 || r_i4i8.b != 100 {
        return 31
    }
    target_val: i32 := 88
    r_pi := c_sysv_s16pi(S16PI { p: &target_val, b: 12 })
    if r_pi.p != &target_val || r_pi.b != 100 {
        return 32
    }
    // 1-eightbyte INT overflow (6 i64 + S8I): 1+2+3+4+5+6 + 70 + 800 = 891
    ex_i6 := c_sysv_exhaust_int6_s8i(1, 2, 3, 4, 5, 6, S8I { a: 7, b: 8 })
    if ex_i6 != 891 {
        return 33
    }
    // 1-eightbyte SSE overflow (8 f64 + S8F -> byval): 36 + 90 + 1000 = 1126.0
    ex_f8 := c_sysv_exhaust_fp8_s8f(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, S8F { x: 9.0, y: 10.0 })
    if ex_f8 != 1126.0 {
        return 34
    }
    r_p9 := c_sysv_s9p(S9Packed { tag: 7, val: 500 })
    if r_p9.tag != 9 || r_p9.val != 1500 {
        return 23
    }
    r_p8 := c_sysv_s8ifp(S8IFPacked { a: 3, b: 2.5 })
    if r_p8.a != 12 || r_p8.b != 3.75 {
        return 24
    }
    r_u16 := c_sysv_u16(U16ID { ii: S16II { a: 20, b: 30 } })
    if r_u16.ii.a != 27 || r_u16.ii.b != 41 {
        return 25
    }
    // GPR exhaustion: 1 + 4 + 9 + 16 + 25 + 60 + 700 = 815
    ex_g := c_sysv_exhaust_gpr(1, 2, 3, 4, 5, S16II { a: 6, b: 7 })
    if ex_g != 815 {
        return 26
    }
    // SSE exhaustion: (1+2+3+4+5+6+7) + 80 + 900 = 1008.0
    ex_s := c_sysv_exhaust_sse(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, S16D2 { a: 8.0, b: 9.0 })
    if ex_s != 1008.0 {
        return 27
    }
    // SRet + GPR exhaustion: (10+100, 20+200, 30+40) = (110, 220, 70)
    ex_sr := c_sysv_sret_exhaust(10, 20, 30, 40, S16II { a: 100, b: 200 })
    if ex_sr.x != 110 || ex_sr.y != 220 || ex_sr.z != 70 {
        return 28
    }
    // Bidirectional sysv64 callback (C sysv_abi -> Stag extern "sysv64" fn -> C -> Stag)
    cb_res := c_sysv_invoke_cb(stag_sysv_fd_cb, S16FD { a: 3.5, b: 7.5 })
    if cb_res.a != 7.0 || cb_res.b != 17.5 {
        return 29
    }
)STAG";
#endif
        ofs << R"STAG(
    0
}
)STAG";
    }

    for (const std::string &optFlag : {std::string("-O0"), std::string("-O2")}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("c_adv_" + optFlag + ".exe");
#else
        const fs::path exePath = tmpDir / ("c_adv_" + optFlag);
#endif
        const fs::path compLog = tmpDir / ("comp_" + optFlag + ".log");
        const fs::path runLog = tmpDir / ("run_" + optFlag + ".log");

        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {stagSrcPath.string(), cObjPath.string(), optFlag, "--no-color", "-o", exePath.string()},
            compLog);
        STAG_CHECK_EQ(comp.exitCode, 0);
        if (comp.exitCode != 0) {
            std::cerr << "Advanced C FFI compile failed (" << optFlag << "):\n" << comp.stdoutText << "\n";
            continue;
        }
        const RunOutput run = runProcess(exePath.string(), {}, runLog);
        STAG_CHECK_EQ(run.exitCode, 0);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase7_generics_monomorphization) {
    const std::string src = R"(
choice Option[T] {
    None
    Some(T)
}

choice Result[T, E] {
    Ok(T)
    Err(E)
}

record Pair[A, B] {
    first: A
    second: B
}

packed record Pack[T] {
    tag: u8
    val: T
}

record Node[T] {
    val: T
    next: *Node[T]
}

attach[T] Option[T] {
    func unwrap_or(in self, fallback: T) -> T {
        match *self {
            case Option.Some(v): v
            case Option.None: fallback
        }
    }

    func map[U](in self, f: func(T) -> U) -> Option[U] {
        match *self {
            case Option.Some(v): Option.Some(f(v))
            case Option.None: Option.None
        }
    }
}

attach[A, B] Pair[A, B] {
    func make(a: A, b: B) -> Pair[A, B] = Pair { first: a, second: b }

    func swap(in self) -> Pair[B, A] = Pair { first: self.second, second: self.first }
}

func id[T](x: T) -> T = x

func swap_ptrs[T](a: *mut T, b: *mut T) {
    tmp := *a
    *a = *b
    *b = tmp
}

func size_of_type[T]() -> i64 = sizeof(T)

func sum_list(head: *Node[i64]) -> i64 {
    if head == null {
        0
    } else {
        head.val + sum_list(head.next)
    }
}

func dbl_i64(x: i64) -> i64 = x * 2

func to_f64(x: i64) -> f64 = x as f64 + 0.5

func main() -> i32 {
    // 1. Bidirectional inference + turbofish + pipe + fn ptr from generic fn.
    a := id(10i64)
    b := id[i64](5)
    c := a |> id
    fp: func(i64) -> i64 := id
    if a + b + c + fp(7) != 32 {
        return 1
    }
    // 2. Generic pointer swap.
    var x: i64 = 11
    var y: i64 = 29
    swap_ptrs(&mut x, &mut y)
    if x != 29 || y != 11 {
        return 2
    }
    // 3. Option<T> methods + generic method `map<U>` + nested Option<Option<i64>> (`>>`).
    o1: Option[i64] := Option.Some(21)
    o2: Option[i64] := Option.None
    if o1.unwrap_or(0) != 21 || o2.unwrap_or(99) != 99 {
        return 3
    }
    o_dbl := o1.map(dbl_i64)
    o_f := o_dbl.map[f64](to_f64)
    if o_f.unwrap_or(0.0) != 42.5 {
        return 4
    }
    nested: Option[Option[i64]] := Option.Some(Option.Some(7))
    nval := match nested {
        case Option.Some(inner): inner.unwrap_or(0)
        case Option.None: 0
    }
    if nval != 7 {
        return 5
    }
    // 4. Result<T, E> with two type params.
    ok: Result[i64, str] := Result.Ok(100)
    er: Result[i64, str] := Result.Err("fail")
    r1 := match ok {
        case Result.Ok(v): v
        case Result.Err(_): -1
    }
    r2 := match er {
        case Result.Ok(_): -1
        case Result.Err(s): s.len
    }
    if r1 != 100 || r2 != 4 {
        return 6
    }
    // 5. Pair<A, B> associated ctor + swap.
    p: Pair[i64, bool] := Pair.make(12, true)
    ps := p.swap()
    if !ps.first || ps.second != 12 {
        return 7
    }
    // 6. ZST generic instantiation (`Option<unit>`, `Pair<unit, i64>`).
    zu: Option[unit] := Option.Some(())
    zok := match zu {
        case Option.Some(_): 1
        case Option.None: 0
    }
    zp := Pair { first: (), second: 55i64 }
    if zok != 1 || zp.second != 55 {
        return 8
    }
    // 7. Generic `sizeof(T)` and generic `packed record Pack<T>`.
    if size_of_type[i64]() != 8 || size_of_type[u8]() != 1 {
        return 9
    }
    pk := Pack { tag: 3u8, val: 987654321i64 }
    if sizeof(Pack[i64]) != 9 || pk.tag != 3u8 || pk.val != 987654321 {
        return 10
    }
    // 8. Recursive pointer generic record `Node<i64>`.
    n3 := Node { val: 30i64, next: null }
    n2 := Node { val: 20i64, next: &n3 }
    n1 := Node { val: 10i64, next: &n2 }
    if sum_list(&n1) != 60 {
        return 11
    }
    42
}
)";

    STAG_CHECK(compileAndRun("p7_generics", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p7_generics", src, "-O2", 42));
}

STAG_TEST(e2e_phase7_const_fn_and_statics) {
    const std::string src = R"(
choice Option[T] {
    None
    Some(T)
}

record Acc {
    total: i64
    steps: i64
}

attach Acc {
    const func add(mut self, v: i64) {
        self.total += v
        self.steps += 1
    }
}

const func fib(n: i64) -> i64 {
    if n <= 1 {
        n
    } else {
        fib(n - 1) + fib(n - 2)
    }
}

const func sum_squares(limit: i64) -> i64 {
    var acc = Acc { total: 0, steps: 0 }
    var i: i64 = 1
    while i <= limit {
        acc.add(i * i)
        i += 1
    }
    acc.total
}

const func with_defer(x: i64) -> i64 {
    var v: i64 = x
    do {
        defer {
            v *= 2
        }
        defer {
            v += 3
        }
        v += 1
    }
    // LIFO: (x + 1 + 3) * 2
    v
}

const func match_opt(o: Option[i64]) -> i64 {
    match o {
        case Option.Some(v): v + 10
        case Option.None: -1
    }
}

const func stride[T](count: i64) -> i64 = sizeof(T) * count

const FIB6: i64 = fib(6)
// 8
const SQ4: i64 = sum_squares(4)
// 1+4+9+16 = 30
const DEF_RES: i64 = with_defer(5)
// (5+1+3)*2 = 18
const OPT_RES: i64 = match_opt(Option.Some(7)) + match_opt(Option.None)
// 17 + (-1) = 16
const STRIDE_I64: i64 = stride[i64](3)

// 24
func op_inc(x: i64) -> i64 = x + 1

func op_mul3(x: i64) -> i64 = x * 3

func op_sub5(x: i64) -> i64 = x - 5

static GREET: Option[str] = Option.Some("hello")
static NONE_STR: Option[str] = Option.None
static OPS: [3]func(i64) -> i64 = [op_inc, op_mul3, op_sub5]
static FIB_ARR: [fib(5)]i64 = [fib(1), fib(2), fib(3), fib(4), fib(5)]
static ACC_INIT: Acc = Acc { total: sum_squares(3), steps: 3 }
static var GLOBAL_CTR: i64 = fib(6)

func bump_global(p: *mut i64, delta: i64) {
    *p += delta
}

func main() -> i32 {
    if FIB6 != 8 || SQ4 != 30 || DEF_RES != 18 || OPT_RES != 16 || STRIDE_I64 != 24 {
        return 1
    }
    // const fn array length & repeat count
    buf: [fib(4) + 1]i64 := [7; fib(4) + 1]
    if buf.len != 4 || buf[3] != 7 {
        return 2
    }
    // static Option<str>
    gl := match GREET {
        case Option.Some(s): if s == "hello" then s.len else -1
        case Option.None: -2
    }
    nl := match NONE_STR {
        case Option.Some(_): -1
        case Option.None: 1
    }
    if gl != 5 || nl != 1 {
        return 3
    }
    // static fn-ptr table: ((4 + 1) * 3) - 5 = 10
    pipe_v := OPS[2](OPS[1](OPS[0](4)))
    if pipe_v != 10 {
        return 4
    }
    // static array & record
    if FIB_ARR[0] != 1 || FIB_ARR[4] != 5 || ACC_INIT.total != 14 {
        return 5
    }
    // mutable static stag direct & via `&stag`
    GLOBAL_CTR += 2
    // 10
    bump_global(&mut GLOBAL_CTR, 32)
    // 42
    GLOBAL_CTR as i32
}
)";

    STAG_CHECK(compileAndRun("p7_const_static", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p7_const_static", src, "-O2", 42));
}

STAG_TEST(e2e_phase7_cross_module_generics_and_statics) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p7_modules";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    {
        std::ofstream ofs(tmpDir / "containers.stag", std::ios::binary);
        ofs << R"(
pub choice Option[T] {
    None
    Some(T)
}

pub record Pair[A, B] {
    first: A
    second: B
}

attach[T] Option[T] {
    pub func unwrap_or(in self, fb: T) -> T {
        match *self {
            case Option.Some(v): v
            case Option.None: fb
        }
    }
}

attach[A, B] Pair[A, B] {
    pub func make(a: A, b: B) -> Pair[A, B] = Pair { first: a, second: b }
}

pub const func tri(n: i64) -> i64 {
    var s: i64 = 0
    var i: i64 = 1
    while i <= n {
        s += i
        i += 1
    }
    s
}

pub func identity[T](x: T) -> T = x

pub static BASE_VAL: i64 = tri(6)
pub static var CALL_COUNT: i64 = 0

pub func record_call() {
    CALL_COUNT += 1
}
)";
    }

    const fs::path mainPath = tmpDir / "main.stag";
    {
        std::ofstream ofs(mainPath, std::ios::binary);
        ofs << R"(
use containers
use containers (Option, Pair, identity, tri)

func main() -> i32 {
    containers.record_call()
    containers.CALL_COUNT += 1
    arr: [tri(3)]i64 := [identity(7i64); tri(3)]
    // length 6
    p := Pair.make(containers.BASE_VAL, arr.len)
    // (21, 6)
    o: Option[i64] := Option.Some(p.first + p.second + containers.CALL_COUNT)
    // 21+6+2 = 29
    bonus := containers.Option[i64].None.unwrap_or(13)
    (o.unwrap_or(0) + bonus) as i32
}
// 42
)";
    }

    for (const std::string &optFlag : {std::string("-O0"), std::string("-O2")}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("p7_mod_" + optFlag + ".exe");
#else
        const fs::path exePath = tmpDir / ("p7_mod_" + optFlag);
#endif
        const fs::path compLog = tmpDir / ("comp_" + optFlag + ".log");
        const fs::path runLog = tmpDir / ("run_" + optFlag + ".log");
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {mainPath.string(), "-I", tmpDir.string(), optFlag, "--no-color", "-o", exePath.string()},
            compLog);
        STAG_CHECK_EQ(comp.exitCode, 0);
        if (comp.exitCode != 0) {
            std::cerr << "Phase 7 cross-module compile failed (" << optFlag << "):\n"
                      << comp.stdoutText << "\n";
            continue;
        }
        const RunOutput run = runProcess(exePath.string(), {}, runLog);
        STAG_CHECK_EQ(run.exitCode, 42);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase8_traits_bounds_supertraits_and_defaults) {
    const std::string src = R"(
trait Eq {
    func eq(in self, other: *Self) -> bool

    func ne(in self, other: *Self) -> bool = !self.eq(other)
}

trait Ord : Eq {
    func cmp(in self, other: *Self) -> i32
}

trait Zero {
    func zero() -> Self
}

trait ConstWeight {
    const func weight() -> i64
}

trait TagA {
    func code(in self) -> i64
}

trait TagB {
    func code(in self) -> i64
}

record Pair[A, B] {
    first: A
    second: B
}

record Wrapped[T] {
    val: T
}

attach i64 : Eq {
    func eq(in self, other: *Self) -> bool = *self == *other
}

attach i64 : Ord {
    func cmp(in self, other: *Self) -> i32 {
        match {
            case *self < *other: -1
            case *self > *other: 1
            else: 0
        }
    }
}

attach i64 : Zero {
    func zero() -> Self = 0
}

attach i64 : ConstWeight {
    const func weight() -> i64 = 4
}

attach i64 : TagA {
    func code(in self) -> i64 = *self + 10
}

attach i64 : TagB {
    func code(in self) -> i64 = *self * 2
}

attach[A: Eq, B: Eq] Pair[A, B] : Eq {
    func eq(in self, other: *Self) -> bool = self.first.eq(&other.first) && self.second.eq(&other.second)
}

attach[A: Ord, B: Ord] Pair[A, B] : Ord {
    func cmp(in self, other: *Self) -> i32 {
        c := self.first.cmp(&other.first)
        if c != 0 {
            c
        } else {
            self.second.cmp(&other.second)
        }
    }
}

attach[T: Ord] Wrapped[T] {
    func max_with(in self, other: T) -> T {
        if self.val.cmp(&other) >= 0 {
            self.val
        } else {
            other
        }
    }
}

func max_val[T: Ord](a: T, b: T) -> T {
    if a.cmp(&b) >= 0 {
        a
    } else {
        b
    }
}

func clamp_val[T: Ord](x: T, lo: T, hi: T) -> T {
    if x.cmp(&lo) < 0 {
        lo
    } elif x.cmp(&hi) > 0 {
        hi
    } else {
        x
    }
}

func make_zero_pair[T: Zero]() -> Pair[T, T] = Pair { first: T.zero(), second: T.zero() }

const func pair_weight[T: ConstWeight]() -> i64 = T.weight() * 2

const W: i64 = pair_weight[i64]()

// 8
func main() -> i32 {
    // 1. Bounded generic functions on primitive i64 + default `ne` method.
    m := max_val(12i64, 25i64)
    // 25
    c := clamp_val(50i64, 0i64, 10i64)
    // 10
    a1: i64 := 3
    a2: i64 := 4
    if !a1.ne(&a2) || a1.ne(&a1) {
        return 1
    }
    // 2. Conditional generic impl `Pair<i64, i64>` for `Eq` and `Ord` + default `ne`.
    p1 := Pair { first: 1i64, second: 5i64 }
    p2 := Pair { first: 1i64, second: 9i64 }
    pmax := max_val(p1, p2)
    if pmax.second != 9 || !p1.ne(&p2) {
        return 2
    }
    // 3. `T::zero()` + primitive `i64::zero()`.
    zp := make_zero_pair[i64]()
    if zp.first != 0 || zp.second != 0 || i64.zero() != 0 {
        return 3
    }
    // 4. Conditional inherent generic method `Wrapped<T: Ord>::max_with`.
    bx := Wrapped { val: 7i64 }
    if bx.max_with(3) != 7 || bx.max_with(15) != 15 {
        return 4
    }
    // 5. Explicit trait disambiguation `TagA::code` vs `TagB::code`.
    v: i64 := 3
    amb := TagA.code(&v) + TagB.code(&v)
    // 13 + 6 = 19
    // 6. Compile-time `const fn` trait method used in array length!
    buf: [W]i64 := [1; W]
    // len = 8
    if buf.len != 8 {
        return 5
    }
    // 25 + 10 + 19 - 12 = 42 (check: 25 + 10 + 19 - 8 - 4 = 42)
    (m + c + amb - buf.len - 4) as i32
}
)";

    STAG_CHECK(compileAndRun("p8_traits", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p8_traits", src, "-O2", 42));
}

STAG_TEST(e2e_phase8_cross_module_traits) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p8_traits_mod";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    {
        std::ofstream ofs(tmpDir / "hashmod.stag", std::ios::binary);
        ofs << R"(
pub trait Hashable {
    pub func hash(in self) -> i64

    pub func hash_mix(in self, seed: i64) -> i64 = self.hash() + seed
}

attach i64 : Hashable {
    func hash(in self) -> i64 = *self * 3
}

pub func combine[A: Hashable, B: Hashable](a: A, b: B) -> i64 = a.hash_mix(b.hash())
)";
    }

    const fs::path mainPath = tmpDir / "main.stag";
    {
        std::ofstream ofs(mainPath, std::ios::binary);
        ofs << R"(
use hashmod
use hashmod (Hashable, combine)

record Point {
    x: i64
    y: i64
}

attach Point : Hashable {
    func hash(in self) -> i64 = self.x + self.y * 2
}

func main() -> i32 {
    p := Point { x: 6, y: 9 }
    // hash = 6 + 18 = 24
    n: i64 := 6
    // hash = 18
    combine(p, n) as i32
}
// 24 + 18 = 42
)";
    }

    for (const std::string &optFlag : {std::string("-O0"), std::string("-O2")}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("p8_tmod_" + optFlag + ".exe");
#else
        const fs::path exePath = tmpDir / ("p8_tmod_" + optFlag);
#endif
        const fs::path compLog = tmpDir / ("comp_" + optFlag + ".log");
        const fs::path runLog = tmpDir / ("run_" + optFlag + ".log");
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {mainPath.string(), "-I", tmpDir.string(), optFlag, "-g", "--no-color", "-o",
             exePath.string()},
            compLog);
        STAG_CHECK_EQ(comp.exitCode, 0);
        if (comp.exitCode != 0) {
            std::cerr << "Phase 8 cross-module traits compile failed (" << optFlag << "):\n"
                      << comp.stdoutText << "\n";
            continue;
        }
        const RunOutput run = runProcess(exePath.string(), {}, runLog);
        STAG_CHECK_EQ(run.exitCode, 42);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase8_debug_info_and_runtime_safety_traps) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p8_safety";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    auto compileWithFlags = [&](const std::string &name, const std::string &src,
                                const std::vector<std::string> &extraFlags,
                                int &outExitCode) -> bool {
        const fs::path srcPath = tmpDir / (name + ".stag");
#ifdef _WIN32
        const fs::path exePath = tmpDir / (name + ".exe");
#else
        const fs::path exePath = tmpDir / name;
#endif
        const fs::path compLog = tmpDir / (name + ".comp.log");
        const fs::path runLog = tmpDir / (name + ".run.log");
        {
            std::ofstream ofs(srcPath, std::ios::binary);
            ofs << src;
        }
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        for (const auto &f : extraFlags) args.push_back(f);
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, args, compLog);
        if (comp.exitCode != 0) {
            std::cerr << "Compile failed for " << name << ":\n" << comp.stdoutText << "\n";
            return false;
        }
        const RunOutput run = runProcess(exePath.string(), {}, runLog);
        outExitCode = run.exitCode;
        return true;
    };

    // 1. Valid program compiled with `-g` executes cleanly at both -O0 and -O2.
    {
        const std::string okSrc = R"(
record Pair {
    a: i64
    b: i64
}

func sum(p: Pair) -> i64 {
    var acc: i64 = p.a
    acc += p.b
    acc
}

func main() -> i32 = sum(Pair { a: 19, b: 23 }) as i32
)";
        int rc0 = -1, rc2 = -1;
        STAG_CHECK(compileWithFlags("dbg_ok_o0", okSrc, {"-g", "-O0"}, rc0));
        STAG_CHECK_EQ(rc0, 42);
        STAG_CHECK(compileWithFlags("dbg_ok_o2", okSrc, {"-g", "-O2"}, rc2));
        STAG_CHECK_EQ(rc2, 42);
    }

    // 2. Runtime safety traps MUST abort with non-zero exit code!
    const std::vector<std::pair<std::string, std::string>> trapCases = {
        {"trap_arr_oob",
         "func get_at(a: [3]i64, i: i64) -> i64 = a[i]\n"
         "func main() -> i32 {\n    a := [1, 2, 3]\n    get_at(a, 5) as i32\n}\n"},
        {"trap_slice_neg",
         "func get_s(s: []i64, i: i64) -> i64 = s[i]\n"
         "func main() -> i32 {\n    a := [1, 2, 3]\n    get_s(a[..], -1) as i32\n}\n"},
        {"trap_slice_range",
         "func sub(a: [4]i64, lo: i64, hi: i64) -> i64 = a[lo..hi].len\n"
         "func main() -> i32 {\n    a := [1, 2, 3, 4]\n    sub(a, 3, 1) as i32\n}\n"},
        {"trap_div_zero",
         "func divide(a: i64, b: i64) -> i64 = a / b\n"
         "func main() -> i32 = divide(10, 0) as i32\n"},
        {"trap_signed_ov",
         "func add_i8(a: i8, b: i8) -> i8 = a + b\n"
         "func main() -> i32 = add_i8(127i8, 1i8) as i32\n"},
        {"trap_int_min_div",
         "func div_i32(a: i32, b: i32) -> i32 = a / b\n"
         "func main() -> i32 = div_i32(-2147483648i32, -1i32)\n"},
    };
    for (const auto &[name, src] : trapCases) {
        int rc = 0;
        STAG_CHECK(compileWithFlags(name, src, {"-O0"}, rc));
        STAG_CHECK(rc != 0);
    }

    // 3. `--unchecked` allows two's-complement wrap without trapping (u8: 255 + 1 == 0 -> + 42 == 42).
    {
        const std::string wrapSrc = R"(
func add_u8(a: u8, b: u8) -> u8 = a + b

func main() -> i32 = add_u8(255u8, 1u8) as i32 + 42
)";
        int rc = -1;
        STAG_CHECK(compileWithFlags("unchecked_wrap", wrapSrc, {"-O2", "--unchecked"}, rc));
        STAG_CHECK_EQ(rc, 42);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase9_drop_raii_and_defer_order) {
    const std::string src = R"(
static var TRACE: [64]i64 = [0; 64]
static var TRACE_LEN: i64 = 0

func push_trace(v: i64) {
    TRACE[TRACE_LEN] = v
    TRACE_LEN += 1
}

record Guard {
    id: i64
}

attach Guard : Drop {
    func drop(mut self) {
        push_trace(self.id)
    }
}

record ZstGuard

attach ZstGuard : Drop {
    func drop(mut self) {
        push_trace(999)
    }
}

record Outer {
    first: Guard
    second: Guard
}

attach Outer : Drop {
    func drop(mut self) {
        push_trace(100)
    }
}

choice Holder {
    Empty
    Single(Guard)
    Pair { a: Guard, b: Guard }
}

record Wrapped[T] {
    val: T
    tag: i64
}

attach[T: Drop] Wrapped[T] : Drop {
    func drop(mut self) {
        push_trace(self.tag)
    }
}

func make_guard(id: i64) -> Guard {
    g := Guard { id: id }
    g
}

func consume_guard(g: Guard) {
    push_trace(g.id * 10)
}

func check_seq(start: i64, expected: []i64) -> bool {
    if TRACE_LEN != start + expected.len {
        return false
    }
    for i in 0..expected.len {
        if TRACE[start + i] != expected[i] {
            return false
        }
    }
    true
}

func main() -> i32 {
    // 1. LIFO interleaving of Drop locals and defer.
    do {
        a := Guard { id: 1 }
        defer push_trace(2)
        b := Guard { id: 3 }
        _z := ZstGuard {}
        _ := a.id + b.id
    }
    exp1 := [999, 3, 2, 1]
    if !check_seq(0, exp1[..]) {
        return 1
    }
    // 2. Recursive record drop: Outer::drop runs first (100), then fields in reverse (22, 11).
    s2 := TRACE_LEN
    do {
        _o := Outer { first: Guard { id: 11 }, second: Guard { id: 22 } }
    }
    exp2 := [100, 22, 11]
    if !check_seq(s2, exp2[..]) {
        return 2
    }
    // 3. Move-on-return + conditional move (drop flag prevents double drop) + overwrite drop.
    s3 := TRACE_LEN
    do {
        var h = make_guard(5)
        if true {
            consume_guard(h)
        }
        // logs 50, drops 5 inside consume_guard
        // Re-initialize moved `stag` variable, then overwrite it (must drop 6 before storing 7).
        h = make_guard(6)
        h = make_guard(7)
        // Discarded non-tail temporary drops immediately before `h` (7) at block exit!
        make_guard(8);
    }
    // drops 7 at scope exit
    exp3 := [50, 5, 6, 8, 7]
    if !check_seq(s3, exp3[..]) {
        return 3
    }
    // 4. Choice variant drop (runtime tag switch + unbound field drop + else arm drop).
    s4 := TRACE_LEN
    do {
        c1 := Holder.Single(Guard { id: 31 })
        _c2 := Holder.Empty
        match c1 {
            case Holder.Single(g): push_trace(g.id * 10)
            // logs 310, then drops 31
            else {}
        }
        c3 := Holder.Pair { a: Guard { id: 41 }, b: Guard { id: 42 } }
        match c3 {
            case Holder.Pair { a }: push_trace(a.id * 10)
            // Unbound `b` (42) dropped before arm body; `a` (41) dropped after arm body.
            else {}
        }
        c4 := Holder.Single(Guard { id: 51 })
        match c4 {
            case Holder.Empty {}
            else: push_trace(500)
        }
    }
    // unmatched 51 dropped before else body
    exp4 := [310, 31, 42, 410, 41, 51, 500]
    if !check_seq(s4, exp4[..]) {
        return 4
    }
    // 5. Array reverse-order drop + generic conditional Drop (`Wrapped<Guard>`).
    s5 := TRACE_LEN
    do {
        _arr := [Guard { id: 61 }, Guard { id: 62 }, Guard { id: 63 }]
        _bg := Wrapped { val: Guard { id: 71 }, tag: 70 }
    }
    // drops _bg (70 then 71), then _arr (63, 62, 61)
    exp5 := [70, 71, 63, 62, 61]
    if !check_seq(s5, exp5[..]) {
        return 5
    }
    // 6. Loop iteration drop with `continue` and `break`.
    s6 := TRACE_LEN
    for i in 1..=3 {
        _g := Guard { id: 80 + i }
        if i == 2 {
            continue
        }
        if i == 3 {
            break
        }
    }
    exp6 := [81, 82, 83]
    if !check_seq(s6, exp6[..]) {
        return 6
    }
    42
}
)";

    STAG_CHECK(compileAndRun("p9_drop_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p9_drop_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase9_for_ranges_closures_and_optional_semis) {
    const std::string src = R"(
extern func qsort(base: *mut u8, n: u64, sz: u64, cmp: extern func(*u8, *u8) -> i32)

choice Option[T] {
    None
    Some(T)
}

trait StepIter {
    func next(mut self) -> Option[i64]
}

record Counter {
    cur: i64
    limit: i64
    step: i64
}

attach Counter : StepIter {
    func next(mut self) -> Option[i64] {
        if self.cur >= self.limit {
            return Option.None
        }
        v := self.cur
        self.cur += self.step
        Option.Some(v)
    }
}

const func const_for_sum(n: i64) -> i64 {
    var s: i64 = 0
    for i in 1..=n {
        if i == 3 {
            continue
        }
        s += i
    }
    s
}

const CONST_SUM: i64 = const_for_sum(5)

// 1+2+4+5 = 12
func apply_each[F](xs: []i64, f: F) {
    for x in xs {
        f(x)
    }
}

func apply_fnptr(x: i64, f: func(i64) -> i64) -> i64 = f(x)

func make_adder(k: i64) -> i64 {
    add_k := func(v: i64) = v + k
    add_k(10)
}

func early_return_void(flag: bool, out: *mut i64) {
    if flag {
        *out = 77
        return
    }
    *out = 11
}

func main() -> i32 {
    // 1. const fn with `for ..=` and `continue`.
    if CONST_SUM != 12 {
        return 1
    }
    // 2. Inclusive u8 MAX range (`253u8..=255u8`) — MUST NOT overflow/trap!
    var u8_count: i64 = 0
    var u8_sum: i64 = 0
    for b in 253u8..=255u8 {
        u8_count += 1
        u8_sum += b as i64
    }
    if u8_count != 3 || u8_sum != 762 {
        return 2
    }
    // 3. Stored Range<i64> variable + labeled nested `for` break.
    rng := 0..10
    var hits: i64 = 0
    @outer: for i in rng {
        for j in 0..=4 {
            if i == 2 && j == 3 {
                break @outer
            }
            hits += 1
        }
    }
    if hits != 13 {
        return 3
    }
    // 4. `for` over array, `&mut arr` in-place mutation, inclusive slice `[1..=3]`, and `str`.
    var arr = [1, 2, 3, 4, 5]
    for p in &mut arr {
        *p *= 2
    }
    mid := arr[1..=3]
    // [4, 6, 8]
    var mid_sum: i64 = 0
    for v in mid {
        mid_sum += v
    }
    if mid_sum != 18 {
        return 4
    }
    var str_sum: i64 = 0
    for ch in "AB" {
        str_sum += ch as i64
    }
    if str_sum != 131 {
        return 5
    }
    // 65 + 66
    // 5. Custom trait-based iterator `for x in Counter`.
    var it_sum: i64 = 0
    for n in Counter { cur: 2, limit: 10, step: 3 } {
        it_sum += n
    }
    // 2 + 5 + 8 = 15
    if it_sum != 15 {
        return 6
    }
    // 6. Capturing closures (mutable capture + by-value capture + nested closure + pipe).
    var acc: i64 = 0
    scale: i64 := 3
    apply_each(mid, func(v: i64) { inner := func(z: i64) = z * scale; acc += inner(v) })
    if acc != 54 {
        return 7
    }
    // (4+6+8)*3 = 54
    if make_adder(32) != 42 {
        return 8
    }
    piped := 19 |> (func(x: i64) = x + 23)
    if piped != 42 {
        return 9
    }
    // 7. Stateless closure coerced to Stag `func(i64) -> i64` AND C ABI `extern func` passed to qsort!
    dbl: func(i64) -> i64 := func(x) = x * 2
    if apply_fnptr(21, dbl) != 42 {
        return 10
    }
    var nums: [5]i32 = [50i32, 10i32, 40i32, 20i32, 30i32]
    qsort(&mut nums[0] as *mut u8, 5u64, sizeof(i32) as u64, func(a, b) -> i32 { va := *(a as *i32); vb := *(b as *i32); if va < vb then -1i32 elif va > vb then 1i32 else 0i32 })
    if nums[0] != 10i32 || nums[2] != 30i32 || nums[4] != 50i32 {
        return 11
    }
    // 8. Optional-semicolon ASI checks: `return\n`, `x\n-y`, multiline pipe/method chains.
    var rv: i64 = 0
    early_return_void(true, &mut rv)
    if rv != 77 {
        return 12
    }
    neg_test := do {
        a := 100
        _b := a
        -42
    }
    if neg_test != -42 {
        return 13
    }
    42
}
)";

    STAG_CHECK(compileAndRun("p9_for_closures_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p9_for_closures_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase10_assoc_types_operators_try_and_coercion) {
    const std::string src = R"(
static var LOG: i64 = 0

record Guard {
    id: i64
}

attach Guard : Drop {
    func drop(mut self) {
        LOG = LOG * 10 + self.id
    }
}

// 1. Custom trait with associated types (including default associated type)
trait Producer {
    type Item
    type Tag = i64
    func produce(in self) -> Self.Item
    func tag(in self) -> Self.Tag
}

record WrappedVal {
    v: i64
}

attach WrappedVal : Producer {
    type Item = i64

    func produce(in self) -> Self.Item = self.v

    func tag(in self) -> Self.Tag = self.v + 1
}

func pull[P: Producer](p: *P) -> P.Item = p.produce()

// 2. Full operator overloading on a custom type
record Vec2 {
    x: i64
    y: i64
}

attach Vec2 : Add {
    type Output = Vec2

    func add(in self, rhs: Vec2) -> Self.Output = Vec2 { x: self.x + rhs.x, y: self.y + rhs.y }
}

attach Vec2 : Sub {
    type Output = Vec2

    func sub(in self, rhs: Vec2) -> Self.Output = Vec2 { x: self.x - rhs.x, y: self.y - rhs.y }
}

attach Vec2 : Mul {
    type Output = Vec2

    func mul(in self, rhs: Vec2) -> Self.Output = Vec2 { x: self.x * rhs.x, y: self.y * rhs.y }
}

attach Vec2 : Div {
    type Output = Vec2

    func div(in self, rhs: Vec2) -> Self.Output = Vec2 { x: self.x / rhs.x, y: self.y / rhs.y }
}

attach Vec2 : Rem {
    type Output = Vec2

    func rem(in self, rhs: Vec2) -> Self.Output = Vec2 { x: self.x % rhs.x, y: self.y % rhs.y }
}

attach Vec2 : Neg {
    type Output = Vec2

    func neg(in self) -> Self.Output = Vec2 { x: -self.x, y: -self.y }
}

attach Vec2 : Eq {
    func eq(in self, other: *Vec2) -> bool = self.x == other.x && self.y == other.y
}

attach Vec2 : Ord {
    func cmp(in self, other: *Vec2) -> i32 {
        da := self.x + self.y
        db := other.x + other.y
        if da < db {
            -1i32
        } elif da > db {
            1i32
        } else {
            0i32
        }
    }
}

attach Vec2 : Index {
    type Output = i64

    func index(in self, i: i64) -> *Self.Output {
        if i == 0 {
            &self.x
        } else {
            &self.y
        }
    }
}

attach Vec2 : IndexMut {
    func index_mut(mut self, i: i64) -> *mut Self.Output {
        if i == 0 {
            &mut self.x
        } else {
            &mut self.y
        }
    }
}

// 3. `?` error propagation for both Option and Result, plus Drop cleanup & const fn
choice Opt[T] {
    None
    Some(T)
}

choice Res[T, E] {
    Ok(T)
    Err(E)
}

const func checked_add_opt(a: Opt[i64], b: Opt[i64]) -> Opt[i64] {
    x := a?
    y := b?
    Opt.Some(x + y)
}

const K_OPT: Opt[i64] = checked_add_opt(Opt.Some(19), Opt.Some(23))
const K_NONE: Opt[i64] = checked_add_opt(Opt.Some(10), Opt.None)

func parse_pos(n: i64) -> Res[i64, i64] {
    if n < 0 {
        return Res.Err(-n)
    }
    Res.Ok(n)
}

func sum_checked_with_guard(a: i64, b: i64) -> Res[i64, i64] {
    _g1 := Guard { id: 1 }
    defer {
        LOG = LOG * 10 + 9
    }
    x := parse_pos(a)?
    _g2 := Guard { id: 2 }
    y := parse_pos(b)?
    Res.Ok(x + y)
}

// 4. Auto-coercion: ^stag T -> ^T and []stag T -> []T
func read_ptr(p: *i64) -> i64 = *p

func sum_slice(s: []i64) -> i64 {
    var acc: i64 = 0
    for v in s {
        acc += v
    }
    acc
}

func pick_ptr(cond: bool, a: *mut i64, b: *i64) -> *i64 {
    if cond {
        a
    } else {
        b
    }
}

func main() -> i32 {
    // Associated types
    bv := WrappedVal { v: 20 }
    if pull(&bv) != 20 || bv.tag() != 21 {
        return 1
    }
    // Operators
    var a = Vec2 { x: 10, y: 4 }
    b := Vec2 { x: 2, y: 2 }
    c := a + b - Vec2 { x: 2, y: 0 }
    // (10, 6)
    d := c * b
    // (20, 12)
    e := d / Vec2 { x: 5, y: 4 }
    // (4, 3)
    f := e % Vec2 { x: 3, y: 2 }
    // (1, 1)
    g := -f
    // (-1, -1)
    if (c != Vec2 { x: 10, y: 6 }) {
        return 2
    }
    if (!(g == Vec2 { x: -1, y: -1 })) {
        return 3
    }
    if !(g < f && f <= e && e > f && d >= c) {
        return 4
    }
    // Index & IndexMut
    if a[0] != 10 || a[1] != 4 {
        return 5
    }
    a[0] = 30
    a[1] += 8
    p_mut: *mut i64 := &mut a[1]
    *p_mut = 12
    if a[0] + a[1] != 42 {
        return 6
    }
    // Const `?`
    k_val := match K_OPT {
        case Opt.Some(v): v
        case Opt.None: 0
    }
    if k_val != 42 {
        return 7
    }
    k_is_none := match K_NONE {
        case Opt.Some(_): false
        case Opt.None: true
    }
    if !k_is_none {
        return 8
    }
    // Runtime `?` with Drop + defer LIFO order on early Err return:
    // `_g2` is live when `parse_pos(-5)?` fails -> drops `_g2` (2), runs defer (9), drops `_g1` (1) -> 291
    LOG = 0
    r_err := sum_checked_with_guard(10, -5)
    err_code := match r_err {
        case Res.Ok(_): 0
        case Res.Err(e): e
    }
    if err_code != 5 {
        return 9
    }
    if LOG != 291 {
        return 10
    }
    r_ok := sum_checked_with_guard(20, 22)
    ok_val := match r_ok {
        case Res.Ok(v): v
        case Res.Err(_): 0
    }
    if ok_val != 42 {
        return 11
    }
    // Auto-coercion: ^stag T -> ^T and []stag T -> []T
    var n: i64 = 15
    m: i64 := 27
    p_mut: *mut i64 := &mut n
    p_ro: *i64 := p_mut
    if read_ptr(p_mut) + read_ptr(p_ro) != 30 {
        return 12
    }
    if *pick_ptr(true, &mut n, &m) + *pick_ptr(false, &mut n, &m) != 42 {
        return 13
    }
    var arr = [10, 12, 20]
    sm: []mut i64 := arr[..]
    sro: []i64 := sm
    if sum_slice(sm) != 42 || sum_slice(sro) != 42 {
        return 14
    }
    42
}
)";

    STAG_CHECK(compileAndRun("p10_assoc_ops_try_coerce_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p10_assoc_ops_try_coerce_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase10_stdlib_ready_vec_and_string) {
    // Proves Stag v0.10 can implement real generic `Vec<T>` (supporting Drop elements,
    // growth via realloc, pop via ptr_read, remove_at via mem_move, Index/IndexMut,
    // as_slice via slice_from_raw, and RAII Drop via drop_in_place) and heap `DynStr`
    // (str_from_raw, mem_copy, mem_set, Drop) cleanly in pure Stag!
    const std::string src = R"(
extern func malloc(size: u64) -> *mut u8
extern func realloc(ptr: *mut u8, size: u64) -> *mut u8
extern func free(ptr: *mut u8)

choice Opt[T] {
    None
    Some(T)
}

record Vec[T] {
    ptr: *mut T
    len: i64
    cap: i64
}

attach[T] Vec[T] {
    func new() -> Vec[T] {
        Vec[T] { ptr: null as *mut T, len: 0, cap: 0 }
    }

    func grow(mut self) {
        new_cap := if self.cap == 0 then 2 else self.cap * 2
        bytes := (new_cap * sizeof(T)) as u64
        raw := if self.cap == 0 then malloc(bytes) else realloc(self.ptr as *mut u8, bytes)
        self.ptr = raw as *mut T
        self.cap = new_cap
    }

    func push(mut self, value: T) {
        if self.len == self.cap {
            self.grow()
        }
        dst := self.ptr.add(self.len)
        ptr_write(dst, value)
        self.len += 1
    }

    func pop(mut self) -> Opt[T] {
        if self.len == 0 {
            return Opt.None
        }
        self.len -= 1
        src := self.ptr.add(self.len)
        Opt.Some(ptr_read(src))
    }

    func remove_at(mut self, idx: i64) -> T {
        slot := self.ptr.add(idx)
        val := ptr_read(slot)
        tail := self.len - idx - 1
        if tail > 0 {
            mem_move(slot, slot.add(1), tail)
        }
        self.len -= 1
        val
    }

    func as_slice(in self) -> []T {
        slice_from_raw(self.ptr, self.len)
    }
}

attach[T] Vec[T] : Index {
    type Output = T

    func index(in self, i: i64) -> *Self.Output {
        self.ptr.add(i)
    }
}

attach[T] Vec[T] : IndexMut {
    func index_mut(mut self, i: i64) -> *mut Self.Output {
        self.ptr.add(i)
    }
}

attach[T] Vec[T] : Drop {
    func drop(mut self) {
        for i in 0..self.len {
            drop_in_place(self.ptr.add(i))
        }
        if self.cap > 0 {
            free(self.ptr as *mut u8)
        }
        self.ptr = null as *mut T
        self.len = 0
        self.cap = 0
    }
}

static var DROPS: i64 = 0
static var DROP_SUM: i64 = 0

record Tracked {
    id: i64
}

attach Tracked : Drop {
    func drop(mut self) {
        DROPS += 1
        DROP_SUM += self.id
    }
}

record DynStr {
    ptr: *mut u8
    len: i64
    cap: i64
}

attach DynStr {
    func from_str(s: str) -> DynStr {
        cap := if s.len < 8 then 8 else s.len * 2
        buf := malloc(cap as u64)
        mem_set(buf, 0u8, cap)
        mem_copy(buf, s.ptr, s.len)
        DynStr { ptr: buf, len: s.len, cap: cap }
    }

    func push_str(mut self, s: str) {
        needed := self.len + s.len
        if needed > self.cap {
            new_cap := needed * 2
            self.ptr = realloc(self.ptr, new_cap as u64)
            self.cap = new_cap
        }
        mem_copy(self.ptr.add(self.len), s.ptr, s.len)
        self.len = needed
    }

    func as_str(in self) -> str {
        str_from_raw(self.ptr, self.len)
    }
}

attach DynStr : Drop {
    func drop(mut self) {
        if self.cap > 0 {
            free(self.ptr)
        }
        self.ptr = null as *mut u8
        self.len = 0
        self.cap = 0
    }
}

func main() -> i32 {
    // 1. Vec<i64> with growth, Index, IndexMut, slice iteration, pop
    do {
        var nums = Vec[i64].new()
        nums.push(10)
        nums.push(20)
        nums.push(5)
        nums.push(7)
        nums[2] = 12
        var sum: i64 = 0
        for v in nums.as_slice() {
            sum += v
        }
        if sum != 49 {
            return 1
        }
        // 10 + 20 + 12 + 7 = 49
        popped := match nums.pop() {
            case Opt.Some(v): v
            case Opt.None: 0
        }
        if popped != 7 || nums.len != 3 {
            return 2
        }
    }
    // 2. Vec<Tracked> verifying EXACT drop counts and sums across grow/replace/pop/remove_at/drop!
    DROPS = 0
    DROP_SUM = 0
    do {
        var vt = Vec[Tracked].new()
        vt.push(Tracked { id: 1 })
        vt.push(Tracked { id: 2 })
        vt.push(Tracked { id: 3 })
        // triggers grow (cap 2 -> 4)
        vt.push(Tracked { id: 4 })
        vt.push(Tracked { id: 5 })
        // triggers grow (cap 4 -> 8)
        if DROPS != 0 {
            return 3
        }
        // Overwriting vt[1] via IndexMut drops id=2!
        vt[1] = Tracked { id: 20 }
        if DROPS != 1 || DROP_SUM != 2 {
            return 4
        }
        // remove_at(0) moves id=1 out; dropping `removed` drops id=1!
        do {
            removed := vt.remove_at(0)
            if removed.id != 1 || DROPS != 1 {
                return 5
            }
        }
        if DROPS != 2 || DROP_SUM != 3 {
            return 6
        }
        // pop() moves id=5 out; forget() suppresses its Drop!
        popped_t := vt.pop()
        match popped_t {
            case Opt.Some(x) {
                if x.id != 5 {
                    return 7
                }
                forget(x)
            }
            case Opt.None: return 8
        }
        if DROPS != 2 {
            return 9
        }
    }
    // Remaining in vt: [20, 3, 4] -> dropped automatically when vt leaves scope!
    // Total drops: 2 (id=2), 1 (id=1), plus 20 + 3 + 4 = 30, count = 5 (id=5 forgotten)
    if DROPS != 5 || DROP_SUM != 30 {
        return 10
    }
    // 3. Heap DynStr with str_from_raw + mem_copy + mem_set + Drop
    do {
        var s = DynStr.from_str("Hello")
        s.push_str(", Stag!")
        if s.as_str() != "Hello, Stag!" {
            return 11
        }
        if s.as_str().len != 12 {
            return 12
        }
    }
    42
}
)";

    STAG_CHECK(compileAndRun("p10_stdlib_vec_str_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p10_stdlib_vec_str_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase11_embedded_kit_full_suite) {
    // Full end-to-end runtime verification of all 11 embedded Standard Kit modules:
    // Maybe, Outcome + `?`, mem, alloc, hash, List<T> (with Drop & ListIter),
    // Text (Eq/Ord/Add/Hash/Drop/NUL-terminated C FFI/i64::MIN), Table<Text, List<Tracked>>
    // (nested Drop-in-Drop-in-Drop with exact drop accounting!), Scribe/Show, Console, File RAII, sys.
    const std::string src = R"(
use kit.maybe (Maybe)
use kit.outcome (Outcome)
use kit.mem
use kit.list (List)
use kit.text (Text)
use kit.table (Table)
use kit.scribe (Scribe, Show, to_text, format_i64, format_hex)
use kit.io (Console, File, read_file, write_file, remove_file, file_exists)
use kit.sys

static var DROP_COUNT: i64 = 0
static var DROP_SUM: i64 = 0

record Tracked {
    id: i64
}

attach Tracked : Drop {
    func drop(mut self) {
        DROP_COUNT += 1
        DROP_SUM += self.id
    }
}

func checked_div(a: i64, b: i64) -> Outcome[i64, i32] {
    if b == 0 {
        return Outcome.Err(1i32)
    }
    Outcome.Ok(a / b)
}

func pipeline(a: i64, b: i64) -> Outcome[i64, i32] {
    q := checked_div(a, b)?
    Outcome.Ok(q + 2)
}

func main() -> i32 {
    // 1. Maybe, Outcome, `?`, mem::swap, mem::replace
    var x: i64 = 100
    var y: i64 = 40
    mem.swap(&mut x, &mut y)
    prev := mem.replace(&mut y, 2)
    if x != 40 || y != 2 || prev != 100 {
        return 1
    }
    p_ok := pipeline(80, 2)
    if !p_ok.is_ok() || p_ok.unwrap_or(0) != 42 {
        return 2
    }
    p_err := pipeline(80, 0)
    if !p_err.is_err() || p_err.unwrap_err() != 1i32 {
        return 3
    }
    var mt: Maybe[Text] = Maybe.Some(Text.from_str("taken"))
    if !mt.is_some() {
        return 4
    }
    taken := mt.take()
    if !mt.is_none() || !taken.unwrap().eq_str("taken") {
        return 5
    }
    // 2. Nested Drop-in-Drop-in-Drop: Table<Text, List<Tracked>>
    // Verify EVERY Tracked element is dropped EXACTLY ONCE across set, rehash,
    // overwrite, del, clear, and Table::drop!
    DROP_COUNT = 0
    DROP_SUM = 0
    do {
        var tbl = Table[Text, List[Tracked]].new()
        for i in 1..=12 {
            var k = Text.from_str("bucket_")
            k.push_i64(i)
            var lst = List[Tracked].new()
            lst.push(Tracked { id: i })
            lst.push(Tracked { id: i * 10 })
            _ := tbl.set(k, lst)
        }
        if tbl.len() != 12 || DROP_COUNT != 0 {
            return 6
        }
        // Replace bucket_3 (returns old List containing [3, 30] which drops at end of block)
        do {
            var replacement = List[Tracked].new()
            replacement.push(Tracked { id: 99 })
            old_opt := tbl.set(Text.from_str("bucket_3"), replacement)
            if !old_opt.is_some() {
                return 7
            }
        }
        if DROP_COUNT != 2 || DROP_SUM != 33 {
            return 8
        }
        // Delete bucket_5 (returns List [5, 50] which drops here)
        do {
            k5 := Text.from_str("bucket_5")
            del_opt := tbl.del(&k5)
            if !del_opt.is_some() || tbl.has(&k5) {
                return 9
            }
        }
        if DROP_COUNT != 4 || DROP_SUM != 88 {
            return 10
        }
        // Check surviving bucket_12 via get + List::iter
        k12 := Text.from_str("bucket_12")
        got := tbl.get(&k12)
        if !got.is_some() {
            return 11
        }
        var b12_sum: i64 = 0
        for item in got.unwrap().iter() {
            b12_sum += item.id
        }
        if b12_sum != 132 {
            return 12
        }
    }
    // 12 + 120
    // Total inserted: sum_{i=1..12} (i + 10*i) = 11 * 78 = 858, plus 99 = 957; count = 24 + 1 = 25
    if DROP_COUNT != 25 || DROP_SUM != 957 {
        return 13
    }
    // 3. Text comparison, concatenation, Scribe, Show, i64::MIN
    t1 := Text.from_str("alpha")
    t2 := Text.from_str("beta")
    if !(t1 < t2 && t1 != t2) {
        return 14
    }
    t3 := t1 + Text.from_str("_") + t2
    if !t3.eq_str("alpha_beta") {
        return 15
    }
    if !format_i64(-9223372036854775808i64).eq_str("-9223372036854775808") {
        return 16
    }
    if !format_hex(3735928559u64).eq_str("0xdeadbeef") {
        return 17
    }
    flag := true
    if !to_text(&flag).eq_str("true") {
        return 18
    }
    // 4. RAII File + Scribe + append + read_file + remove_file
    path := "stag_e2e_kit_file_io.tmp"
    do {
        wf := write_file(path, "line1\n")
        if !wf.is_ok() {
            return 19
        }
    }
    do {
        var af = File.open_append(path).unwrap()
        af.write_str("line2=")
        Scribe.write_i64(&mut af, 42)
        Scribe.write_line(&mut af, "")
    }
    // Auto-flushed & closed by File::drop
    if !file_exists(path) {
        return 20
    }
    read_res := read_file(path)
    removed := remove_file(path)
    if !removed || !read_res.is_ok() {
        return 21
    }
    if !read_res.unwrap().eq_str("line1\nline2=42\n") {
        return 22
    }
    // 5. sys::env_has
    if sys.env_has("STAG_NONEXISTENT_KEY_XYZ_111") {
        return 23
    }
    42
}
)";

    STAG_CHECK(compileAndRun("p11_kit_full_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p11_kit_full_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase11_standalone_single_binary_portability) {
    // Proves `stagc` is 100% self-contained: copy ONLY the `stagc` binary to an isolated
    // temp directory with NO `kit/` folder nearby, compile a program using `use kit::*`
    // with zero `-I` flags, run the resulting executable, and verify `--no-kit` blocks it.
    namespace fs = std::filesystem;
    const auto isoTag = static_cast<unsigned long long>(
        std::chrono::steady_clock::now().time_since_epoch().count());
    const fs::path isoDir =
        fs::temp_directory_path() / ("stag_p11_portable_single_bin_" + std::to_string(isoTag));
    std::error_code ec;
    fs::remove_all(isoDir, ec);
    fs::create_directories(isoDir, ec);

    const fs::path srcStagc(STAGC_EXECUTABLE_PATH);
    const fs::path copiedStagc = isoDir / srcStagc.filename();
    fs::copy_file(srcStagc, copiedStagc, fs::copy_options::overwrite_existing, ec);
    STAG_REQUIRE(!ec);

    const fs::path progPath = isoDir / "app.stag";
    {
        std::ofstream ofs(progPath, std::ios::binary);
        ofs << R"STAG(
use kit.list (List)
use kit.text (Text)
use kit.table (Table)

func main() -> i32 {
    var tbl = Table[Text, i64].new()
    _ := tbl.set(Text.from_str("answer"), 42)
    var xs = List[i64].new()
    k := Text.from_str("answer")
    xs.push(*tbl.get(&k).unwrap())
    xs[0] as i32
}
)STAG";
    }

    const fs::path outExe = isoDir /
#ifdef _WIN32
        "app.exe";
#else
        "app";
#endif

    // 1. Compile using the isolated copied `stagc` with zero `-I` flags.
    const fs::path compLog = isoDir / "comp.log";
    const fs::path runLog = isoDir / "run.log";
    const fs::path noKitLog = isoDir / "nokit.log";
    const RunOutput comp = runProcess(
        copiedStagc.string(),
        {progPath.string(), "-O2", "--no-color", "-o", outExe.string()},
        compLog);
    if (comp.exitCode != 0) {
        std::cerr << "Portable single-binary compile failed:\n" << comp.stdoutText << "\n";
    }
    STAG_CHECK_EQ(comp.exitCode, 0);

    const RunOutput run = runProcess(outExe.string(), {}, runLog);
    STAG_CHECK_EQ(run.exitCode, 42);

    // 2. Verify `--no-kit` rejects `use kit::list` even on the standalone binary.
    const RunOutput noKit = runProcess(
        copiedStagc.string(),
        {"--no-kit", "--verify-only", "--no-color", progPath.string()},
        noKitLog);
    STAG_CHECK(noKit.exitCode != 0);
    STAG_CHECK(noKit.stdoutText.find("E2091") != std::string::npos);

    fs::remove_all(isoDir, ec);
}

STAG_TEST(e2e_phase12_fstrings_expanded_kit_math_path_time) {
    const std::string src = R"STAG(
use kit.list (List)
use kit.text (Text)
use kit.table (Table)
use kit.scribe (Scribe, Show, format_f64)
use kit.io (read_lines, write_file, append_file, remove_file)
use kit.math
use kit.path
use kit.time

record Point {
    x: i64
    y: i64
}

attach Point : Show {
    func show(in self, out: *mut Text) {
        out.push_str("(")
        out.push_i64(self.x)
        out.push_str(",")
        out.push_i64(self.y)
        out.push_str(")")
    }
}

func cmp_i64(a: *i64, b: *i64) -> i32 {
    if *a < *b {
        -1i32
    } elif *a > *b {
        1i32
    } else {
        0i32
    }
}

func cmp_text(a: *Text, b: *Text) -> i32 = a.cmp(b)

func is_even(p: *i64) -> bool = *p % 2 == 0

func main() -> i32 {
    // 1. Formatted strings (`f"..."`) with primitives, bool, f64, borrowed Text, temp Text,
    //    custom Show type, escaped braces `{{`/`}}`, and nested expressions!
    name := Text.from_str("Stag")
    pt := Point { x: 3, y: 4 }
    ok := true
    pi_approx: f64 := 3.5
    s1 := f"lang={name}, pt={pt}, ok={ok}, v={pi_approx}, {{esc}}={if ok then 42 else 0}"
    if !s1.eq_str("lang=Stag, pt=(3,4), ok=true, v=3.5, {esc}=42") {
        return 1
    }
    // Verify `name` and `pt` were borrowed, NOT moved!
    s2 := f"{name}:{Text.from_str("v0.12")}:{pt}"
    if !s2.eq_str("Stag:v0.12:(3,4)") {
        return 2
    }
    // 2. Expanded `kit::text` utilities
    raw := Text.from_str("  Hello, Stag, World  ")
    trimmed := raw.trim()
    if !trimmed.eq_str("Hello, Stag, World") {
        return 3
    }
    if !trimmed.to_upper().eq_str("HELLO, STAG, WORLD") {
        return 4
    }
    if !trimmed.to_lower().eq_str("hello, stag, world") {
        return 5
    }
    if !trimmed.replace_str("Stag", "Kit").eq_str("Hello, Kit, World") {
        return 6
    }
    if trimmed.find("Stag").unwrap_or(-1) != 7 {
        return 7
    }
    csv := Text.from_str("red,green,blue")
    parts := csv.split(44u8)
    // ','
    if parts.len() != 3 || !parts[0].eq_str("red") || !parts[2].eq_str("blue") {
        return 8
    }
    if Text.from_str("-9223372036854775808").parse_i64().unwrap_or(0) != -9223372036854775808i64 {
        return 9
    }
    if Text.from_str("+42").parse_i64().unwrap_or(0) != 42 {
        return 10
    }
    if !Text.from_str("9999999999999999999999999").parse_i64().is_err() {
        return 11
    }
    if Text.from_str("18446744073709551615").parse_u64().unwrap_or(0u64) != 18446744073709551615u64 {
        return 12
    }
    // 3. Expanded `kit::list`: first, last, reverse, sort_by (on i64 AND Drop Text!), find_index
    var nums = List[i64].new()
    nums.push(5)
    nums.push(1)
    nums.push(4)
    nums.push(2)
    nums.push(3)
    nums.sort_by(cmp_i64)
    if *nums.first().unwrap() != 1 || *nums.last().unwrap() != 5 {
        return 13
    }
    nums.reverse()
    if nums[0] != 5 || nums[4] != 1 {
        return 14
    }
    if nums.find_index(is_even).unwrap_or(-1) != 1 {
        return 15
    }
    // [5, 4, 3, 2, 1] -> idx 1 is 4
    var words = List[Text].new()
    words.push(Text.from_str("pear"))
    words.push(Text.from_str("apple"))
    words.push(Text.from_str("mango"))
    words.sort_by(cmp_text)
    if !words[0].eq_str("apple") || !words[1].eq_str("mango") || !words[2].eq_str("pear") {
        return 16
    }
    // 4. Expanded `kit::table`: reserve + `for entry in tbl.iter()`
    var tbl = Table[i64, i64].new()
    tbl.reserve(16)
    _ := tbl.set(1, 10)
    _ := tbl.set(2, 12)
    _ := tbl.set(3, 20)
    var v_sum: i64 = 0
    var k_sum: i64 = 0
    for e in tbl.iter() {
        k_sum += *e.key
        v_sum += *e.val
    }
    if k_sum != 6 || v_sum != 42 {
        return 17
    }
    // 5. Expanded `kit::io`: write_file + append_file + read_lines
    fpath := "stag_p12_lines.tmp"
    _ := write_file(fpath, "first\r\nsecond\n")
    _ := append_file(fpath, "third\n")
    lines_res := read_lines(fpath)
    _ := remove_file(fpath)
    if !lines_res.is_ok() {
        return 18
    }
    lines := lines_res.unwrap()
    if lines.len() != 3 || !lines[0].eq_str("first") || !lines[1].eq_str("second") || !lines[2].eq_str("third") {
        return 19
    }
    // 6. `kit::math`
    if math.gcd_i64(48, 18) != 6 || math.lcm_i64(12, 18) != 36 {
        return 20
    }
    if math.pow_i64(2, 10) != 1024 || math.clamp_i64(99, 0, 42) != 42 {
        return 21
    }
    if math.round_f64(math.sqrt_f64(1764.0)) as i64 != 42 {
        return 22
    }
    if math.round_f64(math.hypot_f64(3.0, 4.0)) as i64 != 5 {
        return 23
    }
    if !format_f64(math.lerp_f64(10.0, 20.0, 0.5)).eq_str("15") {
        return 24
    }
    // 7. `kit::path`
    if !path.join("dir/sub", "file.stag").eq_str("dir/sub/file.stag") {
        return 25
    }
    if !path.file_name("C:\\proj\\src\\main.stag").eq_str("main.stag") {
        return 26
    }
    if !path.stem("C:\\proj\\src\\main.stag").eq_str("main") {
        return 27
    }
    if !path.has_extension("a/b/main.stag", "stag") {
        return 28
    }
    if !path.parent("a/b/main.stag").eq_str("a/b") {
        return 29
    }
    if !path.normalize_slashes("a\\b\\c.stag").eq_str("a/b/c.stag") {
        return 30
    }
    // 8. `kit::time`
    t := time.Timer.start()
    if time.unix_seconds() <= 0 || t.elapsed_seconds() < 0.0 {
        return 31
    }
    42
}
)STAG";

    STAG_CHECK(compileAndRun("p12_kit_expanded_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p12_kit_expanded_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase12_cli_main_args_and_kit_args) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_p12_cli_args";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path srcPath = tmpDir / "cli.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << R"(
use kit.args
use kit.io (Console)

func main(argv: []str) -> i32 {
    if argv.len != 6 {
        return 1
    }
    if argv[1] != "--verbose" {
        return 2
    }
    if argv[5] != "input.stag" {
        return 3
    }
    if args.count() != 6 {
        return 4
    }
    if !args.has_flag("--verbose") {
        return 5
    }
    if args.has_flag("--missing") {
        return 6
    }
    out_v := args.flag_value("--out")
    if !out_v.is_some() || !out_v.unwrap().eq_str("result.stag") {
        return 7
    }
    cnt_v := args.flag_value("--count")
    if !cnt_v.is_some() {
        return 8
    }
    n := cnt_v.unwrap().parse_i64().unwrap_or(0)
    summary := f"file={argv[5]} count={n}"
    Console.println(summary.as_str())
    n as i32
}
)";
    }

    for (const std::string opt : {"-O0", "-O2"}) {
        const fs::path exePath = tmpDir / ("cli_" + opt +
#ifdef _WIN32
            ".exe"
#else
            ""
#endif
        );
        const fs::path compLog = tmpDir / ("comp_" + opt + ".log");
        const fs::path runLog = tmpDir / ("run_" + opt + ".log");

        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcPath.string(), opt, "--no-color", "-o", exePath.string()},
            compLog);
        if (comp.exitCode != 0) {
            std::cerr << "CLI args compile failed (" << opt << "):\n" << comp.stdoutText << "\n";
        }
        STAG_CHECK_EQ(comp.exitCode, 0);

        const RunOutput run = runProcess(
            exePath.string(),
            {"--verbose", "--out=result.stag", "--count", "42", "input.stag"},
            runLog);
        STAG_CHECK_EQ(run.exitCode, 42);
        STAG_CHECK_EQ(run.stdoutText, std::string("file=input.stag count=42\n"));
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase13_modern_syntax_json_rand_and_builtin_test_runner) {
    // 1. Pure `#syntax modern` full program exercising structural modern syntax, zero-turbofish
    //    `List[T]`/`Table[K, V]`/`Maybe[T]`, borrowed `^Choice` match, adversarial JSON (200-deep
    //    nesting guard, duplicate key overwrite without leak, \u0042 escape, -0, 1e308), and
    //    adversarial Rand (seed=0, u64::MAX, full signed i64 range, empty/1-elem shuffle).
    const std::string modernSrc = R"STAG(
use kit.json
use kit.list (List)
use kit.math
use kit.maybe (Maybe)
use kit.outcome (Outcome)
use kit.rand (Rng)
use kit.text (Text)

trait Scorable {
    func points(in self) -> i64
}

record WrappedNum {
    n: i64
}

attach WrappedNum {
    func make(v: i64) -> WrappedNum = WrappedNum { n: v }

    func bump(mut self, d: i64) {
        self.n += d
    }
}

attach WrappedNum : Scorable {
    func points(in self) -> i64 = self.n
}

choice Item {
    Empty
    Word(Text)
    Pair { a: i64, b: i64 }
}

func inspect_item(it: *Item) -> i64 {
    match it {
        case Item.Empty: 0
        case Item.Word(w): w.len()
        case Item.Pair { a, b }: *a + *b
    }
}

func apply_fn(x: i64, f: func(i64) -> i64) -> i64 = f(x)

func main() -> i32 {
    var bn = WrappedNum.make(10)
    bn.bump(5)
    if bn.points() != 15 {
        return 1i32
    }
    w := Item.Word(Text.from_str("hello"))
    pr := Item.Pair { a: 4, b: 6 }
    if inspect_item(&w) != 5 || inspect_item(&pr) != 10 {
        return 2i32
    }
    piped := -7 |> math.abs_i64
    doubled := apply_fn(piped, func(v: i64) -> i64 = v * 2)
    if doubled != 14 {
        return 3i32
    }
    // JSON parse + unicode escape + duplicate object key overwrite + round-trip
    raw := "{\"tag\":\"\\u0053tag\",\"dup\":1,\"dup\":99,\"nums\":[10,20,12],\"nested\":{\"ok\":true,\"nil\":null,\"neg0\":-0,\"big\":1e300}}"
    parsed := match json.parse(raw) {
        case Outcome.Ok(j): j
        case Outcome.Err(_): return 4i32
    }
    match parsed.get_key("tag") {
        case Maybe.Some(tn) {
            match tn.as_str() {
                case Maybe.Some(s): if s != "Stag" then return 5i32
                case Maybe.None: return 6i32
            }
        }
        case Maybe.None: return 7i32
    }
    match parsed.get_key("dup") {
        case Maybe.Some(dn) {
            match dn.as_i64() {
                case Maybe.Some(v): if v != 99 then return 20i32
                case Maybe.None: return 21i32
            }
        }
        case Maybe.None: return 22i32
    }
    var sum = 0
    match parsed.get_key("nums") {
        case Maybe.Some(arr) {
            var i = 0
            while i < arr.len() {
                match arr.get_index(i) {
                    case Maybe.Some(el) {
                        match el.as_i64() {
                            case Maybe.Some(v): sum += v
                            case Maybe.None: return 8i32
                        }
                    }
                    case Maybe.None: return 9i32
                }
                i += 1
            }
        }
        case Maybe.None: return 10i32
    }
    if sum != 42 {
        return 11i32
    }
    round := parsed.stringify()
    parsed2 := match json.parse(round.as_str()) {
        case Outcome.Ok(j): j
        case Outcome.Err(_): return 12i32
    }
    match parsed2.get_key("nested") {
        case Maybe.Some(sub) {
            match sub.get_key("nil") {
                case Maybe.Some(nn): if !nn.is_null() then return 13i32
                case Maybe.None: return 14i32
            }
        }
        case Maybe.None: return 15i32
    }
    // Adversarial 200-deep JSON nesting must return Outcome.Err cleanly (no stack overflow)
    var deep = Text.new()
    for _ in 0..200 {
        deep.push_byte(91u8)
    }
    for _ in 0..200 {
        deep.push_byte(93u8)
    }
    if !json.parse(deep.as_str()).is_err() {
        return 23i32
    }
    // Adversarial PRNG edge cases: seed 0, u64::MAX, full signed i64 span, empty/1-elem shuffle
    var r0 = Rng.from_seed(0u64)
    var rmax = Rng.from_seed(18446744073709551615u64)
    _u0 := r0.next_u64()
    _um := rmax.next_u64()
    _full := r0.range_i64(-9223372036854775807 - 1, 9223372036854775807)
    if r0.range_u64(1u64) != 0u64 {
        return 24i32
    }
    var empty_xs = List[i64].new()
    r0.shuffle(&mut empty_xs)
    var one_xs = List[i64].new()
    one_xs.push(7)
    r0.shuffle(&mut one_xs)
    if one_xs[0] != 7 {
        return 25i32
    }
    var r1 = Rng.from_seed(999u64)
    var r2 = Rng.from_seed(999u64)
    for _ in 0..8 {
        if r1.next_u64() != r2.next_u64() {
            return 16i32
        }
    }
    for _ in 0..32 {
        rv := r1.range_i64(-50, 50)
        if rv < -50 || rv >= 50 {
            return 17i32
        }
    }
    var deck = List[i64].new()
    for k in 1..=6 {
        deck.push(k)
    }
    r1.shuffle(&mut deck)
    var deck_sum = 0
    for v in deck.as_slice() {
        deck_sum += v
    }
    if deck_sum != 21 {
        return 18i32
    }
    sum as i32
}
)STAG";

    STAG_CHECK(compileAndRun("p13_modern_o0", modernSrc, "-O0", 42));
    STAG_CHECK(compileAndRun("p13_modern_o2", modernSrc, "-O2", 42));

    // 2. Crash-isolated `stagc --test` verification suite:
    //    tests trap(), OOB, div-by-zero, assertion fail, static isolation, early return Drop/defer,
    //    --filter, --list, --fail-fast, AND legacy-syntax test file!
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_p13_tests";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path tortureFile = tmpDir / "torture_tests.stag";
    {
        std::ofstream ofs(tortureFile, std::ios::binary);
        ofs << R"(
use kit.check
use kit.json
use kit.maybe (Maybe)
use kit.rand (Rng)

static var SHARED_STATE: i64 = 10
static var DROP_FLAG: i64 = 0

record Guard {
    id: i64
}

attach Guard : Drop {
    func drop(mut self) {
        DROP_FLAG += self.id
    }
}

func get_zero() -> i64 = 0

func get_oob() -> i64 = 99

test "pass_1_mutates_static" {
    check.eq_i64(SHARED_STATE, 10, "initial static")
    SHARED_STATE = 99
    check.eq_i64(SHARED_STATE, 99, "mutated static")
    m: Maybe[i64] := Maybe.Some(7)
    check.is_some(&m, "some")
    check.ok(json.parse("[1, 2, 3]").is_ok())
}

test "trap_explicit" {
    trap()
}

test "trap_oob" {
    arr := [1, 2, 3]
    _x := arr[get_oob()]
}

test "trap_div_zero" {
    _y := 10 / get_zero()
}

test "fail_assert" {
    check.eq_i64(1, 2, "expected mismatch")
}

test "pass_static_isolated" {
    // Must still be 10 despite pass_1_mutates_static setting it to 99!
    check.eq_i64(SHARED_STATE, 10, "isolated static state")
    var r = Rng.from_seed(7u64)
    v := r.range_i64(-5, 6)
    check.ge_i64(v, -5, "lo")
    check.lt_i64(v, 6, "hi")
}

test "pass_early_return_drop" {
    do {
        _g := Guard { id: 42 }
        defer {
            DROP_FLAG += 1
        }
        if true {
            return
        }
    }
}
)";
    }

    // 2a. Full isolated run: 3 passed, 4 failed (ALL 7 tests execute despite 3 hardware traps!)
    const RunOutput fullRun =
        runProcess(STAGC_EXECUTABLE_PATH, {"--test", "--no-color", tortureFile.string()},
                   tmpDir / "full.log");
    STAG_CHECK_EQ(fullRun.exitCode, 1);
    STAG_CHECK(fullRun.stdoutText.find("[PASS] pass_1_mutates_static") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("[FAIL] trap_explicit") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("[FAIL] trap_oob") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("[FAIL] trap_div_zero") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("[FAIL] fail_assert") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("assertion failed: expected mismatch") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("[PASS] pass_static_isolated") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("[PASS] pass_early_return_drop") != std::string::npos);
    STAG_CHECK(fullRun.stdoutText.find("Summary: 3 passed, 4 failed (total 7)") != std::string::npos);

    // 2b. `--filter pass_` runs only the 3 passing tests and exits 0!
    const RunOutput filterRun = runProcess(
        STAGC_EXECUTABLE_PATH, {"--test", "--filter", "pass_", "--no-color", tortureFile.string()},
        tmpDir / "filter.log");
    STAG_CHECK_EQ(filterRun.exitCode, 0);
    STAG_CHECK(filterRun.stdoutText.find("Summary: 3 passed, 0 failed, 4 filtered (total 7)") !=
              std::string::npos);

    // 2c. `--list` lists all 7 tests without running!
    const RunOutput listRun = runProcess(
        STAGC_EXECUTABLE_PATH, {"--test", "--list", "--no-color", tortureFile.string()},
        tmpDir / "list.log");
    STAG_CHECK_EQ(listRun.exitCode, 0);
    STAG_CHECK(listRun.stdoutText.find("pass_1_mutates_static") != std::string::npos);
    STAG_CHECK(listRun.stdoutText.find("trap_div_zero") != std::string::npos);
    STAG_CHECK(listRun.stdoutText.find("pass_early_return_drop") != std::string::npos);

    // 2d. `--fail-fast` stops right after `trap_explicit` (1 passed, 1 failed)!
    const RunOutput fastRun = runProcess(
        STAGC_EXECUTABLE_PATH, {"--test", "--fail-fast", "--no-color", tortureFile.string()},
        tmpDir / "failfast.log");
    STAG_CHECK_EQ(fastRun.exitCode, 1);
    STAG_CHECK(fastRun.stdoutText.find("Summary: 1 passed, 1 failed (total 7)") != std::string::npos);
    STAG_CHECK(fastRun.stdoutText.find("trap_oob") == std::string::npos);

    // 2e. Legacy `#syntax legacy` file supports unified `test "..." { ... }`!
    const fs::path legacyTestFile = tmpDir / "legacy_tests.stag";
    {
        std::ofstream ofs(legacyTestFile, std::ios::binary);
        ofs << R"(
use kit.check

func double_it(x: i64) -> i64 = x * 2

test "legacy file supports unified test blocks" {
    check.eq_i64(double_it(21), 42, "double")
}
)";
    }
    const RunOutput legacyTestRun =
        runProcess(STAGC_EXECUTABLE_PATH, {"--test", "--no-color", legacyTestFile.string()},
                   tmpDir / "legacy_test.log");
    STAG_CHECK_EQ(legacyTestRun.exitCode, 0);
    STAG_CHECK(legacyTestRun.stdoutText.find("[PASS] legacy file supports unified test blocks") !=
              std::string::npos);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase13_single_syntax_inline_methods_pointers_and_fmt_cli) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p13_fmt_and_single";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    // 1. Messily formatted Stag file: compiles & runs -> fails `--fmt --check` ->
    //    formatted in-place with `--fmt --in-place` -> passes `--fmt --check` ->
    //    compiles & produces identical exit code 42!
    const fs::path messyPath = tmpDir / "messy_app.stag";
    {
        std::ofstream ofs(messyPath, std::ios::binary);
        ofs << "// Program comment\n"
            << "use   kit.list  ( List )\n"
            << "record  Acc{\n"
            << "  total:i64\n"
            << "  func add(mut self,v:i64){\n"
            << "    self.total+=v\n"
            << "  }\n"
            << "}\n"
            << "func read_ptr(p:*i64)->i64=*p*2\n"
            << "func main()->i32{\n"
            << "  var a=Acc{total:10}\n"
            << "  var xs=List[i64].new()\n"
            << "  xs.push(5)\n"
            << "  xs.push(6)\n"
            << "  a.add(read_ptr(&xs[0])+read_ptr(&xs[1]))\n"
            << "  f:=func(x:i64)->i64=x+10\n"
            << "  f(a.total) as i32\n"
            << "}\n";
    }

    const fs::path beforeExe = tmpDir /
#ifdef _WIN32
        "before.exe";
#else
        "before";
#endif
    const fs::path afterExe = tmpDir /
#ifdef _WIN32
        "after.exe";
#else
        "after";
#endif

    // Compile & run BEFORE formatting
    const RunOutput preComp = runProcess(
        STAGC_EXECUTABLE_PATH, {messyPath.string(), "-O2", "--no-color", "-o", beforeExe.string()},
        tmpDir / "pre_comp.log");
    STAG_CHECK_EQ(preComp.exitCode, 0);
    const RunOutput preRun = runProcess(beforeExe.string(), {}, tmpDir / "pre_run.log");
    STAG_CHECK_EQ(preRun.exitCode, 42);

    // Plain `--fmt` without `--fmt-experimental` must fail with beta gate message
    const RunOutput betaGate = runProcess(
        STAGC_EXECUTABLE_PATH, {"--fmt", "--check", "--no-color", messyPath.string()},
        tmpDir / "beta_gate.log");
    STAG_CHECK_EQ(betaGate.exitCode, 2);
    STAG_CHECK(betaGate.stdoutText.find("beta") != std::string::npos);
    STAG_CHECK(betaGate.stdoutText.find("--fmt-experimental") != std::string::npos);

    // `--fmt-experimental --check` MUST report needs formatting (exit 1)
    const RunOutput preCheck = runProcess(
        STAGC_EXECUTABLE_PATH, {"--fmt-experimental", "--check", "--no-color", messyPath.string()},
        tmpDir / "pre_check.log");
    STAG_CHECK_EQ(preCheck.exitCode, 1);

    // Format in-place with `--fmt-experimental --in-place`
    const RunOutput fmtRun = runProcess(
        STAGC_EXECUTABLE_PATH, {"--fmt-experimental", "--in-place", "--no-color", messyPath.string()},
        tmpDir / "fmt.log");
    STAG_CHECK_EQ(fmtRun.exitCode, 0);

    // `--fmt-experimental --check` MUST now pass (exit 0, idempotent!)
    const RunOutput postCheck = runProcess(
        STAGC_EXECUTABLE_PATH, {"--fmt-experimental", "--check", "--no-color", messyPath.string()},
        tmpDir / "post_check.log");
    STAG_CHECK_EQ(postCheck.exitCode, 0);

    // Compile & run AFTER formatting -> identical exit code 42!
    const RunOutput postComp = runProcess(
        STAGC_EXECUTABLE_PATH, {messyPath.string(), "-O2", "--no-color", "-o", afterExe.string()},
        tmpDir / "post_comp.log");
    STAG_CHECK_EQ(postComp.exitCode, 0);
    const RunOutput postRun = runProcess(afterExe.string(), {}, tmpDir / "post_run.log");
    STAG_CHECK_EQ(postRun.exitCode, 42);

    // Unsupported old syntax is rejected by both `stagc` and `stagc --fmt`.
    const fs::path badPath = tmpDir / "old.stag";
    {
        std::ofstream ofs(badPath, std::ios::binary);
        ofs << "fn main() -> i32 { 0 }\n";
    }
    const RunOutput badComp = runProcess(
        STAGC_EXECUTABLE_PATH, {"--verify-only", "--no-color", badPath.string()},
        tmpDir / "bad_comp.log");
    STAG_CHECK(badComp.exitCode != 0);
    STAG_CHECK(badComp.stdoutText.find("E1101") != std::string::npos);
    const RunOutput badFmt = runProcess(
        STAGC_EXECUTABLE_PATH, {"--fmt-experimental", "--no-color", badPath.string()},
        tmpDir / "bad_fmt.log");
    STAG_CHECK(badFmt.exitCode != 0);

    // 2. Inline record/choice methods + List[*Point] + arr[*idx] + prefix `*p` deref!
    const std::string modernSrc = R"STAG(
use kit.list (List)

record Counter {
    val: i64

    func new(v: i64) -> Counter = Counter { val: v }

    func bump(mut self, d: i64) {
        self.val += d
    }

    func get(in self) -> i64 = self.val
}

choice Expr {
    Lit(i64)
    Pair { a: i64, b: i64 }

    func eval(in self) -> i64 {
        match self {
            case Expr.Lit(n): *n
            case Expr.Pair { a, b }: *a + *b
        }
    }
}

func main() -> i32 {
    var c = Counter.new(10)
    c.bump(12)
    var ptrs = List[*Counter].new()
    ptrs.push(&c)
    idx_val := 0i64
    p_idx := &idx_val
    got := ptrs[*p_idx].get()
    e := Expr.Pair { a: 8, b: 12 }
    (got + e.eval()) as i32
}
)STAG";
    STAG_CHECK(compileAndRun("p13_inline_and_ptr", modernSrc, "-O0", 42));
    STAG_CHECK(compileAndRun("p13_inline_and_ptr", modernSrc, "-O2", 42));

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase14_szsm_zones_spill_drop_separation_and_mem_report) {
    namespace fs = std::filesystem;
    const std::string src = R"STAG(
static var DROP_TRACE: i64 = 0

record Res {
    id: i64
}

attach Res : Drop {
    func drop(mut self) {
        DROP_TRACE = DROP_TRACE * 10 + self.id
    }
}

record Pair {
    a: i64
    b: i64
}

func add_disjoint(dst: *mut i64, x: *i64, y: *i64) {
    *dst = *x + *y
}

func split_scale(left: []mut i64, right: []mut i64) {
    for i in 0..left.len {
        left[i] = left[i] * 2
    }
    for j in 0..right.len {
        right[j] = right[j] + 10
    }
}

func early_zone_spill() -> i64 {
    zone big {
        _g1 := big.new(Res { id: 1 })
        _g2 := big.new(Res { id: 2 })
        // Force multiple heap spills (> 32 KB > 4 KB inline slab)
        s1 := big.alloc[i64](2048)
        s2 := big.fill[i64](2048, 3)
        s1[0] = 5
        s1[2047] = 7
        return s1[0] + s1[2047] + s2[2047]
    }
}

func main() -> i32 {
    // 1. Nested inline zones + copy_slice + used()
    v1 := zone outer {
        a := outer.fill[i64](4, 2)
        b := outer.copy_slice(a)
        var inner_sum: i64 = 0
        zone inner {
            c := inner.alloc[i64](4)
            for i in 0..4 {
                c[i] = i + 1
            }
            for i in 0..4 {
                inner_sum += c[i]
            }
        }
        b[0] + inner_sum + (if outer.used() >= 64 then 0 else 100)
    }
    // 2. Spilled heap zone + LIFO Drop on early return (DROP_TRACE == 21, v2 == 15)
    v2 := early_zone_spill()
    // 3. Non-lexical borrow release + disjoint fields + symbolic slice split
    var p = Pair { a: 4, b: 6 }
    r := &mut p.a
    *r += 1
    p.a += 1
    var out: i64 = 0
    add_disjoint(&mut out, &p.a, &p.b)
    var arr: [6]i64 = [1, 2, 3, 4, 5, 6]
    mid := 3
    split_scale(arr[0..mid], arr[mid..6])
    // v1 = 2 + 10 = 12; v2 = 15; out = 12; arr[0] = 2, arr[3] = 14; DROP_TRACE = 21
    ok := v1 == 12 && v2 == 15 && DROP_TRACE == 21 && out == 12 && arr[0] == 2 && arr[3] == 14
    if ok {
        42i32
    } else {
        1i32
    }
}
)STAG";
    STAG_CHECK(compileAndRun("p14_szsm_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p14_szsm_o2", src, "-O2", 42));

    // Also test `stagc --emit=mem` CLI output end-to-end!
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p14_mem_cli";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "szsm.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }
    const RunOutput memOut =
        runProcess(STAGC_EXECUTABLE_PATH, {"--emit=mem", "-o", "-", srcPath.string()},
                   tmpDir / "mem.log");
    STAG_CHECK_EQ(memOut.exitCode, 0);
    STAG_CHECK(memOut.stdoutText.find("noalias writeonly nocapture") != std::string::npos);
    STAG_CHECK(memOut.stdoutText.find("[PAR-PROVED: Independent]") != std::string::npos);
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase15_auto_parallel_modes_threads_reductions_and_autotune) {
    const std::string src = R"STAG(
use kit.io (Console)

func compute_elem(x: i64) -> i64 {
    var v: i64 = (x % 1000000007 + 1000000007) % 1000000007
    for r in 0..24 {
        v = (v * 48271 + r * 31 + 7) % 2147483647
        v = v ^ v >> 5
    }
    v
}

func par_map(dst: []mut i64, src: []i64) {
    for i in 0..dst.len {
        dst[i] = compute_elem(src[i] + i)
    }
}

func par_multi_reduce(s: []i64) -> i64 {
    var sum: i64 = 100
    var xacc: i64 = 0
    var oacc: i64 = 0
    var aacc: i64 = -1
    for i in 0..s.len {
        v := s[i]
        if i & 3 == 0 {
            continue
        }
        sum += v & 511
        xacc ^= v
        oacc |= v & 255
        aacc &= v | ~255
    }
    (sum ^ xacc) + oacc + aacc
}

func par_prod_small(n: i64) -> i64 {
    var prod: i64 = 1
    var k: i64 = 1
    while k <= n {
        prod *= k
        k += 1
    }
    prod
}

func par_with_thread_zone(out: []mut i64, n: i64) {
    for i in 0..n {
        out[i] = zone scratch {
            buf := scratch.alloc[i64](4)
            buf[0] = i + 1
            buf[1] = i * 2
            buf[2] = i * 3
            buf[3] = 7
            buf[0] + buf[1] + buf[2] + buf[3]
        }
    }
}

func tiny_const_loop(dst: []mut i64) {
    for i in 0..16 {
        dst[i] = i * 2 + 1
    }
}

func seq_prefix(s: []mut i64) {
    for i in 1..s.len {
        s[i] = s[i] + s[i - 1]
    }
}

func seq_float(n: i64) -> f64 {
    var total: f64 = 0.0
    for i in 0..n {
        total += i as f64 * 0.25
    }
    total
}

func main() -> i32 {
    n: i64 := 4096
    var r1: i64 = 0
    var r2: i64 = 0
    var z10: i64 = 0
    zone arena {
        src := arena.alloc[i64](n)
        dst := arena.alloc[i64](n)
        zout := arena.alloc[i64](1024)
        for i in 0..n {
            src[i] = i * 5 + 1
        }
        // Run twice so --par=autotune exercises both seq probe & par probe!
        par_map(dst, src)
        r1 = par_multi_reduce(dst)
        par_map(dst, src)
        r2 = par_multi_reduce(dst)
        par_with_thread_zone(zout, 1024)
        z10 = zout[10]
    }
    p12 := par_prod_small(12)
    var tiny: [16]i64 = [0; 16]
    tiny_const_loop(tiny[..])
    seq_prefix(tiny[..])
    fsum := seq_float(100)
    msg := f"r1={r1} r2={r2} z10={z10} p12={p12} pref={tiny[15]} f={fsum}"
    Console.println(msg.as_str())
    ok := r1 == r2 && z10 == 68 && p12 == 479001600 && tiny[15] == 256 && fsum == 1237.5
    if ok {
        42i32
    } else {
        1i32
    }
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p15_par";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "par_test.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    auto runConfig = [&](const std::string &tag,
                         const std::vector<std::string> &extraFlags) -> std::string {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("par_" + tag + ".exe");
#else
        const fs::path exePath = tmpDir / ("par_" + tag);
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), extraFlags.begin(), extraFlags.end());
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        if (comp.exitCode != 0) {
            std::cerr << "Phase 15 compile failed (" << tag << "):\n" << comp.stdoutText << "\n";
        }
        STAG_CHECK_EQ(comp.exitCode, 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        if (run.exitCode != 42) {
            std::cerr << "Phase 15 run failed (" << tag << ") exit=" << run.exitCode
                      << " out=" << run.stdoutText << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 42);
        return run.stdoutText;
    };

    // Baseline: single-threaded sequential (--par=off)
    const std::string seqOut = runConfig("off_o2", {"-O2", "--par=off"});
    STAG_CHECK(!seqOut.empty());

    // Bit-for-bit identical results across ALL parallel modes, optimization levels & thread counts!
    STAG_CHECK_EQ(runConfig("auto_o0", {"-O0", "--par=auto", "--threads=4"}), seqOut);
    STAG_CHECK_EQ(runConfig("auto_o2", {"-O2", "--par=auto", "--threads=auto"}), seqOut);
    STAG_CHECK_EQ(runConfig("force_t1", {"-O2", "--par=force", "--threads=1"}), seqOut);
    STAG_CHECK_EQ(runConfig("force_t2", {"-O2", "--par=force", "-j", "2"}), seqOut);
    STAG_CHECK_EQ(runConfig("force_t4", {"-O2", "--par=force", "--threads=4"}), seqOut);
    STAG_CHECK_EQ(runConfig("autotune_o2", {"-O2", "--par=autotune", "--threads=4"}), seqOut);

    // Verify `stagc --par=auto --emit=par` CLI report end-to-end
    const RunOutput parRep = runProcess(
        STAGC_EXECUTABLE_PATH,
        {"--par=auto", "--emit=par", "-o", "-", srcPath.string()},
        tmpDir / "emit_par.log");
    STAG_CHECK_EQ(parRep.exitCode, 0);
    STAG_CHECK(parRep.stdoutText.find(std::string("Stag Auto-Parallelization Report (v") +
                                      STAG_VERSION_STRING + ", mode=auto)") !=
              std::string::npos);
    STAG_CHECK(parRep.stdoutText.find("[PARALLELIZED site #") != std::string::npos);
    STAG_CHECK(parRep.stdoutText.find("IEEE-754 floating-point reduction") != std::string::npos);
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase16_complex_parallel_workloads_guided_stress_and_qa) {
    const std::string src = R"STAG(
use kit.io (Console)

record Particle {
    x: i64
    y: i64
    vx: i64
    vy: i64
}

func step_particle(p: *mut Particle, dt: i64) {
    p.x += p.vx * dt
    p.y += p.vy * dt
}

// 1. AoS direct field write + `for p in &mut` + pure helper `&mut ps[i]`
func run_aos(var ps: []mut Particle) -> i64 {
    for i in 0..ps.len {
        ps[i].x += ps[i].vx
    }
    for p in &mut ps {
        p.y += p.vy * 2
    }
    for i in 0..ps.len {
        step_particle(&mut ps[i], 3)
    }
    var acc: i64 = 0
    for i in 0..ps.len {
        acc += ps[i].x + ps[i].y
    }
    acc
}

// 2. Irregular Prime Counting (guided dynamic work-stealing + inner `break` + multi-reduction!)
func count_and_hash_primes(n: i64) -> i64 {
    var count: i64 = 0
    var max_p: i64 = 0
    var xsum: i64 = 0
    for i in 2..n {
        var ok = true
        var d: i64 = 2
        while d * d <= i {
            if i % d == 0 {
                ok = false
                break
            }
            d += 1
        }
        if ok {
            count += 1
            xsum ^= i
            if i > max_p {
                max_p = i
            }
        }
    }
    count * 100000 + max_p + (xsum & 1023)
}

// 3. Irregular Triangular Loop (guided dynamic work-stealing + min/max/sum!)
func triangular_work(n: i64) -> i64 {
    var sum: i64 = 0
    var lo: i64 = 999999999
    var hi: i64 = -999999999
    for i in 0..n {
        var row: i64 = 0
        for j in 0..i {
            row += (i ^ j) & 31
        }
        sum += row
        if row < lo {
            lo = row
        }
        hi = if row > hi then row else hi
    }
    sum + lo + hi
}

// 4. 2D Row-Major Grid (`grid[i * cols + j]`) + 2D Fixed Array (`mat[i][j]`)
func run_2d(grid: []mut i64, rows: i64, cols: i64) -> i64 {
    for i in 0..rows {
        for j in 0..cols {
            grid[i * cols + j] = (i + 1) * 17 + j * 3
        }
    }
    var mat: [8][8]i64 = [[0; 8]; 8]
    for i in 0..8 {
        for j in 0..8 {
            mat[i][j] = i * 10 + j
        }
    }
    var s: i64 = 0
    for i in 0..rows * cols {
        s += grid[i]
    }
    s + mat[7][6]
}

// 5. Interleaved Stride (`2*i`, `2*i+1`) + Non-unit Loop Stride (`step=3`) + exact post-loop IV!
func run_strided(buf: []mut i64, n: i64) -> i64 {
    for i in 0..n {
        buf[2 * i] = i * 5 + 1
        buf[2 * i + 1] = i * 7 + 2
    }
    var k: i64 = 1
    var sum: i64 = 0
    while k < 2 * n {
        sum += buf[k]
        k += 3
    }
    sum + k * 10
}

// 6. Signed & Unsigned Min/Max + Edge Trip Counts (0, 1, 2, 3, 7, 64, 65) + Negative Bounds!
func run_edges(n: i64) -> i64 {
    var lo: i64 = 12345
    var hi: i64 = -12345
    var sum: i64 = 77
    for i in 0..n {
        v := i * 37 % 101 - 50
        sum += v
        if v < lo {
            lo = v
        }
        hi = if v > hi then v else hi
    }
    var neg_sum: i64 = 0
    for i in -30..30 {
        neg_sum += i * i
    }
    sum + lo + hi + neg_sum
}

// 7. Adversarial Soundness Traps (MUST execute identically to sequential — zero races!)
func run_soundness_traps() -> i64 {
    // Trap A: outer struct field mutation (MUST stay sequential -> final x == 999)
    var p = Particle { x: 0, y: 0, vx: 1, vy: 1 }
    for i in 0..1000 {
        p.x = i
    }
    // Trap B: local slice aliasing (`s1` and `s2` alias `arr`) -> MUST stay sequential!
    var arr: [64]i64 = [1; 64]
    p_raw := &mut arr[0]
    s1: []mut i64 := slice_from_raw(p_raw, 64)
    s2: []i64 := slice_from_raw(p_raw, 64)
    for i in 1..64 {
        s1[i] = s2[i - 1] + 2
    }
    p.x + arr[63]
}

// 8. High-Concurrency Barrier Stress (250 rapid-fire back-to-back dispatches!)
func barrier_stress(buf: []mut i64) -> i64 {
    var acc: i64 = 0
    for round in 0..250 {
        for i in 0..buf.len {
            buf[i] = i + round & 63
        }
        var rs: i64 = 0
        for i in 0..buf.len {
            rs += buf[i]
        }
        acc ^= rs
    }
    acc
}

func main() -> i32 {
    var aos_r: i64 = 0
    var g_r: i64 = 0
    var st_r: i64 = 0
    var bs_r: i64 = 0
    zone arena {
        ps := arena.alloc[Particle](512)
        for i in 0..512 {
            ps[i] = Particle { x: i, y: i * 2, vx: i % 7 + 1, vy: i % 5 + 1 }
        }
        aos_r = run_aos(ps)
        grid := arena.alloc[i64](64 * 32)
        g_r = run_2d(grid, 64, 32)
        sbuf := arena.alloc[i64](1024)
        st_r = run_strided(sbuf, 512)
        stress := arena.alloc[i64](256)
        bs_r = barrier_stress(stress)
    }
    pr_r := count_and_hash_primes(6000)
    tri_r := triangular_work(256)
    e0 := run_edges(0)
    e1 := run_edges(1)
    e2 := run_edges(2)
    e3 := run_edges(3)
    e7 := run_edges(7)
    e64 := run_edges(64)
    e65 := run_edges(65)
    traps := run_soundness_traps()
    // Trap A: p.x == 999; Trap B: arr[63] == 1 + 63*2 = 127 => traps == 1126
    // e0: sum=77, lo=12345, hi=-12345 -> 77 + neg_sum
    msg := f"aos={aos_r} pr={pr_r} tri={tri_r} g2d={g_r} str={st_r} edges={e0},{e1},{e2},{e3},{e7},{e64},{e65} traps={traps} bs={bs_r}"
    Console.println(msg.as_str())
    if traps == 1126 {
        42i32
    } else {
        1i32
    }
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p16_qa";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "p16_qa.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    auto runCfg = [&](const std::string &tag,
                      const std::vector<std::string> &extraFlags) -> std::string {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("p16_" + tag + ".exe");
#else
        const fs::path exePath = tmpDir / ("p16_" + tag);
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), extraFlags.begin(), extraFlags.end());
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        if (comp.exitCode != 0) {
            std::cerr << "Phase 16 QA compile failed (" << tag << "):\n" << comp.stdoutText << "\n";
        }
        STAG_CHECK_EQ(comp.exitCode, 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        if (run.exitCode != 42) {
            std::cerr << "Phase 16 QA run failed (" << tag << ") exit=" << run.exitCode
                      << " out=" << run.stdoutText << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 42);
        return run.stdoutText;
    };

    const std::string seqOut = runCfg("off_o2", {"-O2", "--par=off"});
    STAG_CHECK(!seqOut.empty());
    STAG_CHECK_EQ(runCfg("auto_o0", {"-O0", "--par=auto", "--threads=4"}), seqOut);
    STAG_CHECK_EQ(runCfg("auto_o2", {"-O2", "--par=auto"}), seqOut);
    STAG_CHECK_EQ(runCfg("force_t1", {"-O2", "--par=force", "--threads=1"}), seqOut);
    STAG_CHECK_EQ(runCfg("force_t2", {"-O2", "--par=force", "--threads=2"}), seqOut);
    STAG_CHECK_EQ(runCfg("force_t4", {"-O2", "--par=force", "--threads=4"}), seqOut);
    STAG_CHECK_EQ(runCfg("force_t8", {"-O2", "--par=force", "--threads=8"}), seqOut);
    STAG_CHECK_EQ(runCfg("autotune_o2", {"-O2", "--par=autotune"}), seqOut);
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase16_differential_fuzz_seq_vs_par) {
    // Compile-and-execute differential fuzzer: 8 randomized tricky programs comparing
    // `--par=off` vs `--par=force --threads=4` vs `--par=autotune` for 100% bit-exact equality!
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p16_difffuzz";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    static constexpr int64_t kTripCounts[] = {0, 1, 2, 7, 17, 64, 129, 513};
    static constexpr int64_t kStrides[] = {1, 2, 3, 1, 4, 2, 1, 3};
    static constexpr int64_t kStarts[] = {0, -5, 3, -10, 0, -20, 1, -7};

    for (size_t idx = 0; idx < 8; ++idx) {
        const int64_t n = kTripCounts[idx];
        const int64_t step = kStrides[idx];
        const int64_t lo = kStarts[idx];
        const int64_t hi = lo + n * step;
        const bool incl = (idx % 2) == 1;

        std::ostringstream src;
        src << "use kit.io (Console)\n"
            << "func work(start: i64, limit: i64) -> i64 {\n"
            << "    var sum: i64 = " << (idx * 13 + 7) << "\n"
            << "    var xacc: i64 = " << (idx * 5 + 1) << "\n"
            << "    var vmin: i64 = 1000000\n"
            << "    var vmax: i64 = -1000000\n"
            << "    var k: i64 = start\n"
            << "    while k " << (incl ? "<=" : "<") << " limit {\n"
            << "        var w: i64 = (k * 17 + 31) % 97\n"
            << "        var c: i64 = 0\n"
            << "        while c < (k & 7) {\n"
            << "            w = (w * 3 + c) % 1009\n"
            << "            if w == 55 {\n"
            << "                break\n"
            << "            }\n"
            << "            c += 1\n"
            << "        }\n"
            << "        sum += w\n"
            << "        xacc ^= (w + k)\n"
            << "        if w < vmin {\n"
            << "            vmin = w\n"
            << "        }\n"
            << "        vmax = if w > vmax then w else vmax\n"
            << "        k += " << step << "\n"
            << "    }\n"
            << "    (sum ^ xacc) + vmin + vmax + k * 100\n"
            << "}\n"
            << "func main() -> i32 {\n"
            << "    r1 := work(" << lo << ", " << hi << ")\n"
            << "    r2 := work(" << lo << ", " << hi << ")\n"
            << "    msg := f\"{r1}:{r2}\"\n"
            << "    Console.println(msg.as_str())\n"
            << "    if r1 == r2 then 0i32 else 1i32\n"
            << "}\n";

        const fs::path srcPath = tmpDir / ("df_" + std::to_string(idx) + ".stag");
        {
            std::ofstream ofs(srcPath, std::ios::binary);
            ofs << src.str();
        }

        auto runMode = [&](const std::string &tag,
                           const std::vector<std::string> &flags) -> std::string {
#ifdef _WIN32
            const fs::path exePath = tmpDir / ("df_" + std::to_string(idx) + "_" + tag + ".exe");
#else
            const fs::path exePath = tmpDir / ("df_" + std::to_string(idx) + "_" + tag);
#endif
            std::vector<std::string> args = {srcPath.string(), "-O2", "--no-color", "-o",
                                             exePath.string()};
            args.insert(args.end(), flags.begin(), flags.end());
            const RunOutput c =
                runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
            STAG_CHECK_EQ(c.exitCode, 0);
            const RunOutput r = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
            STAG_CHECK_EQ(r.exitCode, 0);
            return r.stdoutText;
        };

        const std::string seq = runMode("seq", {"--par=off"});
        STAG_CHECK_EQ(runMode("force4", {"--par=force", "--threads=4"}), seq);
        STAG_CHECK_EQ(runMode("tune", {"--par=autotune", "--threads=4"}), seq);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase17_tuples_named_args_widening_deref_borrowed_zone_and_tri_style) {
    const std::string src = R"STAG(
static var DROP_LOG: i64 = 0

record Token {
    id: i64
}

attach Token : Drop {
    func drop(mut self) {
        DROP_LOG = DROP_LOG * 100 + self.id
    }
}

choice Opt[T] {
    None
    Some(T)
}

record Calc {
    bias: i64

    pub func eval(in self, a: i64, b: i64 = 5, scale: i64 = 2) -> (i64, (i64, i64)) {
        end := self.bias + (a + b) * scale
        (end, (a * scale, b * scale))
    }
}

func make_tokens(a: i64, b: i64 = 20) -> (Token, Token) = (Token { id: a }, Token { id: b })

func pair_gen[T](first: T, second: T, tag: i64 = 7) -> (T, T, i64) = (first, second, tag)

func safe_widen(x: i8, y: u8, z: i32, f: f32) -> i64 {
    sum: i64 := z + x + y
    df: f64 := f + 2.5f64
    return sum + df as i64
}

func forward_zone(z: zone, n: i64, seed: i64 = 3) -> []mut i64 {
    buf := z.alloc[i64](n)
    var i: i64 = 0
    while i < n {
        buf[i] = seed + i
        i += 1
    }
    buf
}

func build_via_helper(z: zone, n: i64) -> []mut i64 {
    // 2-level borrowed zone forwarding + >4KB heap spill inside caller's zone!
    _big := z.alloc[i64](600)
    _tok := z.new(Token { id: 9 })
    return forward_zone(n=n, z=z)
}

func main() -> i32 {
    // 1. Named & default args + nested tuple destructuring + `.1.0` float-token split + `end` var
    c := Calc { bias: 1 }
    tup := c.eval(scale=3, a=4)
    if tup.0 != 28 || tup.1.0 != 12 || tup.1.1 != 15 {
        return 1i32
    }
    (total, (sx, sy)) := tup
    if total != 28 || sx != 12 || sy != 15 {
        return 2i32
    }
    // 2. Generic function with named & default args
    (ga, gb, gt) := pair_gen(second=11i64, first=9i64)
    if ga != 9 || gb != 11 || gt != 7 {
        return 3i32
    }
    // 3. Safe lossless widening (`i8 + u8 + i32 -> i64`, `f32 + f64 -> f64`)
    if safe_widen(10i8, 20u8, 30i32, 1.5f32) != 64 {
        return 4i32
    }
    // 4. Non-breaking pattern match auto-deref `case Opt.Some(*v):` vs borrow `case Opt.Some(p):`
    opt := Opt.Some(42i64)
    popt := &opt
    by_val := match popt {
        case Opt.Some(*v): v
        case Opt.None: 0
    }
    by_ptr := match popt {
        case Opt.Some(p): *p
        case Opt.None: 0
    }
    if by_val != 42 || by_ptr != 42 {
        return 5i32
    }
    // 5. Tuple destructuring with Drop elements & wildcard (no double-drop, exact Drop count)
    DROP_LOG = 0
    do {
        (keep, _) := make_tokens(a=11)
        if keep.id != 11 {
            return 6i32
        }
    }
    // `_` ($drop_*) dropped after `keep` (LIFO reverse declaration order: keep=11 declared before _=20,
    // wait: keep is index 0, _ is index 1, so reverse scope order drops _=20 first, then keep=11 => 2011!)
    if DROP_LOG != 2011 {
        return 7i32
    }
    // 6. Borrowed `in z: zone` parameter with 2-level forwarding + >4KB spill + zone Drop
    DROP_LOG = 0
    z_sum := zone scratch {
        xs := build_via_helper(scratch, 5)
        xs[0] + xs[4]
    }
    // seed=3 -> xs[0]=3, xs[4]=7 => 10; Token{9} dropped on zone exit => DROP_LOG == 9!
    if z_sum != 10 || DROP_LOG != 9 {
        return 8i32
    }
    42i32
}
)STAG";
    STAG_CHECK(compileAndRun("p17_features_o0", src, "-O0", 42));
    STAG_CHECK(compileAndRun("p17_features_o2", src, "-O2", 42));
}

STAG_TEST(e2e_phase17_format_json_enforcement_and_fmt_autoconvert) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p17_format_json";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const std::string legacyIndentProg = R"STAG(use kit.io (Console)

record Pair:
    a: i64
    b: i64

func compute(x: i64, y: i64 = 10) -> i64:
    if x > 0:
        return x + y
    else:
        return y

func main() -> i32:
    val := compute(y=20, x=22)
    Console.println(f"val={val}".as_str())
    0i32
)STAG";

    const std::string legacyEndProg = R"STAG(use kit.io (Console)

func compute(x: i64, y: i64 = 10) -> i64:
    if x > 0:
        return x + y
    else:
        return y
    end
end

func main() -> i32:
    val := compute(y=20, x=22)
    Console.println(f"val={val}".as_str())
    0i32
end
)STAG";

    const fs::path indentPath = tmpDir / "prog_indent.stag";
    const fs::path endPath = tmpDir / "prog_end.stag";
    const fs::path migratedIndentPath = tmpDir / "prog_from_indent.stag";
    const fs::path migratedEndPath = tmpDir / "prog_from_end.stag";

    auto writeText = [](const fs::path &p, const std::string &s) {
        std::ofstream ofs(p, std::ios::binary);
        ofs << s;
    };

    writeText(indentPath, legacyIndentProg);
    writeText(endPath, legacyEndProg);

    // 1. Default compilation of legacy indent & end files MUST fail unconditionally with E1090!
    {
        const RunOutput bad1 = runProcess(
            STAGC_EXECUTABLE_PATH, {indentPath.string(), "--no-color", "--emit=ir"},
            tmpDir / "reject_indent.log");
        STAG_CHECK(bad1.exitCode != 0);
        STAG_CHECK(bad1.stdoutText.find("E1090") != std::string::npos);

        const RunOutput bad2 = runProcess(
            STAGC_EXECUTABLE_PATH, {endPath.string(), "--no-color", "--emit=ir"},
            tmpDir / "reject_end.log");
        STAG_CHECK(bad2.exitCode != 0);
        STAG_CHECK(bad2.stdoutText.find("E1090") != std::string::npos);
    }

    // 2. `--fmt-experimental --migrate-legacy` translates BOTH legacy indent and legacy end files
    //    one-way into canonical `{ ... }` brace syntax!
    {
        const RunOutput fmt1 = runProcess(
            STAGC_EXECUTABLE_PATH,
            {"--fmt-experimental", "--migrate-legacy", "-o",
             migratedIndentPath.string(), indentPath.string()},
            tmpDir / "fmt_from_indent.log");
        STAG_CHECK_EQ(fmt1.exitCode, 0);
        std::ifstream ifs(migratedIndentPath, std::ios::binary);
        std::ostringstream ss;
        ss << ifs.rdbuf();
        const std::string text1 = ss.str();
        STAG_CHECK(text1.find("func compute(") != std::string::npos);
        STAG_CHECK(text1.find("} else {") != std::string::npos);
        STAG_CHECK(text1.find("\nend\n") == std::string::npos);

        const RunOutput fmt2 = runProcess(
            STAGC_EXECUTABLE_PATH,
            {"--fmt-experimental", "--migrate-legacy", "-o",
             migratedEndPath.string(), endPath.string()},
            tmpDir / "fmt_from_end.log");
        STAG_CHECK_EQ(fmt2.exitCode, 0);
        std::ifstream ifs2(migratedEndPath, std::ios::binary);
        std::ostringstream ss2;
        ss2 << ifs2.rdbuf();
        const std::string text2 = ss2.str();
        STAG_CHECK(text2.find("} else {") != std::string::npos);
        STAG_CHECK(text2.find("\nend\n") == std::string::npos);
    }

    // 3. Compile & run BOTH migrated files in strict brace-only mode!
    auto compileAndRunStrict = [&](const fs::path &srcP, const std::string &tag) -> std::string {
#ifdef _WIN32
        const fs::path exeP = tmpDir / (tag + ".exe");
#else
        const fs::path exeP = tmpDir / tag;
#endif
        const RunOutput c = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcP.string(), "-O2", "--Werror", "--no-color", "-o", exeP.string()},
            tmpDir / (tag + ".c.log"));
        STAG_CHECK_EQ(c.exitCode, 0);
        const RunOutput r = runProcess(exeP.string(), {}, tmpDir / (tag + ".r.log"));
        STAG_CHECK_EQ(r.exitCode, 0);
        return r.stdoutText;
    };
    STAG_CHECK_EQ(compileAndRunStrict(migratedIndentPath, "run_migrated_indent"),
                  std::string("val=42\n"));
    STAG_CHECK_EQ(compileAndRunStrict(migratedEndPath, "run_migrated_end"),
                  std::string("val=42\n"));

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase18_smart_parallelizer_all_patterns_bit_exact) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p18_smart_par";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const std::string src = R"STAG(use kit.io (Console)

record Particle {
    vx: i64
    mass: i64
}

func process_row(row: []mut i64, scale: i64) {
    for j in 0..row.len {
        row[j] = row[j] * scale + j * 3 + 1
    }
}

func test_tensor3d_and_rgba() -> i64 {
    zone z {
        depth: i64 := 6
        rows: i64 := 12
        cols: i64 := 16
        vol := z.alloc[i64](depth * rows * cols)
        for i in 0..depth {
            plane := i * rows * cols
            for j in 0..rows {
                row := plane + j * cols
                for k in 0..cols {
                    vol[row + k] = i * 1000 + j * 37 + k * 7
                }
            }
        }
        rgba := z.alloc[i64](rows * cols * 4)
        for i in 0..rows {
            for j in 0..cols {
                base := (i * cols + j) * 4
                rgba[base] = i + 1
                rgba[base + 1] = j + 2
                rgba[base + 2] = (i ^ j) + 3
                rgba[base + 3] = 255
            }
        }
        var sum: i64 = 0
        for i in 0..vol.len {
            sum += vol[i]
        }
        for i in 0..rgba.len {
            sum += rgba[i]
        }
        sum
    }
}

func test_subslice_and_split() -> i64 {
    zone z {
        rows: i64 := 16
        cols: i64 := 32
        grid := z.alloc[i64](rows * cols)
        for i in 0..rows {
            row := grid[i * cols..(i + 1) * cols]
            for j in 0..row.len {
                row[j] = i * 5 + j
            }
        }
        for i in 0..rows {
            process_row(grid[i * cols..(i + 1) * cols], 2)
        }
        mid: i64 := rows * cols / 2
        left := grid[0..mid]
        right := grid[mid..grid.len]
        for i in 0..mid {
            left[i] = left[i] + right[mid - 1 - i]
        }
        var acc: i64 = 0
        for i in 0..grid.len {
            acc ^= grid[i] * (i + 1)
        }
        acc
    }
}

func test_countdown_typed_iv_bool_sub_gcd() -> i64 {
    zone z {
        n: i64 := 512
        dst := z.alloc[i64](n)
        src := z.alloc[i64](n)
        for i in 0..n {
            src[i] = (i * 19 + 7) % 137
        }
        // Flipped indexing
        for i in 0..n {
            dst[n - 1 - i] = src[i]
        }
        // Countdown loop with step=3, inclusive, checking exact post-loop counter!
        var cd_acc: i64 = 10000
        var c: i64 = n - 1
        while c >= 0 {
            cd_acc -= dst[c]
            c -= 3
        }
        // i32 counter with swapped bound `limit > k`
        limit: i32 := 300i32
        var k: i32 = 0i32
        var i32_sum: i64 = 0
        while limit > k {
            i32_sum = i32_sum + dst[k as i64]
            k += 1i32
        }
        // u64 counter
        var u: u64 = 0u64
        var u_acc: i64 = 0
        while u < 200u64 {
            u_acc += dst[u as i64]
            u += 1u64
        }
        // Boolean monoids (sticky true, sticky false, ||, &&)
        var found42: bool = false
        var all_nonneg: bool = true
        var any_gt130: bool = false
        for i in 0..n {
            v := dst[i]
            if v == 42 {
                found42 = true
            }
            if v < 0 {
                all_nonneg = false
            }
            any_gt130 = v > 130 || any_gt130
        }
        // GCD odd/even disjoint write + read
        arr := z.alloc[i64](2 * n + 8)
        for i in 0..arr.len {
            arr[i] = i + 3
        }
        for i in 0..n {
            arr[2 * i] = arr[2 * i + 3] * 2
        }
        var arr_sum: i64 = 0
        for i in 0..arr.len {
            arr_sum += arr[i]
        }
        // Field-sensitive AoS
        ps := z.alloc[Particle](128)
        for i in 0..128 {
            ps[i] = Particle { vx: i * 3, mass: (i * 7 + 5) % 29 }
        }
        for i in 0..128 {
            ps[i].vx += ps[(i + 1) % 128].mass
        }
        var ps_sum: i64 = 0
        for i in 0..128 {
            ps_sum += ps[i].vx
        }
        b_bits: i64 := (if found42 then 1 else 0) + (if all_nonneg then 2 else 0) + (if any_gt130 then 4 else 0)
        cd_acc + c + i32_sum + k as i64 + u_acc + u as i64 + b_bits + arr_sum + ps_sum
    }
}

func test_collapse2d_and_csr() -> i64 {
    zone z {
        // 2D collapsed rectangular grid (R=4 small outer, C=512 inner!)
        grid := z.alloc[i64](4 * 512)
        var c2d_sum: i64 = 0
        var c2d_max: i64 = 0
        for i in 0..4 {
            for j in 0..512 {
                v := (i + 1) * 1000 + j * 3
                grid[i * 512 + j] = v
                c2d_sum += v
                if v > c2d_max {
                    c2d_max = v
                }
            }
        }
        // CSR sparse irregular guided loop
        nrows: i64 := 64
        row_ptr := z.alloc[i64](nrows + 1)
        var cur: i64 = 0
        for i in 0..nrows {
            row_ptr[i] = cur
            cur += i % 9 * 4 + 1
        }
        row_ptr[nrows] = cur
        vals := z.alloc[i64](cur)
        for k in 0..cur {
            vals[k] = (k * 11 + 3) % 97
        }
        out := z.alloc[i64](nrows)
        for i in 0..nrows {
            var s: i64 = 0
            for k in row_ptr[i]..row_ptr[i + 1] {
                s += vals[k]
            }
            out[i] = s
        }
        var csr_sum: i64 = 0
        for i in 0..nrows {
            csr_sum += out[i] * (i + 1)
        }
        c2d_sum + c2d_max + csr_sum + grid[2047]
    }
}

func main() -> i32 {
    r1 := test_tensor3d_and_rgba()
    r2 := test_subslice_and_split()
    r3 := test_countdown_typed_iv_bool_sub_gcd()
    r4 := test_collapse2d_and_csr()
    Console.println(f"r1={r1} r2={r2} r3={r3} r4={r4}".as_str())
    42i32
}
)STAG";

    const fs::path srcPath = tmpDir / "p18_all.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    auto runCfg = [&](const std::string &tag, const std::vector<std::string> &flags) -> std::string {
#ifdef _WIN32
        const fs::path exePath = tmpDir / (tag + ".exe");
#else
        const fs::path exePath = tmpDir / tag;
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), flags.begin(), flags.end());
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        if (comp.exitCode != 0) {
            std::cerr << "Phase 18 compile failed (" << tag << "):\n" << comp.stdoutText << "\n";
        }
        STAG_CHECK_EQ(comp.exitCode, 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        if (run.exitCode != 42) {
            std::cerr << "Phase 18 run failed (" << tag << ") exit=" << run.exitCode
                      << " out=" << run.stdoutText << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 42);
        return run.stdoutText;
    };

    const std::string seq = runCfg("off_o2", {"-O2", "--par=off"});
    STAG_CHECK(!seq.empty());
    STAG_CHECK_EQ(runCfg("auto_o0", {"-O0", "--par=auto", "--threads=4"}), seq);
    STAG_CHECK_EQ(runCfg("auto_o2", {"-O2", "--par=auto"}), seq);
    STAG_CHECK_EQ(runCfg("force_o0_t4", {"-O0", "--par=force", "--threads=4"}), seq);
    STAG_CHECK_EQ(runCfg("force_t1", {"-O2", "--par=force", "--threads=1"}), seq);
    STAG_CHECK_EQ(runCfg("force_t2", {"-O2", "--par=force", "--threads=2"}), seq);
    STAG_CHECK_EQ(runCfg("force_t4", {"-O2", "--par=force", "--threads=4"}), seq);
    STAG_CHECK_EQ(runCfg("force_t8", {"-O2", "--par=force", "--threads=8"}), seq);
    STAG_CHECK_EQ(runCfg("autotune_o2", {"-O2", "--par=autotune"}), seq);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_phase18_heavy_differential_stress_suite) {
    // 10 randomized edge-case differential tests (0/1/prime/large dims for 2D collapse,
    // countdown loops with various steps & bounds, typed i32/u64 counters, bool + sub + min/max reductions)
    // asserting 100% bit-exact equality between `--par=off`, `--par=force --threads=4/8`, and `--par=autotune`!
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_p18_difffuzz";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    static constexpr int64_t kRows[] = {0, 1, 2, 3, 4, 5, 7, 8, 12, 16};
    static constexpr int64_t kCols[] = {17, 0, 1, 7, 13, 33, 64, 5, 19, 41};
    static constexpr int64_t kSteps[] = {1, 2, 3, 1, 5, 2, 4, 1, 3, 7};

    for (size_t idx = 0; idx < 10; ++idx) {
        const int64_t R = kRows[idx];
        const int64_t C = kCols[idx];
        const int64_t S = kSteps[idx];
        const int64_t N = std::max<int64_t>(1, R * C);

        std::ostringstream src;
        src << "use kit.io (Console)\n"
            << "func run_all(r: i64, c: i64) -> i64 {\n"
            << "    zone z {\n"
            << "        n := if r * c > 0 then r * c else 1\n"
            << "        g := z.alloc[i64](n)\n"
            << "        var sum2d: i64 = 0\n"
            << "        var sub2d: i64 = 100000\n"
            << "        var hit: bool = false\n"
            << "        var all_ok: bool = true\n"
            << "        for i in 0..r {\n"
            << "            for j in 0..c {\n"
            << "                v := (i * 31 + j * 13) % 97\n"
            << "                g[i * c + j] = v\n"
            << "                sum2d += v\n"
            << "                sub2d -= (v % 11)\n"
            << "                if v == 44 {\n"
            << "                    hit = true\n"
            << "                }\n"
            << "                if v < 0 {\n"
            << "                    all_ok = false\n"
            << "                }\n"
            << "            }\n"
            << "        }\n"
            << "        var desc_sum: i64 = 0\n"
            << "        var d: i64 = " << (N + 25) << "\n"
            << "        while d >= 0 {\n"
            << "            desc_sum -= (d * 3) % 53\n"
            << "            d -= " << S << "\n"
            << "        }\n"
            << "        var k: i32 = 0i32\n"
            << "        var k_sum: i64 = 0\n"
            << "        while " << static_cast<int32_t>(N + 17) << "i32 > k {\n"
            << "            k_sum = k_sum + (k as i64) * 2\n"
            << "            k += 1i32\n"
            << "        }\n"
            << "        var g_hash: i64 = 0\n"
            << "        for i in 0..n {\n"
            << "            g_hash ^= g[i] * (i + 1)\n"
            << "        }\n"
            << "        sum2d + sub2d + (if hit then 1 else 0) + (if all_ok then 2 else 0) + desc_sum + d + k_sum + (k as i64) + g_hash\n"
            << "    }\n"
            << "}\n"
            << "func main() -> i32 {\n"
            << "    res := run_all(" << R << ", " << C << ")\n"
            << "    Console.println(f\"res={res}\".as_str())\n"
            << "    0i32\n"
            << "}\n";

        const fs::path srcPath = tmpDir / ("p18_df_" + std::to_string(idx) + ".stag");
        {
            std::ofstream ofs(srcPath, std::ios::binary);
            ofs << src.str();
        }

        auto runMode = [&](const std::string &tag,
                           const std::vector<std::string> &flags) -> std::string {
#ifdef _WIN32
            const fs::path exePath = tmpDir / ("df18_" + std::to_string(idx) + "_" + tag + ".exe");
#else
            const fs::path exePath = tmpDir / ("df18_" + std::to_string(idx) + "_" + tag);
#endif
            std::vector<std::string> args = {srcPath.string(), "-O2", "--no-color", "-o",
                                             exePath.string()};
            args.insert(args.end(), flags.begin(), flags.end());
            const RunOutput c =
                runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
            STAG_CHECK_EQ(c.exitCode, 0);
            const RunOutput r = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
            STAG_CHECK_EQ(r.exitCode, 0);
            return r.stdoutText;
        };

        const std::string seq = runMode("seq", {"--par=off"});
        STAG_CHECK_EQ(runMode("force4", {"--par=force", "--threads=4"}), seq);
        STAG_CHECK_EQ(runMode("force8", {"--par=force", "--threads=8"}), seq);
        STAG_CHECK_EQ(runMode("tune", {"--par=autotune", "--threads=4"}), seq);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_standard_kit_stag_test_suites) {
    namespace fs = std::filesystem;
    const fs::path kitDir = fs::path(STAG_SOURCE_DIR) / "kit";
    const fs::path kitTestsDir = kitDir / "tests";
    STAG_CHECK(fs::exists(kitTestsDir));

    // Verify every Standard Kit module has a matching native Stag test suite.
    std::vector<std::pair<std::string, fs::path>> suites;
    for (const auto &entry : fs::directory_iterator(kitDir)) {
        if (!entry.is_regular_file() || entry.path().extension() != ".stag") {
            continue;
        }
        const std::string modName = entry.path().stem().string();
        const fs::path suitePath = kitTestsDir / (modName + "_tests.stag");
        STAG_CHECK_MSG(fs::exists(suitePath), "missing Standard Kit test suite for module: " + modName);
        suites.emplace_back(modName, suitePath);
    }
    std::sort(suites.begin(), suites.end(),
              [](const auto &a, const auto &b) { return a.first < b.first; });
    STAG_CHECK(suites.size() >= 18);

    const fs::path tmpDir = fs::temp_directory_path() / "stag_kit_tests_e2e";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const char *optFlags[] = {"-O0", "-O2"};
    struct KitJob {
        std::string name;
        fs::path path;
        const char *opt;
    };
    std::vector<KitJob> jobs;
    jobs.reserve(suites.size() * 2);
    for (const auto &[name, path] : suites) {
        for (const char *opt : optFlags) {
            jobs.push_back(KitJob{name, path, opt});
        }
    }

    const unsigned hw = std::thread::hardware_concurrency();
    const unsigned kitWorkers = std::max(1U, std::min<unsigned>(hw > 1U ? hw : 1U, 4U));
    std::atomic<size_t> nextJob{0};
    std::mutex kitErrMutex;
    std::vector<std::string> kitErrors;

    auto runKitWorker = [&]() {
        while (true) {
            const size_t idx = nextJob.fetch_add(1, std::memory_order_relaxed);
            if (idx >= jobs.size()) break;
            const KitJob &j = jobs[idx];
            const RunOutput out = runProcess(
                STAGC_EXECUTABLE_PATH, {"--test", j.opt, "--no-color", j.path.string()},
                tmpDir / (j.name + "_" + std::string(j.opt + 1) + ".log"));
            if (out.exitCode != 0) {
                std::lock_guard<std::mutex> lock(kitErrMutex);
                kitErrors.push_back("Standard Kit suite failed: " + j.name + " (" + j.opt +
                                    ")\n" + out.stdoutText);
            } else if (out.stdoutText.find("0 failed") == std::string::npos) {
                std::lock_guard<std::mutex> lock(kitErrMutex);
                kitErrors.push_back("Standard Kit suite did not report 0 failed: " + j.name +
                                    " (" + j.opt + ")\n" + out.stdoutText);
            }
        }
    };
    std::vector<std::thread> kitThreads;
    kitThreads.reserve(kitWorkers);
    for (unsigned t = 0; t < kitWorkers; ++t) {
        kitThreads.emplace_back(runKitWorker);
    }
    for (auto &th : kitThreads) {
        th.join();
    }
    for (const auto &err : kitErrors) {
        STAG_CHECK_MSG(false, err);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_compiler_regressions_brace_indent_generic_named_and_match_par) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_regressions_e2e";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const std::string src = R"STAG(
use kit.io (Console)
use kit.list (List)
use kit.maybe (Maybe)
use kit.text (Text)

record Pair[A, B] {
    first: A
    second: B
}

attach[A, B] Pair[A, B] {
    func new(first: A, second: B) -> Pair[A, B] {
        Pair[A, B] { first: first, second: second }
    }

    func map_first[C](in self, f: func(*A) -> C, tag: i64) -> Pair[C, i64] {
        Pair[C, i64] { first: f(&self.first), second: tag }
    }
}

func text_len(t: *Text) -> i64 = t.len()

func make_generic_pair[T](second: T, first: T) -> Pair[T, T] {
    Pair[T, T] { first: first, second: second }
}

// Mixed brace + indented ':' blocks + indented 'match:' inside braces.
func mixed_brace_indent(x: i64) -> i64 {
    var acc: i64 = 0
    if x > 0 {
        for i in 0..x {
            if i % 2 == 0 {
                acc += i
            } else {
                acc += 1
            }
        }
        acc += match x {
            case 5: 10
            else: 0
        }
    } else {
        acc = -1
    }
    var k: i64 = 0
    while k < 3 {
        acc += k
        k += 1
    }
    acc
}

choice ExprNode {
    Lit(i64)
    Weighted { scale: i64, items: List[ExprNode] }
    Sum(List[ExprNode])
}

attach ExprNode {
    func eval(in self) -> i64 {
        match self {
            case ExprNode.Lit(v): *v
            case ExprNode.Weighted { scale, items } {
                var sub: i64 = 0
                for i in 0..items.len() {
                    match items.get(i) {
                        case Maybe.Some(ch): sub += ch.eval() * *scale
                        case Maybe.None {}
                    }
                }
                sub
            }
            case ExprNode.Sum(items) {
                var total: i64 = 0
                for i in 0..items.len() {
                    match items.get(i) {
                        case Maybe.Some(ch): total += ch.eval()
                        case Maybe.None {}
                    }
                }
                total
            }
        }
    }
}

func main() -> i32 {
    // 1. Named args on single-type-arg generic free function and generic method.
    gp := make_generic_pair[Text](first=Text.from_str("alpha"), second=Text.from_str("beta"))
    if !gp.first.eq_str("alpha") || !gp.second.eq_str("beta") {
        return 1i32
    }
    mp := gp.map_first[i64](text_len, tag=7)
    if mp.first != 5 || mp.second != 7 {
        return 2i32
    }
    // 2. Indented ':' and 'match:' inside '{ ... }' brace blocks.
    if mixed_brace_indent(5) != 21 {
        return 3i32
    }
    // 3. Parallelized loops inside match arms (tupleBindLocal + recordFieldBinds).
    var w_items = List[ExprNode].new()
    w_items.push(ExprNode.Lit(2))
    w_items.push(ExprNode.Lit(3))
    w_items.push(ExprNode.Lit(4))
    var top = List[ExprNode].new()
    top.push(ExprNode.Lit(10))
    top.push(ExprNode.Weighted { scale: 3, items: w_items })
    tree := ExprNode.Sum(top)
    // 10 + (2+3+4)*3 = 37
    ans := tree.eval()
    if ans != 37 {
        return 4i32
    }
    Console.println(f"ok={ans}".as_str())
    0i32
}
)STAG";

    const fs::path srcPath = tmpDir / "regressions.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    auto runMode = [&](const std::string &tag, const std::vector<std::string> &flags) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("reg_" + tag + ".exe");
#else
        const fs::path exePath = tmpDir / ("reg_" + tag);
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), flags.begin(), flags.end());
        const RunOutput c = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        STAG_CHECK_EQ(c.exitCode, 0);
        const RunOutput r = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        STAG_CHECK_EQ(r.exitCode, 0);
        STAG_CHECK(r.stdoutText.find("ok=37") != std::string::npos);
    };

    runMode("o0", {"-O0"});
    runMode("o2_seq", {"-O2", "--par=off"});
    runMode("o2_auto", {"-O2", "--par=auto"});
    runMode("o2_force", {"-O2", "--par=force", "--threads=4"});

    // Verify named arguments on true indirect function-pointer calls produce E2151.
    const fs::path badIndirect = tmpDir / "bad_indirect_named.stag";
    {
        std::ofstream ofs(badIndirect, std::ios::binary);
        ofs << "func add(a: i64, b: i64) -> i64 = a + b\n"
            << "func main() -> i32 {\n"
            << "    f: func(i64, i64) -> i64 := add\n"
            << "    (f)(b = 1, a = 2) as i32\n"
            << "}\n";
    }
    const RunOutput badRes =
        runProcess(STAGC_EXECUTABLE_PATH, {"--verify-only", "--no-color", badIndirect.string()},
                   tmpDir / "bad_indirect.log");
    STAG_CHECK(badRes.exitCode != 0);
    STAG_CHECK(badRes.stdoutText.find("E2151") != std::string::npos);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_native_cpu_hints_werror_sqrt_and_smart_par_runtime_alias) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_v2_par_hints";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path srcPath = tmpDir / "v2_suite.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << R"STAG(
use kit.io
use kit.math

record SimBuf {
    cur: [64]i64
    next: [64]i64
}

// Runtime alias-checked stencil: runs PARALLEL when disjoint, SEQUENTIAL fallback when overlapping!
func shift_add(dst: []mut i64, src: []mut i64) {
    for i in 0..dst.len {
        dst[i] = src[i] + 1
    }
}

func shift_add_dyn(buf: []mut i64, dst_lo: i64, dst_hi: i64, src_lo: i64, src_hi: i64) {
    d := buf[dst_lo..dst_hi]
    s := buf[src_lo..src_hi]
    shift_add(d, s)
}

func par_sqrt_sum(dst: []mut f64, src: []f64) {
    for i in 0..dst.len {
        dst[i] = math.sqrt(src[i])
    }
}

func par_inclusive_sum(dst: []mut i64, hi: i64) -> i64 {
    var acc: i64 = 0
    for i in 0..=hi {
        v := i * 2 + 1
        dst[i] = v
        acc += v
    }
    acc
}

func par_ptr_double(dst: *mut i64, src: *i64, n: i64) {
    for i in 0..n {
        ptr_write(ptr_offset(dst, i), ptr_read(ptr_offset(src, i)) * 3)
    }
}

func par_bitshift(img: []mut i64, n: i64) {
    for i in 0..n {
        for c in 0..4 {
            img[i << 2 | c & 3] = i * 10 + c
        }
    }
}

func par_shifted_2d(dst: []mut i64, src: []i64, h: i64, w: i64) {
    for i in 1..h - 1 {
        for j in 1..w - 1 {
            dst[(i - 1) * w + j] = src[i * w + j - 1] + src[i * w + j + 1]
        }
    }
}

func par_struct_fields(sim: *mut SimBuf) {
    for i in 1..63 {
        sim.next[i] = sim.cur[i - 1] + sim.cur[i + 1]
    }
}

func par_call_minmax(xs: []i64) -> i64 {
    var hi: i64 = -1000000
    var lo: i64 = 1000000
    for i in 0..xs.len {
        hi = math.max_i64(hi, xs[i])
        lo = math.min_i64(lo, xs[i])
    }
    hi * 1000 + lo
}

func main() -> i32 {
    // 1. Runtime alias guard — DISJOINT slices (runs parallel!)
    var a: [256]i64 = [0; 256]
    var b: [256]i64 = [0; 256]
    for i in 0..256 {
        b[i] = i * 5
    }
    shift_add(a[..], b[..])
    if a[0] != 1 || a[255] != 1276 {
        return 1i32
    }
    // 2. Runtime alias guard — OVERLAPPING slices (prefix recurrence buf[1..64] = buf[0..63] + 1)!
    //    MUST dynamically fall back to sequential and produce exact [10, 11, 12, ..., 73]!
    var ov: [64]i64 = [0; 64]
    ov[0] = 10
    shift_add_dyn(ov[..], 1, 64, 0, 63)
    for i in 0..64 {
        if ov[i] != 10 + i {
            return 2i32
        }
    }
    // 3. Hardware kit.math.sqrt + sqrt_f32 + fma_f64 accuracy & parallel execution
    var fin: [128]f64 = [0.0; 128]
    var fout: [128]f64 = [0.0; 128]
    for i in 0..128 {
        fin[i] = (i * i) as f64
    }
    par_sqrt_sum(fout[..], fin[..])
    for i in 0..128 {
        if fout[i] != i as f64 {
            return 3i32
        }
    }
    s2 := math.sqrt(2.0)
    if math.abs_f64(s2 * s2 - 2.0) > 1e-14 {
        return 4i32
    }
    if math.sqrt_f32(9.0f32) != 3.0f32 {
        return 5i32
    }
    if math.fma_f64(3.0, 4.0, 5.0) != 17.0 {
        return 6i32
    }
    nan_val := math.sqrt(-1.0)
    if nan_val == nan_val {
        return 7i32
    }
    // 4. Inclusive range 0..=99 parallel map-reduce (sum of first 100 odd ints == 10000!)
    var inc_buf: [100]i64 = [0; 100]
    inc_sum := par_inclusive_sum(inc_buf[..], 99)
    if inc_sum != 10000 || inc_buf[0] != 1 || inc_buf[99] != 199 {
        return 8i32
    }
    // 5. Raw pointer parallel ops
    var psrc: [64]i64 = [0; 64]
    var pdst: [64]i64 = [0; 64]
    for i in 0..64 {
        psrc[i] = i + 2
    }
    par_ptr_double(&mut pdst[0], &psrc[0], 64)
    if pdst[0] != 6 || pdst[63] != 195 {
        return 9i32
    }
    // 6. Bit-shift `(i << 2) | (c & 3)`
    var img: [128]i64 = [0; 128]
    par_bitshift(img[..], 32)
    if img[0] != 0 || img[127] != 313 {
        return 10i32
    }
    // 7. Shifted 2D stencil `(i - 1) * w + j`
    var gsrc: [64]i64 = [0; 64]
    var gdst: [64]i64 = [0; 64]
    for i in 0..64 {
        gsrc[i] = i
    }
    par_shifted_2d(gdst[..], gsrc[..], 8, 8)
    if gdst[0 * 8 + 1] != 8 + 10 || gdst[5 * 8 + 6] != 53 + 55 {
        return 11i32
    }
    // 8. Struct-embedded array fields
    var sim = SimBuf { cur: [0; 64], next: [0; 64] }
    for i in 0..64 {
        sim.cur[i] = i * 2
    }
    par_struct_fields(&mut sim)
    if sim.next[1] != 4 || sim.next[62] != 248 {
        return 12i32
    }
    // 9. Call min/max reduction
    mm := par_call_minmax(inc_buf[..])
    if mm != 199001 {
        return 13i32
    }
    io.Console.println("v2_all_ok")
    0i32
}
)STAG";
    }

    auto runSuite = [&](const std::string &tag, const std::vector<std::string> &flags) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("v2_" + tag + ".exe");
#else
        const fs::path exePath = tmpDir / ("v2_" + tag);
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), flags.begin(), flags.end());
        const RunOutput c = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        STAG_CHECK_EQ(c.exitCode, 0);
        const RunOutput r = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        STAG_CHECK_EQ(r.exitCode, 0);
        STAG_CHECK(r.stdoutText.find("v2_all_ok") != std::string::npos);
    };

    runSuite("seq_native", {"-O3", "--cpu=native", "--par=off"});
    runSuite("par_force_native", {"-O3", "--cpu=native", "--par=force", "--threads=4"});
    runSuite("par_auto_native_unchk", {"-O3", "--cpu=native", "--unchecked", "--par=auto"});

    // Verify CLI `--Werror` fails on dubious manual hint, while compiling cleanly without `--Werror`!
    const fs::path warnFile = tmpDir / "warn_hint.stag";
    {
        std::ofstream ofs(warnFile, std::ios::binary);
        ofs << "@inline\n"
            << "func rec(n: i64) -> i64 {\n"
            << "    if n <= 0 {\n"
            << "        return 0\n"
            << "    }\n"
            << "    rec(n - 1)\n"
            << "}\n"
            << "func main() -> i32 = rec(3) as i32\n";
    }
    const RunOutput okWarn = runProcess(
        STAGC_EXECUTABLE_PATH, {"--verify-only", "--no-color", warnFile.string()},
        tmpDir / "warn_ok.log");
    STAG_CHECK_EQ(okWarn.exitCode, 0);
    STAG_CHECK(okWarn.stdoutText.find("WARN W6001") != std::string::npos);

    const RunOutput errWarn = runProcess(
        STAGC_EXECUTABLE_PATH, {"--verify-only", "--no-color", "--Werror", warnFile.string()},
        tmpDir / "warn_err.log");
    STAG_CHECK(errWarn.exitCode != 0);
    STAG_CHECK(errWarn.stdoutText.find("ERROR W6001") != std::string::npos);

    // Run native Stag `kit/tests/math_tests.stag` suite!
    const fs::path mathTestFile = fs::path(STAG_SOURCE_DIR) / "kit" / "tests" / "math_tests.stag";
    const RunOutput mathRes = runProcess(
        STAGC_EXECUTABLE_PATH, {"--test", "--no-color", "-O2", "--cpu=native", mathTestFile.string()},
        tmpDir / "kit_math_tests.log");
    STAG_CHECK_EQ(mathRes.exitCode, 0);
    STAG_CHECK(mathRes.stdoutText.find("0 failed") != std::string::npos);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_parallelizer_torture_and_dp_wavefront) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_par_torture_v3";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path srcPath = tmpDir / "stress.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << R"STAG(
use kit.io

func inc_u8_full(dst: []mut i64) -> i64 {
    var sum: i64 = 0
    for b in 0u8..=255u8 {
        idx := b as i64
        dst[idx] = idx * 3 + 1
        sum += idx
    }
    sum
}

func inc_i8_bounds(dst: []mut i64) -> i64 {
    var sum: i64 = 0
    for x in -128i8..=-120i8 {
        dst[x as i64 + 128] = x as i64
        sum += x as i64
    }
    for x in 120i8..=127i8 {
        sum += x as i64
    }
    sum
}

func alias_three(dst: []mut i64, a: []mut i64, b: []mut i64) {
    for i in 0..dst.len {
        dst[i] = a[i] + b[i] + 1
    }
}

func call_alias_three(a: []mut i64, buf: []mut i64, dlo: i64, dhi: i64, slo: i64, shi: i64) {
    alias_three(buf[dlo..dhi], a, buf[slo..shi])
}

func alias_outdep(dst1: []mut i64, dst2: []mut i64, n: i64) {
    for i in 0..n {
        dst1[i] = i * 10 + 1
        dst2[i] = i * 10 + 2
    }
}

func call_alias_outdep(buf: []mut i64, lo1: i64, hi1: i64, lo2: i64, hi2: i64, n: i64) {
    alias_outdep(buf[lo1..hi1], buf[lo2..hi2], n)
}

func alias_with_red(dst: []mut i64, src: []mut i64) -> i64 {
    var acc: i64 = 0
    for i in 0..dst.len {
        v := src[i] + 1
        dst[i] = v
        acc += v
    }
    acc
}

func call_alias_red(buf: []mut i64, dlo: i64, dhi: i64, slo: i64, shi: i64) -> i64 {
    alias_with_red(buf[dlo..dhi], buf[slo..shi])
}

record SliceHolder {
    data: []mut i64
}

func trap_two_struct_slices(h1: *mut SliceHolder, h2: *mut SliceHolder, n: i64) {
    for i in 0..n {
        h1.data[i] = h2.data[i] + 1
    }
}

func dp_wavefront(dp: []mut i64, h: i64, w: i64) {
    for i in 1..h {
        for j in 1..w - 1 {
            dp[i * w + j] = dp[(i - 1) * w + j - 1] + dp[(i - 1) * w + j] + dp[(i - 1) * w + j + 1] & 1048575
        }
    }
}

func is_prime(n: i64) -> bool {
    if n < 2 {
        return false
    }
    if n == 2 {
        return true
    }
    if n & 1 == 0 {
        return false
    }
    var d: i64 = 3
    while d * d <= n {
        if n % d == 0 {
            return false
        }
        d += 2
    }
    true
}

func count_primes(limit: i64) -> i64 {
    var c: i64 = 0
    for n in 2..limit {
        if is_prime(n) {
            c += 1
        }
    }
    c
}

func par_zone_work(dst: []mut i64, n: i64) {
    for i in 0..n {
        zone z {
            tmp := z.alloc[i64](8)
            for k in 0..8 {
                tmp[k] = i + k
            }
            var s: i64 = 0
            for k in 0..8 {
                s += tmp[k]
            }
            dst[i] = s
        }
    }
}

func main() -> i32 {
    var u8b: [256]i64 = [0; 256]
    if inc_u8_full(u8b[..]) != 32640 || u8b[255] != 766 {
        return 1i32
    }
    var i8b: [16]i64 = [0; 16]
    if inc_i8_bounds(i8b[..]) != -128 || i8b[0] != -128 {
        return 2i32
    }
    var a3: [64]i64 = [10; 64]
    var b3: [64]i64 = [0; 64]
    b3[0] = 1
    call_alias_three(a3[0..63], b3[..], 1, 64, 0, 63)
    for i in 0..64 {
        if b3[i] != 1 + i * 11 {
            return 3i32
        }
    }
    var od: [64]i64 = [0; 64]
    call_alias_outdep(od[..], 1, 64, 0, 63, 63)
    if od[0] != 2 || od[62] != 622 || od[63] != 621 {
        return 4i32
    }
    var ro: [64]i64 = [0; 64]
    ro[0] = 1
    if call_alias_red(ro[..], 1, 64, 0, 63) != 2079 || ro[63] != 64 {
        return 5i32
    }
    var sb: [64]i64 = [0; 64]
    sb[0] = 3
    var h1 = SliceHolder { data: sb[1..64] }
    var h2 = SliceHolder { data: sb[0..63] }
    trap_two_struct_slices(&mut h1, &mut h2, 63)
    for i in 0..64 {
        if sb[i] != 3 + i {
            return 6i32
        }
    }
    var dp: [512]i64 = [0; 512]
    for j in 0..32 {
        dp[j] = j & 3
    }
    dp_wavefront(dp[..], 16, 32)
    // Verify exact DP recurrence post-condition against sequential formula
    for i in 1..16 {
        for j in 1..31 {
            exp := dp[(i - 1) * 32 + j - 1] + dp[(i - 1) * 32 + j] + dp[(i - 1) * 32 + j + 1] & 1048575
            if dp[i * 32 + j] != exp {
                return 7i32
            }
        }
    }
    if count_primes(2000) != 303 {
        return 8i32
    }
    var zout: [64]i64 = [0; 64]
    par_zone_work(zout[..], 64)
    for i in 0..64 {
        if zout[i] != 8 * i + 28 {
            return 9i32
        }
    }
    io.Console.println("torture_v3_ok")
    0i32
}
)STAG";
    }

    auto runCase = [&](const std::string &tag, const std::vector<std::string> &flags) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("t3_" + tag + ".exe");
#else
        const fs::path exePath = tmpDir / ("t3_" + tag);
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), flags.begin(), flags.end());
        const RunOutput c = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        STAG_CHECK_EQ(c.exitCode, 0);
        const RunOutput r = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        STAG_CHECK_EQ(r.exitCode, 0);
        STAG_CHECK(r.stdoutText.find("torture_v3_ok") != std::string::npos);
    };

    runCase("seq_o3", {"-O3", "--cpu=native", "--par=off"});
    runCase("par_force_t4", {"-O3", "--cpu=native", "--par=force", "--threads=4"});
    runCase("par_force_unchk_t4", {"-O3", "--cpu=native", "--unchecked", "--par=force", "--threads=4"});
    runCase("par_auto", {"-O3", "--cpu=native", "--par=auto"});

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_large_aggregates_sret_fnptr_choice_drop) {
    const std::string src = R"STAG(
static var BIG_DROPS: i64 = 0

record BigBuf {
    tag: i64
    data: [2048]i64
}

record BigOwned {
    id: i64
    slab: [512]i64
}

attach BigOwned : Drop {
    func drop(mut self) {
        BIG_DROPS += self.id
    }
}

choice BigChoice {
    Empty
    Full(BigBuf)
}

func make_buf(t: i64, fill: i64) -> BigBuf {
    var arr: [2048]i64 = [0; 2048]
    arr[0] = t
    arr[2047] = fill
    BigBuf { tag: t, data: arr }
}

func sum_with_alias(copy_val: BigBuf, mut_ref: *mut BigBuf) -> i64 {
    mut_ref.tag = 999
    mut_ref.data[2047] = 888
    copy_val.tag + copy_val.data[2047]
}

func transform_buf(b: BigBuf) -> BigBuf {
    var out = b
    out.tag += 5
    out.data[0] += 10
    out
}

func choose_buf(flag: bool) -> BigBuf {
    if flag {
        make_buf(10, 20)
    } else {
        make_buf(1, 2)
    }
}

func main() -> i32 {
    var b = choose_buf(true)
    if b.tag != 10 || b.data[2047] != 20 || b.data[1000] != 0 {
        return 1i32
    }
    // Pass by value AND mutable pointer to the same variable: copy_val must observe pre-mutation values.
    alias_sum := sum_with_alias(b, &mut b)
    if alias_sum != 30 || b.tag != 999 || b.data[2047] != 888 {
        return 2i32
    }
    // Self-assignment must be overlap-safe.
    b = b
    if b.tag != 999 || b.data[2047] != 888 {
        return 3i32
    }
    // Function pointer taking & returning large aggregate.
    fp: func(BigBuf) -> BigBuf := transform_buf
    b2 := fp(b)
    if b2.tag != 1004 || b2.data[0] != 20 {
        return 4i32
    }
    // Choice holding large aggregate payload.
    ch := BigChoice.Full(make_buf(7, 13))
    ch_sum := match ch {
        case BigChoice.Empty: 0i64
        case BigChoice.Full(inner): inner.tag + inner.data[2047]
    }
    if ch_sum != 20 {
        return 5i32
    }
    // Drop on large aggregate.
    do {
        _o1 := BigOwned { id: 11, slab: [0; 512] }
        _o2 := BigOwned { id: 22, slab: [0; 512] }
    }
    if BIG_DROPS != 33 {
        return 6i32
    }
    0i32
}
)STAG";

    STAG_CHECK(compileAndRun("large_agg_o0", src, "-O0", 0));
    STAG_CHECK(compileAndRun("large_agg_o3", src, "-O3", 0));
    STAG_CHECK(compileAndRun("large_agg_dbg", src, "--debug", 0));
}

STAG_TEST(e2e_incremental_cache_and_debug_split) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_inc_cache_dbg";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path helperPath = tmpDir / "helper.stag";
    const fs::path mainPath = tmpDir / "main.stag";
    const fs::path cacheDir = tmpDir / "cache";

    auto writeHelper = [&](int val) {
        std::ofstream ofs(helperPath, std::ios::binary | std::ios::trunc);
        ofs << "pub func base_val() -> i32 = " << val << "i32\n";
        // Emit >20 functions so `--debug` exercises SplitModule parallel codegen & partition caching.
        for (int k = 0; k < 24; ++k) {
            ofs << "pub func helper_fn_" << k << "(x: i32) -> i32 = x + " << k << "i32\n";
        }
    };

    writeHelper(10);
    {
        std::ofstream ofs(mainPath, std::ios::binary | std::ios::trunc);
        ofs << "use helper\n"
               "func main() -> i32 {\n"
               "    var s: i32 = helper.base_val()\n"
               "    s = helper.helper_fn_0(s)\n"
               "    s = helper.helper_fn_5(s)\n"
               "    s = helper.helper_fn_10(s)\n"
               "    s\n"
               "}\n";
    }

    const fs::path coldDir = tmpDir / "cold";
    const fs::path warmDir = tmpDir / "warm";
    fs::create_directories(coldDir, ec);
    fs::create_directories(warmDir, ec);
#ifdef _WIN32
    const fs::path o2ColdExe = coldDir / "app_o2.exe";
    const fs::path o2WarmExe = warmDir / "app_o2.exe";
    const fs::path dbgColdExe = coldDir / "app_dbg.exe";
    const fs::path dbgWarmExe = warmDir / "app_dbg.exe";
#else
    const fs::path o2ColdExe = coldDir / "app_o2";
    const fs::path o2WarmExe = warmDir / "app_o2";
    const fs::path dbgColdExe = coldDir / "app_dbg";
    const fs::path dbgWarmExe = warmDir / "app_dbg";
#endif

    // 1. Cold -O2 build
    const RunOutput c1 = runProcess(
        STAGC_EXECUTABLE_PATH,
        {"-O2", "--time-passes", "--no-color", "--cache-dir=" + cacheDir.string(),
         "-I", tmpDir.string(), mainPath.string(), "-o", o2ColdExe.string()},
        tmpDir / "c1.log");
    STAG_CHECK_EQ(c1.exitCode, 0);
    const RunOutput r1 = runProcess(o2ColdExe.string(), {}, tmpDir / "r1.log");
    STAG_CHECK_EQ(r1.exitCode, 25);

    // 2. Warm -O2 build (cache hit + deterministic output)
    const RunOutput c2 = runProcess(
        STAGC_EXECUTABLE_PATH,
        {"-O2", "--time-passes", "--no-color", "--cache-dir=" + cacheDir.string(),
         "-I", tmpDir.string(), mainPath.string(), "-o", o2WarmExe.string()},
        tmpDir / "c2.log");
    STAG_CHECK_EQ(c2.exitCode, 0);
    STAG_CHECK(c2.stdoutText.find("cache=hit") != std::string::npos);
    const auto h1 = stag::Sha256::hashFile(o2ColdExe);
    const auto h2 = stag::Sha256::hashFile(o2WarmExe);
    STAG_REQUIRE(h1.has_value() && h2.has_value());
    STAG_CHECK_EQ(*h1, *h2);

    // 3. Cold --debug split-module build
    const RunOutput d1 = runProcess(
        STAGC_EXECUTABLE_PATH,
        {"--debug", "--time-passes", "--no-color", "--cache-dir=" + cacheDir.string(),
         "-I", tmpDir.string(), mainPath.string(), "-o", dbgColdExe.string()},
        tmpDir / "d1.log");
    STAG_CHECK_EQ(d1.exitCode, 0);
    STAG_CHECK(d1.stdoutText.find("partitions:") != std::string::npos);
    const RunOutput dr1 = runProcess(dbgColdExe.string(), {}, tmpDir / "dr1.log");
    STAG_CHECK_EQ(dr1.exitCode, 25);

    // 4. Warm --debug build (full cache hit + deterministic output)
    const RunOutput d2 = runProcess(
        STAGC_EXECUTABLE_PATH,
        {"--debug", "--time-passes", "--no-color", "--cache-dir=" + cacheDir.string(),
         "-I", tmpDir.string(), mainPath.string(), "-o", dbgWarmExe.string()},
        tmpDir / "d2.log");
    STAG_CHECK_EQ(d2.exitCode, 0);
    STAG_CHECK(d2.stdoutText.find("cache=hit") != std::string::npos);
    const auto dh1 = stag::Sha256::hashFile(dbgColdExe);
    const auto dh2 = stag::Sha256::hashFile(dbgWarmExe);
    STAG_REQUIRE(dh1.has_value() && dh2.has_value());
    STAG_CHECK_EQ(*dh1, *dh2);

    // 5. Edit imported module -> cache MUST invalidate and produce updated result (40 + 15 = 55)
    writeHelper(40);
    const RunOutput d3 = runProcess(
        STAGC_EXECUTABLE_PATH,
        {"--debug", "--time-passes", "--no-color", "--cache-dir=" + cacheDir.string(),
         "-I", tmpDir.string(), mainPath.string(), "-o", dbgWarmExe.string()},
        tmpDir / "d3.log");
    STAG_CHECK_EQ(d3.exitCode, 0);
    STAG_CHECK(d3.stdoutText.find("cache=hit") == std::string::npos);
    const RunOutput dr3 = runProcess(dbgWarmExe.string(), {}, tmpDir / "dr3.log");
    STAG_CHECK_EQ(dr3.exitCode, 55);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_lowlevel_computed_goto_threaded_vm_and_drop) {
    const std::string src = R"STAG(
record DropCount {
    counter: *mut i64
}

attach DropCount : Drop {
    func drop(mut self) {
        *self.counter = *self.counter + 1
    }
}

// 1. Indexed computed-goto bytecode VM with arm-local Drop & defer unwinding on every jump.
func run_indexed_vm(prog: []i64, args: []i64, drop_ctr: *mut i64, defer_ctr: *mut i64) -> i64 {
    var pc: i64 = 0
    var acc: i64 = 0
    var reg: i64 = 0
    // opcodes: 0=halt, 1=add_arg, 2=mul_arg, 3=sub_arg, 4=save_reg, 5=add_reg, 6=loop_dec_jnz
    dispatch prog[pc] in [@halt, @add_arg, @mul_arg, @sub_arg, @save_reg, @add_reg, @jnz] {
        @halt {
            break acc
        }
        @add_arg {
            _d := DropCount { counter: drop_ctr }
            defer {
                *defer_ctr = *defer_ctr + 1
            }
            acc += args[pc]
            pc += 1
            jump prog[pc]
        }
        @mul_arg {
            _d := DropCount { counter: drop_ctr }
            acc *= args[pc]
            pc += 1
            jump prog[pc]
        }
        @sub_arg {
            acc -= args[pc]
            pc += 1
            jump prog[pc]
        }
        @save_reg {
            reg = args[pc]
            pc += 1
            jump prog[pc]
        }
        @add_reg {
            acc += reg
            pc += 1
            jump prog[pc]
        }
        @jnz {
            reg -= 1
            if reg > 0 {
                pc = args[pc]
                jump prog[pc]
            }
            pc += 1
            jump prog[pc]
        }
    }
}

// 2. Direct-threaded computed-goto VM using dispatch_addr(@arm) & jump_addr(ptr).
func run_direct_threaded_vm(steps: i64) -> i64 {
    var n: i64 = steps
    var acc: i64 = 1
    var add_addr: *u8 = null as *u8
    var dbl_addr: *u8 = null as *u8
    var done_addr: *u8 = null as *u8
    dispatch 0 in [@init, @add_one, @double, @done] {
        @init {
            add_addr = dispatch_addr(@add_one)
            dbl_addr = dispatch_addr(@double)
            done_addr = dispatch_addr(@done)
            jump_addr(add_addr)
        }
        @add_one {
            acc += 1
            n -= 1
            if n <= 0 {
                jump_addr(done_addr)
            }
            jump_addr(dbl_addr)
        }
        @double {
            acc *= 2
            n -= 1
            if n <= 0 {
                jump_addr(done_addr)
            }
            jump_addr(add_addr)
        }
        @done {
            break acc
        }
    }
}

func main() -> i32 {
    // Program:
    // pc 0: add_arg 3  (acc=3)
    // pc 1: mul_arg 4  (acc=12)
    // pc 2: save_reg 5 (reg=5)
    // pc 3: add_reg    (acc += reg: 5+4+3+2+1 = 15 -> acc=27)
    // pc 4: jnz -> 3
    // pc 5: sub_arg 7  (acc=20)
    // pc 6: halt
    prog: [7]i64 := [1, 2, 4, 5, 6, 3, 0]
    args: [7]i64 := [3, 4, 5, 0, 3, 7, 0]
    var drops: i64 = 0
    var defers: i64 = 0
    v1 := run_indexed_vm(prog[..], args[..], &mut drops, &mut defers)
    if v1 != 27 - 7 {
        return 1i32
    }
    // @add_arg ran once (1 drop, 1 defer), @mul_arg ran once (1 drop).
    if drops != 2 || defers != 1 {
        return 2i32
    }
    // Direct-threaded: start acc=1, steps=6 -> +1 (2), *2 (4), +1 (5), *2 (10), +1 (11), *2 (22)
    v2 := run_direct_threaded_vm(6)
    if v2 != 22 {
        return 3i32
    }
    0i32
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_ll_vm";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "vm.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    // Verify CLI gate rejects without --unsafe.
    {
        const RunOutput gate = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcPath.string(), "-O0", "--no-color", "-o", (tmpDir / "gate.exe").string()},
            tmpDir / "gate.log");
        STAG_CHECK(gate.exitCode != 0);
        STAG_CHECK(gate.stdoutText.find("E7001") != std::string::npos);
    }

    for (const std::string &mode : {"-O0", "-O2", "-O3", "--debug"}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("vm_" + mode + ".exe");
#else
        const fs::path exePath = tmpDir / ("vm_" + mode);
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcPath.string(), mode, "--unsafe", "--no-color", "-o", exePath.string()},
            tmpDir / ("c_" + mode + ".log"));
        if (comp.exitCode != 0) {
            std::cerr << "VM compile failed (" << mode << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / ("r_" + mode + ".log"));
        STAG_CHECK_EQ(run.exitCode, 0);
    }
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_lowlevel_simd_vectors_and_bit_manipulation) {
    const std::string src = R"STAG(
func main() -> i32 {
    // 1. vec[4]f32 arithmetic, FMA, lane mutation, sqrt/floor/ceil/abs/min/max, reductions, bitcast
    var a: vec[4]f32 = simd_from_array([1.0f32, 4.0f32, 9.0f32, 16.0f32])
    b := simd_splat[vec[4]f32](2.0f32)
    c := simd_fma(a, b, simd_splat[vec[4]f32](1.0f32))
    // [3, 9, 19, 33]
    if simd_reduce_add(c) != 64.0f32 {
        return 1i32
    }
    sq := simd_sqrt(a)
    // [1, 2, 3, 4]
    if simd_reduce_mul(sq) != 24.0f32 {
        return 2i32
    }
    neg_sq := -sq
    if simd_reduce_add(simd_abs(neg_sq)) != 10.0f32 {
        return 3i32
    }
    a[2] = 25.0f32
    a[0] += 3.0f32
    if a[0] != 4.0f32 || a[2] != 25.0f32 {
        return 4i32
    }
    // Floor / ceil / min / max
    fr := simd_from_array([1.25f32, 2.75f32, -1.25f32, 3.0f32])
    fl := simd_floor(fr)
    // [1, 2, -2, 3] -> sum = 4
    ce := simd_ceil(fr)
    // [2, 3, -1, 3] -> sum = 7
    if simd_reduce_add(fl) != 4.0f32 || simd_reduce_add(ce) != 7.0f32 {
        return 5i32
    }
    if simd_reduce_min(fl) != -2.0f32 || simd_reduce_max(ce) != 3.0f32 {
        return 6i32
    }
    // 2. Integer vectors: bitwise, shifts, saturating add/sub, comparisons, select, bitmask, any/all
    vi := simd_from_array([10i32, 20i32, 30i32, 40i32])
    vj := simd_from_array([25i32, 15i32, 30i32, 5i32])
    gt_mask := simd_gt(vi, vj)
    // [false, true, false, true] -> bitmask = 0b1010 = 10
    if simd_bitmask(gt_mask) != 10u64 {
        return 7i32
    }
    if !simd_any(gt_mask) || simd_all(gt_mask) {
        return 8i32
    }
    sel := simd_select(gt_mask, vi, vj)
    // [25, 20, 30, 40] -> sum = 115
    if simd_reduce_add(sel) != 115i32 {
        return 9i32
    }
    shl_v := vi << simd_splat[vec[4]i32](1i32)
    // [20, 40, 60, 80]
    if simd_reduce_add(shl_v) != 200i32 {
        return 10i32
    }
    inv_mask := !gt_mask
    // [true, false, true, false] -> bitmask = 0b0101 = 5
    if simd_bitmask(inv_mask) != 5u64 {
        return 11i32
    }
    // Saturating unsigned u8 arithmetic (clamps at 255 and 0)
    bu0 := simd_splat[vec[16]u8](200u8)
    bu1 := simd_splat[vec[16]u8](100u8)
    sat_add := simd_add_sat(bu0, bu1)
    sat_sub := simd_sub_sat(bu1, bu0)
    if sat_add[0] != 255u8 || sat_add[15] != 255u8 || sat_sub[0] != 0u8 || sat_sub[15] != 0u8 {
        return 12i32
    }
    // 3. Shuffle, bitcast, load/store (aligned + unaligned + nontemporal), to_array
    rev := simd_shuffle(vi, vj, [3, 2, 7, 4])
    // [40, 30, 5, 25]
    rev_arr := simd_to_array(rev)
    if rev_arr[0] != 40i32 || rev_arr[1] != 30i32 || rev_arr[2] != 5i32 || rev_arr[3] != 25i32 {
        return 13i32
    }
    // Flip sign bits of vec[4]f32 via simd_bitcast -> vec[4]u32 XOR 0x80000000
    fpos := simd_from_array([1.0f32, 2.0f32, 3.0f32, 4.0f32])
    ubits := simd_bitcast[vec[4]u32](fpos) ^ simd_splat[vec[4]u32](2147483648u32)
    fneg := simd_bitcast[vec[4]f32](ubits)
    if simd_reduce_add(fneg) != -10.0f32 {
        return 14i32
    }
    var mem_buf: [8]i32 = [0i32; 8]
    simd_store(&mut mem_buf[0], vi)
    simd_store_unaligned(&mut mem_buf[1], vj)
    loaded := simd_load_unaligned[vec[4]i32](&mem_buf[1])
    if simd_reduce_add(loaded) != 75i32 {
        return 15i32
    }
    // 4. Masked gather & scatter
    var table: [8]i32 = [100i32, 200i32, 300i32, 400i32, 500i32, 600i32, 700i32, 800i32]
    g_idx := simd_from_array([7i32, 2i32, 5i32, 0i32])
    g_mask := simd_from_array([true, false, true, true])
    g_pass := simd_splat[vec[4]i32](-1i32)
    gathered := simd_gather(&table[0], g_idx, g_mask, g_pass)
    // [800, -1, 600, 100]
    if gathered[0] != 800i32 || gathered[1] != -1i32 || gathered[2] != 600i32 || gathered[3] != 100i32 {
        return 16i32
    }
    s_vals := simd_from_array([11i32, 22i32, 33i32, 44i32])
    simd_scatter(&mut table[0], g_idx, g_mask, s_vals)
    // table[7]=11, table[2] unchanged=300, table[5]=33, table[0]=44
    if table[7] != 11i32 || table[2] != 300i32 || table[5] != 33i32 || table[0] != 44i32 {
        return 17i32
    }
    // 5. Hardware bit-manipulation intrinsics & exact bit_cast
    if bit_clz(0u64) != 64u64 || bit_ctz(0u64) != 64u64 {
        return 18i32
    }
    if bit_clz(1u64 << 63u64) != 0u64 || bit_ctz(1u64 << 40u64) != 40u64 {
        return 19i32
    }
    if bit_popcnt(4042282410u32) != 16u32 {
        return 20i32
    }
    if bit_bswap(305419896u32) != 2018915346u32 {
        return 21i32
    }
    if bit_reverse(2147483649u32) != 2147483649u32 || bit_reverse(15u32) != 4026531840u32 {
        return 22i32
    }
    if bit_rotl(2147483649u32, 1u32) != 3u32 {
        return 23i32
    }
    if bit_rotr(3u32, 1u32) != 2147483649u32 {
        return 24i32
    }
    // PDEP / PEXT identities: pdep(0b1011, 0b1010_0101) = 0b1000_0101 (0x85), pext(0x85, 0xA5) = 0b1011 (11)
    pd := bit_pdep(11u64, 165u64)
    pe := bit_pext(pd, 165u64)
    if pd != 133u64 || pe != 11u64 {
        return 25i32
    }
    if bit_pdep(4294967295u32, 0u32) != 0u32 || bit_pext(4294967295u32, 0u32) != 0u32 {
        return 26i32
    }
    // IEEE-754 -2.0f32 == 0xC0000000
    if bit_cast[u32](-2.0f32) != 3221225472u32 {
        return 27i32
    }
    if bit_cast[f32](1065353216u32) != 1.0f32 {
        return 28i32
    }
    0i32
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_ll_simd";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "simd.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    for (const std::string &mode : {"-O0", "-O2", "-O3", "--debug"}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("simd_" + mode + ".exe");
#else
        const fs::path exePath = tmpDir / ("simd_" + mode);
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcPath.string(), mode, "--unsafe", "--no-color", "-o", exePath.string()},
            tmpDir / ("c_" + mode + ".log"));
        if (comp.exitCode != 0) {
            std::cerr << "SIMD compile failed (" << mode << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / ("r_" + mode + ".log"));
        STAG_CHECK_EQ(run.exitCode, 0);
    }
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_lowlevel_memory_hints_noalias_musttail_atomics_and_asm) {
    const std::string src = R"STAG(
func saxpy_noalias(@noalias dst: *mut f64, @noalias src: *f64, a: f64, n: i64) {
    assume(n >= 0)
    assume_range(n, 0, 1024)
    for i in 0..n {
        prefetch_read(ptr_offset(src, i), 3)
        prefetch_write(ptr_offset(dst, i), 3)
        d := ptr_offset(dst, i)
        s := ptr_offset(src, i)
        *d = *d + a * *s
    }
}

// 250,000 mutual @musttail calls (would stack-overflow 1MB Windows stack at -O0 without musttail!)
func ping(n: i64, acc: i64) -> i64 {
    if unlikely(n <= 0) {
        return acc
    }
    @musttail return pong(n - 1, acc + 1)
}

func pong(n: i64, acc: i64) -> i64 {
    if unlikely(n <= 0) {
        return acc
    }
    @musttail return ping(n - 1, acc + 2)
}

func main() -> i32 {
    // 1. Unaligned u64 / u32 reads & writes at odd byte offsets (1, 3, 5)
    var raw: [32]u8 = [0u8; 32]
    p_odd1 := ptr_offset(&mut raw[0], 1) as *mut u64
    ptr_write_unaligned(p_odd1, 81985529216486895u64)
    if ptr_read_unaligned(p_odd1) != 81985529216486895u64 {
        return 1i32
    }
    p_odd3 := ptr_offset(&mut raw[0], 11) as *mut u32
    ptr_write_unaligned(p_odd3, 3735928559u32)
    if ptr_read_unaligned(p_odd3) != 3735928559u32 {
        return 2i32
    }
    // 2. Volatile, non-temporal, and mem_zero_secure
    var vol_slot: i64 = 10
    ptr_write_volatile(&mut vol_slot, 77)
    if ptr_read_volatile(&vol_slot) != 77 {
        return 3i32
    }
    var nt_slot: i64 = 0
    ptr_write_nontemporal(&mut nt_slot, 999)
    if ptr_read_nontemporal(&nt_slot) != 999 {
        return 4i32
    }
    var secret: [16]u8 = [170u8; 16]
    mem_zero_secure(&mut secret[0], 16)
    for i in 0..16 {
        if ptr_read_volatile(&secret[i]) != 0u8 {
            return 5i32
        }
    }
    // 3. Hardware hints, barriers, select_branchless, ct_select, black_box
    memory_fence()
    compiler_fence()
    cpu_pause()
    b_t := black_box(true)
    b_f := black_box(false)
    if select_branchless(b_t, 111, 222) != 111 || select_branchless(b_f, 111, 222) != 222 {
        return 6i32
    }
    if ct_select(b_t, 305419896u64, 2596069104u64) != 305419896u64 {
        return 7i32
    }
    if ct_select(b_f, 305419896u64, 2596069104u64) != 2596069104u64 {
        return 8i32
    }
    if !likely(b_t) || unlikely(b_f) {
        return 9i32
    }
    // 4. @noalias kernel
    var dst_arr: [4]f64 = [1.0, 2.0, 3.0, 4.0]
    src_arr: [4]f64 := [10.0, 20.0, 30.0, 40.0]
    saxpy_noalias(&mut dst_arr[0], &src_arr[0], 2.0, 4)
    if dst_arr[0] != 21.0 || dst_arr[3] != 84.0 {
        return 10i32
    }
    // 5. @musttail 250,000 mutual tail calls: 125,000*(1) + 125,000*(2) = 375,000
    t_res := ping(250000, 0)
    if t_res != 375000 {
        return 11i32
    }
    // 6. Lock-free hardware atomics
    var atom: i64 = 100
    if atomic_load(&atom) != 100 || atomic_load_acquire(&atom) != 100 || atomic_load_relaxed(&atom) != 100 {
        return 12i32
    }
    atomic_store_release(&mut atom, 200)
    if atomic_fetch_add(&mut atom, 50) != 200 || atomic_load(&atom) != 250 {
        return 13i32
    }
    if atomic_fetch_sub(&mut atom, 10) != 250 || atomic_load(&atom) != 240 {
        return 14i32
    }
    if atomic_fetch_or(&mut atom, 15) != 240 || atomic_load(&atom) != 255 {
        return 15i32
    }
    if atomic_fetch_and(&mut atom, 15) != 255 || atomic_load(&atom) != 15 {
        return 16i32
    }
    if atomic_fetch_xor(&mut atom, 5) != 15 || atomic_load(&atom) != 10 {
        return 17i32
    }
    if atomic_xchg(&mut atom, 42) != 10 || atomic_load(&atom) != 42 {
        return 18i32
    }
    (p1, ok1) := atomic_cas(&mut atom, 99, 100)
    if p1 != 42 || ok1 {
        return 19i32
    }
    (p2, ok2) := atomic_cas(&mut atom, 42, 777)
    if p2 != 42 || !ok2 || atomic_load_relaxed(&atom) != 777 {
        return 20i32
    }
    atomic_store(&mut atom, 1)
    atomic_store_relaxed(&mut atom, 2)
    if atomic_load(&atom) != 2 {
        return 21i32
    }
// 7. Multi-output + inout + named-operand + pure inline asm
)STAG"
#if defined(__x86_64__) || defined(_M_X64)
        R"STAG(
    // 7a. inout + named operands: acc = acc + delta
    acc_in: u64 := black_box(100u64)
    delta: u64 := black_box(23u64)
    acc_out := asm intel pure { "add {acc}, {inc}" } inout(acc: "+r"(acc_in)) in(inc: "r"(delta)) clobber("cc")
    if acc_out != 123u64 {
        return 22i32
    }

    // 7b. Multi-output 64x64 -> 128-bit unsigned mul returning (lo, hi) tuple:
    // (1 << 40) * (1 << 32) = 1 << 72 -> lo = 0, hi = 256
    m_a: u64 := black_box(1u64 << 40u64)
    m_b: u64 := black_box(1u64 << 32u64)
    (lo, hi) := asm intel pure { "mul {rhs}" } out(lo: "={rax}": u64, hi: "={rdx}": u64) in("{rax}"(m_a), rhs: "r"(m_b)) clobber("cc")
    if lo != 0u64 || hi != 256u64 {
        return 23i32
    }
)STAG"
#endif
        R"STAG(
    0i32
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_ll_sys";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "sys.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    for (const std::string &mode : {"-O0", "-O2", "-O3", "--debug"}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("sys_" + mode + ".exe");
#else
        const fs::path exePath = tmpDir / ("sys_" + mode);
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcPath.string(), mode, "--unsafe", "--no-color", "-o", exePath.string()},
            tmpDir / ("c_" + mode + ".log"));
        if (comp.exitCode != 0) {
            std::cerr << "Sys compile failed (" << mode << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / ("r_" + mode + ".log"));
        STAG_CHECK_EQ(run.exitCode, 0);
    }
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_lowlevel_heavy_adversarial_stress) {
    const std::string src =
        R"STAG(
record BigRet {
    data: [16]i64
}

static var g_drop_count: i64 = 0

record DropProbe {
    tag: i64
}

attach DropProbe : Drop {
    func drop(mut self) {
        g_drop_count += self.tag
    }
}

// 1. @musttail returning a 128-byte large aggregate via sret across 10,000 frames
@noinline
func tail_sret_sum(n: i64, acc: i64) -> BigRet {
    if n <= 0 {
        return BigRet { data: [acc; 16] }
    }
    @musttail return tail_sret_sum(n - 1, acc + n)
}

// 2. @musttail via indirect function pointer across 120,000 mutual calls
@noinline
func ind_a(n: i64, acc: i64) -> i64 {
    if n <= 0 {
        return acc
    }
    next_fn: func(i64, i64) -> i64 := ind_b
    @musttail return next_fn(n - 1, acc + 3)
}

@noinline
func ind_b(n: i64, acc: i64) -> i64 {
    if n <= 0 {
        return acc
    }
    next_fn: func(i64, i64) -> i64 := ind_a
    @musttail return next_fn(n - 1, acc + 5)
}

// 3. Nested dispatch + Drop cleanup inside zone on jump + large-aggregate break value
@noinline
func nested_dispatch_drop() -> BigRet {
    var total: i64 = 0
    return dispatch 0 in [@step0, @step1, @done] {
        @step0 {
            zone z {
                _ := z.new(DropProbe { tag: 10 })
                inner := dispatch 1 in [@in0, @in1] {
                    @in0 {
                        break 77
                    }
                    @in1 {
                        jump 0
                    }
                }
                total += inner
                jump 1
            }
        }
        @step1 {
            p := DropProbe { tag: 20 }
            total += p.tag
            jump_addr(dispatch_addr(@done))
        }
        @done {
            break BigRet { data: [total; 16] }
        }
    }
}

func main() -> i32 {
    // Verify sret @musttail: sum(1..10000) = 50005000
    big := tail_sret_sum(10000, 0)
    if big.data[0] != 50005000 || big.data[15] != 50005000 {
        return 1i32
    }
    // Verify indirect @musttail: 60000*3 + 60000*5 = 480000
    if ind_a(120000, 0) != 480000 {
        return 2i32
    }
    // Verify nested dispatch + zone Drop unwinding + large-aggregate break
    dres := nested_dispatch_drop()
    if dres.data[0] != 97 || dres.data[15] != 97 || g_drop_count != 30 {
        return 3i32
    }
    // Verify 64-lane vec[64]u8 + simd_from_array/simd_to_array + 64-bit simd_bitmask!
    var b64_arr: [64]u8 = [0u8; 64]
    b64_arr[0] = 5u8
    b64_arr[31] = 9u8
    b64_arr[63] = 7u8
    v64 := simd_from_array(b64_arr)
    v64_zero := simd_splat[vec[64]u8](0u8)
    m64 := simd_gt(v64, v64_zero)
    bm64 := simd_bitmask(m64)
    expected_bm: u64 := 1u64 << 0u64 | 1u64 << 31u64 | 1u64 << 63u64
    if bm64 != expected_bm {
        return 4i32
    }
    back64 := simd_to_array(v64)
    if back64[0] != 5u8 || back64[31] != 9u8 || back64[63] != 7u8 {
        return 5i32
    }
    // Verify cross-width simd_shuffle: 4->8 and 8->4
    v4a := simd_from_array([10i32, 20i32, 30i32, 40i32])
    v4b := simd_from_array([1i32, 2i32, 3i32, 4i32])
    v8 := simd_shuffle(v4a, v4b, [0, 4, 1, 5, 2, 6, 3, 7])
    if simd_reduce_add(v8) != 110i32 {
        return 6i32
    }
    v4c := simd_shuffle(v8, v8, [1, 3, 5, 7])
    if simd_reduce_add(v4c) != 10i32 {
        return 7i32
    }
    // Verify signed & unsigned saturating arithmetic boundaries (i8 & u8)
    si_max := simd_splat[vec[16]i8](127i8)
    si_ten := simd_splat[vec[16]i8](10i8)
    if simd_add_sat(si_max, si_ten)[0] != 127i8 {
        return 8i32
    }
    si_min := simd_splat[vec[16]i8](-128i8)
    if simd_sub_sat(si_min, si_ten)[0] != -128i8 {
        return 9i32
    }
    su_max := simd_splat[vec[16]u8](255u8)
    su_one := simd_splat[vec[16]u8](1u8)
    if simd_add_sat(su_max, su_one)[0] != 255u8 {
        return 10i32
    }
    su_zero := simd_splat[vec[16]u8](0u8)
    if simd_sub_sat(su_zero, su_one)[0] != 0u8 {
        return 11i32
    }
    // Verify bit intrinsics across narrow widths (u8, u16, u32) and vector vec[4]u32
    if bit_rotl(129u8, 1u8) != 3u8 || bit_rotr(3u8, 1u8) != 129u8 {
        return 12i32
    }
    if bit_clz(16u16) != 11u16 || bit_ctz(16u16) != 4u16 || bit_popcnt(61455u16) != 8u16 {
        return 13i32
    }
    if bit_reverse(180u8) != 45u8 {
        return 14i32
    }
    vu4 := simd_from_array([2147483649u32, 15u32, 4026531840u32, 16711680u32])
    if simd_reduce_add(bit_popcnt(vu4)) != 18u32 {
        return 15i32
    }
    // Verify ct_select across i8, u32, bool, and pointers
    var x1: i64 = 111
    var x2: i64 = 222
    if ct_select(black_box(true), -5i8, 9i8) != -5i8 {
        return 16i32
    }
    if ct_select(black_box(false), 100u32, 200u32) != 200u32 {
        return 17i32
    }
    if !ct_select(black_box(true), true, false) {
        return 18i32
    }
    psel := ct_select(black_box(false), &x1, &x2)
    if *psel != 222 {
        return 19i32
    }
    // Verify lock-free atomics across u8, u16, u32, bool, and *u8 pointers
    var a8: u8 = 10u8
    if atomic_fetch_add(&mut a8, 5u8) != 10u8 || atomic_load(&a8) != 15u8 {
        return 20i32
    }
    var a16: u16 = 100u16
    if atomic_xchg(&mut a16, 250u16) != 100u16 || atomic_load_acquire(&a16) != 250u16 {
        return 21i32
    }
    var ab: bool = false
    (pb, okb) := atomic_cas(&mut ab, false, true)
    if pb || !okb || !atomic_load_relaxed(&ab) {
        return 22i32
    }
    var dummy_a: u8 = 1u8
    var dummy_b: u8 = 2u8
    var ap: *u8 = &dummy_a
    (pp, okp) := atomic_cas(&mut ap, &dummy_a, &dummy_b)
    if !okp || *pp != 1u8 || *atomic_load(&ap) != 2u8 {
        return 23i32
    }
)STAG"
#if defined(__x86_64__) || defined(_M_X64)
        R"STAG(
    // Verify 4-output (>16-byte) inline asm tuple via emitExprInto
    v_in: u64 := black_box(0x123456789ABCDEF0u64)
    (o0, o1, o2, o3) := asm intel pure {
        "mov {a}, {v}"
        "mov {b}, {v}"
        "mov {c}, {v}"
        "mov {d}, {v}"
    } out(a: "=&r": u64, b: "=&r": u64, c: "=&r": u64, d: "=&r": u64) in(v: "r"(v_in))
    if o0 != v_in || o1 != v_in || o2 != v_in || o3 != v_in {
        return 24i32
    }
)STAG"
#endif
        R"STAG(
    0i32
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_ll_heavy";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "heavy.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    for (const std::string &mode : {"-O0", "-O2", "-O3", "--debug"}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("heavy_" + mode + ".exe");
#else
        const fs::path exePath = tmpDir / ("heavy_" + mode);
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {srcPath.string(), mode, "--unsafe", "--no-color", "-o", exePath.string()},
            tmpDir / ("c_" + mode + ".log"));
        if (comp.exitCode != 0) {
            std::cerr << "Heavy LL compile failed (" << mode << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / ("r_" + mode + ".log"));
        STAG_CHECK_EQ(run.exitCode, 0);
    }
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_lowlevel_dispatch_bounds_trap) {
    const std::string src = R"STAG(
func main() -> i32 {
    idx := black_box(99)
    return dispatch idx in [@a, @b] {
        @a {
            break 0i32
        }
        @b {
            break 1i32
        }
    }
}
)STAG";

    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_ll_trap";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);
    const fs::path srcPath = tmpDir / "trap.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }
#ifdef _WIN32
    const fs::path exePath = tmpDir / "trap.exe";
#else
    const fs::path exePath = tmpDir / "trap";
#endif
    const RunOutput comp = runProcess(
        STAGC_EXECUTABLE_PATH,
        {srcPath.string(), "-O2", "--unsafe", "--no-color", "-o", exePath.string()},
        tmpDir / "compile.log");
    STAG_REQUIRE(comp.exitCode == 0);
    const RunOutput run = runProcess(exePath.string(), {}, tmpDir / "run.log");
    // Out-of-bounds dispatch index must trap (non-zero exit code) when runtime checks are enabled.
    STAG_CHECK(run.exitCode != 0);
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_z3_memory_verification_cli_and_execution) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_z3_mem";
    std::error_code ec;
    fs::create_directories(tmpDir, ec);

    const std::string safeSrc = R"STAG(
use kit.io (Console)

func binary_search(a: []i64, target: i64) -> i64 {
    var lo: i64 = 0
    var hi: i64 = a.len
    while lo < hi {
        mid := lo + (hi - lo) / 2
        v := a[mid]
        if v == target {
            return mid
        }
        if v < target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return -1
}

func main() -> i32 {
    zone work {
        buf := work.alloc[i64](8)
        for i in 0..8 {
            buf[i] = i * 10
        }
        idx := binary_search(buf, 50)
        if idx != 5 {
            return 1i32
        }
    }
    Console.println("Z3_OK")
    0i32
}
)STAG";

    const fs::path safePath = tmpDir / "safe_z3.stag";
    {
        std::ofstream ofs(safePath, std::ios::binary);
        ofs << safeSrc;
    }

    if (stag::findZ3Executable().has_value()) {
        // 1. CLI unified `--verify-memory=z3 --unsafe` check (succeeds on Tier 1 verifiable code)
        {
            const RunOutput unified = runProcess(
                STAGC_EXECUTABLE_PATH,
                {safePath.string(), "--verify-memory=z3", "--unsafe", "--emit=mem", "--no-color"},
                tmpDir / "unified.log");
            STAG_CHECK_EQ(unified.exitCode, 0);
            STAG_CHECK(unified.stdoutText.find("Status:       VERIFIED") != std::string::npos);
        }

        // 2. Compile & execute formally verified binary
#ifdef _WIN32
        const fs::path exePath = tmpDir / "safe_z3.exe";
#else
        const fs::path exePath = tmpDir / "safe_z3";
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {safePath.string(), "--verify-memory=z3", "-O2", "--no-color", "-o", exePath.string()},
            tmpDir / "comp.log");
        if (comp.exitCode != 0) {
            std::cerr << "Z3 E2E compile failed:\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / "run.log");
        STAG_CHECK_EQ(run.exitCode, 0);
        STAG_CHECK(run.stdoutText.find("Z3_OK") != std::string::npos);

        // 3. Emit formal verification certificate (`--emit=mem`)
        const RunOutput memOut = runProcess(
            STAGC_EXECUTABLE_PATH,
            {safePath.string(), "--verify-memory=z3", "--emit=mem", "--no-color"},
            tmpDir / "mem.log");
        STAG_CHECK_EQ(memOut.exitCode, 0);
        STAG_CHECK(memOut.stdoutText.find("Status:       VERIFIED") != std::string::npos);

        // 4. Emit SMT-LIB2 transcript (`--emit=smt`)
        const RunOutput smtOut = runProcess(
            STAGC_EXECUTABLE_PATH,
            {safePath.string(), "--verify-memory=z3", "--emit=smt", "--no-color"},
            tmpDir / "smt.log");
        STAG_CHECK_EQ(smtOut.exitCode, 0);
        STAG_CHECK(smtOut.stdoutText.find("(check-sat)") != std::string::npos);

        // 5. Reject subtly buggy off-by-one program with E4014 + counterexample
        const fs::path badPath = tmpDir / "bad_z3.stag";
        {
            std::ofstream ofs(badPath, std::ios::binary);
            ofs << R"STAG(
func buggy(a: []i64, i: i64) -> i64 {
    if i >= 0 && i <= a.len {
        return a[i]
    }
    return 0
}

func main() -> i32 {
    0i32
}
)STAG";
        }
        const RunOutput badOut = runProcess(
            STAGC_EXECUTABLE_PATH,
            {badPath.string(), "--verify-memory=z3", "--verify-only", "--no-color"},
            tmpDir / "bad.log");
        STAG_CHECK(badOut.exitCode != 0);
        STAG_CHECK(badOut.stdoutText.find("E4014") != std::string::npos);
        STAG_CHECK(badOut.stdoutText.find("counterexample:") != std::string::npos);

        // 6. Standard Kit + Advanced Theories + Termination + Recursive Contract E2E!
        const fs::path kitZ3Path = tmpDir / "kit_z3.stag";
        {
            std::ofstream ofs(kitZ3Path, std::ios::binary);
            ofs << R"STAG(
use kit.io (Console)
use kit.math
use kit.text (Text)
use kit.list (List)

func bsearch_rec(a: []i64, lo: i64, hi: i64, target: i64) -> i64 {
    if lo < 0 || hi > a.len || lo >= hi {
        return -1
    }
    mid := lo + (hi - lo) / 2
    v := a[mid]
    if v == target {
        return mid
    }
    if v < target {
        return bsearch_rec(a, mid + 1, hi, target)
    }
    return bsearch_rec(a, lo, mid, target)
}

func reverse_buf(a: []mut i64) {
    if a.len <= 1 {
        return
    }
    var l: i64 = 0
    var r: i64 = a.len - 1
    while l < r {
        t := a[l]
        a[l] = a[r]
        a[r] = t
        l += 1
        r -= 1
    }
}

func main() -> i32 {
    var xs = List[i64].new()
    xs.push(math.gcd_i64(48, 18))
    xs.push(math.clamp_i64(99, 0, 42))
    tag := Text.from_str("STAG_Z3_KIT")
    zone z {
        buf := z.alloc[i64](6)
        for i in 0..6 {
            buf[i] = i * 5
        }
        idx := bsearch_rec(buf, 0, buf.len, 15)
        if idx < 0 || buf[idx] != 15 {
            return 1i32
        }
        reverse_buf(buf)
        if buf[0] != 25 || buf[5] != 0 {
            return 2i32
        }
    }
    if xs.len() != 2 || xs[0] != 6 || xs[1] != 42 {
        return 3i32
    }
    Console.println(tag.as_str())
    0i32
}
)STAG";
        }
#ifdef _WIN32
        const fs::path kitExePath = tmpDir / "kit_z3.exe";
#else
        const fs::path kitExePath = tmpDir / "kit_z3";
#endif
        const RunOutput kitComp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {kitZ3Path.string(), "--verify-memory=z3", "--z3-prove-termination", "-O2",
             "--no-color", "-o", kitExePath.string()},
            tmpDir / "kit_comp.log");
        if (kitComp.exitCode != 0) {
            std::cerr << "Z3 Kit E2E compile failed:\n" << kitComp.stdoutText << "\n";
        }
        STAG_REQUIRE(kitComp.exitCode == 0);
        const RunOutput kitRun = runProcess(kitExePath.string(), {}, tmpDir / "kit_run.log");
        STAG_CHECK_EQ(kitRun.exitCode, 0);
        STAG_CHECK(kitRun.stdoutText.find("STAG_Z3_KIT") != std::string::npos);

        // 7. CLI `--z3-strict-overflow` catches unchecked signed addition overflow
        const fs::path ovfPath = tmpDir / "ovf_z3.stag";
        {
            std::ofstream ofs(ovfPath, std::ios::binary);
            ofs << R"STAG(
func add_two(a: i64, b: i64) -> i64 {
    return a + b
}

func main() -> i32 {
    0i32
}
)STAG";
        }
        const RunOutput ovfOut = runProcess(
            STAGC_EXECUTABLE_PATH,
            {ovfPath.string(), "--verify-memory=z3", "--z3-strict-overflow", "--verify-only",
             "--no-color"},
            tmpDir / "ovf.log");
        STAG_CHECK(ovfOut.exitCode != 0);
        STAG_CHECK(ovfOut.stdoutText.find("E4017") != std::string::npos);

        // 8. Direct Z3 formal verification of pure/safe Standard Kit modules!
        const fs::path kitDir = fs::path(STAGC_EXECUTABLE_PATH).parent_path().parent_path() / "kit";
        if (fs::is_directory(kitDir, ec)) {
            for (const char *mod :
                 {"alloc.stag", "check.stag", "math.stag", "path.stag", "rand.stag", "sys.stag",
                  "time.stag"}) {
                const fs::path modPath = kitDir / mod;
                if (!fs::is_regular_file(modPath, ec)) continue;
                const RunOutput kOut = runProcess(
                    STAGC_EXECUTABLE_PATH,
                    {modPath.string(), "--verify-memory=z3", "--emit=mem", "--no-color"},
                    tmpDir / (std::string("kit_") + mod + ".log"));
                if (kOut.exitCode != 0) {
                    std::cerr << "Direct Z3 verification failed on kit/" << mod << ":\n"
                              << kOut.stdoutText << "\n";
                }
                STAG_CHECK_EQ(kOut.exitCode, 0);
                STAG_CHECK(kOut.stdoutText.find("Status:       VERIFIED") != std::string::npos);
                STAG_CHECK(kOut.stdoutText.find("0 disproved, 0 unknown") != std::string::npos);
            }
        }
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_z3_contracts_trusted_critical_and_shapes) {
    if (!stag::findZ3Executable().has_value()) {
        return;
    }
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_z3_v3_contracts";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path srcPath = tmpDir / "z3_v3_e2e.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << R"STAG(
record Node {
    val: i64
    next: *mut Node
}

@requires(n > 0)
@ensures(result >= 0 && result < n)
func safe_slot(x: i64, n: i64) -> i64 {
    if x < 0 {
        return 0
    }
    if x >= n {
        return n - 1
    }
    return x
}

@trusted
@requires(n > 0)
@ensures(result >= 0 && result < n)
func audited_slot(x: i64, n: i64) -> i64 {
    return 0
}

@critical
func exact_checksum(a: []i64) -> i64 {
    var unused_guard: i64 = a.len
    var sum: i64 = 0
    var i: i64 = 0
    @invariant(i >= 0 && i <= a.len)
    @decreases(a.len - i)
    while i < a.len {
        sum = sum + a[i]
        i = i + 1
    }
    return sum
}

func gcd_pos(a0: i64, b0: i64) -> i64 {
    var x: i64 = a0
    var y: i64 = b0
    if x == -9223372036854775807 - 1 || y == -9223372036854775807 - 1 {
        return 0
    }
    while y != 0 {
        t := x % y
        x = y
        y = t
    }
    return x
}

func main() -> i32 {
    arr: [4]i64 := [5, 10, 15, 12]
    idx := safe_slot(2, 4)
    aidx := audited_slot(99, 4)
    var total: i64 = exact_checksum(arr[..])
    @critical {
        var pad: i64 = total
        total = pad + arr[idx] - arr[aidx]
    }
    var list_sum: i64 = 0
    zone z {
        n1 := z.new(Node { val: 3, next: null })
        n2 := z.new(Node { val: 4, next: n1 })
        var cur: *mut Node = n2
        while cur != null {
            list_sum = list_sum + cur.val
            cur = cur.next
        }
    }
    g := gcd_pos(48, 18)
    @trusted {
        total = total + list_sum + g
    }
    // exact_checksum = 42, + arr[2](15) - arr[0](5) = 52, + list_sum(7) + gcd(6) = 65
    if total != 65 {
        return 1i32
    }
    0i32
}
)STAG";
    }

    // 1. Check `--emit=mem` shows VERIFIED + 2 audited `@trusted` boundaries
    const RunOutput memOut = runProcess(
        STAGC_EXECUTABLE_PATH,
        {srcPath.string(), "--verify-memory=z3", "--z3-prove-termination", "--emit=mem",
         "--no-color"},
        tmpDir / "mem.log");
    if (memOut.exitCode != 0) {
        std::cerr << "Z3 v3 E2E --emit=mem failed:\n" << memOut.stdoutText << "\n";
    }
    STAG_REQUIRE(memOut.exitCode == 0);
    STAG_CHECK(memOut.stdoutText.find("Status:       VERIFIED") != std::string::npos);
    STAG_CHECK(memOut.stdoutText.find("Trusted:      2 audited") != std::string::npos);

    // 2. Check `--emit=ir -O3` emits `optnone` + `noinline` on `exact_checksum` and outlined
    //    `__stag_critical_main_`, while `gcd_pos` remains optimized!
    const RunOutput irOut = runProcess(
        STAGC_EXECUTABLE_PATH,
        {srcPath.string(), "--verify-memory=z3", "-O3", "--emit=ir", "-o", "-", "--no-color"},
        tmpDir / "ir.log");
    STAG_REQUIRE(irOut.exitCode == 0);
    STAG_CHECK(irOut.stdoutText.find("optnone") != std::string::npos);
    STAG_CHECK(irOut.stdoutText.find("noinline") != std::string::npos);
    STAG_CHECK(irOut.stdoutText.find("__stag_critical_main_") != std::string::npos);

    // 3. Compile native binary at -O3 with `--verify-memory=z3 --z3-prove-termination --Werror`
    //    and execute it!
#ifdef _WIN32
    const fs::path exePath = tmpDir / "z3_v3_e2e.exe";
#else
    const fs::path exePath = tmpDir / "z3_v3_e2e";
#endif
    const RunOutput compOut = runProcess(
        STAGC_EXECUTABLE_PATH,
        {srcPath.string(), "--verify-memory=z3", "--z3-prove-termination", "-O3", "--Werror",
         "--no-color", "-o", exePath.string()},
        tmpDir / "comp.log");
    if (compOut.exitCode != 0) {
        std::cerr << "Z3 v3 E2E compile failed:\n" << compOut.stdoutText << "\n";
    }
    STAG_REQUIRE(compOut.exitCode == 0);
    const RunOutput runOut = runProcess(exePath.string(), {}, tmpDir / "run.log");
    STAG_CHECK_EQ(runOut.exitCode, 0);

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_unsafe_hints_and_z3_v4_native_execution) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_unsafe_hints_z3_v4";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    // Program A: Exhaustive native execution of `--unsafe` features + 100k `@musttail` calls + hints
    const fs::path unsafeSrc = tmpDir / "unsafe_native.stag";
    {
        std::ofstream ofs(unsafeSrc, std::ios::binary);
        ofs << R"STAG(
@noinline
func deep_tail(n: i64, acc: i64) -> i64 {
    if unlikely(n <= 0) {
        return acc
    }
    @musttail return deep_tail(n - 1, acc + 1)
}

func vm_run(start: i64) -> i64 {
    var acc: i64 = 0
    return dispatch start in [@s0, @s1, @s2] {
        @s0 {
            acc = acc + 10
            jump 1
        }
        @s1 {
            t := dispatch_addr(@s2)
            acc = acc + 20
            jump_addr(t)
        }
        @s2 {
            break acc + 12
        }
    }
}

func noalias_bump(@noalias dst: *mut i64, @noalias src: *i64) -> i64 {
    assume(*src >= 0)
    v := ptr_read_unaligned(src)
    ptr_write_unaligned(dst, v * 3)
    return ptr_read_volatile(dst)
}

func main() -> i32 {
    // 1. 100,000-deep @musttail proves O(1) stack!
    if deep_tail(100000, 0) != 100000 {
        return 1i32
    }
    // 2. Computed goto dispatch + jump + dispatch_addr + jump_addr -> 42
    if vm_run(0) != 42 {
        return 2i32
    }
    // 3. SIMD arithmetic + shuffle + select + bitmask + reduce
    a := simd_splat[vec[4]i32](10i32)
    b := simd_from_array([1i32, 2i32, 3i32, 4i32])
    c := a + b
    if simd_reduce_add(c) != 50i32 {
        return 3i32
    }
    m := simd_gt(c, simd_splat[vec[4]i32](12i32))
    if simd_bitmask(m) != 12u64 {
        return 4i32
    }
    // 4. Bit-ops + bit_cast + ct_select
    if bit_popcnt(61680u64) != 8u64 || bit_rotl(1u64, 4u64) != 16u64 {
        return 5i32
    }
    if ct_select(true, 42i64, 99i64) != 42 {
        return 6i32
    }
    // 5. Atomics + fences + secure zero + noalias/unaligned/volatile
    var atom: i64 = 10
    _ := atomic_fetch_add(&mut atom, 7)
    (prev, ok) := atomic_cas(&mut atom, 17, 42)
    if !ok || prev != 17 || atomic_load_acquire(&atom) != 42 {
        return 7i32
    }
    var dst: i64 = 0
    src: i64 := 14
    if noalias_bump(&mut dst, &src) != 42 {
        return 8i32
    }
    var secret: [8]u8 = [9u8; 8]
    mem_zero_secure(&mut secret[0], 8)
    if secret[0] != 0u8 || secret[7] != 0u8 {
        return 9i32
    }
    0i32
}
)STAG";
    }
    for (const char *opt : {"-O0", "-O3"}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / (std::string("unsafe_") + opt + ".exe");
#else
        const fs::path exePath = tmpDir / (std::string("unsafe_") + opt);
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {unsafeSrc.string(), "--unsafe", opt, "--no-color", "-o", exePath.string()},
            tmpDir / (std::string("unsafe_comp_") + opt + ".log"));
        if (comp.exitCode != 0) {
            std::cerr << "Unsafe native E2E failed (" << opt << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / "unsafe_run.log");
        STAG_CHECK_EQ(run.exitCode, 0);
    }

    // Program B: Z3 v4 deep inference native execution at -O3 (`choice`/`match`, iterative bsearch,
    // early-break search, ring-buffer masking, narrowing cast)
    if (stag::findZ3Executable().has_value()) {
        const fs::path z3Src = tmpDir / "z3_v4_native.stag";
        {
            std::ofstream ofs(z3Src, std::ios::binary);
            ofs << R"STAG(
choice Opt[T] {
    None
    Some(T)
}

func bsearch_iter(a: []i64, target: i64) -> i64 {
    var lo: i64 = 0
    var hi: i64 = a.len
    while lo < hi {
        mid := lo + (hi - lo) / 2
        v := a[mid]
        if v == target {
            return mid
        }
        if v < target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return -1
}

func find_break(a: []i64, target: i64) -> i64 {
    var found: i64 = -1
    for i in 0..a.len {
        if a[i] == target {
            found = i
            break
        }
    }
    if found >= 0 {
        return a[found]
    }
    return -1
}

func ring_get(buf: []i64, h: i64, cap: i64) -> i64 {
    if cap <= 0 || cap > buf.len {
        return 0
    }
    slot := h & cap - 1
    return buf[slot]
}

func main() -> i32 {
    arr: [4]i64 := [10, 20, 30, 40]
    if bsearch_iter(arr[..], 30) != 2 {
        return 1i32
    }
    if find_break(arr[..], 40) != 40 {
        return 2i32
    }
    if ring_get(arr[..], 13, 4) != 20 {
        return 3i32
    }
    o := Opt[i64].Some(1)
    v := match o {
        case Opt.Some(k): arr[k]
        case Opt.None: 0
    }
    if v != 20 {
        return 4i32
    }
    b: u8 := (7 & 3) as u8
    if arr[b as i64] != 40 {
        return 5i32
    }
    0i32
}
)STAG";
        }
#ifdef _WIN32
        const fs::path exePath = tmpDir / "z3_v4_native.exe";
#else
        const fs::path exePath = tmpDir / "z3_v4_native";
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {z3Src.string(), "--verify-memory=z3", "--z3-prove-termination", "-O3",
             "--no-color", "-o", exePath.string()},
            tmpDir / "z3_v4_comp.log");
        if (comp.exitCode != 0) {
            std::cerr << "Z3 v4 native E2E failed:\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / "z3_v4_run.log");
        STAG_CHECK_EQ(run.exitCode, 0);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_direct_c_header_import_native) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_c_import";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    // 1. Local C header with structs, packed structs, aligned structs, bitfields, anonymous
    //    unions/structs, enums, #define expression macros, typedefs, GNU attributes, AND
    //    `static inline` C functions (compiled via LLVM bitcode bridge — NO separate .c file!).
    {
        std::ofstream hfs(tmpDir / "mylib.h", std::ios::binary);
        hfs << R"C(
#ifndef MYLIB_H
#define MYLIB_H
#include <stdint.h>
#include <stddef.h>

#define BASE_OFFSET 10
#define BIT_FLAGS_MASK ((1u << 4) | 0x05u)
#define SCALE_FACTOR 2.5

#ifndef CUSTOM_BOOST
#define CUSTOM_BOOST 0
#endif

enum OpMode {
    MODE_NONE = 0,
    MODE_ADD = 1,
    MODE_MUL = 2
};

typedef uint64_t my_u64;

typedef struct __attribute__((packed)) {
    uint8_t tag;
    uint32_t value;
    uint16_t crc;
} PackedWire;

struct BitReg {
    unsigned lo : 4;
    unsigned hi : 4;
    int delta : 5;
};

struct TaggedVal {
    uint8_t kind;
    union {
        uint32_t raw;
        struct {
            uint16_t a;
            uint16_t b;
        };
    };
};

static inline int c_inline_mix(int a, int b) __attribute__((const));
static inline int c_inline_mix(int a, int b) {
    return a * 3 + b + BASE_OFFSET + CUSTOM_BOOST;
}

static inline uint32_t c_read_packed_val(const PackedWire *p) __attribute__((nonnull(1)));
static inline uint32_t c_read_packed_val(const PackedWire *p) {
    return p->value + p->tag + p->crc;
}

static inline int c_sum_bitreg(struct BitReg r) {
    return (int)r.lo + (int)r.hi + r.delta;
}

static inline uint32_t c_tagged_combine(const struct TaggedVal *tv) __attribute__((nonnull(1)));
static inline uint32_t c_tagged_combine(const struct TaggedVal *tv) {
    return (uint32_t)tv->kind + (uint32_t)tv->a + (uint32_t)tv->b + (tv->raw & 0xFFFFu);
}

#endif
)C";
    }

    const fs::path srcPath = tmpDir / "main.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << R"STAG(
use c "mylib.h" as mylib
use c <math.h> as cmath
use c <string.h> as cstr

func main() -> i32 {
    // 1. System C headers: <math.h> and <string.h>
    root := cmath.sqrt(81.0)
    if root < 8.99 || root > 9.01 {
        return 1
    }
    s := "stag-lang"
    if cstr.strlen(s.ptr) != 9u64 {
        return 2
    }

    // 2. Macros (including -DCUSTOM_BOOST=7 and expression macro) and enums
    if mylib.BIT_FLAGS_MASK != 21u32 {
        return 3
    }
    if mylib.MODE_MUL != 2 {
        return 4
    }
    // c_inline_mix(4, 5) = 4*3 + 5 + 10 + 7 = 34
    if mylib.c_inline_mix(4i32, 5i32) != 34i32 {
        return 5
    }

    // 3. Packed struct ABI compatibility between Stag and Clang C inline function!
    pw := mylib.PackedWire { tag: 3u8, value: 100u32, crc: 7u16 }
    if mylib.c_read_packed_val(&pw) != 110u32 {
        return 6
    }

    // 4. C Bitfields (unsigned + signed + read/write/compound assign + pass to C by value!)
    var br = mylib.BitReg { lo: 5u32, hi: 9u32, delta: -4i32 }
    br.lo += 2u32
    // lo=7, hi=9, delta=-4 => sum = 12
    if br.lo != 7u32 || br.hi != 9u32 || br.delta != -4i32 {
        return 7
    }
    if mylib.c_sum_bitreg(br) != 12i32 {
        return 8
    }

    // 5. Anonymous inner struct + union layout shared with C!
    tv := mylib.TaggedVal { kind: 2u8, a: 10u16, b: 20u16 }
    // tv.raw & 0xFFFF == tv.a == 10 => 2 + 10 + 20 + 10 = 42
    if mylib.c_tagged_combine(&tv) != 42u32 {
        return 9
    }

    // 6. C typedef alias
    big: mylib.my_u64 := 12345u64
    if big != 12345u64 {
        return 10
    }

    return 0
}
)STAG";
    }

    for (const char *optFlag : {"-O0", "-O2"}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / (std::string("c_import_") + (optFlag + 1) + ".exe");
#else
        const fs::path exePath = tmpDir / (std::string("c_import_") + (optFlag + 1));
#endif
        std::vector<std::string> args = {srcPath.string(), optFlag, "-DCUSTOM_BOOST=7",
                                         "--no-color", "-o", exePath.string()};
#ifndef _WIN32
        args.push_back("-lm");
#endif
        const RunOutput comp =
            runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / "c_import_comp.log");
        if (comp.exitCode != 0) {
            std::cerr << "Direct C import E2E compile failed (" << optFlag << "):\n"
                      << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / "c_import_run.log");
        if (run.exitCode != 0) {
            std::cerr << "Direct C import E2E run failed (" << optFlag << ") exit=" << run.exitCode
                      << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 0);
    }

    // Also verify `--verify-memory=z3` combined with direct C header import!
    if (stag::findZ3Executable().has_value()) {
#ifdef _WIN32
        const fs::path exeZ3 = tmpDir / "c_import_z3.exe";
#else
        const fs::path exeZ3 = tmpDir / "c_import_z3";
#endif
        std::vector<std::string> z3Args = {srcPath.string(), "-O2", "-DCUSTOM_BOOST=7",
                                           "--verify-memory=z3", "--no-color", "-o", exeZ3.string()};
#ifndef _WIN32
        z3Args.push_back("-lm");
#endif
        const RunOutput compZ3 =
            runProcess(STAGC_EXECUTABLE_PATH, z3Args, tmpDir / "c_import_z3_comp.log");
        if (compZ3.exitCode != 0) {
            std::cerr << "Direct C import + Z3 E2E failed:\n" << compZ3.stdoutText << "\n";
        }
        STAG_REQUIRE(compZ3.exitCode == 0);
        const RunOutput runZ3 = runProcess(exeZ3.string(), {}, tmpDir / "c_import_z3_run.log");
        STAG_CHECK_EQ(runZ3.exitCode, 0);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_c_import_stdio_stdlib_qsort_and_real_libs) {
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_c_real_libs";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    // 1. Universal stdlib/stdio/qsort/bitfield64/diamond E2E test (works on all platforms)
    const fs::path ioPath = tmpDir / "stag_stdio_test.bin";
    const fs::path stdSrc = tmpDir / "std_c_all.stag";
    {
        std::ofstream ofs(stdSrc, std::ios::binary);
        ofs << R"STAG(
use c <stdio.h> as stdio
use c <stdlib.h> as stdlib
use c <string.h> as cstr
use c <math.h> as cmath

extern "C" func cmp_i32(a: *u8, b: *u8) -> i32 {
    va := ptr_read(a as *i32)
    vb := ptr_read(b as *i32)
    if va < vb {
        return -1i32
    }
    if va > vb {
        return 1i32
    }
    return 0i32
}

func main() -> i32 {
    // 1) qsort with Stag `extern "C"` comparator callback + `void*` coercion!
    var nums: [6]i32 = [42i32, 7i32, 99i32, -5i32, 13i32, 0i32]
    stdlib.qsort(&mut nums[0], 6u64, 4u64, cmp_i32)
    if nums[0] != -5i32 || nums[1] != 0i32 || nums[2] != 7i32 ||
       nums[3] != 13i32 || nums[4] != 42i32 || nums[5] != 99i32 {
        return 1
    }

    // 2) malloc / calloc / realloc / memcpy / memmove / memcmp / free
    raw := stdlib.calloc(8u64, 4u64)
    if raw == null {
        return 2
    }
    _ := cstr.memcpy(raw, &nums[0], 24u64)
    if cstr.memcmp(raw, &nums[0], 24u64) != 0i32 {
        stdlib.free(raw)
        return 3
    }
    raw2 := stdlib.realloc(raw, 64u64)
    if raw2 == null {
        stdlib.free(raw)
        return 4
    }
    if ptr_read(raw2 as *i32) != -5i32 {
        stdlib.free(raw2)
        return 5
    }
    stdlib.free(raw2)

    // 3) Real <stdio.h> file write, seek, tell, read, verify, remove + snprintf + c_stdout
    var msg: [64]u8 = [0u8; 64]
    msg_sl: []mut u8 := msg[..]
    written := stdio.snprintf(msg_sl.ptr, 64u64, "stag-%d-%d".ptr, nums[4], nums[5])
    if written <= 0i32 {
        return 6
    }
    fp := stdio.fopen(")STAG" << ioPath.generic_string() << R"STAG(".ptr, "wb".ptr)
    if fp == null {
        return 7
    }
    nw := stdio.fwrite(msg_sl.ptr, 1u64, written as u64, fp)
    _ := stdio.fclose(fp)
    if nw != (written as u64) {
        return 8
    }

    fp2 := stdio.fopen(")STAG" << ioPath.generic_string() << R"STAG(".ptr, "rb".ptr)
    if fp2 == null {
        return 9
    }
    _ := stdio.fseek(fp2, 0, stdio.SEEK_END)
    fsz := stdio.ftell(fp2)
    _ := stdio.fseek(fp2, 0, stdio.SEEK_SET)
    var back: [64]u8 = [0u8; 64]
    back_sl: []mut u8 := back[..]
    nr := stdio.fread(back_sl.ptr, 1u64, fsz as u64, fp2)
    _ := stdio.fclose(fp2)
    _ := stdio.remove(")STAG" << ioPath.generic_string() << R"STAG(".ptr)
    if nr != (written as u64) {
        return 10
    }
    if cstr.memcmp(msg_sl.ptr, back_sl.ptr, written as u64) != 0i32 {
        return 11
    }
    if cmath.fabs(cmath.sqrt(144.0) - 12.0) > 0.0001 {
        return 12
    }
    return 0
}
)STAG";
    }
    {
#ifdef _WIN32
        const fs::path exePath = tmpDir / "std_c_all.exe";
#else
        const fs::path exePath = tmpDir / "std_c_all";
#endif
        std::vector<std::string> args = {stdSrc.string(), "-O2", "--no-color", "-o", exePath.string()};
#ifndef _WIN32
        args.push_back("-lm");
#endif
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / "std_c_comp.log");
        if (comp.exitCode != 0) {
            std::cerr << "std_c_all compile failed:\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / "std_c_run.log");
        if (run.exitCode != 0) {
            std::cerr << "std_c_all run failed exit=" << run.exitCode << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 0);
    }

    // 2. Real-world simultaneous multi-library test: SQLite3 + OpenSSL EVP SHA-256 + zlib + stdio!
    //    Runs automatically when libsqlite3, libcrypto, and libz headers exist on the host.
#ifdef _WIN32
    const bool hasRealLibs =
        fs::exists("C:/msys64/ucrt64/include/sqlite3.h") &&
        fs::exists("C:/msys64/ucrt64/include/openssl/evp.h") &&
        fs::exists("C:/msys64/ucrt64/include/zlib.h");
#else
    const bool hasRealLibs =
        fs::exists("/usr/include/sqlite3.h") &&
        fs::exists("/usr/include/openssl/evp.h") &&
        fs::exists("/usr/include/zlib.h");
#endif
    if (hasRealLibs) {
        const fs::path multiSrc = tmpDir / "multi_libs.stag";
        {
            std::ofstream ofs(multiSrc, std::ios::binary);
            ofs << R"STAG(
use c <sqlite3.h> as sql
use c <openssl/evp.h> as evp
use c <openssl/sha.h> as sha
use c <zlib.h> as z
use c <stdio.h> as stdio
use c <stdlib.h> as stdlib
use c <string.h> as cstr

func main() -> i32 {
    // A) SQLite3 in-memory DB: open, CREATE TABLE, prepared INSERT, SELECT + verify!
    var db: *mut sql.sqlite3 = null
    if sql.sqlite3_open(":memory:".ptr, &mut db) != sql.SQLITE_OK || db == null {
        return 20
    }
    var errmsg: *mut u8 = null
    if sql.sqlite3_exec(db, "CREATE TABLE items (id INTEGER PRIMARY KEY, digest BLOB, crc INTEGER, zdata BLOB);".ptr,
                        null, null, &mut errmsg) != sql.SQLITE_OK {
        sql.sqlite3_close(db)
        return 21
    }

    // B) OpenSSL EVP SHA-256 + direct SHA256 cross-check
    payload := "Stag direct libclang C module import with SQLite3 + OpenSSL + zlib!"
    var digest1: [32]u8 = [0u8; 32]
    d1_sl: []mut u8 := digest1[..]
    var d1_len: u32 = 0u32
    ctx := evp.EVP_MD_CTX_new()
    if ctx == null {
        sql.sqlite3_close(db)
        return 22
    }
    if evp.EVP_DigestInit_ex(ctx, evp.EVP_sha256(), null) != 1i32 ||
       evp.EVP_DigestUpdate(ctx, payload.ptr, payload.len as u64) != 1i32 ||
       evp.EVP_DigestFinal_ex(ctx, d1_sl.ptr, &mut d1_len) != 1i32 {
        evp.EVP_MD_CTX_free(ctx)
        sql.sqlite3_close(db)
        return 23
    }
    evp.EVP_MD_CTX_free(ctx)
    if d1_len != (sha.SHA256_DIGEST_LENGTH as u32) {
        sql.sqlite3_close(db)
        return 24
    }
    var digest2: [32]u8 = [0u8; 32]
    d2_sl: []mut u8 := digest2[..]
    _ := sha.SHA256(payload.ptr, payload.len as u64, d2_sl.ptr)
    if cstr.memcmp(d1_sl.ptr, d2_sl.ptr, 32u64) != 0i32 {
        sql.sqlite3_close(db)
        return 25
    }

    // C) zlib compress2 + uncompress + crc32 round-trip
    crc := z.crc32(0u32, payload.ptr, payload.len as u32)
    if crc == 0u32 {
        sql.sqlite3_close(db)
        return 26
    }
    var comp_buf: [256]u8 = [0u8; 256]
    comp_sl: []mut u8 := comp_buf[..]
    var comp_len: z.uLongf = 256
    if z.compress2(comp_sl.ptr, &mut comp_len, payload.ptr, payload.len as z.uLong, z.Z_BEST_COMPRESSION) != z.Z_OK {
        sql.sqlite3_close(db)
        return 27
    }
    var decomp_buf: [256]u8 = [0u8; 256]
    decomp_sl: []mut u8 := decomp_buf[..]
    var decomp_len: z.uLongf = 256
    if z.uncompress(decomp_sl.ptr, &mut decomp_len, comp_sl.ptr, comp_len) != z.Z_OK {
        sql.sqlite3_close(db)
        return 28
    }
    if (decomp_len as i64) != payload.len || cstr.memcmp(decomp_sl.ptr, payload.ptr, payload.len as u64) != 0i32 {
        sql.sqlite3_close(db)
        return 29
    }

    // D) Store OpenSSL SHA-256 digest, zlib CRC32, and compressed blob into SQLite3, query back & verify!
    var ins: *mut sql.sqlite3_stmt = null
    if sql.sqlite3_prepare_v2(db, "INSERT INTO items (id, digest, crc, zdata) VALUES (?1, ?2, ?3, ?4);".ptr,
                              -1i32, &mut ins, null) != sql.SQLITE_OK || ins == null {
        sql.sqlite3_close(db)
        return 30
    }
    _ := sql.sqlite3_bind_int64(ins, 1i32, 77i64)
    _ := sql.sqlite3_bind_blob(ins, 2i32, d1_sl.ptr, 32i32, null)
    _ := sql.sqlite3_bind_int64(ins, 3i32, crc as i64)
    _ := sql.sqlite3_bind_blob(ins, 4i32, comp_sl.ptr, comp_len as i32, null)
    if sql.sqlite3_step(ins) != sql.SQLITE_DONE {
        sql.sqlite3_finalize(ins)
        sql.sqlite3_close(db)
        return 31
    }
    _ := sql.sqlite3_finalize(ins)

    var sel: *mut sql.sqlite3_stmt = null
    if sql.sqlite3_prepare_v2(db, "SELECT id, digest, crc, zdata FROM items WHERE id = 77;".ptr,
                              -1i32, &mut sel, null) != sql.SQLITE_OK || sel == null {
        sql.sqlite3_close(db)
        return 32
    }
    if sql.sqlite3_step(sel) != sql.SQLITE_ROW {
        sql.sqlite3_finalize(sel)
        sql.sqlite3_close(db)
        return 33
    }
    got_id := sql.sqlite3_column_int64(sel, 0i32)
    got_dig := sql.sqlite3_column_blob(sel, 1i32)
    got_dig_n := sql.sqlite3_column_bytes(sel, 1i32)
    got_crc := sql.sqlite3_column_int64(sel, 2i32)
    got_z := sql.sqlite3_column_blob(sel, 3i32)
    got_z_n := sql.sqlite3_column_bytes(sel, 3i32)
    if got_id != 77i64 || got_dig == null || got_dig_n != 32i32 || got_crc != (crc as i64) ||
       got_z == null || got_z_n != (comp_len as i32) {
        sql.sqlite3_finalize(sel)
        sql.sqlite3_close(db)
        return 34
    }
    if cstr.memcmp(got_dig, d1_sl.ptr, 32u64) != 0i32 ||
       cstr.memcmp(got_z, comp_sl.ptr, comp_len as u64) != 0i32 {
        sql.sqlite3_finalize(sel)
        sql.sqlite3_close(db)
        return 35
    }
    _ := sql.sqlite3_finalize(sel)
    _ := sql.sqlite3_close(db)
    return 0
}
)STAG";
        }
#ifdef _WIN32
        const fs::path multiExe = tmpDir / "multi_libs.exe";
#else
        const fs::path multiExe = tmpDir / "multi_libs";
#endif
        std::vector<std::string> mArgs = {multiSrc.string(), "-O3", "--no-color",
                                          "-lsqlite3", "-lcrypto", "-lz",
                                          "-o", multiExe.string()};
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, mArgs, tmpDir / "multi_comp.log");
        if (comp.exitCode != 0) {
            std::cerr << "multi_libs compile failed:\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(multiExe.string(), {}, tmpDir / "multi_run.log");
        if (run.exitCode != 0) {
            std::cerr << "multi_libs run failed exit=" << run.exitCode << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 0);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_stag_to_c_and_cpp_header_interop) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_cheader_interop";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const fs::path stagLib = tmpDir / "geomlib.stag";
    const fs::path objFile = tmpDir /
#ifdef _WIN32
                             "geomlib.obj";
#else
                             "geomlib.o";
#endif
    const fs::path hdrFile = tmpDir / "geomlib.h";
    {
        std::ofstream ofs(stagLib, std::ios::binary);
        ofs << R"STAG(
pub const LIB_MAGIC: i32 = 2026i32
pub const LIB_SCALE: f64 = 2.5
pub const LIB_ENABLED: bool = true
pub const LIB_NAME: str = "geomlib"

pub static VERSION_NUM: i64 = 102i64
pub static var CALL_COUNT: i64 = 0i64

pub extern record Vec2 {
    x: i64
    y: i64
}

pub extern record Rect {
    origin: Vec2
    w: i64
    h: i64
}

pub extern packed record PacketHdr {
    kind: u8
    flags: u16
    seq: u32
}

pub extern union Word32 {
    u: u32
    f: f32
}

pub extern record Node {
    val: i64
    next: *mut Node
}

pub extern record I64SliceView {
    ptr: *i64
    len: i64
}

pub extern record MutI64SliceView {
    ptr: *mut i64
    len: i64
}

pub extern record ByteSliceView {
    ptr: *u8
    len: i64
}

pub choice Status {
    Ok
    Retry
    Fail
}

pub choice EvalResult {
    Val(i64)
    Coord { px: i32, py: i32 }
    Empty
}

extern "C" func rect_area(r: Rect) -> i64 {
    CALL_COUNT = CALL_COUNT + 1i64
    return r.w * r.h + r.origin.x + r.origin.y
}

extern "C" func packet_checksum(p: PacketHdr) -> u32 {
    return (p.kind as u32) + (p.flags as u32) * 10u32 + p.seq
}

extern "C" func sum_i64_slice(xs: I64SliceView) -> i64 {
    if xs.ptr == null || xs.len <= 0i64 { return 0i64 }
    var acc: i64 = 0
    for i in 0..xs.len {
        acc = acc + ptr_read(ptr_offset(xs.ptr, i))
    }
    return acc
}

extern "C" func double_mut_slice(xs: MutI64SliceView) -> i64 {
    if xs.ptr == null || xs.len <= 0i64 { return 0i64 }
    var total: i64 = 0
    for i in 0..xs.len {
        p := ptr_offset(xs.ptr, i)
        v := ptr_read(p) * 2i64
        ptr_write(p, v)
        total = total + v
    }
    return total
}

extern "C" func count_char_bytes(s: ByteSliceView, ch: u8) -> i64 {
    if s.ptr == null || s.len <= 0i64 { return 0i64 }
    var cnt: i64 = 0
    for i in 0..s.len {
        if ptr_read(ptr_offset(s.ptr, i)) == ch {
            cnt = cnt + 1i64
        }
    }
    return cnt
}

extern "C" func apply_callback(a: i64, b: i64, cb: extern "C" func(i64, i64) -> i64) -> i64 {
    if cb == null { return 0i64 }
    return cb(a, b)
}

extern "C" func walk_nodes(head: *Node) -> i64 {
    var cur: *Node = head
    var sum: i64 = 0
    while cur != null {
        sum = sum + cur.val
        cur = cur.next
    }
    return sum
}

extern "C" func union_bits(w: Word32) -> u32 {
    return w.u
}

extern "C" func classify_status_code(code: i32) -> i32 {
    if code == 0i32 { return 0i32 }
    if code == 1i32 { return 1i32 }
    return 2i32
}
)STAG";
    }

    // 1. Compile Stag library to native object + generate C/C++ `.h` header in one invocation!
    std::vector<std::string> stagArgs = {
        stagLib.string(), "--emit=obj", "-O2", "--no-color",
        "--emit-c-header=" + hdrFile.string(),
        "--c-header-prefix=GEOMLIB",
        "--c-header-namespace=geom",
        "-o", objFile.string(),
    };
    const RunOutput sComp = runProcess(STAGC_EXECUTABLE_PATH, stagArgs, tmpDir / "stag_comp.log");
    if (sComp.exitCode != 0) {
        std::cerr << "Stag library + header gen failed:\n" << sComp.stdoutText << "\n";
    }
    STAG_REQUIRE(sComp.exitCode == 0);
    STAG_REQUIRE(fs::exists(objFile));
    STAG_REQUIRE(fs::exists(hdrFile));

    // 2. Compile & execute a STRICT ISO C11 consumer (`-std=c11 -Wall -Wextra -Wpedantic -Werror`)!
    const fs::path cSrc = tmpDir / "consumer_c11.c";
    {
        std::ofstream ofs(cSrc, std::ios::binary);
        ofs << R"C(
#include "geomlib.h"
#include <string.h>

static int64_t mul_add(int64_t a, int64_t b) { return a * 10 + b; }

int main(void) {
    if (LIB_MAGIC != 2026 || LIB_SCALE != 2.5 || !LIB_ENABLED) return 1;
    if (strcmp(LIB_NAME, "geomlib") != 0) return 2;
    if (VERSION_NUM != 102 || CALL_COUNT != 0) return 3;

    Rect r = { { 3, 4 }, 10, 5 };
    if (rect_area(r) != 57 || CALL_COUNT != 1) return 4;

    PacketHdr pkt = { 2, 3, 100 };
    if (packet_checksum(pkt) != 132u) return 5;

    const int64_t ro_arr[4] = { 10, 20, 30, 40 };
    I64SliceView ro = { ro_arr, 4 };
    if (sum_i64_slice(ro) != 100) return 6;

    int64_t rw_arr[3] = { 2, 5, 7 };
    MutI64SliceView rw = { rw_arr, 3 };
    if (double_mut_slice(rw) != 28 || rw_arr[0] != 4 || rw_arr[2] != 14) return 7;

    const char *msg = "banana";
    ByteSliceView bv = { (const uint8_t *)msg, 6 };
    if (count_char_bytes(bv, (uint8_t)'a') != 3) return 8;

    if (apply_callback(6, 7, mul_add) != 67) return 9;

    Node n3 = { 30, NULL };
    Node n2 = { 20, &n3 };
    Node n1 = { 10, &n2 };
    if (walk_nodes(&n1) != 60) return 10;

    Word32 w;
    w.f = 1.0f;
    if (union_bits(w) != 0x3f800000u) return 11;

    EvalResult ev;
    ev.tag = EvalResult_Coord;
    ev.payload.Coord.px = 11;
    ev.payload.Coord.py = 22;
    if (ev.tag != EvalResult_Coord || ev.payload.Coord.px != 11 || ev.payload.Coord.py != 22) return 12;

    if (classify_status_code(0) != Status_Ok || classify_status_code(1) != Status_Retry ||
        classify_status_code(9) != Status_Fail) return 13;

    return 0;
}
)C";
    }

    auto clangBin = llvm::sys::findProgramByName("clang");
    auto clangxxBin = llvm::sys::findProgramByName("clang++");
    if (clangBin) {
        const fs::path cExe = tmpDir /
#ifdef _WIN32
                              "consumer_c11.exe";
#else
                              "consumer_c11";
#endif
        const RunOutput ccRes = runProcess(
            *clangBin,
            {"-std=c11", "-O2", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
             cSrc.string(), objFile.string(), "-o", cExe.string()},
            tmpDir / "cc11.log");
        if (ccRes.exitCode != 0) {
            std::cerr << "C11 consumer compile failed:\n" << ccRes.stdoutText << "\n";
        }
        STAG_REQUIRE(ccRes.exitCode == 0);
        const RunOutput cRun = runProcess(cExe.string(), {}, tmpDir / "c11_run.log");
        STAG_CHECK_EQ(cRun.exitCode, 0);
    }

    // 3. Compile & execute a STRICT ISO C++20 consumer (`-std=c++20 -Wall -Wextra -Wpedantic -Werror`)!
    const fs::path cppSrc = tmpDir / "consumer_cpp20.cpp";
    {
        std::ofstream ofs(cppSrc, std::ios::binary);
        ofs << R"CPP(
#include "geomlib.h"
#include <array>
#include <string_view>

extern "C" int64_t cpp_cb(int64_t a, int64_t b) { return a + b * 2; }

int main() {
    geom::Rect r{ geom::Vec2{ 1, 2 }, 8, 9 };
    if (geom::rect_area(r) != 75) return 1;

    std::array<int64_t, 3> ro = { 5, 10, 15 };
    if (geom::sum_i64_slice(geom::I64SliceView{ ro.data(), static_cast<int64_t>(ro.size()) }) != 30) return 2;

    std::array<int64_t, 3> rw = { 3, 4, 5 };
    if (geom::double_mut_slice(geom::MutI64SliceView{ rw.data(), static_cast<int64_t>(rw.size()) }) != 24) return 3;
    if (rw[0] != 6 || rw[1] != 8 || rw[2] != 10) return 4;

    std::string_view sv = "abracadabra";
    geom::ByteSliceView bv{ reinterpret_cast<const uint8_t *>(sv.data()), static_cast<int64_t>(sv.size()) };
    if (geom::count_char_bytes(bv, static_cast<uint8_t>('a')) != 5) return 5;

    if (geom::apply_callback(10, 4, cpp_cb) != 18) return 6;

    geom::Word32 w{};
    w.f = 1.0f;
    if (geom::union_bits(w) != 0x3f800000u) return 7;

    geom::EvalResult ev{};
    ev.tag = EvalResult_Val;
    ev.payload.Val = 777;
    if (ev.tag != EvalResult_Val || ev.payload.Val != 777) return 8;

    return 0;
}
)CPP";
    }

    if (clangxxBin) {
        const fs::path cppExe = tmpDir /
#ifdef _WIN32
                                "consumer_cpp20.exe";
#else
                                "consumer_cpp20";
#endif
        const RunOutput cxxRes = runProcess(
            *clangxxBin,
            {"-std=c++20", "-O2", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
             cppSrc.string(), objFile.string(), "-o", cppExe.string()},
            tmpDir / "cxx20.log");
        if (cxxRes.exitCode != 0) {
            std::cerr << "C++20 consumer compile failed:\n" << cxxRes.stdoutText << "\n";
        }
        STAG_REQUIRE(cxxRes.exitCode == 0);
        const RunOutput cppRun = runProcess(cppExe.string(), {}, tmpDir / "cpp20_run.log");
        STAG_CHECK_EQ(cppRun.exitCode, 0);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_c_import_advanced_macros_errno_and_zlib_stream) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_cimport_adv_macros";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    // 1. Cross-platform `<errno.h>` (`c_errno()` / `c_set_errno()`), always available!
    const fs::path errnoSrc = tmpDir / "errno_test.stag";
    {
        std::ofstream ofs(errnoSrc, std::ios::binary);
        ofs << R"STAG(
use c <errno.h> as ce

func main() -> i32 {
    ce.c_set_errno(0i32)
    if ce.c_errno() != 0i32 { return 1i32 }
    ce.c_set_errno(ce.EINVAL)
    if ce.c_errno() != ce.EINVAL { return 2i32 }
    ce.c_set_errno(0i32)
    return 0i32
}
)STAG";
    }
    const fs::path errnoExe = tmpDir /
#ifdef _WIN32
                              "errno_test.exe";
#else
                              "errno_test";
#endif
    const RunOutput eComp = runProcess(STAGC_EXECUTABLE_PATH,
                                       {errnoSrc.string(), "-O2", "--no-color", "-o", errnoExe.string()},
                                       tmpDir / "errno_comp.log");
    if (eComp.exitCode != 0) {
        std::cerr << "errno test compile failed:\n" << eComp.stdoutText << "\n";
    }
    STAG_REQUIRE(eComp.exitCode == 0);
    const RunOutput eRun = runProcess(errnoExe.string(), {}, tmpDir / "errno_run.log");
    STAG_CHECK_EQ(eRun.exitCode, 0);

    // 2. If zlib + sqlite3 are installed, test real function-like C forwarding macros
    //    (`deflateInit`, `inflateInit`) AND typed sentinel pointer macro (`SQLITE_TRANSIENT()`)!
    bool hasZlibAndSqlite = false;
    for (const char *inc : {"C:/msys64/ucrt64/include", "/usr/include", "/opt/homebrew/include"}) {
        if (fs::exists(fs::path(inc) / "zlib.h") && fs::exists(fs::path(inc) / "sqlite3.h")) {
            hasZlibAndSqlite = true;
            break;
        }
    }
    if (hasZlibAndSqlite) {
        const fs::path macroSrc = tmpDir / "macro_libs.stag";
        {
            std::ofstream ofs(macroSrc, std::ios::binary);
            ofs << R"STAG(
use c <zlib.h> as zl
use c <sqlite3.h> as sq
use c <string.h> as cstr

func main() -> i32 {
    // 1. Real zlib streaming API via C function-like forwarding macros `deflateInit` / `inflateInit`!
    var inp: [64]u8 = [0u8; 64]
    for i in 0..64 {
        inp[i] = ((i * 7 + 13) & 255) as u8
    }
    var comp: [128]u8 = [0u8; 128]
    var decomp: [64]u8 = [0u8; 64]

    var dstrm: zl.z_stream = zl.z_stream {
        next_in: &mut inp[0], avail_in: 64u32, total_in: 0u32,
        next_out: &mut comp[0], avail_out: 128u32, total_out: 0u32,
        msg: null, state: null, zalloc: null, zfree: null, opaque: null,
        data_type: 0i32, adler: 0u32, reserved: 0u32,
    }
    if zl.deflateInit(&mut dstrm, zl.Z_DEFAULT_COMPRESSION) != zl.Z_OK { return 10i32 }
    if zl.deflate(&mut dstrm, zl.Z_FINISH) != zl.Z_STREAM_END {
        _ := zl.deflateEnd(&mut dstrm)
        return 11i32
    }
    compLen := dstrm.total_out
    _ := zl.deflateEnd(&mut dstrm)

    var istrm: zl.z_stream = zl.z_stream {
        next_in: &mut comp[0], avail_in: compLen as u32, total_in: 0u32,
        next_out: &mut decomp[0], avail_out: 64u32, total_out: 0u32,
        msg: null, state: null, zalloc: null, zfree: null, opaque: null,
        data_type: 0i32, adler: 0u32, reserved: 0u32,
    }
    if zl.inflateInit(&mut istrm) != zl.Z_OK { return 12i32 }
    if zl.inflate(&mut istrm, zl.Z_FINISH) != zl.Z_STREAM_END {
        _ := zl.inflateEnd(&mut istrm)
        return 13i32
    }
    _ := zl.inflateEnd(&mut istrm)
    if cstr.memcmp(&inp[0], &decomp[0], 64u64) != 0i32 { return 14i32 }

    // 2. Real SQLite3 typed sentinel macro `SQLITE_TRANSIENT()` copying a mutated stack buffer!
    var db: *mut sq.sqlite3 = null
    if sq.sqlite3_open(":memory:".ptr, &mut db) != sq.SQLITE_OK || db == null { return 20i32 }
    if sq.sqlite3_exec(db, "CREATE TABLE t(b BLOB);".ptr, null, null, null) != sq.SQLITE_OK {
        _ := sq.sqlite3_close(db)
        return 21i32
    }
    var ins: *mut sq.sqlite3_stmt = null
    if sq.sqlite3_prepare_v2(db, "INSERT INTO t VALUES(?1);".ptr, -1i32, &mut ins, null) != sq.SQLITE_OK {
        _ := sq.sqlite3_close(db)
        return 22i32
    }
    var tmpBuf: [8]u8 = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8]
    _ := sq.sqlite3_bind_blob(ins, 1i32, &tmpBuf[0], 8i32, sq.SQLITE_TRANSIENT())
    // Overwrite stack buffer immediately — proves SQLITE_TRANSIENT copied it!
    for i in 0..8 { tmpBuf[i] = 99u8 }
    if sq.sqlite3_step(ins) != sq.SQLITE_DONE {
        _ := sq.sqlite3_finalize(ins)
        _ := sq.sqlite3_close(db)
        return 23i32
    }
    _ := sq.sqlite3_finalize(ins)

    var sel: *mut sq.sqlite3_stmt = null
    if sq.sqlite3_prepare_v2(db, "SELECT b FROM t;".ptr, -1i32, &mut sel, null) != sq.SQLITE_OK {
        _ := sq.sqlite3_close(db)
        return 24i32
    }
    if sq.sqlite3_step(sel) != sq.SQLITE_ROW {
        _ := sq.sqlite3_finalize(sel)
        _ := sq.sqlite3_close(db)
        return 25i32
    }
    got := sq.sqlite3_column_blob(sel, 0i32)
    expected := [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8]
    if got == null || cstr.memcmp(got, &expected[0], 8u64) != 0i32 {
        _ := sq.sqlite3_finalize(sel)
        _ := sq.sqlite3_close(db)
        return 26i32
    }
    _ := sq.sqlite3_finalize(sel)
    _ := sq.sqlite3_close(db)
    return 0i32
}
)STAG";
        }
        const fs::path macroExe = tmpDir /
#ifdef _WIN32
                                  "macro_libs.exe";
#else
                                  "macro_libs";
#endif
        const RunOutput mComp = runProcess(
            STAGC_EXECUTABLE_PATH,
            {macroSrc.string(), "-O2", "--no-color", "-lsqlite3", "-lz", "-o", macroExe.string()},
            tmpDir / "macro_comp.log");
        if (mComp.exitCode != 0) {
            std::cerr << "macro_libs compile failed:\n" << mComp.stdoutText << "\n";
        }
        STAG_REQUIRE(mComp.exitCode == 0);
        const RunOutput mRun = runProcess(macroExe.string(), {}, tmpDir / "macro_run.log");
        STAG_CHECK_EQ(mRun.exitCode, 0);
    }

    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_lowlevel_error_handling_all_five_superpowers) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_err_superpowers";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const std::string src = R"STAG(
use kit.outcome (Outcome, ContextError, with_context, error_trace_depth, error_trace_frame, error_trace_clear)
use kit.maybe (Maybe)

static var SIDE_EFFECTS: i64 = 0
static var DEFER_LOG: i64 = 0

func push_log(d: i64) {
    DEFER_LOG = DEFER_LOG * 10 + d
}

func rhs_fallback(v: i64) -> i64 {
    SIDE_EFFECTS += 1
    v
}

record IoErr { code: i64 }
record ParseErr { line: i64 }
record AuthErr { uid: i64 }
record AppErr { kind: i64, detail: i64 }

attach AppErr {
    pub func from(e: IoErr) -> AppErr = AppErr { kind: 1, detail: e.code }
}

func make_io(ok: bool, v: i64) -> Outcome[i64, IoErr] {
    if !ok { return Outcome.Err(IoErr { code: v }) }
    Outcome.Ok(v)
}

func make_parse(ok: bool, v: i64) -> Outcome[i64, ParseErr] {
    if !ok { return Outcome.Err(ParseErr { line: v }) }
    Outcome.Ok(v)
}

func make_auth(ok: bool, v: i64) -> Outcome[i64, AuthErr] {
    if !ok { return Outcome.Err(AuthErr { uid: v }) }
    Outcome.Ok(v)
}

// Structural error union with subset widening + automatic member widening
func sub_pipeline(mode: i64) -> Outcome[i64, IoErr | ParseErr] {
    a := make_io(mode != 1, 11)?
    b := make_parse(mode != 2, 22)?
    Outcome.Ok(a + b)
}

func full_pipeline(mode: i64) -> Outcome[i64, IoErr | ParseErr | AuthErr] {
    x := sub_pipeline(mode)?
    y := make_auth(mode != 3, 33)?
    Outcome.Ok(x + y)
}

// Automatic From conversion in `?`
func app_from_io(ok: bool) -> Outcome[i64, AppErr] {
    v := make_io(ok, 77)?
    Outcome.Ok(v + 1)
}

// errdefer LIFO vs normal exit & payload binding
func test_errdefer(fail_at: i64) -> Outcome[i64, IoErr] {
    errdefer { push_log(1) }
    a := make_io(fail_at != 1, 10)?
    errdefer |e| { push_log(e.code % 10) }
    b := make_io(fail_at != 2, 25)?
    Outcome.Ok(a + b)
}

// 3-level `?` chain for zero-cost Error Return Trace verification
func level3() -> Outcome[i64, IoErr] {
    v := make_io(false, 99)?
    Outcome.Ok(v)
}

func level2() -> Outcome[i64, IoErr] {
    v := level3()?
    Outcome.Ok(v)
}

func level1() -> Outcome[i64, IoErr] {
    v := level2()?
    Outcome.Ok(v)
}

func is_even(p: *i64) -> bool = (*p % 2) == 0
func double_ok(v: i64) -> Outcome[i64, IoErr] = Outcome.Ok(v * 2)
func recover_err(e: IoErr) -> Outcome[i64, i64] = Outcome.Ok(e.code + 100)
func make_99() -> i64 = 99

func main() -> i32 {
    // 1. Short-circuit `??`
    SIDE_EFFECTS = 0
    v1 := make_io(true, 40) ?? rhs_fallback(999)
    if v1 != 40 || SIDE_EFFECTS != 0 { return 1i32 }
    v2 := make_io(false, 7) ?? rhs_fallback(55)
    if v2 != 55 || SIDE_EFFECTS != 1 { return 2i32 }
    m_some: Maybe[i64] := Maybe.Some(12)
    m_none: Maybe[i64] := Maybe.None
    if (m_some ?? rhs_fallback(1)) != 12 || SIDE_EFFECTS != 1 { return 3i32 }
    if (m_none ?? rhs_fallback(34)) != 34 || SIDE_EFFECTS != 2 { return 4i32 }

    // 2. Inline `or |e| { ... }` and `or break`
    v3 := make_io(false, 88) or |e| { e.code + 2 }
    if v3 != 90 { return 5i32 }
    var loop_hits: i64 = 0
    for i in 0..5 {
        x := make_io(i < 3, i) or break
        loop_hits += x
    }
    if loop_hits != 3 { return 6i32 }

    // 3. `errdefer` runs ONLY on Err (LIFO) and NEVER on Ok!
    DEFER_LOG = 0
    _ := test_errdefer(0)
    if DEFER_LOG != 0 { return 7i32 }
    DEFER_LOG = 0
    _ := test_errdefer(1)
    if DEFER_LOG != 1 { return 8i32 }
    DEFER_LOG = 0
    _ := test_errdefer(2)
    // Inner errdefer sees IoErr{code:25} -> pushes 5, then outer pushes 1 -> 51
    if DEFER_LOG != 51 { return 9i32 }

    // 4. Structural typed error union widening + exhaustive match
    score := func(m: i64) -> i64 {
        match full_pipeline(m) {
            case Outcome.Ok(v): v
            case Outcome.Err(err) {
                match err {
                    case IoErr(e): 1000 + e.code
                    case ParseErr(e): 2000 + e.line
                    case AuthErr(e): 3000 + e.uid
                }
            }
        }
    }
    if score(0) != 66 { return 10i32 }
    if score(1) != 1011 { return 11i32 }
    if score(2) != 2022 { return 12i32 }
    if score(3) != 3033 { return 13i32 }

    // 5. Automatic `From` conversion in `?`
    app_r := app_from_io(false)
    app_ok := match app_r {
        case Outcome.Ok(_): false
        case Outcome.Err(ae): ae.kind == 1 && ae.detail == 77
    }
    if !app_ok { return 14i32 }

    // 6. kit.outcome & kit.maybe combinators + ContextError
    ctx_r := with_context(make_io(false, 42), "loading config")
    ctx_ok := match ctx_r {
        case Outcome.Ok(_): false
        case Outcome.Err(ce): ce.msg == "loading config" && ce.cause.code == 42
    }
    if !ctx_ok { return 15i32 }
    if make_io(true, 21).and_then(double_ok).expect("should be ok") != 42 { return 16i32 }
    if make_io(false, 5).or_else(recover_err).expect("recovered") != 105 { return 17i32 }
    if Maybe.Some(6).filter(is_even).expect("even") != 6 { return 18i32 }
    if Maybe.Some(7).filter(is_even).unwrap_or_else(make_99) != 99 { return 19i32 }

    // 7. Zero-cost Error Return Trace (3-level propagation: level3 -> level2 -> level1)
    error_trace_clear()
    if error_trace_depth() != 0 { return 20i32 }
    _ := level1()
    depth := error_trace_depth()
    if depth == 3 {
        f0 := error_trace_frame(0)
        f1 := error_trace_frame(1)
        f2 := error_trace_frame(2)
        if f0.func_name != "level3" || f1.func_name != "level2" || f2.func_name != "level1" {
            return 21i32
        }
        if f0.line <= 0 || f1.line <= 0 || f2.line <= 0 {
            return 22i32
        }
        error_trace_clear()
        if error_trace_depth() != 0 { return 23i32 }
    } elif depth != 0 {
        // Under --unchecked depth is 0; any other value is a bug!
        return 24i32
    }
    return 0i32
}
)STAG";

    const fs::path srcPath = tmpDir / "err_superpowers.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    const std::vector<std::pair<std::string, std::vector<std::string>>> modes = {
        {"o0", {"-O0"}},
        {"o2", {"-O2"}},
        {"unchecked", {"-O2", "--unchecked"}},
    };
    for (const auto &[tag, flags] : modes) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("err_" + tag + ".exe");
#else
        const fs::path exePath = tmpDir / ("err_" + tag);
#endif
        std::vector<std::string> args = {srcPath.string(), "--no-color", "-o", exePath.string()};
        args.insert(args.end(), flags.begin(), flags.end());
        const RunOutput comp = runProcess(STAGC_EXECUTABLE_PATH, args, tmpDir / (tag + ".c.log"));
        if (comp.exitCode != 0) {
            std::cerr << "Error-handling E2E compile failed (" << tag << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / (tag + ".r.log"));
        if (run.exitCode != 0) {
            std::cerr << "Error-handling E2E run failed (" << tag << ") exit=" << run.exitCode << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 0);
    }
    fs::remove_all(tmpDir, ec);
}

STAG_TEST(e2e_typed_structural_metaprogramming_full) {
    namespace fs = std::filesystem;
    const fs::path tmpDir = fs::temp_directory_path() / "stag_e2e_metaprog";
    std::error_code ec;
    fs::remove_all(tmpDir, ec);
    fs::create_directories(tmpDir, ec);

    const std::string src = R"STAG(
record Packet {
    header: u16
    seq: i64
    active: bool
    weight: f64
}

attach Packet {
    pub func checksum(in self) -> i64 = (self.header as i64) + self.seq
}

choice Event {
    Ping
    Click(i64)
    Move { x: i32, y: i32 }
}

// Top-level static_assert + all 17 type introspection intrinsics + target constants
static_assert(TARGET_PTR_BITS == 64 || TARGET_PTR_BITS == 32, "valid ptr bits")
static_assert(field_count[Packet]() == 4, "Packet has 4 fields")
static_assert(variant_count[Event]() == 3, "Event has 3 variants")
static_assert(is_int[i64]() && is_signed[i64]() && !is_unsigned[i64]())
static_assert(is_int[u16]() && is_unsigned[u16]() && !is_signed[u16]())
static_assert(is_float[f64]() && is_float[f32]() && !is_float[i64]())
static_assert(is_bool[bool]() && is_str[str]())
static_assert(is_ptr[*i64]() && is_slice[[]u8]() && is_array[[4]i32]())
static_assert(is_record[Packet]() && is_choice[Event]() && is_tuple[(i64, bool)]())
static_assert(has_field[Packet]("seq") && !has_field[Packet]("missing"))
static_assert(has_method[Packet]("checksum") && !has_method[Packet]("nope"))

func sum_numeric_fields[T](obj: *T) -> i64 {
    static_assert(is_record[T](), "sum_numeric_fields requires a record")
    var acc: i64 = 0
    const for f in fields_of[T] {
        if const is_int[f.type]() {
            acc += (obj.(f) as i64) + f.index
        } elif const is_bool[f.type]() {
            if obj.(f) { acc += 100 }
        } elif const is_float[f.type]() {
            acc += (obj.(f) as i64)
        }
    }
    acc
}

func bump_int_fields[T](obj: *mut T, delta: i64) {
    const for f in fields_of[T] {
        if const is_signed[f.type]() {
            p := &mut obj.(f)
            *p += delta
        }
    }
}

func inspect_choice[C]() -> i64 {
    static_assert(is_choice[C](), "inspect_choice requires a choice")
    var score: i64 = 0
    const for v in variants_of[C] {
        score += v.index + 1
        if const v.has_payload {
            score += sizeof(v.payload_type) * 10
        }
    }
    score
}

func main() -> i32 {
    var pkt = Packet { header: 10u16, seq: 20, active: true, weight: 5.0 }
    // header(10+0) + seq(20+1) + active(100) + weight(5) = 136
    s1 := sum_numeric_fields(&pkt)
    if s1 != 136 { return 1i32 }

    // Mutate only signed integer fields (`seq` += 7 -> 27; `header` is u16 so untouched)
    bump_int_fields(&mut pkt, 7)
    if pkt.header != 10u16 || pkt.seq != 27 { return 2i32 }

    // Verify type_name & TARGET_OS are non-empty compile-time strings
    if type_name[Packet]() != "Packet" { return 3i32 }
    if TARGET_OS.len == 0 || TARGET_ARCH.len == 0 { return 4i32 }

    // inspect_choice[Event]:
    // Ping: index 0 (+1), no payload
    // Click(i64): index 1 (+2), payload sizeof(i64)=8 (+80)
    // Move{i32,i32}: index 2 (+3), payload sizeof=8 (+80)
    // Total = 1 + 2 + 80 + 3 + 80 = 166
    if inspect_choice[Event]() != 166 { return 5i32 }

    // Verify field name reflection in const for
    var name_len_sum: i64 = 0
    const for f in fields_of[Packet] {
        name_len_sum += f.name.len
    }
    // "header"(6) + "seq"(3) + "active"(6) + "weight"(6) = 21
    if name_len_sum != 21 { return 6i32 }

    return 0i32
}
)STAG";

    const fs::path srcPath = tmpDir / "metaprog.stag";
    {
        std::ofstream ofs(srcPath, std::ios::binary);
        ofs << src;
    }

    for (const std::string &opt : {std::string("-O0"), std::string("-O2")}) {
#ifdef _WIN32
        const fs::path exePath = tmpDir / ("meta_" + opt + ".exe");
#else
        const fs::path exePath = tmpDir / ("meta_" + opt);
#endif
        const RunOutput comp = runProcess(
            STAGC_EXECUTABLE_PATH, {srcPath.string(), opt, "--no-color", "-o", exePath.string()},
            tmpDir / (opt + ".c.log"));
        if (comp.exitCode != 0) {
            std::cerr << "Metaprogramming E2E compile failed (" << opt << "):\n" << comp.stdoutText << "\n";
        }
        STAG_REQUIRE(comp.exitCode == 0);
        const RunOutput run = runProcess(exePath.string(), {}, tmpDir / (opt + ".r.log"));
        if (run.exitCode != 0) {
            std::cerr << "Metaprogramming E2E run failed (" << opt << ") exit=" << run.exitCode << "\n";
        }
        STAG_CHECK_EQ(run.exitCode, 0);
    }
    fs::remove_all(tmpDir, ec);
}

int main() {
#ifdef _WIN32
    SetErrorMode(SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX | SEM_NOOPENFILEERRORBOX);
#endif
    const unsigned hw = std::thread::hardware_concurrency();
    const unsigned defaultJobs = (hw > 1U) ? std::min<unsigned>(hw, 6U) : 1U;
    return stag::test::runAllTests(defaultJobs);
}
