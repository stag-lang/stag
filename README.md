<p align="center">
  <img src="logo/Stag.jpeg" alt="Stag Programming Language Logo" width="220" />
</p>

<h1 align="center">Stag</h1>

<p align="center">
  A statically typed systems programming language and LLVM-backed ahead-of-time compiler.
</p>

<p align="center">
  <a href="https://stag-lang.github.io"><img src="https://img.shields.io/badge/Website-stag--lang.github.io-1f2937?style=flat-square" alt="Website" /></a>
  <a href="https://github.com/stag-lang/stag/releases"><img src="https://img.shields.io/github/v/release/stag-lang/stag?style=flat-square&color=0f766e" alt="Latest Release" /></a>
  <a href="https://github.com/stag-lang/stag/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/stag-lang/stag/ci.yml?branch=main&label=CI&style=flat-square" alt="CI Status" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache%202.0-2563eb?style=flat-square" alt="Apache 2.0 License" /></a>
</p>

---

**Website:** [https://stag-lang.github.io](https://stag-lang.github.io)  
**Releases:** [https://github.com/stag-lang/stag/releases](https://github.com/stag-lang/stag/releases)  
**Documentation:** [Language & Compiler Guide](docs/GUIDE.md) | [C++20 Embedding API](docs/EMBEDDING_API.md) | [Contributing Guide](CONTRIBUTING.md)

---

## Overview

Stag compiles brace-delimited source files (`.stag`) ahead-of-time to native machine code via LLVM. Brace-delimited blocks (`{ ... }`) are the sole official Stag syntax (rejected with `E1090` if omitted; legacy indentation/`end` blocks require `--allow-legacy-blocks` and emit `W1001`, with new compiler features supporting braces only). The toolchain ships as two standalone binaries plus an embedded 18-module Standard Kit:

- **`stagc`** — ahead-of-time compiler, native test runner (`--test`), static analysis reporting (`--emit=mem`, `--emit=par`, `--emit=hints`), and canonical formatter (`--fmt-experimental`, currently beta).
- **`stag-lsp`** — Language Server Protocol implementation providing real-time diagnostics, hover types, go-to-definition, document symbols, semantic tokens, inlay hints, and Standard Kit completions.
- **`libstag_lib` + `<stag/Stag.hpp>`** — embeddable C++20 compiler library exposing lexing, parsing, semantic analysis, HIR lowering, memory/parallelism analysis, formatting, and compilation.

### Core Capabilities

| Area | Implemented Behavior |
| :--- | :--- |
| **Type System** | Explicit static typing, bidirectional local inference, generics (`record`, `choice`, `trait`, `attach`, `func`), monomorphization, tagged unions (`choice`) with exhaustive `match`, tuples, fixed arrays, fat-pointer slices (`[]T`, `[]mut T`), and UTF-8 `str`. |
| **Memory Model** | Deterministic stack allocation, lexically scoped arena `zone` blocks, RAII `Drop` destructor insertion, `defer` statements, static move/use-after-move and escape analysis (`--emit=mem`), and runtime bounds/overflow/division checks (toggleable via `--unchecked`). |
| **Auto-Parallelism** | Static dependence and reduction analysis (`--par=auto|force|autotune`, `--threads=N|auto`) with LLVM OpenMP/work-stealing runtime dispatch and `--emit=par` proof reports. |
| **C Interop, Direct C Modules & C/C++ Header Export** | Manual `extern func` FFI, `asm`, and `-L`/`-l` linking, plus **[beta]** direct C header/module imports via dynamically loaded `libclang` (`use c "header.h" as m`, `use c <math.h>`) with full C11/GNU11 layout fidelity, macro/inline bitcode bridge, and **[beta]** C11/C++11..23 header generation (`--emit=c-header`, `--emit-c-header`) with compile-time `STAG_STATIC_ASSERT` ABI checks. |
| **Standard Kit** | 18 modules embedded directly inside `stagc` (no external runtime directory required): `alloc`, `args`, `check`, `hash`, `io`, `json`, `list`, `math`, `maybe`, `mem`, `outcome`, `path`, `rand`, `scribe`, `sys`, `table`, `text`, `time`. |
| **Low-Level Systems** | Opt-in (`--unsafe`) scoped computed goto (`dispatch`/`jump`/`dispatch_addr`/`jump_addr`), explicit SIMD vectors (`vec[N]T` + intrinsics), bit manipulation & `bit_cast`, unaligned/volatile/non-temporal/`mem_zero_secure` memory I/O, hardware hints & constant-time select, lock-free atomics, manual `@noalias`/`@restrict`, `@musttail`, and multi-output/`inout`/named/`pure` `asm`. |
| **Formal SMT Verification & Codegen Control** | Optional `--verify-memory=z3` formal SMT-LIB2 memory/bounds/termination/data-race prover (unified with Tier 1 `--unsafe` SIMD/unaligned/atomic/bit-ops/hints, opt-in surgical `--z3-fallback-szsm` for Tier 3 `asm`/`jump_addr`), pure formal contracts (`@requires`, `@ensures`, `@invariant`, `@decreases`, `@assert`, `old`, `valid_ptr`, `valid_range`, `disjoint`, `same_alloc`, `in_bounds`, `forall`), strictly audited `@trusted` boundaries (`W6009` TCB guard), and `@critical` exact unoptimized (`optnone noinline nomerge`) functions and blocks. |
| **Build Performance** | Whole-program reachability tree-shaking & internalization, content-addressed incremental build cache, `--debug` fast split-module codegen, zero-FCA large-aggregate ABI, and automatic `lld` linking when available. |
| **Diagnostics & Testing** | Structured error/warning codes (`E0000`–`E9002`, `W1001`, `W2001`–`W6008`), `--Werror`, built-in crash-isolated `test "..." { ... }` runner (`--test`, `--filter`, `--list`, `--fail-fast`), and an 8-engine coverage-guided, error-path soundness, and direct C-import fuzzer. |

---

## Compilation Pipeline

```mermaid
flowchart LR
    Src["Source (.stag)"] --> Lex["Lexer"]
    Lex --> Parse["Parser (AST)"]
    Parse --> Mod["Module Loader & Embedded Kit"]
    Mod --> Sema["Semantic Analysis & Type Checker"]
    Sema --> Hir["HIR Lowering"]
    Hir --> Mem["Memory & Move Analysis (--emit=mem)"]
    Mem --> Par["Dependence & Parallel Analysis (--emit=par)"]
    Par --> Hints["Advisory Hint Pass (--emit=hints)"]
    Hints --> CG["LLVM IR CodeGen (--emit=ir)"]
    CG --> Opt["LLVM Optimizer (-O0..-O3,-Os,-Oz)"]
    Opt --> Out["Native Binary / Object / Assembly"]
```

---

## Installation

### Automatic Installer (Linux & macOS)

Run the installer script from [stag-lang.github.io](https://stag-lang.github.io) to automatically detect your OS and CPU architecture, fetch the latest release, verify its SHA-256 checksum, and install `stagc` and `stag-lsp`:

```bash
curl -fsSL https://stag-lang.github.io/install.sh | bash
```

### Direct Downloads (`v0.2.0` Pre-Release & Releases)

Download prebuilt installers or portable archives directly below, or browse all releases at [GitHub Releases](https://github.com/stag-lang/stag/releases):

| Platform | Architecture | Installer (Direct Download) | Portable Archive (Direct Download) |
| :--- | :--- | :--- | :--- |
| **Windows** | x86_64 | [stag-setup-0.2.0-windows-x64.exe](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-setup-0.2.0-windows-x64.exe) | [stag-0.2.0-windows-x64.zip](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-0.2.0-windows-x64.zip) |
| **Linux** | x86_64 | [stag-setup-0.2.0-linux-x64](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-setup-0.2.0-linux-x64) | [stag-0.2.0-linux-x64.tar.gz](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-0.2.0-linux-x64.tar.gz) |
| **Linux** | arm64 | [stag-setup-0.2.0-linux-arm64](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-setup-0.2.0-linux-arm64) | [stag-0.2.0-linux-arm64.tar.gz](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-0.2.0-linux-arm64.tar.gz) |
| **macOS** | arm64 | — | [stag-0.2.0-macos-arm64.tar.gz](https://github.com/stag-lang/stag/releases/download/v0.2.0/stag-0.2.0-macos-arm64.tar.gz) |

Verify downloaded artifacts using [SHA256SUMS.txt](https://github.com/stag-lang/stag/releases/download/v0.2.0/SHA256SUMS.txt). Both the Windows and Linux installers place `stagc` on your `PATH` and optionally install `stag-lsp` if selected during setup.

Verify your installation:

```bash
stagc --version
stag-lsp --version
```

### Visual Studio Code Extension

Install the official **Stag Programming Language** extension from the [Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=stag-lang.stag-lang) ([source](https://github.com/stag-lang/stag-vscode)):

```bash
code --install-extension stag-lang.stag-lang
```

The extension provides TextMate syntax highlighting for `.stag` files and connects automatically to `stag-lsp` for live diagnostics, hover types, go-to-definition, document symbols, signature help, and Standard Kit completions.

### Build from Source

Prerequisites:
- C++20 compiler (`clang++` 18+ or `g++` 13+)
- CMake 3.20+ and Ninja
- LLVM 20–23 development headers and libraries (`llvm-config`) plus `libclang` (`clang-c/Index.h`) for direct C header imports (`use c`)

#### Linux / macOS

```bash
git clone https://github.com/stag-lang/stag.git
cd stag
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
ctest --test-dir build --output-on-failure
```

#### Windows (MSYS2 UCRT64)

```powershell
# Inside an MSYS2 UCRT64 shell (or with C:\msys64\ucrt64\bin on PATH):
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_COMPILER=clang++
cmake --build build -j
ctest --test-dir build --output-on-failure
```

---

## Quick Start

Create `hello.stag`:

```stag
use kit.io (Console)
use kit.list (List)
use kit.text (Text)

func sum_squares(xs: []i64) -> i64 {
    var total: i64 = 0
    for i in 0..xs.len {
        total += xs[i] * xs[i]
    }
    total
}

func main() -> i32 {
    var nums = List[i64].new()
    for i in 1..6 {
        nums.push(i)
    }
    ans := sum_squares(nums.as_slice())
    msg := f"sum of squares(1..5) = {ans}"
    Console.println(msg.as_str())
    0i32
}
```

Compile and run:

```bash
stagc hello.stag -O2 -o hello
./hello
```

Output:

```text
sum of squares(1..5) = 55
```

### Built-in Unit Testing

Any `.stag` file can define `test "<name>" { ... }` blocks executed in crash-isolated subprocesses:

```stag
use kit.check

test "sum of squares matches closed form" {
    var acc: i64 = 0
    for i in 1..11 {
        acc += i * i
    }
    check.eq_i64(acc, 385, "sum(1..10^2)")
}
```

Run tests with:

```bash
stagc --test hello.stag
stagc --test -O2 --filter "squares" hello.stag
```

---

## Command-Line Reference

```text
Usage: stagc [options] <input.stag> [extra.o|extra.a|extra.lib ...]
       stagc --fmt-experimental [-i|--in-place] [--check] [-o <out>] <file.stag> [...]
```

| Flag | Description |
| :--- | :--- |
| `-o <path>` | Output path (`-` writes text emissions to stdout). |
| `-O<0\|1\|2\|3\|s\|z>` | Optimization level (default: `-O0`). |
| `--debug` | Fast incremental debug build (`-O0`, FastISel, parallel partitioned codegen, per-partition object cache). |
| `--no-cache` | Disable the content-addressed incremental build cache. |
| `--cache-dir <dir>` | Override the incremental build cache directory (default: `<out-dir>/.stag-cache`). |
| `--time-passes` | Print per-phase compilation timings to stderr. |
| `--emit=<kind>` | Emit `exe` (default), `obj`, `asm`, `ir`, `c-header` [beta], `ast`, `hir`, `mem`, `smt`, `par`, `hints`, or `tokens`. |
| `--emit-c-header <path>` | `[beta]` Emit a C11/C++11..23 header (`.h`) alongside compilation (`--c-header-prefix`, `--c-header-namespace`). |
| `--verify-memory=<mode>` | Memory verification backend: `szsm` (default) or `z3` (formal SMT-LIB2 prover; supports unified verification with `--unsafe`). |
| `--z3-path=<path>` | Explicit path to the `z3` solver executable for `--verify-memory=z3`. |
| `--z3-timeout=<ms>` | Per-VC Z3 timeout in milliseconds (default: `5000`; `15000` with `--z3-deep`). |
| `--z3-rlimit=<N>` | Per-VC deterministic Z3 resource limit (default: `2000000`; `8000000` with `--z3-deep`). |
| `--z3-deep` | High-effort Z3 mode (`--z3-effort=deep`): deeper splitting, 2-step k-induction, 3-component lexicographic termination, and multi-tactic solver portfolio. |
| `--z3-strict-overflow` | Prove overflow freedom on all integer arithmetic under `--verify-memory=z3`. |
| `--z3-prove-termination` | Prove loop termination for all loops via ranking functions or `@decreases(...)` under `--verify-memory=z3`. |
| `--z3-fallback-szsm` | Under `--verify-memory=z3`, fall back only functions with unverifiable Tier 3 constructs (`asm`, `jump_addr`, pointer `bit_cast`, `simd_gather`/`simd_scatter`) outside `@trusted` to SZSM. |
| `--par[=<mode>]` | Loop auto-parallelization: `off` (default), `auto`, `force`, `autotune`. |
| `--threads=<N\|auto>` | Worker thread count for `--par` (alias: `-j <N\|auto>`). |
| `--cpu=<name\|native>` | Target CPU for SIMD/vectorization (alias: `-mcpu`). |
| `--features=<list>` | Target feature flags such as `+avx2,+fma` (alias: `--mattr`). |
| `--target=<triple>` | Cross-compilation target triple (default: host triple). |
| `-I <dir>` | Add directory to module and C header search path. |
| `--c-include <dir>` | `[beta]` Add C header search directory for `use c` imports. |
| `-D <NAME[=VAL]>` | `[beta]` Define C preprocessor macro for `use c` header imports. |
| `--c-flag <flag>` | `[beta]` Pass extra Clang frontend flag when importing C headers. |
| `--kit-path <dir>` | Override the embedded Standard Kit directory. |
| `--no-kit` | Disable the embedded Standard Kit (freestanding mode). |
| `-L <dir>`, `-l <lib>` | Linker library search path and library linkage. |
| `-g` | Emit DWARF / CodeView debug symbols. |
| `--unchecked` | Disable runtime bounds, overflow, and division trap checks. |
| `--unsafe` | Enable opt-in low-level systems extensions (`dispatch`, `vec[N]T`/SIMD, bit intrinsics, unaligned/volatile/nontemporal I/O, hardware hints, `@noalias`, `@musttail`, multi-output/`inout`/named `asm`, atomics); caller assumes safety responsibility. |
| `--allow-legacy-blocks` | Permit legacy indentation/`end` blocks with warning `W1001` (official syntax is `{ ... }`; new features are brace-only). |
| `--Werror` | Treat all compiler warnings as errors. |
| `--verify-only` | Run frontend, analyses, and LLVM IR verification without emitting output. |
| `--test` | Compile and run `test "..." { ... }` blocks (`--filter`, `--list`, `--fail-fast`). |
| `--fmt-experimental` | `[beta]` Format Stag source into official `{ ... }` brace style and migrate legacy indentation/`end` files (`-i`, `--check`, `--format-config`). |

---

## Standard Kit Modules

All 18 modules are embedded inside `stagc` and verified by dedicated native Stag test suites in [`kit/tests/`](kit/tests/):

| Module | Summary |
| :--- | :--- |
| `kit.alloc` | Typed and raw heap allocation (`alloc_bytes`, `alloc_zeroed`, `realloc_bytes`, `alloc_array`). |
| `kit.args` | Process argument count and indexed retrieval (`count`, `at`, `all`). |
| `kit.check` | Test assertions (`assert`, `ok`, `eq_i64`, `eq_u64`, `eq_str`, `near_f64`, `is_some`, `is_ok`). |
| `kit.hash` | `Hash` trait, streaming `Hasher`, and `hash_of[T: Hash]`. |
| `kit.io` | `Console` I/O, buffered `File` handles, `read_file`, `write_file`, `append_file`, `read_lines`. |
| `kit.json` | Zero-dependency JSON parser (`parse`), DOM (`Json`), typed accessors, and serializer (`stringify`). |
| `kit.list` | Growable RAII dynamic array `List[T]` with slicing, iteration, reversal, and in-place sorting. |
| `kit.math` | Floating-point and integer math (`sin`, `cos`, `sqrt`, `pow`, `hypot`, `clamp`, `gcd`, `lcm`). |
| `kit.maybe` | Generic optional type `Maybe[T]` (`Some`, `None`, `map`, `and_then`, `unwrap_or`, `take`). |
| `kit.mem` | Low-level typed memory primitives (`swap`, `replace`, `bytes_eq`, `bytes_cmp`, `zero`). |
| `kit.outcome` | Generic error type `Outcome[T, E]` (`Ok`, `Err`, `map`, `map_err`, `and_then`, `?` operator). |
| `kit.path` | Cross-platform path joining, parent/filename/stem/extension extraction, and normalization. |
| `kit.rand` | Deterministic Xoshiro256\*\* + SplitMix64 PRNG (`Rng`) with unbiased bounded ranges and `shuffle`. |
| `kit.scribe` | Zero-overhead formatting traits (`Scribe`, `Show`), `to_text`, `format_i64`, `format_f64`, `format_hex`. |
| `kit.sys` | Process exit/abort and portable environment lookup (`env_get`, `env_has`). |
| `kit.table` | Generic open-addressing hash map `Table[K: Eq + Hash, V]` with RAII drop and heterogeneous lookup. |
| `kit.text` | Owned NUL-terminated UTF-8 string `Text` with O(1) `as_cstr()`, slicing, split, replace, and integer parsing. |
| `kit.time` | Monotonic high-resolution `Timer`, `unix_seconds`, `unix_millis`, `sleep_ms`, and `Duration`. |

---

## C++20 Embedding API

External tools, linters, IDEs, and custom build drivers can embed the Stag compiler directly through [`include/stag/Stag.hpp`](include/stag/Stag.hpp):

```cpp
#include <stag/Stag.hpp>
#include <iostream>

int main() {
    stag::api::AnalysisResult res = stag::api::analyzeSource(
        "func add(a: i64, b: i64) -> i64 = a + b\n",
        "snippet.stag");

    if (res.ok()) {
        std::cout << "AST:\n" << stag::api::formatAst(res) << "\n";
    }
    return res.ok() ? 0 : 1;
}
```

See [`docs/EMBEDDING_API.md`](docs/EMBEDDING_API.md) for the complete API specification and CMake integration instructions.

---

## Repository Layout

```text
stag/
├── include/stag/        # Public C++20 compiler & embedding headers (Stag.hpp)
├── src/                 # Lexer, Parser, Sema, HIR, Memory/Par Analysis, LLVM CodeGen, LSP
├── kit/                 # 18 embedded Standard Kit modules
│   └── tests/           # Native Stag test suites covering all 18 kit modules
├── tests/               # C++ unit, end-to-end, API, LSP, and regression fuzz tests
├── tools/fuzzer/        # 8-engine coverage-guided, error-path soundness & C-import fuzzer
├── examples/            # 28 runnable example programs (incl. C FFI and multi-module demos)
├── installer/           # Native Windows and Linux installer builders
├── scripts/             # Tooling scripts (SPDX Apache-2.0 header checker)
├── docs/                # Language guide, C++20 embedding reference, and release notes
└── logo/                # Project branding assets
```

---

## Testing & Verification

Run the full CTest verification suite (`stag_unit_tests`, `stag_e2e_tests` including all 18 Standard Kit suites at `-O0` and `-O2`, and `stag_fuzz_tests`):

```bash
ctest --test-dir build --output-on-failure
```

Build and run the standalone multi-engine compiler fuzzer:

```bash
cmake -S tools/fuzzer -B tools/fuzzer/build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build tools/fuzzer/build -j
./tools/fuzzer/build/stag-fuzz-hunter --runs=20000 --threads=auto
```

---

## Documentation

- [Language & Compiler Guide](docs/GUIDE.md) — syntax, types, memory zones, auto-parallelism, C FFI, Standard Kit, CLI, and LSP reference.
- [C++20 Embedding API](docs/EMBEDDING_API.md) — full reference for `include/stag/Stag.hpp` and tooling integration.
- [Contributing Guide](CONTRIBUTING.md) — development setup, coding conventions, CI gates, and pull request workflow.

---

## License & Third-Party Notices

The Stag compiler (`stagc`), Language Server (`stag-lsp`), C++20 Embedding API (`libstag_lib` / `<stag/Stag.hpp>`), embedded Standard Kit (`kit/`), installers, and documentation are licensed under the [Apache License, Version 2.0](LICENSE).  
Copyright (c) 2026 Stag Language Contributors.

### Third-Party Fuzzer Components

The standalone development fuzzer under `tools/fuzzer/` (not linked into `stagc`, `stag-lsp`, `libstag_lib`, or any released compiler binary) incorporates mutation engines and helper libraries from the following upstream open-source projects, whose original copyright notices and licenses are preserved verbatim under `tools/fuzzer/third_party/`:

| Component | Path | Upstream Project | License |
| :--- | :--- | :--- | :--- |
| **LLVM libFuzzer** | Linked via `compiler-rt` | [LLVM Project](https://llvm.org/docs/LibFuzzer.html) | Apache-2.0 WITH LLVM-exception |
| **Honggfuzz Mangler** | `tools/fuzzer/third_party/honggfuzz/` | [google/honggfuzz](https://github.com/google/honggfuzz) (Google Inc.) | Apache-2.0 |
| **AFL++ Havoc Mutator** | `tools/fuzzer/third_party/aflpp/` | [AFLplusplus/AFLplusplus](https://github.com/AFLplusplus/AFLplusplus) | Apache-2.0 |
| **AFL++ MOpt-Adaptive** | `tools/fuzzer/third_party/mopt/` | [AFLplusplus/AFLplusplus](https://github.com/AFLplusplus/AFLplusplus) | AGPL-3.0-or-later |
| **AFL++ AutoTokens** | `tools/fuzzer/third_party/autotokens/` | [AFLplusplus/AFLplusplus](https://github.com/AFLplusplus/AFLplusplus) | Apache-2.0 |
| **Gramatron PDA Mutator** | `tools/fuzzer/third_party/gramatron/` | [HexHive/Gramatron](https://github.com/HexHive/Gramatron) (via AFL++) | Apache-2.0 |
| **uthash / utarray** | `tools/fuzzer/third_party/gramatron/uthash.h`, `utarray.h` | [troydhanson/uthash](https://troydhanson.github.io/uthash/) | BSD-1-Clause |
