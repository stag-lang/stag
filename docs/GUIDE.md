# Stag Language Reference and Manual

This document is the technical specification and programming manual for the Stag programming language, its compiler (`stagc`), Language Server (`stag-lsp`), Standard Kit (`kit.*`), and C++20 embedding interface (`include/stag/Stag.hpp`).

---

## Table of Contents

1. [Toolchain, Architecture, Installation, and `stag-lsp`](#1-toolchain-architecture-installation-and-stag-lsp)
2. [Lexical Structure, Comments, and Brace Syntax](#2-lexical-structure-comments-and-brace-syntax)
3. [Canonical Formatter (`--fmt-experimental`) and One-Way Legacy Migration](#3-canonical-formatter---fmt-experimental-and-one-way-legacy-migration)
4. [Bindings, Mutability, Constants, and Statics](#4-bindings-mutability-constants-and-statics)
5. [Type System, Coercion, Pointers, Arrays, Slices, and Tuples](#5-type-system-coercion-pointers-arrays-slices-and-tuples)
6. [Operators, Forward Pipe, and Formatted Strings](#6-operators-forward-pipe-and-formatted-strings)
7. [Control Flow and Pattern Matching](#7-control-flow-and-pattern-matching)
8. [Functions, Named and Default Arguments, Closures, and `main`](#8-functions-named-and-default-arguments-closures-and-main)
9. [Records, Unions, Choices, Inline Methods, and `attach`](#9-records-unions-choices-inline-methods-and-attach)
10. [Generics, Traits, Operator Overloading, `const func`, and Typed Structural Metaprogramming](#10-generics-traits-operator-overloading-const-func-and-typed-structural-metaprogramming)
11. [Ownership, Move Semantics, `Drop`, and `defer`](#11-ownership-move-semantics-drop-and-defer)
12. [Sealed Zone and Separation Memory Model (SZSM)](#12-sealed-zone-and-separation-memory-model-szsm)
13. [Automatic Loop Parallelization (`--par`) and Optimization Hints](#13-automatic-loop-parallelization---par-and-optimization-hints)
14. [Error Handling (`Maybe`, `Outcome`, Error Unions, `??`, `or`, `errdefer`, Error Traces)](#14-error-handling-maybe-outcome-error-unions--or-errdefer-error-traces)
15. [Modules and Visibility (`use`, `pub`)](#15-modules-and-visibility-use-pub)
16. [Built-in Crash-Isolated Testing (`test`, `--test`)](#16-built-in-crash-isolated-testing-test---test)
17. [C FFI, Calling Conventions, Inline Assembly, and Intrinsics](#17-c-ffi-calling-conventions-inline-assembly-and-intrinsics)
18. [Embedded Standard Kit (`kit.*`) Complete Reference](#18-embedded-standard-kit-kit-complete-reference)
19. [Runtime Checks, Debugging, Cross-Compilation, Diagnostics, and Emission Outputs](#19-runtime-checks-debugging-cross-compilation-diagnostics-and-emission-outputs)
20. [C++20 Embedding and Tooling API (`stag/Stag.hpp`)](#20-c20-embedding-and-tooling-api-stagstaghpp)
21. [Worked End-to-End Input/Output Specifications](#21-worked-end-to-end-inputoutput-specifications)
22. [Opt-In Low-Level Systems Extensions (`--unsafe`)](#22-opt-in-low-level-systems-extensions---unsafe)
23. [Formal SMT Memory Verification (`--verify-memory=z3`), Contracts, `@trusted`, and `@critical`](#23-formal-smt-memory-verification---verify-memoryz3-contracts-trusted-and-critical)
24. [Diagnostic Code Reference & Editor Integration](#24-diagnostic-code-reference--editor-integration)

---

## 1. Toolchain, Architecture, Installation, and `stag-lsp`

### 1.1 Binaries and Installers

A Stag toolchain installation provides two binaries in `<prefix>/bin`:

- **`stagc`**: ahead-of-time native compiler (LLVM 20+ backend), beta canonical formatter (`--fmt-experimental`) with one-way legacy block migration (`--migrate-legacy`), and crash-isolated test runner (`--test`).
- **`stag-lsp`**: native Language Server Protocol (LSP 3.17) server communicating over stdio using `Content-Length` framed JSON-RPC 2.0 messages.

`stagc` embeds all 18 `kit.*` Standard Kit source modules directly inside the executable. No external runtime or standard library directory is required to compile Stag programs. Final native executable linking invokes `clang` or `gcc` found on `PATH`.

Both Windows (`stag-setup-<version>-windows-x64.exe`) and Linux (`stag-setup-<version>-linux-{x64,arm64}`) installers install `stagc` and prompt the user whether to install `stag-lsp` (via GUI checkbox or interactive terminal prompt, controllable non-interactively via `--with-lsp` / `--no-lsp`). The VS Code extension (`stag-vscode`) is maintained and distributed separately via the VS Code Marketplace.

### 1.2 Compiler Pipeline Architecture

```mermaid
flowchart TD
    SRC["UTF-8 Source Files (.stag) + Embedded kit/*.stag"] --> LEX["1. Lexer (Tokens, Comments)"]
    LEX --> PAR["2. Parser (AST, Brace-Only Blocks)"]
    PAR --> MOD["3. ModuleLoader (Transitive 'use' Graph)"]
    PAR --> FMT["Formatter (Beta, Canonical 4-Space Braces + --migrate-legacy)"]
    MOD --> SEMA["4. SemanticAnalyzer + ConstEval (Types, Generics, Traits, Moves, HIR)"]
    SEMA --> SZSM["5. MemoryAnalyzer (SZSM Escape/Borrow Proofs + Auto-Parallelizer)"]
    SZSM --> HINTS["6. HintAnalyzer (Auto Hints + Contradiction Warnings W6001..W6008)"]
    HINTS --> CG["7. LLVM CodeGen + ParRuntime (Verified LLVM IR + DWARF/CodeView)"]
    CG --> OPT["8. LLVM PassBuilder Optimizer (-O0..-O3/-Os/-Oz, TargetIRAnalysis, SIMD)"]
    OPT --> BE["9. Backend (.o / .s) + Native Linker (Executable)"]
```

Each intermediate representation can be inspected directly via `--emit=<kind>`:

| `--emit` Value | Pipeline Stage | Output Format |
|---|---|---|
| `tokens` | Stage 1 (`Lexer`) | Tab-separated `line:col`, token kind, and lexeme |
| `ast` | Stage 2 (`Parser`) | Indented textual AST dump |
| `hir` | Stage 4 (`SemanticAnalyzer`) | Typed HIR with local IDs, types, and desugared control flow |
| `mem` | Stage 5 (`MemoryAnalyzer` / `Z3MemoryVerifier`) | Interprocedural effect summaries, parameter attributes, loop proofs, or formal Z3 verification certificate |
| `smt` | Stage 5 (`Z3MemoryVerifier`) | Complete SMT-LIB2 verification transcript with verdicts, timings, and counterexamples |
| `par` | Stage 5 (`MemoryAnalyzer` + `--par`) | Per-loop parallelization decisions, cost estimates, and sequential fallback reasons |
| `hints` | Stage 6 (`HintAnalyzer`) | Manual and automatically inferred function/branch/loop optimization hints |
| `ir` | Stage 7–8 (`CodeGen` + `Optimizer`) | Verified LLVM IR text (`.ll`) |
| `c-header` | Stage 4–9 (`CHeaderGen`) | **[beta]** Self-contained C11/C++11..23 header (`.h`) with `STAG_STATIC_ASSERT` ABI checks |
| `asm` | Stage 9 (`Backend`) | Target machine assembly (`.s`) |
| `obj` | Stage 9 (`Backend`) | Native relocatable object file (`.o` / `.obj`) |
| `exe` *(default)* | Stage 9 (`Backend` + Linker) | Native linked executable |

### 1.3 Compiler Invocation

```sh
stagc main.stag -o main                         # compile with -O0 (default)
stagc main.stag -O2 -o main                     # compile with LLVM -O2
stagc main.stag -O3 --cpu=native -o main        # target host CPU & full LLVM SIMD vectorization
stagc main.stag -O3 --cpu=native --features=+avx2,+fma -o main
stagc main.stag --emit=ir -O2 -o -              # emit LLVM IR to stdout
stagc main.stag --emit=asm -O2 -o m.s           # emit target assembly
stagc main.stag --emit=obj -O2 -o m.o           # emit object file
stagc main.stag --emit=ast -o -                 # dump parsed AST
stagc main.stag --emit=hir -o -                 # dump typed HIR
stagc main.stag --emit=mem -o -                 # dump SZSM memory certificates
stagc main.stag --emit=par --par=auto -o -      # dump loop parallelization proofs
stagc main.stag --emit=hints -o -               # dump manual and auto-inferred optimization hints
stagc main.stag --emit=tokens -o -              # dump lexer token stream
stagc main.stag --Werror --verify-only          # treat all warnings as errors and verify IR only
stagc --test main.stag                          # build and run all `test "..."` blocks with crash isolation
```

Complete CLI flag summary:

| Flag | Arguments / Default | Description |
|---|---|---|
| `-o <path>` | `-` for stdout on text emits | Output file path. |
| `-I <dir>` | repeatable | Add directory to `use` module search path. |
| `--kit-path <dir>` | embedded kit by default | Override the embedded Standard Kit (`kit.*`) directory on disk. |
| `--no-kit` | off | Disable the embedded Standard Kit (freestanding compilation). |
| `-L <dir>` / `-l <lib>` | repeatable | Forward linker search paths and libraries to the native linker. |
| `--emit=<kind>` | `exe` | Select output stage (`exe`, `obj`, `asm`, `ir`, `c-header` [beta], `ast`, `hir`, `mem`, `smt`, `par`, `hints`, `tokens`). |
| `--emit-c-header=<path>` | off | **[beta]** Emit a C11/C++11..23 header (`.h`) alongside normal object/executable/verify compilation (`-` for stdout). |
| `--c-header-prefix=<PREFIX>` | file stem | **[beta]** Custom uppercase include-guard prefix (`STAG_<PREFIX>_H`) for generated C/C++ headers. |
| `--c-header-namespace=<ns>` | `stag` | **[beta]** Optional C++ namespace wrapping exported C++ helpers and `using` re-exports in generated headers. |
| `--verify-memory=<mode>` | `szsm` | Memory verification backend: `szsm` (default static analyzer) or `z3` (formal SMT-LIB2 proof engine; supports unified verification with `--unsafe`). |
| `--z3-only=<pattern>` | all functions | Repeatable / comma-separated substring filter under `--verify-memory=z3`; only matching functions are verified by Z3 while non-matching functions use SZSM. |
| `--z3-path=<path>` | auto-discovered | Explicit path to the `z3` executable for `--verify-memory=z3`. |
| `--z3-timeout=<ms>` | `2000` (`15000` with `--z3-deep`) | Per-VC Z3 solver timeout in milliseconds (clamped to `50..60000`). |
| `--z3-deep` | off | Enable high-effort verification: deeper VC case splitting (`depth=6`), 2-step k-induction invariant recovery, 16-round Houdini, 3-component lexicographic termination, multi-tactic Z3 portfolio, and hard `E4018` errors on solver `Unknown`/timeout. |
| `--z3-strict-unknown` | off | Treat solver `Unknown`/timeout as a hard `E4018` error even in standard mode (without `--z3-strict-unknown` or `--z3-deep`, standard mode falls back per-function to SZSM with warning `W4001`; real disproved violations `E4012..E4017` always remain hard errors). |
| `--z3-strict-overflow` | off | Require Z3 to prove absence of signed/unsigned integer overflow on all arithmetic, not only index/offset/size expressions. |
| `--z3-prove-termination` | off | Require Z3 to prove loop termination for every loop via ranking functions or explicit `@decreases(...)` measures (`E4018` on failure). |
| `--z3-fallback-szsm` | off | Under `--verify-memory=z3`, fall back only functions containing unverifiable Tier 3 constructs (`asm`, `jump_addr`, pointer-producing `bit_cast`, `simd_gather`/`simd_scatter`) outside `@trusted` to SZSM instead of emitting `E4018`. |
| `-v`, `--verbose` | off | Print live per-function Z3 verification progress, VC counts, verdicts, and millisecond timings to `stderr`. |
| `--unsafe` | off | Enable opt-in low-level systems extensions (Section 22); verified automatically by Z3 under `--verify-memory=z3` for Tier 1 constructs. |
| `-O<level>` | `-O0` | LLVM optimization pipeline: `0`, `1`, `2`, `3`, `s`, `z`. |
| `--debug` | off | Fast incremental debug build: `-O0`, LLVM FastISel, parallel `SplitModule` codegen, and per-partition SHA-256 object caching while retaining full semantic, memory, and runtime safety checks. |
| `--no-cache` | off | Disable the content-addressed incremental object cache. |
| `--cache-dir <dir>` | `<out-dir>/.stag-cache` | Override the directory used for cached manifests and object files. |
| `--time-passes` | off | Print per-phase compilation timings (`parse`, `sema`, `mem`, `hints`, `codegen`, `opt`, `backend`, `link`) to stderr. |
| `--cpu=<name\|native>` | host generic | Target CPU model for codegen and SIMD vectorization. |
| `--features=<list>` | empty | Comma-separated LLVM CPU feature flags, e.g. `+avx2,+fma`. |
| `--par[=<mode>]` | `off` | Auto-parallelizer mode: `off`, `auto`, `force`, `autotune`. |
| `--threads=<N\|auto>` | `auto` | Worker thread count (`1..64`) for `--par` (alias `-j`). |
| `--Werror` | off | Promote all warnings (`W2xxx`, `W4001`, `W6xxx`) to hard errors. |
| `-g` | off | Emit DWARF v4 (ELF/Mach-O/MinGW) or CodeView (MSVC) debug info. |
| `--unchecked` | off | Disable runtime bounds, division, and integer overflow traps, as well as zero-cost error return trace recording. |
| `--target=<triple>` | host triple | Cross-compilation LLVM target triple. |
| `--verify-only` | off | Run frontend, analyzers, and LLVM IR verifier without writing output artifacts. |
| `--test` | off | Compile and execute `test "..." { ... }` blocks in crash-isolated subprocesses. |
| `--filter <substr>` | empty | With `--test`, run only tests whose name contains `<substr>`. |
| `--list` | off | With `--test`, print discovered test names without executing them. |
| `--fail-fast` | off | With `--test`, stop on the first failing test. |
| `--fmt-experimental` | off | **[beta]** Canonical brace-only formatter (`-i`/`--in-place`, `--check`, `-o`). |
| `--migrate-legacy` | off | **[beta]** Used with `--fmt-experimental` to perform one-way translation of legacy indentation (`:`) and `end`-delimited `.stag` files into `{ ... }` braces. |
| `--no-color` | off | Disable ANSI escape sequences in diagnostics. |
| `--version` / `-h`, `--help` | — | Print version string or usage help. |

### 1.4 Language Server (`stag-lsp`) and VS Code

`stag-lsp` links directly against `stag_lib` (`Lexer`, `Parser`, `ModuleLoader`, `SemanticAnalyzer`, `MemoryAnalyzer`, `HintAnalyzer`, and `Formatter`).

```mermaid
sequenceDiagram
    participant IDE as VS Code (stag-vscode)
    participant LSP as stag-lsp (stdio JSON-RPC 2.0)
    participant FE as stag_lib Frontend + Analyzers
    IDE->>LSP: initialize (rootUri, capabilities)
    LSP-->>IDE: serverInfo (stag-lsp) + capabilities
    IDE->>LSP: textDocument/didOpen / didChange
    LSP->>FE: Lex -> Parse -> ModuleLoader -> Sema -> SZSM -> Hints
    FE-->>LSP: AnalysisSnapshot (cached last-good HIR + live diagnostics)
    LSP-->>IDE: textDocument/publishDiagnostics
    IDE->>LSP: textDocument/completion (triggers: '.', '@', '(')
    LSP-->>IDE: CompletionList (kit modules, fields, methods, locals, hints)
    IDE->>LSP: textDocument/hover / definition / signatureHelp / formatting
    LSP-->>IDE: Markdown hover / Location (incl. materialized kit/*.stag) / TextEdits
```

Capabilities:

- **Live Diagnostics** (`textDocument/publishDiagnostics`): runs on open, change, and save across syntax, type checking, move checking, SZSM escape/borrow analysis, must-use warnings (`W2009`), and optimization hint checks (`W6001..W6009`).
- **Autocomplete** (`textDocument/completion`, triggers `.`, `@`, and `(`):
  - `@`: completes optimization hints and verification contracts (`@inline`, `@noinline`, `@hot`, `@cold`, `@pure`, `@likely`, `@unlikely`, `@vectorize`, `@novectorize`, `@unroll`, `@nounroll`, `@parallel`, `@noparallel`, `@hint`, `@noalias`, `@restrict`, `@musttail`, `@trusted`, `@critical`, `@requires`, `@ensures`, `@invariant`, `@decreases`, `@assert`, `@nonnull`, `@bounds`, `@disjoint`).
  - `use ` / `use kit.`: completes all 18 embedded Standard Kit modules (`alloc`, `args`, `check`, `hash`, `io`, `json`, `list`, `math`, `maybe`, `mem`, `outcome`, `path`, `rand`, `scribe`, `sys`, `table`, `text`, `time`).
  - `use kit.json (`: completes exported `pub` symbols of the module.
  - `<module>.`: completes exported functions, records, choices, traits, constants, and statics with full Stag signatures (e.g. `Outcome[Text, i32]`).
  - `<Type>.`: completes choice variants and static/associated methods (including generic types such as `List[i64].`).
  - `<expr>.`: resolves the receiver's inferred HIR type (preserving the last valid type-checked snapshot while editing an incomplete line), auto-unwraps `*T` / `*mut T`, and completes record fields, attached/trait methods, slice/string `.len`/`.ptr`, zone methods, and tuple indices `.0`, `.1`, ...
  - General scope: in-scope locals and parameters with inferred types, module declarations, selective imports, keywords (including `errdefer`, `or`, `static_assert`, `fields_of`, `variants_of`), compile-time target constants (`TARGET_OS`, `TARGET_ARCH`, `TARGET_PTR_BITS`), primitive types, and intrinsics (including type introspection intrinsics).
- **Hover** (`textDocument/hover`): displays inferred types for locals, parameters, expressions, fields, and constants; full signatures for functions and methods; full field/variant layouts for records, choices, and traits; and documentation for primitive types, attributes, and intrinsics.
- **Go-to-Definition** (`textDocument/definition`): jumps to local bindings, parameters, functions, methods, records, choices, traits, fields, variants, constants, statics, and `use` targets. Embedded `kit/*.stag` modules are materialized into a versioned temporary directory (`<temp>/stag-lsp-kit-<version>/kit/...`) so Go-to-Definition opens Standard Kit sources directly in the editor.
- **Signature Help** (`textDocument/signatureHelp`, triggers `(` and `,`): shows active parameter position inside function and method calls.
- **Document Symbols** (`textDocument/documentSymbol`): hierarchical outline of declarations, fields, variants, methods, and `test` blocks.
- **Formatting** (`textDocument/formatting`): runs the built-in canonical Stag formatter (beta; CLI flag `stagc --fmt-experimental`).

Binary discovery order in `stag-vscode`:
1. Explicit `stag.lsp.path` setting (if non-empty and exists).
2. `stag-lsp` / `stag-lsp.exe` on `PATH`.
3. Standard install locations:
   - Windows: `%LOCALAPPDATA%\Stag\bin\stag-lsp.exe`, `%ProgramFiles%\Stag\bin\stag-lsp.exe`, `%USERPROFILE%\.stag\bin\stag-lsp.exe`
   - Linux / macOS: `~/.local/bin/stag-lsp`, `~/.stag/bin/stag-lsp`, `/usr/local/bin/stag-lsp`, `/usr/bin/stag-lsp`

VS Code settings exposed by `stag-vscode`:

| Setting | Default | Description |
|---|---|---|
| `stag.lsp.enabled` | `true` | Enable or disable `stag-lsp`. |
| `stag.lsp.path` | `""` | Explicit path to `stag-lsp` executable; auto-detected when empty. |
| `stag.lsp.allowUnsafeLowLevel` | `false` | Pass `--unsafe` to `stag-lsp` for opt-in low-level systems extensions. |

Command palette entry: `Stag: Restart Language Server` (`stag.restartLsp`).

---

## 2. Lexical Structure, Comments, and Brace Syntax

### 2.1 Encoding and Whitespace

- Source files must be valid UTF-8 (an optional leading UTF-8 BOM is accepted).
- Non-ASCII bytes are valid inside string literals and comments, and rejected in identifiers/operators (`E0001`, `E0010`).
- Indentation is insignificant whitespace; blocks are delimited exclusively by `{ ... }`.
- A trailing backslash `\` immediately followed by a newline performs explicit line continuation.
- Inside parentheses `(...)` and brackets `[...]`, newlines are ignored so multi-line expressions and parameter lists can wrap freely.

### 2.2 Comments

- Line comments: `// ...` until end of line.
- Nestable block comments: `/* ... /* nested */ ... */`. Unterminated block comments emit `E0002`.

### 2.3 Literals

- **Integers**: decimal (`42`, `1_000_000`), hexadecimal (`0xFF`, `0x10_u64`), binary (`0b1010_0101`), octal (`0o755`). Optional type suffix: `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`. Un-suffixed integer literals default to `i64` unless constrained by context.
- **Floats**: `3.14`, `1e-9`, `2.5E+4`, optional suffix `f32` or `f64` (default `f64`).
- **Booleans**: `true`, `false`.
- **Null pointer**: `null`.
- **Strings**: `"..."` supporting `\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\0`, and `\xHH`. Type is `str`.
- **Formatted strings**: `f"..."` (see Section 6.3).

### 2.4 Reserved Keywords

`func`, `extern`, `use`, `pub`, `attach`, `trait`, `for`, `in`, `self`, `defer`, `errdefer`, `record`, `union`, `choice`, `const`, `static`, `var`, `mut`, `if`, `elif`, `then`, `else`, `match`, `case`, `loop`, `while`, `do`, `zone`, `pass`, `break`, `continue`, `return`, `as`, `asm`, `sizeof`, `alignof`, `static_assert`, `true`, `false`, `null`, `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, `f32`, `f64`, `bool`, `unit`, `never`, `str`.

`or`, `test`, `packed`, `type`, `fields_of`, and `variants_of` are contextual and may still be used as normal variable or field identifiers where unambiguous.

### 2.5 Brace-Only Block Syntax (`{ ... }`)

Brace-delimited blocks (`{ ... }`) are the **sole syntax** of Stag. Legacy indentation-based (`:`) and `end`-terminated blocks have been removed from the compiler and are rejected unconditionally with compile error `E1090`. Semicolons `;` are optional statement terminators (and may be used to separate multiple statements on a single line).

```stag
func clamp(x: i64, hi: i64) -> i64 {
    if x < 0 {
        return 0
    } elif x > hi {
        return hi
    }
    x
}
```

Empty blocks use `{}`. Single-line `match` arms (`case Pattern: expr`) remain valid inside brace-delimited `match expr { ... }` blocks.

---

## 3. Canonical Formatter (`--fmt-experimental`) and One-Way Legacy Migration

Stag provides a fixed-style canonical formatter (`stagc --fmt-experimental`, currently marked **beta**; passing `--fmt` alone exits with status `2` and prints a beta notice). There is no `format.json` configuration file: all formatted code uses one uniform style (4-space indentation, `{ ... }` braces, no trailing semicolons, and a final trailing newline), similar to `gofmt`.

### 3.1 Formatter Modes

The formatter performs exactly two operations:

1. **Canonical Formatting**: parses valid brace-delimited `.stag` source and emits canonical 4-space `{ ... }` formatting. Before returning output, `formatSource` performs an internal strict re-parse verification (`E1999`) so valid inputs are never corrupted.
2. **One-Way Legacy Migration (`--migrate-legacy`)**: translates pre-brace `.stag` files written with legacy indentation (`:`) or `end`-delimited blocks **one-way** into canonical `{ ... }` brace syntax. Reverse conversion (to indentation or `end`) is intentionally unsupported.

```sh
stagc --fmt-experimental file.stag                         # canonical format to stdout
stagc --fmt-experimental -i file1.stag file2.stag          # format files in place
stagc --fmt-experimental --check file.stag                 # exit non-zero if formatting differs
stagc --fmt-experimental --migrate-legacy -i old.stag      # one-way legacy -> brace migration in place
stagc --fmt-experimental --migrate-legacy -o new.stag old.stag
```

**One-Way Migration Example (`stagc --fmt-experimental --migrate-legacy -o - old.stag`):**

Input (legacy indentation or `end` syntax):
```stag
func add(a: i64, b: i64) -> i64:
    var res: i64 = a + b
    return res
```

Output (canonical `{ ... }` Stag):
```stag
func add(a: i64, b: i64) -> i64 {
    var res: i64 = a + b
    return res
}
```

---

## 4. Bindings, Mutability, Constants, and Statics

### 4.1 Local Bindings

- **Immutable binding (`:=`)**:
  ```stag
  x := 42             // inferred i64
  y: u32 := 10u32     // explicit type annotation
  ```
- **Mutable binding (`var`)**:
  ```stag
var count = 0
var total: f64 = 0.0
count += 1
```
- Unused immutable variables trigger `W2001`; mutable `var` bindings that are never mutated trigger `W2003`. Prefixing a name with `_` (e.g. `_tmp := ...`) or discarding via `_ := expr` suppresses unused warnings.
- Local variables may shadow outer bindings in inner scopes.

### 4.2 Compile-Time Constants (`const`)

```stag
pub const MAX_BUFFER: i64 = 4096
const MASK: u64 = (1u64 << 16u64) - 1u64
```

`const` declarations require an explicit type and an initializer evaluable at compile time (including calls to `const func`). They are inlined as compile-time constants and have no runtime storage address.

### 4.3 Module Globals (`static` and `static var`)

```stag
static VERSION_MAJOR: i32 = 0i32
// immutable, placed in .rodata
static var REQUEST_COUNT: i64 = 0
// mutable, placed in .data
```

`static` initializers must be compile-time constant expressions. Mutable `static var` globals are reset per test subprocess under `stagc --test`.

---

## 5. Type System, Coercion, Pointers, Arrays, Slices, and Tuples

### 5.1 Primitive Types

| Type | Width / Representation |
|---|---|
| `i8`, `i16`, `i32`, `i64` | Two's-complement signed integers (8, 16, 32, 64 bits). |
| `u8`, `u16`, `u32`, `u64` | Unsigned integers (8, 16, 32, 64 bits). |
| `f32`, `f64` | IEEE-754 single and double precision floating point. |
| `bool` | 1-byte boolean (`true` / `false`). |
| `unit` | Zero-sized empty type `()`. |
| `never` | Bottom type for diverging expressions (`return`, `break`, `continue`, `trap()`). Coerces to any expected type. |
| `str` | Fat pointer `{ ptr: *u8, len: i64 }` referencing immutable UTF-8 bytes. |

### 5.2 Lossless Widening Coercion vs Explicit Casts (`as`)

Stag performs implicit numeric widening **only** when the conversion is mathematically injective (lossless across the entire source domain):

- Signed widening: `i8 -> i16 -> i32 -> i64`
- Unsigned widening: `u8 -> u16 -> u32 -> u64`
- Unsigned to wider signed: `u8 -> i16 | i32 | i64`, `u16 -> i32 | i64`, `u32 -> i64`
- Float widening: `f32 -> f64`

Narrowing (`i64 -> i32`), sign changes (`i64 -> u64`), and integer/float conversions (`i64 -> f64`, `f64 -> i64`) are never implicit and require an explicit `as` cast:

```stag
a: i8 := 10i8
b: i64 := a          // valid lossless widening
c: i32 := b as i32   // explicit narrowing cast
d: f64 := b as f64   // explicit int-to-float cast
```

### 5.3 Pointers (`*T`, `*mut T`)

- Immutable pointer: `*T`, created with `&place`.
- Mutable pointer: `*mut T`, created with `&mut place` (requires a mutable binding or mutable dereference).
- Dereference: `*ptr` (reading or writing `*ptr = val` for `*mut T`).
- Automatic dereference on field access and method calls: `p.field` and `p.method()` work directly on `*T` and `*mut T`.
- Safe implicit mutability downgrade: `*mut T` coerces automatically to `*T`, and `[]mut T` coerces automatically to `[]T`.
- Null pointer: `null as *T` or `null as *mut T`. Comparing `p == null` / `p != null` is supported directly.

### 5.4 Fixed-Size Arrays (`[N]T`) and Slices (`[]T`, `[]mut T`)

```stag
var arr: [4]i64 = [1, 2, 3, 4]
zeros := [0u8; 64]           // repeat syntax: 64 bytes of 0u8
s: []i64 := arr[1..3]        // half-open slice [1, 3) -> elements 2, 3
si: []i64 := arr[1..=3]      // inclusive slice [1, 3] -> elements 2, 3, 4
all: []mut i64 := arr[..]    // full mutable slice
n := s.len                   // i64 element count
p := s.ptr                   // *i64 data pointer
```

Indexing `arr[i]` and slicing `arr[lo..hi]` perform runtime bounds checks unless `--unchecked` is passed.

### 5.5 Anonymous Tuples and Recursive Destructuring

```stag
func divmod(a: i64, b: i64) -> (i64, i64) {
    (a / b, a % b)
}

func demo() {
    pair := divmod(17, 5)
    q := pair.0
    r := pair.1
    // Destructuring with nested tuples, mutability, and wildcards
    nested := (10, (20, 30))
    (var a, (_, b)) := nested
    a += b
}
```

Tuple elements are tracked independently by SZSM separation analysis (`t.0` and `t.1` are disjoint places) and support moving `Drop` elements out cleanly without double-drop.

---

## 6. Operators, Forward Pipe, and Formatted Strings

### 6.1 Operator Precedence (Highest to Lowest)

1. Postfix: `x.f`, `x.m(...)`, `x[i]`, `x[a..b]`, `f(...)`, `x?`
2. Unary: `-x`, `!x`, `~x`, `&x`, `&mut x`, `*x`, `sizeof(T)`, `alignof(T)`
3. Cast: `x as T`
4. Multiplicative: `*`, `/`, `%`
5. Additive: `+`, `-`
6. Bitwise shift: `<<`, `>>`
7. Bitwise AND: `&`
8. Bitwise XOR: `^`
9. Bitwise OR: `|`
10. Range: `a..b`, `a..=b`
11. Forward pipe: `a |> f`
12. Comparison: `==`, `!=`, `<`, `<=`, `>`, `>=`
13. Logical AND: `&&` (short-circuiting)
14. Logical OR: `||` (short-circuiting)
15. Assignment: `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`

### 6.2 Forward Pipe (`|>`)

`x |> f` passes `x` as the first argument to `f(x)`; `x |> f(a, b)` passes `x` as the first argument `f(x, a, b)`.

```stag
use kit.math

res := -12 |> math.abs_i64 |> math.clamp_i64(0, 10) // 10
```

### 6.3 Formatted Strings (`f"..."`)

`f"..."` builds an owned `kit.text.Text` value by formatting interpolated `{expr}` segments using `kit.scribe.Show` (implemented for primitives, `bool`, `str`, `Text`, and any user type implementing `Show`). Escaped braces are written `{{` and `}}`.

```stag
use kit.text (Text)

name := Text.from_str("stag")
n := 42
msg := f"lang={name}, n={n}, {{ok}}" // borrows `name` without moving it
```

---

## 7. Control Flow and Pattern Matching

### 7.1 `if` / `elif` / `else`

`if` is an expression. An inline expression form uses `then`:

```stag
sign := if x < 0 then -1 elif x > 0 then 1 else 0
val := if ready then compute() else 0
```

### 7.2 `match` / `case`

Subject matching supports integers, booleans, strings, choice variants (unit, tuple, and record variants), and `else:` wildcard arms:

```stag
choice Shape {
    Empty
    Circle(f64)
    Rect { w: f64, h: f64 }
}

func area(s: *Shape) -> f64 {
    match s {
        case Shape.Empty: 0.0
        case Shape.Circle(r): 3.14159265 * *r * *r
        case Shape.Rect { w, h }: *w * *h
    }
}
```

- **Borrowed pointer matching**: matching a `*Choice` or `*mut Choice` binds payload fields as `*Payload` / `*mut Payload` without moving or copying owned `Drop` payloads.
- **Opt-in pattern dereference (`*v`)**: for non-`Drop` payloads inside `*Choice`, `case Shape.Circle(*r):` binds `r: f64` directly by value.
- **Guarded `match:` (subjectless)**:
  ```stag
grade := match {
    case score >= 90: "A"
    case score >= 80: "B"
    else: "C"
}
```

### 7.3 Loops, Ranges, and Labels

```stag
// Counted range loops
for i in 0..10 {
    work(i)
}

for i in 0..=10 {
    work(i)
}

// Slice iteration
for elem in slice {
    use(elem)
}

// Iterator protocol (any type with `next(mut self) -> Maybe[Item]`)
for entry in table.iter() {
    use(entry.key, entry.val)
}

// While and infinite loops
while cond {
    step()
}

val := @outer: loop {
    for i in 0..10 {
        if i == 7 {
            break @outer i * 10
        }
    }
}
```

### 7.4 Block Expressions (`do { ... }`)

`do { ... }` introduces a scoped block expression whose value is its final expression:

```stag
res := do {
    tmp := a + b
    tmp * 2
}
```

---

## 8. Functions, Named and Default Arguments, Closures, and `main`

### 8.1 Functions

```stag
func add(a: i64, b: i64) -> i64 {
    a + b
}

// Single-expression shorthand
func square(x: i64) -> i64 = x * x
```

### 8.2 Named and Default Arguments

Parameters may declare default values (any expression valid in default position). Call sites may pass arguments positionally or by name (`param = value`) in any order after positional arguments, across free functions, methods, and generic calls (`E2170..E2173`):

```stag
func connect(host: str, port: i64 = 8080, retries: i64 = 3) -> i64 {
    port + retries
}

func demo() {
    a := connect("localhost")
    b := connect("localhost", retries=5)
    c := connect(port=443, host="example.com")
}
```

Named arguments are not allowed on indirect function-pointer calls (`E2151`).

### 8.3 Function Pointers and Closures

```stag
func apply(x: i64, f: func(i64) -> i64) -> i64 = f(x)

func demo() -> i64 {
    apply(20, func(v: i64) -> i64 = v + 2)
}
```

Stateless closures convert directly to `func(...) -> ...` function pointers.

### 8.4 `main` Entry Point

`main` may take either no parameters or CLI arguments as `[]str`, and return `i32` or `unit`:

```stag
func main() -> i32 {
    0i32
}

func main(argv: []str) -> i32 {
    if argv.len > 1 {
        0i32
    } else {
        1i32
    }
}
```

---

## 9. Records, Unions, Choices, Inline Methods, and `attach`

### 9.1 Records and Unions

```stag
pub record Vec2 {
    x: f64
    y: f64

    pub func zero() -> Vec2 = Vec2 { x: 0.0, y: 0.0 }

    pub func dot(in self, other: Vec2) -> f64 = self.x * other.x + self.y * other.y

    pub func scale(mut self, k: f64) {
        self.x *= k
        self.y *= k
    }
}
```

Receiver kinds:
- `in self`: immutable borrow (`*Self`)
- `mut self`: mutable borrow (`*mut Self`)
- `self`: move / by-value (`Self`)
- No `self`: associated static function (`Vec2.zero()`)

Layout modifiers:
- `extern record Name:` — C ABI struct layout.
- `packed record Name:` — 1-byte packed alignment.
- `union Name:` / `extern union Name:` — overlapping fields (C union layout).
- `extern record Opaque` (bodyless) — opaque foreign struct usable only behind pointers.

### 9.2 Choices (Tagged Unions / ADTs)

```stag
pub choice Token {
    Eof
    Int(i64)
    Ident { start: i64, len: i64 }
}
```

### 9.3 `attach` Blocks

Methods and trait implementations can be written either inline inside `record`/`choice` or externally via `attach`:

```stag
attach Vec2 {
    pub func len_sq(in self) -> f64 = self.x * self.x + self.y * self.y
}
```

---

## 10. Generics, Traits, Operator Overloading, `const func`, and Typed Structural Metaprogramming

### 10.1 Parametric Generics (`[T]`)

Stag uses square brackets `[T]` for generic parameters and explicit type arguments everywhere (with bidirectional type inference):

```stag
pub record Pair[A, B] {
    first: A
    second: B
}

attach[A, B] Pair[A, B] {
    pub func new(first: A, second: B) -> Pair[A, B] {
        Pair[A, B] { first: first, second: second }
    }

    pub func map_first[C](in self, f: func(*A) -> C) -> Pair[C, B] {
        Pair[C, B] { first: f(&self.first), second: self.second }
    }
}
```

All generics are monomorphized at compile time with zero runtime heap-wrapping.

### 10.2 Traits, Supertraits, and Associated Types

```stag
pub trait Eq {
    func eq(in self, other: *Self) -> bool
}

pub trait Ord : Eq {
    func cmp(in self, other: *Self) -> i32
}

pub trait Add {
    type Output
    func add(in self, rhs: Self) -> Self.Output
}
```

Conformance uses `attach Type : Trait:`:

```stag
attach Vec2 : Eq {
    func eq(in self, o: *Vec2) -> bool = self.x == o.x && self.y == o.y
}
```

### 10.3 Built-in Operator Overloading Traits

The compiler prelude defines the following traits, which wire directly to operators:

| Trait | Method | Operator |
|---|---|---|
| `Add` (`type Output`) | `add(in self, rhs: Self) -> Self.Output` | `+` |
| `Sub` (`type Output`) | `sub(in self, rhs: Self) -> Self.Output` | `-` |
| `Mul` (`type Output`) | `mul(in self, rhs: Self) -> Self.Output` | `*` |
| `Div` (`type Output`) | `div(in self, rhs: Self) -> Self.Output` | `/` |
| `Rem` (`type Output`) | `rem(in self, rhs: Self) -> Self.Output` | `%` |
| `Neg` (`type Output`) | `neg(in self) -> Self.Output` | unary `-` |
| `Eq` | `eq(in self, other: *Self) -> bool` | `==`, `!=` |
| `Ord : Eq` | `cmp(in self, other: *Self) -> i32` | `<`, `<=`, `>`, `>=` |
| `Index` (`type Output`) | `index(in self, idx: i64) -> *Self.Output` | `x[i]` |
| `IndexMut` | `index_mut(mut self, idx: i64) -> *mut Self.Output` | `x[i] = v` |
| `Drop` | `drop(mut self)` | deterministic scope exit |

### 10.4 Compile-Time Execution (`const func`) and Opportunistic Folding

Functions marked `const func` are evaluated deterministically on the HIR interpreter when called in `const` or `static` initializers, and pure constant expressions are opportunistically folded during compilation (except inside `@critical` functions and `@critical` blocks, which are left untouched):

```stag
const func fib(n: i64) -> i64 {
    if n <= 1 {
        n
    } else {
        fib(n - 1) + fib(n - 2)
    }
}

const FIB40: i64 = fib(40)   // memoized O(N) compile-time evaluation
```

Key properties of the compile-time evaluator (`ConstEval`):
- **Non-Termination Trap Detection (`E2079`)**: detects exact finite-state loop cycles (revisiting the identical local/pointer state at the same loop header) and exact recursive call cycles (direct or mutual recursion with identical pure arguments) immediately with zero false positives, in addition to deterministic step, recursion-depth, and value-cell memory budgets.
- **Pure Call Memoization**: pure `const func` invocations are memoized within each evaluation session so overlapping subproblems (such as recursive `fib(45)`) execute in linear time without exponential blowup.
- **Expanded Constant Domain**: supports compile-time fixed-array and slice slicing (`arr[lo..hi]`, `arr[lo..=hi]`, `arr[..]`), structural `==`/`!=` on arrays, tuples, records, and choices, lexicographic `str` comparisons (`<`, `<=`, `>`, `>=`), and pure hardware math and bit-manipulation intrinsics (`bit_clz`, `bit_ctz`, `bit_popcnt`, `bit_bswap`, `bit_reverse`, `bit_rotl`, `bit_rotr`, `bit_pdep`, `bit_pext`, `bit_cast`, `math_*`, `select_branchless`, `ct_select`).
- **Bounded Opportunistic Folding**: after semantic analysis, side-effect-free constant expressions (including pure `const func` calls with constant arguments) are folded in HIR under tight micro-budgets so compilation latency stays flat and compile-time traps cannot stall builds.

### 10.5 Typed Structural Metaprogramming (Compile-Time Reflection, `if const`, `static_assert`)

Stag provides typed structural metaprogramming directly in semantic analysis—without token macros, preprocessor expansion, or string mixins. All metaprogramming constructs operate on resolved types and constant expressions, preserving IDE tooling, error spans, and deterministic compilation.

#### Compile-Time Assertions (`static_assert`)

`static_assert(cond)` and `static_assert(cond, "message")` are valid both at module top-level and inside function/block bodies. The condition must evaluate to a compile-time `bool` (`E2080` if false or non-constant):

```stag
static_assert(sizeof(i64) == 8, "i64 must be 8 bytes")
static_assert(TARGET_PTR_BITS == 64 || TARGET_PTR_BITS == 32)
```

Built-in compile-time target constants:
- `TARGET_OS: str` (`"windows"`, `"linux"`, `"macos"`, `"freebsd"`, `"unknown"`)
- `TARGET_ARCH: str` (`"x86_64"`, `"aarch64"`, `"x86"`, `"arm"`, `"riscv64"`, `"wasm32"`, `"unknown"`)
- `TARGET_PTR_BITS: i64` (`64` or `32`)

#### Compile-Time Branching (`if const`)

`if const cond { ... } elif const cond2 { ... } else { ... }` evaluates `cond` during semantic analysis and lowers **only** the selected branch. Untaken branches are never type-checked, allowing generic functions to dispatch safely on type properties:

```stag
func zero_or_default[T](x: T) -> i64 {
    if const is_int[T]() {
        x as i64
    } elif const is_bool[T]() {
        if x { 1 } else { 0 }
    } else {
        sizeof(T)
    }
}
```

#### Compile-Time Structural Iteration (`const for` over `fields_of[T]` and `variants_of[T]`)

`const for` unrolls at compile time over the fields of a `record` (`fields_of[T]`) or variants of a `choice` (`variants_of[T]`):

- For `const for f in fields_of[T] { ... }`:
  - `f.name` (`const str`): field name
  - `f.index` (`const i64`): zero-based declaration index
  - `f.is_bitfield` (`const bool`): true for C bitfields
  - `f.type` (compile-time type): usable in type positions (`sizeof(f.type)`, `alignof(f.type)`, `is_int[f.type]()`, `type_name[f.type]()`, local type annotations)
  - `obj.(f)` / `&obj.(f)` / `&mut obj.(f)`: statically typed direct field access on a value or pointer of type `T` (lowers to a normal zero-overhead `FieldAccessExpr`; usable in assignments, borrows, and closures defined inside `const for`)
- For `const for v in variants_of[T] { ... }`:
  - `v.name` (`const str`): variant name
  - `v.index` (`const i64`): zero-based discriminant index
  - `v.has_payload` (`const bool`): whether the variant carries a payload
  - `v.payload_type` (compile-time type): payload type (or `unit` if none; tuple of field types for record-payload variants)
  - Nested `const for`, `if const` / `elif const`, and closures inside `const for` inherit all active outer reflection bindings.

```stag
func sum_int_fields[T](obj: *T) -> i64 {
    var acc: i64 = 0
    const for f in fields_of[T] {
        if const is_int[f.type]() {
            acc += obj.(f) as i64
        }
    }
    acc
}
```

#### Compile-Time Type Introspection Intrinsics

All 17 introspection intrinsics evaluate to compile-time constants usable in `static_assert`, `if const`, `const` initializers, and runtime expressions:

| Intrinsic | Return Type | Meaning |
|---|---|---|
| `type_name[T]()` | `str` | Canonical formatted name of type `T` |
| `field_count[T]()` | `i64` | Number of fields in record `T` |
| `variant_count[T]()` | `i64` | Number of variants in choice or error union `T` |
| `is_int[T]()` | `bool` | `true` for `i8..i64`, `u8..u64` |
| `is_signed[T]()` | `bool` | `true` for `i8..i64` |
| `is_unsigned[T]()` | `bool` | `true` for `u8..u64` |
| `is_float[T]()` | `bool` | `true` for `f32`, `f64` |
| `is_bool[T]()` | `bool` | `true` for `bool` |
| `is_ptr[T]()` | `bool` | `true` for `*U` or `*mut U` |
| `is_slice[T]()` | `bool` | `true` for `[]U` or `[]mut U` |
| `is_array[T]()` | `bool` | `true` for `[N]U` |
| `is_record[T]()` | `bool` | `true` for `record` types |
| `is_choice[T]()` | `bool` | `true` for `choice` and error union types |
| `is_str[T]()` | `bool` | `true` for `str` |
| `is_tuple[T]()` | `bool` | `true` for tuple types |
| `has_field[T]("name")` | `bool` | `true` if record `T` declares field `name` |
| `has_method[T]("name")` | `bool` | `true` if type `T` has attached method `name` |

---

## 11. Ownership, Move Semantics, `Drop`, and `defer`

### 11.1 `Drop` RAII and Move Checking

Any type that implements `Drop` (or contains a field/variant implementing `Drop`, such as `Text`, `List[T]`, `Table[K, V]`, `Json`, `File`) has move semantics:

- Passing or assigning a `Drop` value by value moves ownership; subsequent use emits `E2133`.
- Non-`Drop` values are trivially copyable.
- Compiler-generated recursive drop glue destroys owned fields and active choice variants deterministically in reverse declaration order (LIFO).
- Static drop-flag elision (`AlwaysLive`, `AlwaysMoved`, `Dynamic`) eliminates runtime drop flags whenever liveness is statically known.

### 11.2 `defer` and `defer if`

`defer` schedules a cleanup block to run on every exit from the enclosing block (normal fallthrough, `return`, `break`, `continue`, or `?`), strictly interleaved in LIFO order with local `Drop` destructors:

```stag
func process() -> i64 {
    var ok = false
    defer {
        cleanup_always()
    }
    defer if !ok {
        rollback_on_failure()
    }
    work()
    ok = true
    0
}
```

---

## 12. Sealed Zone and Separation Memory Model (SZSM)

SZSM provides deterministic region allocation and static memory-safety proofs without garbage collection or lifetime annotations.

### 12.1 Lexical Zones (`zone`)

```stag
func build_histogram(data: []i64) -> i64 {
    zone scratch {
        bins := scratch.alloc_zeroed[i64](256)
        for v in data {
            idx := v & 255
            bins[idx] += 1
        }
        var best: i64 = 0
        for i in 0..256 {
            if bins[i] > best {
                best = bins[i]
            }
        }
        best
    }
}
// `scratch` is bulk-reclaimed in O(1) here; all zone-allocated Drop objects are dropped LIFO.
```

Zone operations:
- `z.alloc[T](count: i64) -> []mut T` — uninitialized array allocation in `z`.
- `z.alloc_zeroed[T](count: i64) -> []mut T` — zero-initialized array allocation in `z`.
- `z.new[T](value: T) -> *mut T` — allocates and initializes a single value in `z`.
- `z.bytes(count: i64) -> []mut u8` — raw byte slice in `z`.

Implementation: each `zone` starts with a 4 KB inline stack bump slab (zero syscalls for typical scratch workloads) and spills automatically to chained heap slabs if exceeded.

### 12.2 Borrowed Zone Parameters (`in z: zone`)

Functions may accept a caller's zone without allocating their own:

```stag
func alloc_pair(z: zone, a: i64, b: i64) -> []mut i64 {
    buf := z.alloc[i64](2)
    buf[0] = a
    buf[1] = b
    buf
}
```

### 12.3 Static Safety Proofs and `--emit=mem`

SZSM statically proves memory safety in deterministic linear time:
- **No stack or zone pointer escape (`E4001`, `E4005`, `E4006`)**: pointers/slices originating from a local or `zone` cannot be returned past their owning region or stored into longer-lived globals/outer pointers (including through `ptr_write`, `ptr_write_unaligned`, `ptr_write_volatile`, and `ptr_write_nontemporal`).
- **Separation, non-lexical live borrows, and copy overlap (`E4004`)**: disjoint record fields (`s.a` vs `s.b`), tuple slots (`t.0` vs `t.1`), and symbolic disjoint slices (`arr[0..mid]` vs `arr[mid..n]`) can be mutably borrowed simultaneously, while overlapping mutable arguments, overlapping `mem_copy`, and overlapping C `memcpy`/`strcpy`/`strncpy` calls are rejected.
- **Path-sensitive nullability & C `nonnull` checking (`E4007`)**: refines pointer nullability across `if p != null`, `if p == null { return ... }`, `&&`/`||`, and loop guards; rejects definite null dereferences (`*p`, auto-deref field/index access, `--unsafe` raw/SIMD/atomic loads and stores, indirect calls through null function pointers, and null arguments passed to C `__attribute__((nonnull))` or C stdlib non-null parameters such as `memcpy`, `memmove`, `memset`, `strlen`, `strcmp`).
- **Heap lifetime tracking (`E4008`)**: tracks C heap allocators (`malloc`, `calloc`, `realloc`, `aligned_alloc`, `strdup`) and `free` across local aliases, rejecting definite use-after-free, definite double-free, and passing stack/global/zone pointers to `free` or `realloc`.
- **Interval spatial bounds & C buffer overflow checking (`E4009`)**: propagates integer intervals (including unsigned/signed widths, C bitfield widths, `& mask`, `% K`, `>> K`, and branch guards) and exact C ABI struct/array/allocation capacities (`hasExplicitCLayout` from `libclang`), rejecting provably out-of-bounds array/string/slice accesses and provably overflowing `mem_copy`/`mem_move`/`mem_set`/`mem_zero_secure`/C `memcpy`/`memmove`/`memset`/`memcmp`/`strncpy` transfers.
- **Definite arithmetic traps & `@assert` contradictions (`E4010`)**: rejects statically proved integer division/remainder by zero, signed `INT_MIN / -1`, and statically contradicted `@assert(cond)` checkpoints on reachable paths.
- **Static Drop-Flag Elision**: classifies every `Drop` local as `AlwaysLive`, `AlwaysMoved`, or `Dynamic` to eliminate unnecessary runtime drop flags.
- **LLVM Optimization Attributes & CImport Effects**: fixed-point interprocedural effect inference respects C `const`, `pure`, and `noreturn` attributes and C stdlib memory contracts, emitting LLVM `noalias`, `readonly`, `writeonly`, `captures(none)`, and `memory(...)` attributes automatically. Inspect proofs with `stagc --emit=mem file.stag`.

All path-sensitive SZSM checks respect `@trusted` functions/blocks and avoid auto-parallelizing `@critical` scopes.

```text
Region Lifetime Nesting (SZSM):
+-----------------------------------------------------------+
| Global / Static Region                                    |
|  +-----------------------------------------------------+  |
|  | Function Stack Frame                                |  |
|  |  +-----------------------------------------------+  |  |
|  |  | zone scratch: (4 KB stack slab -> heap spill) |  |  |
|  |  |   buf := scratch.alloc[i64](64)               |  |  |
|  |  |   // valid inside 'scratch'                   |  |  |
|  |  +-----------------------------------------------+  |  |
|  |  // E4001 if pointer/slice from 'scratch' escapes   |  |
|  +-----------------------------------------------------+  |
+-----------------------------------------------------------+
```

---

## 13. Automatic Loop Parallelization (`--par`) and Optimization Hints

Built on SZSM, `stagc` automatically proves and parallelizes data-race-free loops when `--par` is enabled.

### 13.1 Modes and Flags

| Flag | Behavior |
|---|---|
| `--par=off` (default) | Single-threaded code generation. |
| `--par=auto` (or `--par`) | Parallelizes proved loops whose runtime trip count exceeds the static break-even threshold. |
| `--par=force` | Parallelizes all proved loops with `min_trips = 2` (useful for verification and stress testing). |
| `--par=autotune` | Runs an online per-(site, size-bucket) A/B empirical autotuner selecting sequential vs parallel at runtime. |
| `--threads=<N\|auto>`, `-j <N\|auto>` | Sets worker count (`1..64` or `auto`). Overridable at runtime via `STAG_THREADS=<N>`. |
| `--emit=par` | Prints the formal proof certificate or exact sequential fallback reason for every loop. |

Set `STAG_PAR_STATS=1` in the environment to log runtime autotuner measurements to `stderr`.

### 13.2 What the Prover Accepts

- **Bernstein independence (`W(i) ∩ W(j) = ∅` and `W(i) ∩ R(j) = ∅` for `i != j`)**:
  - Single- and multi-dimensional affine indexing, including propagated immutable temporaries (`row := i * cols`, `plane := i * rows * cols`, interleaved `(i * cols + j) * 4 + c`).
  - Shifted 2D stencils (`dst[(i - 1) * w + j] = src[i * w + j - 1] + src[i * w + j + 1]`), interior inner bounds (`for j in 1..w - 1:`, `<=`), and DP / wavefront inner loops (`for i in 1..h: for j in 1..w - 1: dp[i * w + j] = dp[(i - 1) * w + j - 1] + ...` with formal row-boundary disjointness proofs).
  - Power-of-2 bit-shift and bitmask indexing (`img[(i << 2) | (c & 3)]`).
  - Field-sensitive Array-of-Structs separation (`ps[i].vx += ps[(i + 1) % n].mass`) and distinct struct-embedded array fields (`sim.next[i] = sim.cur[i - 1] + sim.cur[i + 1]`).
  - Raw pointer arithmetic (`ptr_offset(base, affine_idx)`, `ptr_read`, `ptr_write`) and fresh heap allocations (`malloc`/`calloc`/`alloc_*` propagated through `slice_from_raw`).
  - Loop-local stack array slices (`tmp := [0; 4]; helper(tmp[..])`) proved thread-private.
  - Disjoint sub-slice row arguments (`process_row(grid[i*cols..(i+1)*cols])`) and pre-loop split slices (`left := a[0..mid]`, `right := a[mid..n]`).
  - **O(1) Runtime Alias-Disjointness Multiversioning**: when distinct slice/array containers are `MayAlias` (not statically proven overlapping), `stagc` emits an O(1) runtime address-range disjointness check (`endA <=u startB || endB <=u startA`) that executes the parallel worker path when disjoint and falls back safely to the exact sequential loop when overlapping.
  - GCD / Bézout non-divisibility (`a[2*i] = a[2*i+3]`) and reverse indexing (`dst[n-1-i] = src[i]`).
  - Inclusive ranges (`for i in lo..=hi:`), ascending, descending (`i -= step`), strided, swapped-bound (`n > i`), and all concrete integer counter widths (`i8..u64`).
  - Calls to pure hardware math intrinsics (`kit.math.sqrt`, `fma_f64`, `sin_f64`, etc.) and pure `libm` functions.
- **Automatic 2D Rectangular Loop Collapse**: fuses small statically-known outer loops (`1..32` outer trips) into a single `[0, R*C)` region to saturate all cores, while keeping large or dynamic 2D stencils uncollapsed so inner loops vectorize at full native SIMD width.
- **Exact Associative Monoid Reductions (up to 16 simultaneous)**:
  - Integer `+=`, signed `-=`, `*=`, `&=`, `|=`, `^=`, `min`, `max` (via `if`, `if..then..else`, or pure `math.min_i64` / `math.max_i64` calls), expanded forms (`acc = acc + x`), and boolean monoids (`&&`, `||`, sticky `if cond: found = true`).
  - Per-worker 128-byte-aligned reduction slots merged deterministically in ascending worker order (bit-identical across 1–64 threads).
- **Guided Dynamic Work-Stealing & Zero-Lock Hot Barrier**: automatically enabled (`sched=guided`) for triangular, branch-skewed, CSR/irregular inner loops, and loops calling pure helpers that contain loops (e.g. primality testing). Captured read-only scalars, pointers, and slice handles are SSA-promoted inside parallel workers for full SIMD vectorization, backed by a zero-lock Dekker spin-then-park runtime barrier.

### 13.3 Soundness Rejections and Runtime Multiversioning Flow

```mermaid
flowchart LR
    LOOP["Counted Loop in HIR"] --> PROOF{"Bernstein / Reduction Proof"}
    PROOF -- "Unproven / Impure / Conflict" --> SEQ["Sequential Loop"]
    PROOF -- "Disjoint Proven Statically" --> TRIP{"trip_count >= min_trips?"}
    PROOF -- "MayAlias Containers" --> GUARD{"O(1) Runtime Disjoint Guard\nendA <=u startB || endB <=u startA"}
    GUARD -- "Overlap" --> SEQ
    GUARD -- "Disjoint" --> TRIP
    TRIP -- "No" --> SEQ
    TRIP -- "Yes" --> PAR["ParRuntime Worker Pool (1..64 threads)\nSSA-Promoted Env + Dekker Barrier"]
```

The prover keeps loops sequential whenever safety cannot be proven, including:
- **Foreign C / `CImport` calls**: any call to an `extern` or `use c` imported function (including C `pure` or `readonly` memory-reading functions such as `strlen`/`memcmp` and buffer functions such as `memcpy`) is rejected, except a strict whitelist of pure scalar-only `libm` math functions and `cAttrConst` functions taking zero pointer/slice/aggregate arguments.
- **`@trusted` and `@critical` boundaries**: loops inside `@trusted` or `@critical` functions, containing `@trusted` or `@critical` blocks, or calling `@trusted` functions remain sequential.
- **`--unsafe` low-level constructs**: loops containing inline `asm`, computed `dispatch`/`jump`/`dispatch_addr`/`jump_addr`, atomic operations, volatile/unaligned/non-temporal raw I/O, `simd_load*`/`simd_store*`/`simd_gather`/`simd_scatter`, prefetches, `mem_zero_secure`, `drop_in_place`/`forget`, fences/traps, or pointer-involving `bit_cast` remain sequential.
- **General dependence rejections**: indirect function-pointer calls, statically overlapping writes (e.g., in-place transpose, in-place reverse, or same-raw-pointer slices), overlapping union fields, non-associative floating-point reductions, unsigned subtraction underflow risks, and early `break`/`return`.

### 13.4 Optimization Hints (Manual & Automatic) and `--emit=hints`

Stag includes a dedicated optimization-hint pass (`HintAnalyzer`, executed after SZSM `MemoryAnalyzer` and before LLVM `CodeGen`). Hints can be placed manually before functions, methods, `if` statements, or loops using `@name` or grouped `@hint(...)`, and are also inferred automatically when omitted:

```stag
@inline
@hot
func dot_step(a: f64, b: f64, acc: f64) -> f64 = math.fma_f64(a, b, acc)

func compute(dst: []mut f64, src: []f64) {
    @vectorize @unroll(4) @parallel for i in 0..dst.len {
        @unlikely if src[i] < 0.0 {
            dst[i] = 0.0
        } else {
            dst[i] = math.sqrt(src[i])
        }
    }
}
```

| Hint | Valid Targets | Effect |
|---|---|---|
| `@inline` / `@noinline` | `func`, method | Emit LLVM `alwaysinline` (or `inlinehint` if auto-inferred) / `noinline`. |
| `@hot` / `@cold` | `func`, method | Emit LLVM `hot` / `cold` function attributes for code layout and optimization priority. |
| `@pure` | `func`, method | Mark side-effect-free functions with LLVM `memory(none)` (also inferred automatically from SZSM). |
| `@likely` / `@unlikely` | `if` | Emit LLVM `!prof` branch weights (`2000:1` / `1:2000`). Auto-inferred for trapping branches and null-pointer guards. |
| `@vectorize` / `@novectorize` | `for`, `while`, `loop` | Enable or disable LLVM SIMD loop vectorization metadata (`llvm.loop.vectorize.enable`). |
| `@unroll` / `@unroll(N)` / `@nounroll` | `for`, `while`, `loop` | Full unroll, factor-`N` unroll (`N` in `2..64`), or disable unrolling (`llvm.loop.unroll.*`). |
| `@parallel` / `@noparallel` | `for`, `while`, `loop` | Override static cost break-even on a proved loop (`@parallel`) or keep a loop sequential (`@noparallel`). |

**Contradiction & Suspicious Hint Warnings (`W6001..W6008`)**:
When a manual hint contradicts compiler analysis, `stagc` emits a diagnostic explaining the mismatch (e.g. `W6001` for `@inline` on recursive/large functions, `W6002` for `@cold` on loop-called functions or `@hot` on trapping functions, `W6003` for `@likely`/`@unlikely` contradicting traps, `W6004` for `@pure` on mutating functions, `W6005` for `@vectorize` on dependent loops, `W6006` for dubious `@unroll`, `W6007` for `@parallel` on loops with unproven memory safety, and `W6008` for conflicting hints on the same item). For safe hints, `stagc` still honors the user's manual hint alongside the warning; for `@parallel` on non-provably-safe loops, `stagc` emits `W6007` and keeps the loop sequential to guarantee race freedom. Inspect all inferred and manual hints with `stagc --emit=hints file.stag`.

### 13.5 Native CPU Targeting and Full SIMD Vectorization

Pass `--cpu=native` (or a specific LLVM CPU name such as `--cpu=znver4`, `--cpu=skylake`, `--cpu=apple-m2`) and optional `--features=+avx2,+fma` alongside `-O2` or `-O3`:

```sh
stagc kernel.stag -O3 --cpu=native --par=auto -o kernel
```

`stagc` queries the host CPU model and hardware ISA features, attaches `target-cpu` and `target-features` to all generated functions, and wires `TargetIRAnalysis` into LLVM's `PassBuilder` so LLVM's Loop Vectorizer and SLP Vectorizer emit native SIMD instructions (such as AVX2/AVX-512 `vsqrtpd` and `vfmadd*` or ARM NEON vector instructions).

---

## 14. Error Handling (`Maybe`, `Outcome`, Error Unions, `??`, `or`, `errdefer`, Error Traces)

Stag uses value-based error handling built exclusively on `Outcome[T, E]` and `Maybe[T]` with zero exception unwinding, zero hidden allocations, and a single unified representation across the entire language.

### 14.1 Propagation (`?`) and Automatic `From` Conversion

Postfix `?` works on any 2-variant `choice` with variants `Some`/`None` or `Ok`/`Err` (including inside `const func`). All `defer` blocks, `errdefer` blocks, and local `Drop` destructors execute deterministically in LIFO order on early return.

When propagating `Outcome[T, SrcErr]` inside a function returning `Outcome[U, DstErr]`, `?` automatically converts `SrcErr` to `DstErr` if any of the following holds:
1. `SrcErr == DstErr` (identity, zero cost).
2. `DstErr` is a structural error union containing `SrcErr` (or a superset of `SrcErr` when `SrcErr` is itself an error union).
3. `DstErr` defines a static conversion method `func from(e: SrcErr) -> DstErr` in an `attach DstErr { ... }` block (or trait implementation).
4. When `DstErr` is a structural error union `M1 | M2 | ... | Mk` and `SrcErr` is not a direct member, `?` searches each member `Mi` for a `from(SrcErr) -> Mi` conversion; if a unique member matches, `Mi.from(e)` is invoked and widened into the union (multiple matching members are rejected as ambiguous with `E2155`).

### 14.2 Coalescing (`??`) and Inline Error Handlers (`or`)

- **Short-circuit coalescing (`expr ?? default`)**: unwraps `Maybe.Some(v)` / `Outcome.Ok(v)`; only evaluates `default` on `None` / `Err`. Right-associative (`a ?? b ?? c`).
- **Inline error handler (`expr or { ... }`, `expr or |e| { ... }`, `expr or return ...`, `expr or break`, `expr or continue`)**: handles `Err(e)` / `None` inline either by producing a fallback value of type `T` or by diverging (`return`, `break`, `continue`).

```stag
port := parse_port(raw) ?? 8080
val := read_config(path) or |e| {
    log_err(e)
    return Outcome.Err(e)
}
```

### 14.3 Error-Only Scoped Cleanup (`errdefer`)

`errdefer { ... }` and `errdefer |e| { ... }` register cleanup code that runs in LIFO order **only** when the enclosing function exits with `Outcome.Err(...)` or `Maybe.None` (whether via `return Outcome.Err(...)`, `return Maybe.None`, or `?` propagation). Normal scope exits and `Outcome.Ok` / `Maybe.Some` returns skip `errdefer` completely.

```stag
func init_pair() -> Outcome[Pair, IoErr] {
    a := acquire_a()?
    errdefer { release_a(a) }
    b := acquire_b()?   // if this fails, release_a(a) runs automatically
    Outcome.Ok(Pair { a: a, b: b })
}
```

### 14.4 Structural Typed Error Unions (`E1 | E2 | E3`)

Any two or more concrete error types can be combined into a canonical structural error union `E1 | E2 | E3`:
- **Canonical normalization**: order-independent and deduplicated (`IoErr | ParseErr` and `ParseErr | IoErr` and `(IoErr | ParseErr) | IoErr` are the exact same type).
- **Automatic widening**: a member `E1` or sub-union `E1 | E2` automatically widens into `E1 | E2 | E3` in `?` propagation, `Outcome.Err(...)`, `return`, and typed bindings. Compound types wrap unions in parentheses (`*(E1 | E2)`, `[]mut (E1 | E2)`, `[4](E1 | E2)`).
- **Exhaustive `match`**: match directly by member type name (`case IoErr(e): ...`, `case ParseErr(e): ...`, or primitive members such as `case i32(code): ...`, `case str(msg): ...`); missing, duplicate (`E2081`), or non-member (`E2083`) arms are compile-time errors.

```stag
func load_setting(path: str) -> Outcome[i64, IoErr | ParseErr] {
    raw := read_file(path)?   // Outcome[str, IoErr] widens automatically
    num := parse_i64(raw)?    // Outcome[i64, ParseErr] widens automatically
    Outcome.Ok(num)
}

func handle(err: IoErr | ParseErr) -> i32 {
    match err {
        case IoErr(e): e.code
        case ParseErr(e): e.line
    }
}
```

### 14.5 Zero-Cost Error Return Trace

Every `?` failure edge records a fixed-size frame `(file, line, func)` into a 16-slot `thread_local` ring buffer in static TLS storage:
- **Zero happy-path overhead**: `Ok` / `Some` paths execute zero trace instructions and zero heap allocations.
- **Cold-path branch weights**: `?`, `??`, `or`, and `errdefer` emit LLVM `!prof` branch weights (`2000:1`) placing error handling and trace recording in cold basic blocks.
- **Must-use diagnostic (`W2009`)**: silently discarding an `Outcome[T, E]` expression statement emits warning `W2009` (bind `_ := expr` to discard explicitly).
- **Freestanding / `--unchecked`**: error trace recording is omitted under `--unchecked`.
- **Inspection API (`kit.outcome`)**: `error_trace_depth()`, `error_trace_frame(idx) -> ErrorTraceFrame`, `error_trace_clear()`, plus `ContextError[E]`, `with_context(res, msg)` (or `res |> with_context(msg)`), `.expect(msg)`, `.and_then(...)`, `.or_else(...)` on `Outcome` and `.expect(msg)`, `.unwrap_or_else(...)`, `.or_else(...)`, `.filter(...)` on `Maybe`.

---

## 15. Modules and Visibility (`use`, `pub`)

```stag
use kit.json
// namespace import: json.parse(...)
use kit.json as j
// aliased namespace import: j.parse(...)
use kit.json (Json, parse)
// selective symbol import
use mypkg.utils (helper)
// resolves mypkg/utils.stag relative to importer or -I dirs
```

- Declarations are module-private by default; mark exported functions, records, choices, traits, methods, constants, and statics with `pub`.
- Override embedded Standard Kit lookup with `--kit-path <dir>` or disable it completely with `--no-kit`.

---

## 16. Built-in Crash-Isolated Testing (`test`, `--test`)

```stag
use kit.check

test "arithmetic invariant" {
    check.eq_i64(2 + 2, 4, "addition")
}
```

Running `stagc --test file.stag`:
- Compiles all `test "..." { ... }` blocks in the root module into a test binary.
- Executes each test in an isolated child subprocess so `trap()`, bounds violations, division by zero, or `static var` mutations in one test cannot corrupt subsequent tests.
- Reports per-test pass/fail status, exit code, and elapsed milliseconds.
- Supports `--filter <substr>`, `--list`, `--fail-fast`, and `-o <path>` (emit standalone test executable).
- Rejects non-unit test bodies (`E2010`), empty names (`E1092`), and duplicate test names (`E2165`).

---

## 17. C FFI, Calling Conventions, Inline Assembly, and Intrinsics

### 17.1 External Functions and Globals

```stag
extern func strlen(s: *u8) -> u64
extern func printf(fmt: *u8, ...) -> i32

extern "win64" func fast_entry(x: i64) -> i64
extern "sysv64" func unix_entry(x: i64) -> i64

extern "C" {
    func custom_init(flags: u32) -> i32
    static var errno_val: i32
}
```

Supported calling conventions: `"C"` (target default), `"win64"`, `"sysv64"`, `"stdcall"`, `"fastcall"`.

### 17.2 Direct C Header and C Module Import (`use c`) [Beta]

> **Beta Status:** Direct C header import (`use c`) is currently marked **beta** in Stag 0.2.1. Macro translation coverage, C header edge cases, and diagnostic details may evolve before stabilization.

In addition to manual `extern func` declarations (Section 17.1), Stag supports importing entire C headers directly as first-class compiler modules via `libclang`:

```stag
use c "my_codec.h" as codec             // Quoted local header with explicit alias
use c "my_codec.h"                      // Default alias derived from header stem (`my_codec`)
use c "my_codec.h" (decode, Frame, MAGIC) // Selective symbol import
use c <math.h> as cmath                 // System header via Clang search paths
use c <string.h> (memcpy, strlen)       // Selective system header import
```

#### Architecture & Zero-Overhead `static inline` Bitcode Bridge

Unlike manual `extern "C"` FFI, direct C header import loads Clang's `libclang` dynamically at runtime (`LoadLibraryA` on Windows, `dlopen` on Linux/macOS; overrideable via `STAG_LIBCLANG_PATH`) so `stagc` preserves standalone single-binary portability with zero load-time dependency on `libclang` when compiling pure Stag programs. For `use c` imports, `libclang` provides target-accurate C11/GNU11 parsing and layout computation, paired with an LLVM bitcode bridge for header-defined inline functions:

| C Construct | Stag Mapping & Semantics |
| :--- | :--- |
| `struct`, `union`, `typedef struct { ... } T` | `extern` records with exact Clang `sizeof`, `alignof`, and field offsets (`__attribute__((packed))`, `__attribute__((aligned(N)))`, `#pragma pack`); cross-header canonical record deduplication ensures types shared across multiple `use c` headers (e.g. `FILE`, `sqlite3`, `EVP_MD_CTX`) unify to a single Stag `RecordId`, automatically upgrading opaque forward declarations when a complete definition is imported. Struct fields whose C names collide with Stag hard keywords (`in`, `var`, `match`, `as`, `for`, etc.) are preserved at their exact Clang byte offsets under a deterministic `c_<name>` identifier (`c_in`, `c_var`, `c_match`) rather than dropped |
| C `const` struct fields (`const int id;`) | Tracked on `RecordFieldInfo::isConst`; direct mutation is rejected at compile time (`E2022`) |
| C Bitfields (`unsigned a : 3; int b : 5;`) | Read, write, and compound assignment lowered to exact bit-range load/store; `&s.bf` rejected (`E2097`). Under `--verify-memory=z3`, exact bit-width bounds (`0 <= u : W <= 2^W - 1`, `-2^(W-1) <= i : W <= 2^(W-1) - 1`) are asserted automatically |
| C11 `_Atomic(T)`, C99 `_Complex`, `_Float16`, `wchar_t`, `__int128` | `_Atomic(T)` unwraps to its underlying storage type `T`; `float _Complex` and `double _Complex` map to `[2]f32` and `[2]f64`; `wchar_t` maps to `u16` (Windows) or `i32` (LP64 Unix); `char16_t`/`char32_t` map to `u16`/`u32`; `_Float16` and 16-byte `__int128`/`long double` struct fields map to `u16` and `[16]u8` storage so structs like `ucontext_t` preserve exact ABI layout |
| Flexible array members (`T data[];`) | Lowered to zero-length trailing array `[0]T` at Clang's exact field offset while keeping function-parameter array decay (`T a[]` -> `*mut T`) intact |
| Anonymous inner `struct` / `union` | Fields flattened into the enclosing Stag record at Clang's exact byte/bit offsets; omitted fields in record literals are zero-initialized |
| Opaque forward structs (`struct Handle;`) | Opaque extern records usable behind `*Handle` / `*mut Handle`; direct by-value instantiation rejected (`E2097`) |
| GNU vector types (`__attribute__((vector_size(N)))`) | Mapped directly to Stag SIMD vector types `vec[K]T` |
| `typedef` aliases & function pointers | First-class type aliases (`alias.MyType`) and `extern func(...)` pointer types |
| `enum` constants & object-like `#define` macros | Fast-path literal evaluation for unbounded simple integer/float/char/string `#define` constants (covering large libraries such as SQLite3, OpenSSL, and zlib), multi-hop chained identifier alias macros (`#define A B`, `#define B C`), plus a prioritized Clang constant-expression probe (up to 4,096 expressions) for complex expressions (`(1u << 8) \| 0x55`, `sizeof(...)`) |
| Typed pointer/function-pointer sentinel macros | Pure compile-time pointer sentinel macros (e.g. `SQLITE_TRANSIENT`, `SQLITE_STATIC`, `MAP_FAILED`, `SIG_ERR`) are synthesized as zero-overhead `static inline` typed accessors (`sq.SQLITE_TRANSIENT()`, `mman.MAP_FAILED()`) returning the exact C pointer or function-pointer type without unsafe casts |
| Function-like forwarding macros | Function-like macros that forward parameters (including C-cast-wrapped calls and cast-wrapped parameters such as `(int)BIO_ctrl((BIO *)(b), ...)`, zlib `deflateInit`, OpenSSL `EVP_MD_CTX_create`) infer exact parameter/return types from the target C function and synthesize zero-overhead `static inline` bitcode wrappers |
| Cross-platform stdio streams & `errno` | Whether `<stdio.h>` exposes `stdin`/`stdout`/`stderr` as macros (Windows UCRT, macOS, glibc) or `extern FILE*` globals (musl/POSIX), zero-overhead inline accessors `c_stdin()`, `c_stdout()`, `c_stderr()`, `c_errno() -> i32`, and `c_set_errno(v: i32)` are synthesized automatically |
| `const T*` vs `T*`, `const void*` vs `void*` | Mutability preserved strictly: `const T*` -> `*T`, `T*` -> `*mut T`, `const void*` -> `*u8`, `void*` -> `*mut u8`, `const char*` -> `*u8`, `char*` -> `*mut u8`. C parameters declared `const void*` accept any `*T` or `*mut T`; `void*` accepts any `*mut T` while rejecting immutable `*T` (`E2026`) |
| GNU attributes (`const`, `pure`, `nonnull`, `noreturn`, `restrict`) | Propagated to SZSM (`Pure`/`ReadOnly`), Z3 (`nonnull` -> `E4013`), and LLVM IR (`memory(none)`, `memory(read)`, `nonnull`, `noalias`, `noreturn`) |
| `static inline` C functions | Referenced non-variadic `static inline` functions are compiled via `clang -emit-llvm -c -O2` into content-cached LLVM bitcode, linked into Stag's module and internalized (`InternalLinkage` + `InlineHint`/`AlwaysInline`) before LLVM optimization so calls inline across the C/Stag boundary with zero call overhead |
| Build cache tracking | Every transitively `#include`d on-disk C header is hashed and recorded in the incremental `BuildCache` manifest |

#### Memory Safety at the C Boundary

Importing a C header does **not** weaken Stag's memory safety guarantees:
1. Pointer mutability (`const T*` -> `*T` vs `T*` -> `*mut T`) and C `const` struct field immutability are enforced at every call site and assignment (`E2026`, `E2022`).
2. Under `--verify-memory=z3`:
   - Every pointer crossing into an imported C function is verified live (`E4012`, blocking expired-zone or freed-heap UAF), with diagnostics identifying the C parameter name and header path.
   - Parameters marked GNU `__attribute__((nonnull(...)))` are formally checked non-null (`E4013`).
   - Standard C memory/string routines (`memcpy`, `memmove`, `memset`, `memcmp`, `memchr`, `strlen`, `strnlen`, `strncmp`, `strncpy`, `snprintf`, `malloc`, `calloc`, `realloc`, `free`) enforce byte-capacity bounds (`E4014`), non-null guards (`E4013`), and `memcpy`/`strncpy` non-overlap (`E4015`), while `memmove` permits overlapping ranges per ISO C11. `memchr` returns a nullable pointer proved within `[ptr, ptr + n)`.
   - C bitfields automatically assert exact hardware bit-width bounds (`u32 : 3` -> `0..7`, `i32 : 4` -> `-8..7`), allowing safe direct indexing of fixed tables without redundant runtime guards.
   - Pointer casts automatically scale tracked element/byte capacity (`malloc(32)` cast to `*mut i64` yields capacity `4` elements; `*i64` of capacity `4` cast to `*u8` yields capacity `32` bytes).
   - C out-parameters (`&mut ptr_local`, `&mut rec_local`) are soundly havoced across C calls (yielding nullable live pointers that require explicit `!= null` checks), and fresh heap allocations (`malloc`/`calloc`/`realloc`) are asserted distinct from pre-existing live pointers so `free(buf)` never falsely invalidates unrelated C handles.
   - Imported C functions returning raw pointers yield nullable pointers in Z3, requiring an explicit `if p != null` guard before dereference (`E4013`).

#### CLI Options & Environment Variables for C Header Imports

- `-I <dir>` / `--c-include <dir>` — add header search directory for `use c`
- `-D <NAME[=VAL]>` — define a C preprocessor macro during header parsing and bitcode compilation
- `--c-flag <flag>` — pass an additional Clang frontend flag when importing C headers
- `STAG_LIBCLANG_PATH` — optional environment variable specifying an explicit path to `libclang.dll` / `libclang.so` / `libclang.dylib`

### 17.3 Exporting Stag Libraries to C and C++ (`--emit=c-header`, `--emit-c-header`) [Beta]

> **Beta Status:** Automatic C/C++ header generation (`--emit=c-header`, `--emit-c-header`) is currently marked **beta** in Stag 0.2.1. Generated header macros, C++ helper conventions, and ABI export options may evolve before stabilization.

Stag can compile native library object files (`.o` / `.obj`) without requiring `func main()` and generate a self-contained `.h` header usable directly from **ISO C99/C11/C17/C23** and **ISO C++11/14/17/20/23** with zero manual binding code:

```bash
# Emit object file and C/C++ header in a single compiler invocation:
stagc geomlib.stag --emit=obj -O2 \
    --emit-c-header=geomlib.h \
    --c-header-prefix=GEOMLIB \
    --c-header-namespace=geom \
    -o geomlib.o

# Or emit only the header to a file or stdout:
stagc geomlib.stag --emit=c-header -o geomlib.h
stagc geomlib.stag --emit=c-header -o -

# Combine with formal Z3 memory verification before publishing the library ABI:
stagc geomlib.stag --emit=obj -O2 --verify-memory=z3 \
    --emit-c-header=geomlib.h -o geomlib.o
```

#### What Is Exported (and What Is Deliberately Excluded)

To keep the binary interface deterministic, target-verified, and free of hidden ABI mismatches across platforms (Windows x64, System V AMD64, AArch64), Stag enforces an explicit C-ABI boundary identical in discipline to `#[repr(C)]` in systems languages:

| Stag Declaration | Exported C / C++ Representation | Notes & Guarantees |
| :--- | :--- | :--- |
| `extern "C" func f(...) -> R { ... }` (and `"win64"`, `"sysv64"`, `"stdcall"`, `"fastcall"`) | `extern "C"` prototype with exact parameter names, calling-convention macro, `STAG_PURE`/`STAG_READONLY`/`STAG_NORETURN` attributes from SZSM/Z3 | Functions without `extern "..."` use the internal Stag ABI and are intentionally omitted from the C header |
| `pub extern record S { ... }` | `typedef struct S S;` + `struct S { ... };` | Topologically sorted by by-value dependencies; cyclic pointers (`next: *mut Node`) supported via upfront forward declarations |
| `pub extern packed record P { ... }` | `#pragma pack(push, 1)` `struct P { ... };` `#pragma pack(pop)` | Exact byte-packed layout across Clang, GCC, and MSVC |
| `pub extern union U { ... }` | `typedef union U U;` + `union U { ... };` | Exact C union layout |
| `pub extern opaque record H` | Forward declaration only (`typedef struct H H;`) | Usable behind opaque handles `*H` / `*mut H` |
| `pub choice E { A, B, C }` (unit-only) | `typedef int32_t E;` + `enum E_Values { E_A = 0, ... };` | Matches Stag's 32-bit tag representation |
| `pub choice R { Ok(i64), Pair { a: i32, b: i32 }, None }` (payload) | `typedef enum R_Tag { ... }` + `typedef struct R { uint32_t tag; union { ... } payload; } R;` | Matches Stag's LLVM `{ i32, [slotCount x slotTy] }` layout byte-for-byte |
| `pub const K: T = ...` | `#define K INT64_C(...)` / `UINT64_C(...)` / float / bool / escaped string literal | Root-module public compile-time constants |
| `pub static S: T = ...` / `pub static var S: T = ...` | `extern const T S;` / `extern T S;` | Unmangled external linkage symbol in root module |
| `extern "C" func(A, B) -> R` (callbacks) | `typedef R (*stag_fn_N)(A, B);` | Exact C function-pointer typedef |
| `vec[N]T` (SIMD vectors) | `__attribute__((vector_size(...)))` (GCC/Clang) or `STAG_ALIGNAS` struct fallback (MSVC) | Exact vector size and alignment |

**Deliberately excluded from raw `extern "C"` signatures (rejected with `E2095` / `E2098`):**
- **`zone` parameters**: lexical arena handles are internal to Stag's static lifetime discipline and have no C ABI. Create zones inside the exported function body if scratch allocation is needed.
- **Non-`extern` Stag records**: structs crossing `extern "C"` must be explicitly marked `extern record` / `extern packed record` / `extern union` so internal layout refactoring never silently breaks external C/C++ callers.
- **Raw Stag fat pointers (`str`, `[]T`, `[]mut T`)**: C does not define a standard fat-pointer ABI for slices or non-null-terminated strings. Pass explicit `(ptr: *T, len: i64)` parameters or a named `pub extern record ByteView { ptr: *u8; len: i64 }` / `pub extern record I64SliceView { ptr: *i64; len: i64 }`.
- **Uninstantiated generic functions/records (`func f[T]`) and capturing closures**: monomorphize concrete wrappers via `extern "C" func` and pass stateless `extern "C" func(...)` callbacks with an explicit `ctx: *mut u8` user-data pointer.

#### Compile-Time ABI Verification (`STAG_STATIC_ASSERT`)

For every exported struct, packed struct, union, tagged choice, and vector type, `stagc` queries LLVM's exact `DataLayout` for the active `--target` triple and emits compile-time assertions directly into the `.h` file:

```c
STAG_STATIC_ASSERT(sizeof(PacketHdr) == 7, "ABI size mismatch for PacketHdr");
STAG_STATIC_ASSERT(STAG_ALIGNOF(PacketHdr) == 1, "ABI alignment mismatch for PacketHdr");
STAG_STATIC_ASSERT(offsetof(PacketHdr, kind) == 0, "ABI offset mismatch for PacketHdr.kind");
STAG_STATIC_ASSERT(offsetof(PacketHdr, flags) == 1, "ABI offset mismatch for PacketHdr.flags");
STAG_STATIC_ASSERT(offsetof(PacketHdr, seq) == 3, "ABI offset mismatch for PacketHdr.seq");
```

These assertions execute automatically when any C11 (`_Static_assert`) or C++11+ (`static_assert`) compiler includes the generated header, guaranteeing at compile time that both languages agree byte-for-byte on every type size, alignment, and field offset.

#### Complete Stag Library -> C11 & C++20 Example

**1. Stag library (`geomlib.stag`):**
```stag
pub const LIB_MAGIC: i32 = 2026i32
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

pub extern record I64View {
    ptr: *i64
    len: i64
}

extern "C" func rect_area(r: Rect) -> i64 {
    CALL_COUNT = CALL_COUNT + 1i64
    return r.w * r.h + r.origin.x + r.origin.y
}

extern "C" func sum_i64(v: I64View) -> i64 {
    if v.ptr == null || v.len <= 0i64 { return 0i64 }
    var acc: i64 = 0
    for i in 0..v.len {
        acc = acc + ptr_read(ptr_offset(v.ptr, i))
    }
    return acc
}
```

**2. Build object + header:**
```bash
stagc geomlib.stag --emit=obj -O2 --emit-c-header=geomlib.h --c-header-namespace=geom -o geomlib.o
```

**3. Consume from strict ISO C11 (`clang -std=c11 -Wall -Wextra -Wpedantic -Werror main.c geomlib.o -o app_c`):**
```c
#include "geomlib.h"
#include <stdio.h>

int main(void) {
    Rect r = { { 3, 4 }, 10, 5 };
    const int64_t data[4] = { 10, 20, 30, 40 };
    I64View view = { data, 4 };
    printf("magic=%d area=%lld sum=%lld calls=%lld\n",
           LIB_MAGIC, (long long)rect_area(r), (long long)sum_i64(view), (long long)CALL_COUNT);
    return 0;
}
```

**4. Consume from strict ISO C++20 (`clang++ -std=c++20 -Wall -Wextra -Wpedantic -Werror main.cpp geomlib.o -o app_cpp`):**
```cpp
#include "geomlib.h"
#include <array>
#include <iostream>

int main() {
    geom::Rect r{ geom::Vec2{ 3, 4 }, 10, 5 };
    std::array<int64_t, 4> data = { 10, 20, 30, 40 };
    geom::I64View view{ data.data(), static_cast<int64_t>(data.size()) };
    std::cout << "area=" << geom::rect_area(r) << " sum=" << geom::sum_i64(view) << "\n";
    return 0;
}
```

### 17.4 Inline Assembly (`asm`)

```stag
func rdtsc_low() -> u64 {
    var lo: u32 = 0u32
    asm("rdtsc", "=a"(lo))
    lo as u64
}
```

### 17.5 Built-in Compiler Intrinsics

- `ptr_offset[T](ptr: *T, count: i64) -> *T` (and `*mut T -> *mut T`)
- `ptr_read[T](ptr: *T) -> T`
- `ptr_write[T](ptr: *mut T, value: T)`
- `mem_copy[T](dst: *mut T, src: *T, count: i64)`
- `mem_move[T](dst: *mut T, src: *T, count: i64)`
- `mem_set(dst: *mut u8, byte: u8, count: i64)`
- `str_from_raw(ptr: *u8, len: i64) -> str`
- `slice_from_raw[T](ptr: *T, len: i64) -> []T` (and `*mut T -> []mut T`)
- `drop_in_place[T](ptr: *mut T)`
- `sizeof(T) -> i64`, `alignof(T) -> i64`
- `trap() -> never`

---

## 18. Embedded Standard Kit (`kit.*`) Complete Reference

All 18 modules are embedded inside `stagc` and require no external dependencies beyond standard C `libc`/`libm`.

### `kit.maybe`
- `choice Maybe[T]`: `None`, `Some(T)`.
- Methods: `is_some`, `is_none`, `unwrap`, `unwrap_or`, `as_ref`, `as_mut`.

### `kit.outcome`
- `choice Outcome[T, E]`: `Ok(T)`, `Err(E)`.
- Methods: `is_ok`, `is_err`, `unwrap`, `unwrap_or`, `unwrap_err`, `ok`, `err`.

### `kit.mem`
- `size_of[T]()`, `align_of[T]()`, `swap[T](a, b)`, `replace[T](dst, val)`, `zero_bytes(dst, len)`, `bytes_eq(a, b, len)`, `bytes_cmp(a, b, len)`.

### `kit.alloc`
- `alloc_bytes(n)`, `alloc_zeroed(n)`, `realloc_bytes(p, n)`, `dealloc_bytes(p)`, `alloc_array[T](n)`, `realloc_array[T](p, n)`, `dealloc_array[T](p)`.

### `kit.hash`
- `record Hasher`: `new`, `write_u8`, `write_u64`, `write_i64`, `write_bytes` (8-byte word hashing), `write_str`, `finish`.
- `trait Hash`, `func hash_of[T: Hash](v: *T) -> u64`.
- Built-in `Eq` and `Hash` implementations for `i8..u64`, `bool`, and `str`.

### `kit.list`
- `record List[T]` (`Drop`, `Index`, `IndexMut`): `new`, `with_cap`, `len`, `cap`, `is_empty`, `reserve`, `push`, `pop`, `get`, `get_mut`, `first`, `last`, `insert`, `remove`, `swap_remove`, `reverse`, `sort_by`, `find_index`, `contains_by`, `clear`, `as_slice`, `as_mut_slice`, `iter` (`ListIter[T]`).

### `kit.text`
- `record Text` (`Drop`, `Eq`, `Ord`, `Add`, `Hash`, NUL-terminated UTF-8): `new`, `with_cap`, `from_str`, `from_cstr`, `clone`, `len`, `cap`, `is_empty`, `reserve`, `push_byte`, `push_raw`, `push_repeat`, `push_str`, `push_u64`, `push_i64`, `push_f64`, `clear`, `as_str`, `as_cstr`, `as_bytes`, `byte_at`, `substr`, `eq_str`, `starts_with`, `ends_with`, `find`, `contains`, `trim_start`, `trim_end`, `trim`, `to_upper`, `to_lower`, `split`, `replace_str`, `parse_u64`, `parse_i64`.

### `kit.table`
- `record Table[K: Eq + Hash, V]` (`Drop`, open-addressing linear probing with tombstones): `new`, `with_cap`, `len`, `cap`, `is_empty`, `reserve`, `set`, `get`, `get_mut`, `has`, `del`, `find_by_hash[Q]`, `get_by_hash[Q]`, `get_mut_by_hash[Q]`, `del_by_hash[Q]`, `clear`, `iter` (`TableIter[K, V]` yielding `TableEntry[K, V]`).

### `kit.scribe`
- `trait Show`: `show(in self, out: *mut Text)`.
- Built-in `Show` implementations for primitives, `bool`, `str`, `Text`, and formatting helpers `format_i64`, `format_u64`, `format_f64`, `format_bool`.

### `kit.io`
- `Console`: `print`, `println`, `eprint`, `eprintln`, `flush`, `read_line`.
- `File` (`Drop`): `open_read`, `open_write`, `open_append`, `read_all`, `write_str`, `write_bytes`, `flush`, `close`.
- Convenience helpers: `read_file`, `read_lines`, `write_file`, `append_file`, `file_exists`, `remove_file`.

### `kit.sys`
- `exit_process(code: i32) -> never`, `abort_process() -> never`, `env_get(name: str) -> Maybe[Text]`, `env_has(name: str) -> bool`.

### `kit.math`
- Constants: `PI`, `TAU`, `E`, `SQRT2`.
- Integer utilities (`const func`): `abs_i64`, `min_i64`, `max_i64`, `clamp_i64`, `gcd_i64`, `lcm_i64`, `pow_i64`.
- Hardware-intrinsic floating-point operations (exact IEEE-754, auto-vectorizable, and pure for `--par`): `sqrt`, `sqrt_f64`, `sqrt_f32`, `fma_f64`, `fma_f32`, `abs_f64`, `abs_f32`, `floor_f64`, `ceil_f64`, `round_f64`, `trunc_f64`, `sin_f64`, `cos_f64`, `exp_f64`, `ln_f64`, `log10_f64`, `pow_f64`.
- Additional floating-point helpers: `min_f64`, `max_f64`, `clamp_f64`, `lerp_f64`, `tan_f64`, `asin_f64`, `acos_f64`, `atan_f64`, `atan2_f64`, `fmod_f64`, `hypot_f64`.

### `kit.args`
- `count() -> i64`, `get(idx: i64) -> Maybe[str]`, `all() -> List[Text]`.

### `kit.path`
- `join(a, b)`, `file_name(p)`, `stem(p)`, `extension(p)`, `has_extension(p, ext)`, `parent(p)`, `is_absolute(p)`, `normalize_slashes(p)`.

### `kit.time`
- Constants: `NANOS_PER_MICRO`, `NANOS_PER_MILLI`, `NANOS_PER_SECOND`, `MICROS_PER_MILLI`, `MICROS_PER_SECOND`, `MILLIS_PER_SECOND`.
- Wall-clock Unix epoch: `unix_seconds()`, `unix_millis()`, `unix_micros()`, `unix_nanos()`, `now_ms()`, `now_us()`, `now_ns()`, `diff_seconds(end, start)`.
- Monotonic clock: `monotonic_ns()`, `monotonic_us()`, `monotonic_ms()`, `monotonic_seconds()`.
- Sleep: `sleep_ns(ns)`, `sleep_us(us)`, `sleep_ms(ms)`, `sleep_seconds(sec)`.
- `record Duration`: `zero`, `from_nanos`, `from_micros`, `from_millis`, `from_seconds`, `as_nanos`, `as_micros`, `as_millis`, `as_millis_f64`, `as_seconds`, `is_zero`, `add`, `sub`.
- `record Timer`: `start`, `elapsed_ns`, `elapsed_us`, `elapsed_ms`, `elapsed_ms_f64`, `elapsed_seconds`, `elapsed`, `lap_ns`, `lap_ms`, `lap`, `reset`.

### `kit.check`
- Test assertions: `fail`, `assert`, `ok`, `eq_i32`, `eq_i64`, `ne_i64`, `lt_i64`, `le_i64`, `gt_i64`, `ge_i64`, `eq_u64`, `eq_bool`, `eq_str`, `ne_str`, `contains_str`, `eq_text`, `near_f64`, `eq[T: Eq]`, `ne[T: Eq]`, `is_some`, `is_none`, `is_ok`, `is_err`.

### `kit.rand`
- `record Rng`: `from_seed(u64)`, `next_u64()`, `next_i64()`, `next_f64()`, `range_u64(bound)`, `range_i64(lo, hi)`, `shuffle[T](list)`.

### `kit.json`
- RFC 8259 parser, zero-DOM validator, DOM, RFC 6901 JSON Pointer, and compact / pretty serializer.
- `const DEFAULT_MAX_DEPTH: i64 = 128`.
- `choice Json`: `Null`, `Bool(bool)`, `Int(i64)`, `Num(f64)`, `Str(Text)`, `Arr(List[Json])`, `Obj(Table[Text, Json])` (implements `Eq`).
- Entry points: `parse(input)`, `parse_with_max_depth(input, max_depth)`, `validate(input)`, `validate_with_max_depth(input, max_depth)`.
- Constructors: `Json.null_val()`, `bool_val`, `int_val`, `float_val`, `str_val`, `text_val`, `array`, `array_with_cap`, `object`, `object_with_cap`.
- Predicates: `is_null`, `is_bool`, `is_int`, `is_float`, `is_number`, `is_str`, `is_array`, `is_object`.
- Accessors: `as_bool`, `as_int`, `as_i64`, `as_f64`, `as_num`, `as_str`, `as_arr`, `as_arr_mut`, `as_obj`, `as_obj_mut`, `get_index`, `get_index_mut`, `get_key`, `get_key_mut`, `has_key`, `len`, `is_empty`.
- Mutators: `push`, `set`, `remove_key`.
- RFC 6901 JSON Pointer: `pointer(path: str) -> Maybe[*Json]`, `pointer_mut(path: str) -> Maybe[*mut Json]`.
- Cloning & comparison: `clone()`, `equals(other)` / `==`.
- Serialization: `write_to`, `write_pretty_to(out, indent)`, `stringify`, `stringify_with_cap(cap)`, `stringify_pretty(indent)`, `stringify_pretty_with_cap(indent, cap)`.

---

## 19. Runtime Checks, Debugging, Cross-Compilation, Diagnostics, and Emission Outputs

### 19.1 Runtime Safety Checks

Enabled by default (disable with `--unchecked` unless forbidden by `format.json`):
- Array and slice bounds checking (`trap()` on out-of-bounds).
- Division/remainder by zero and signed `INT_MIN / -1` overflow trap.
- Checked integer overflow on `+`, `-`, `*` (`llvm.sadd/uadd/ssub/usub/smul/umul.with.overflow`).

### 19.2 Debugging (`-g`)

`stagc -g -O0 file.stag -o app` emits DWARF v4 metadata on ELF/Mach-O/MinGW targets and CodeView on Windows MSVC targets, compatible with `gdb`, `lldb`, and Visual Studio / CodeLLDB.

### 19.3 Cross-Compilation (`--target`)

`stagc --target=<triple> --emit=obj -O2 file.stag -o file.o` supports LLVM target triples including `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`, `x86_64-pc-windows-gnu`, `x86_64-pc-windows-msvc`, `aarch64-apple-darwin`, `riscv64-unknown-linux-gnu`, and `wasm32-unknown-unknown`.

### 19.4 Diagnostic Format, `--Werror`, and Code Ranges

Diagnostics are formatted in Stag's CLI layout:

```text
ERROR E2024 (main.stag:4:12): <message>
  4 :     ...
    :     ^^^^^
  help: ...
summary: 1 error, 0 warnings
```

Pass `--Werror` to promote all compiler warnings (`W2001..W2099`, `W4001`, `W6001..W6009`) to hard errors.

| Range | Subsystem |
|---|---|
| `E0001..E0099` | Lexer (UTF-8, unterminated literals/comments, invalid escapes). |
| `E1000..E1099` | Parser (syntax, brace-only enforcement `E1090`, recursion depth `E1099`, test names `E1092`). |
| `E1100..E1101` | Removed legacy syntax diagnostics. |
| `E1999` | Internal formatter safety verification failure (original source preserved). |
| `E2000..E2199` | Semantic analyzer (types, `static_assert` `E2080`, reflection `E2082`, `errdefer` `E2087`, moves `E2133`, `?`/`??`/`or` `E2155..E2157`, named/default args `E2151`/`E2170..E2173`, generics, traits, duplicate tests `E2165`, recursion depth `E2195`). |
| `W2001..W2099` | Semantic warnings (unused bindings, unreachable code, unmutated `var`, unused `Outcome` `W2009`). |
| `W4001` | Z3 standard-mode per-function fallback to SZSM on solver timeout/`Unknown`. |
| `E4001..E4009` | SZSM memory analyzer (escape `E4001`, overlapping mutable borrow `E4004`, zone violations `E4005..E4006`). |
| `E5000..E5012` | `format.json` policy engine violations. |
| `E6001..E6003` | Optimization hint syntax/target/argument errors (`@name` validation). |
| `W6001..W6008` | Optimization hint contradiction and suspicious-hint warnings (`HintAnalyzer`). |
| `E8001..E8009` | Backend, LLVM target lookup, object emission, and linker errors. |

### 19.5 Exact Input / Output Examples for Compiler Emission Modes

Given the following input program `sample.stag`:

```stag
func scale_add(dst: []mut i64, src: []i64, k: i64) {
    for i in 0..dst.len {
        dst[i] = src[i] * k + 1
    }
}

func main() -> i32 {
    var out: [4]i64 = [0, 0, 0, 0]
    inp: [4]i64 := [1, 2, 3, 4]
    scale_add(out[..], inp[..], 3)
    return out[3] as i32
}
```

- **`stagc sample.stag --emit=tokens -o -`** (excerpt):
```text
1:1	func	func
1:6	IDENT	scale_add
1:15	(	(
1:16	IDENT	dst
1:19	:	:
1:21	[	[
1:22	]	]
1:23	mut	mut
1:27	i64	i64
...
1:52	NEWLINE
2:1	INDENT
2:5	for	for
```

- **`stagc sample.stag --emit=ast -o -`** (excerpt):
```text
Program
  Fn scale_add(dst: []mut i64, src: []i64, k: i64) -> unit
    Block
      Tail
        For i
          Range
            IntLit 0
            Field .len
              Ident dst
          Block
            Tail
              Assign =
                Index []
                  Ident dst
                  Ident i
                Binary +
                  Binary *
                    Index []
                      Ident src
                      Ident i
                    Ident k
                  IntLit 1
```

- **`stagc sample.stag --emit=mem -o -`**:
```text
=== Stag Memory & Parallelism Proof Certificates (SZSM v0.1.0) ===
func scale_add:
  effect: ArgMemReadWrite
  param dst ([]mut i64): writeonly nocapture
  param src ([]i64): readonly nocapture
  loop #0 (iv=i): [PAR-PROVED: Independent] — Bernstein-proved: W(i) ∩ W(j) = ∅ and W(i) ∩ R(j) = ∅ for all i != j
func main:
  effect: Pure
```

- **`stagc sample.stag --emit=par --par=auto -o -`**:
```text
=== Stag Auto-Parallelization Report (v0.1.0, mode=auto) ===
func scale_add:
  loop #0 (iv=i): [PARALLELIZED site #0 | PAR-PROVED: Independent] cost~8cyc/iter, min_trips=14063
    proof: Bernstein-proved: W(i) ∩ W(j) = ∅ and W(i) ∩ R(j) = ∅ for all i != j
Summary: 1 loop(s) analyzed, 1 mathematically proved parallel-safe, 1 scheduled for parallel execution.
```

- **`stagc sample.stag --emit=hints -o -`**:
```text
=== Stag Optimization Hint Report (v0.1.0) ===
  scale_add [loop #0]: @vectorize (auto) - innermost Bernstein-proved independent/reduction loop
Summary: 1 hint(s) (1 auto, 0 manual)
```

---

## 20. C++20 Embedding and Tooling API (`stag/Stag.hpp`)

External C++20 tools (linters, static analyzers, language servers, documentation generators, refactoring utilities, and custom LLVM backends) can embed any stage of the Stag compiler by including `<stag/Stag.hpp>` and linking against the `stag_lib` library target.

All public types, option structs, result objects, input/output formats, lifetime and thread-safety contracts, CMake integration snippets, and complete examples are documented in [`docs/EMBEDDING_API.md`](EMBEDDING_API.md).

---

## 21. Worked End-to-End Input/Output Specifications

This section provides complete, self-contained compiler inputs, exact command-line invocations, and exact expected outputs across core language subsystems.

### 21.1 Generic Data Structures, Traits, and Monomorphization

**Input (`ring_stats.stag`):**

```stag
use kit.io (Console)
use kit.list (List)
use kit.scribe (Show, to_text)
use kit.text (Text)

pub record Summary[T] {
    count: i64
    min_val: T
    max_val: T
}

attach[T: Ord] Summary[T] {
    pub func from_slice(xs: []T) -> Summary[T] {
        var lo = xs[0]
        var hi = xs[0]
        for i in 1..xs.len {
            if xs[i].cmp(&lo) < 0i32 {
                lo = xs[i]
            }
            if xs[i].cmp(&hi) > 0i32 {
                hi = xs[i]
            }
        }
        Summary[T] { count: xs.len, min_val: lo, max_val: hi }
    }
}

func main() -> i32 {
    var vals = List[i64].new()
    vals.push(42)
    vals.push(-7)
    vals.push(19)
    vals.push(104)
    s := Summary[i64].from_slice(vals.as_slice())
    line := f"count={s.count} min={s.min_val} max={s.max_val}"
    Console.println(line.as_str())
    0i32
}
```

**Command & Expected Output:**

```text
$ stagc ring_stats.stag -O2 -o ring_stats && ./ring_stats
count=4 min=-7 max=104
```

- **Monomorphization contract**: `Summary[i64]` is lowered to a concrete LLVM struct `{ i64, i64, i64 }` with zero dynamic dispatch or boxing.

### 21.2 Algebraic Data Types (`choice`), Exhaustive `match`, and `?` Propagation

**Input (`expr_eval.stag`):**

```stag
use kit.io (Console)
use kit.outcome (Outcome)
use kit.text (Text)

choice Op:
    Add(i64, i64)
    Div(i64, i64)

func eval(op: Op) -> Outcome[i64, str]:
    match op:
        case Op.Add(a, b): Outcome.Ok(a + b)
        case Op.Div(_, 0): Outcome.Err("division by zero")
        case Op.Div(a, b): Outcome.Ok(a / b)

func run_pipeline(x: i64, y: i64) -> Outcome[i64, str]:
    sum := eval(Op.Add(x, y))?
    quot := eval(Op.Div(sum, y))?
    Outcome.Ok(quot)

func main() -> i32:
    match run_pipeline(20, 5):
        case Outcome.Ok(v):
            msg := f"ok={v}"
            Console.println(msg.as_str())
        case Outcome.Err(e):
            Console.println(e)
    match run_pipeline(20, 0):
        case Outcome.Ok(_):
            Console.println("unexpected")
        case Outcome.Err(e):
            msg := f"err={e}"
            Console.println(msg.as_str())
    0i32
```

**Command & Expected Output:**

```text
$ stagc expr_eval.stag -O2 -o expr_eval && ./expr_eval
ok=5
err=division by zero
```

- **Exhaustiveness rule**: Omitting any `Op` variant without a wildcard `case _:` fails semantic analysis with a compile-time error before code generation.

### 21.3 Arena `zone` Scoping and Compile-Time Escape Rejection

**Valid Input (`zone_ok.stag`):**

```stag
use kit.io (Console)

func sum_in_zone(n: i64) -> i64 {
    var total: i64 = 0
    zone scratch {
        var buf: [4]i64 = [n, n + 1, n + 2, n + 3]
        for i in 0..4 {
            total += buf[i]
        }
    }
    total
}

func main() -> i32 {
    ans := sum_in_zone(10)
    msg := f"zone_sum={ans}"
    Console.println(msg.as_str())
    0i32
}
```

**Command & Expected Output:**

```text
$ stagc zone_ok.stag -O2 -o zone_ok && ./zone_ok
zone_sum=46
```

**Invalid Input (pointer escaping a `zone`):**

```stag
func bad_escape() -> *i64 {
    var leaked: *i64 = null
    zone z {
        x := 99
        leaked = &x
    }
    leaked
}
```

**Expected Compiler Diagnostic (non-zero exit):**

```text
ERROR E5xxx: pointer to zone-allocated value 'x' escapes zone 'z'
```

### 21.4 C ABI Interoperability (`extern record`, `extern union`, `packed`)

**C Translation Unit (`math_c.c`):**

```c
#include <stdint.h>

typedef struct { int64_t x; int64_t y; } Vec2C;
typedef union { uint32_t bits; float f; } FloatBits;

Vec2C c_add_vec2(Vec2C a, Vec2C b) {
    Vec2C out = { a.x + b.x, a.y + b.y };
    return out;
}

float c_next_float_bits(FloatBits v) {
    v.f += 1.0f;
    return v.f;
}
```

**Stag Caller (`main.stag`):**

```stag
use kit.io (Console)

extern record Vec2C {
    x: i64
    y: i64
}

extern union FloatBits {
    bits: u32
    f: f32
}

extern func c_add_vec2(a: Vec2C, b: Vec2C) -> Vec2C
extern func c_next_float_bits(v: FloatBits) -> f32

func main() -> i32 {
    v := c_add_vec2(Vec2C { x: 10, y: 20 }, Vec2C { x: 5, y: 7 })
    f := c_next_float_bits(FloatBits { bits: 1065353216u32 })
    // IEEE-754 1.0f32
    msg := f"vec=({v.x},{v.y}) next_f={f}"
    Console.println(msg.as_str())
    0i32
}
```

**Commands & Expected Output:**

```text
$ clang -O2 -c math_c.c -o math_c.o
$ stagc main.stag math_c.o -O2 -o c_interop && ./c_interop
vec=(15,27) next_f=2
```

### 21.5 Built-In Test Runner (`--test`) Input/Output Contract

**Input (`math_unit.stag`):**

```stag
use kit.check
use kit.math

test "gcd and lcm identities" {
    check.eq_i64(math.gcd_i64(48, 18), 6, "gcd(48, 18)")
    check.eq_i64(math.lcm_i64(12, 18), 36, "lcm(12, 18)")
}

test "clamp enforces bounds" {
    check.eq_i64(math.clamp_i64(-5, 0, 10), 0, "lower clamp")
    check.eq_i64(math.clamp_i64(42, 0, 10), 10, "upper clamp")
}
```

**Command & Expected Output:**

```text
$ stagc --test -O2 --no-color math_unit.stag
[PASS] gcd and lcm identities
[PASS] clamp enforces bounds
Summary: 2 passed, 0 failed (total 2) in 24.1 ms.
```

- Each `test` block runs in a crash-isolated child process so a trap or signal in one test never aborts subsequent test cases.
- Use `--list` to print discovered test names, `--filter <substr>` to select a subset, and `--fail-fast` to halt on the first failure.

---

## 22. Opt-In Low-Level Systems Extensions (`--unsafe`)

All constructs in this section are disabled by default and rejected at semantic analysis with diagnostic `E7001` unless `--unsafe` is passed explicitly to `stagc` (or `stag-lsp --unsafe` / VS Code setting `stag.lsp.allowUnsafeLowLevel`).

### 22.1 Activation Contract and Retained Static Verification

Passing `--unsafe` explicitly transfers responsibility for low-level memory, aliasing, alignment, atomic ordering, and target ISA invariants to the caller. The compiler does not guarantee memory safety when this flag is enabled; however, it continues to enforce every statically decidable invariant:

- Full static type soundness and explicit conversion discipline.
- Complete dispatch arm coverage and lexical scope confinement (`E7006`), plus forbidden control transfer out of `defer` (`E2087`).
- Pointer/slice target validation (`E7002`) and static call-site alias contradiction checking (`E7003`) for `@noalias` / `@restrict`.
- Calling-convention, ABI signature, large-aggregate (>64-byte) indirect argument, caller-local address, and active `defer`/`zone`/`Drop` cleanup verification for `@musttail` (`E7004`).
- Compile-time power-of-two lane count, constant shuffle mask, constant locality/alignment, and exact-size non-`Drop` `bit_cast` verification (`E7005`).
- LLVM inline assembly constraint and operand verification via `llvm::InlineAsm::verify` (`E2050`–`E2056`).
- Runtime bounds checks on `dispatch` and `jump` indices (unless `--unchecked` is also passed).

### 22.2 Scoped Computed Goto (`dispatch`, `jump`, `dispatch_addr`, `jump_addr`)

`dispatch` provides structured, function-local computed goto for bytecode interpreters and state machines without exposing arbitrary cross-function jump targets.

Syntax:

```stag
dispatch <index_expr> in [@arm0, @arm1, ...] {
    @arm0 {
        <statements>
        jump <next_index_expr>
    }
    @arm1 {
        tgt := dispatch_addr(@arm0)
        jump_addr(tgt)
    }
}
```

Semantics and lowering:

- The arm list `[@arm0, @arm1, ...]` defines a 0-based dense jump table; every declared label must have a corresponding arm body (`E7006`).
- `dispatch` emits a private constant LLVM global array of `blockaddress(@fn, %disp.<label>)` pointers and an `indirectbr` entry terminator.
- Each `jump <idx>` and `jump_addr(<ptr>)` emits a dedicated `indirectbr` site (enabling per-opcode hardware branch-target-buffer specialization in threaded interpreters).
- When runtime safety checks are enabled (default), `dispatch <idx>` and `jump <idx>` trap if `idx` is outside `0..<num_arms>`.
- Every `jump`, `jump_addr`, and `break` deterministically unwinds all arm-local `defer`, `zone`, and `Drop` cleanups before transferring control.
- `dispatch_addr(@arm)` returns `*u8` pointing to the LLVM `blockaddress` of `@arm` inside the enclosing `dispatch`; `jump_addr(ptr)` transfers control directly to a previously obtained address.
- Nested `dispatch` expressions are supported; `break <val>` exits the innermost enclosing `dispatch` (or labeled outer block) and supports returning arbitrarily large aggregates directly via `sret`/in-place initialization.

Worked example:

```stag
func run_vm(code: []i64) -> i64 {
    var pc: i64 = 0
    var acc: i64 = 0
    return dispatch code[pc] in [@halt, @inc, @dbl] {
        @halt {
            break acc
        }
        @inc {
            acc += 1
            pc += 1
            jump code[pc]
        }
        @dbl {
            acc *= 2
            pc += 1
            jump code[pc]
        }
    }
}

func main() -> i32 {
    prog: [5]i64 := [1, 1, 2, 1, 0]
    // inc, inc, dbl, inc, halt -> ((0+1+1)*2)+1 = 5
    return run_vm(prog[..]) as i32
}
```

Expected exit code: `5`.

### 22.3 Explicit SIMD Vector Types (`vec[N]T`) and Intrinsics

Stag defines fixed-width hardware SIMD vectors `vec[N]T` lowering directly to LLVM `<N x T>`:

- **Lane count `N`**: power of two in `{2, 4, 8, 16, 32, 64}`.
- **Element type `T`**: scalar integers (`i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`), floats (`f32`, `f64`), or `bool` (`<N x i1>`).
- **Operators**: element-wise `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, unary `-`, `+`, `~`, `!` (wrapping arithmetic for integer vectors; IEEE-754 for float vectors).
- **Lane access**: `v[i]` (`extractelement`), `v[i] = x` (`insertelement`), and compound assignment `v[i] += x`. Taking the address of a vector lane (`&v[i]`) is rejected with `E7005`.

Complete SIMD intrinsic reference:

| Category | Signature | LLVM Lowering / Semantics |
|---|---|---|
| Broadcast | `simd_splat[vec[N]T](x: T) -> vec[N]T` | `insertelement` + `shufflevector` splat |
| Array bridge | `simd_from_array(a: [N]T) -> vec[N]T` / `simd_to_array(v: vec[N]T) -> [N]T` | Direct vector load/store (`bool` packs/unpacks per lane); `simd_to_array` writes in-place for >64B vectors |
| Contiguous load | `simd_load[vec[N]T](p: *T) -> vec[N]T` / `simd_load_unaligned[vec[N]T](p: *T) -> vec[N]T` | Naturally aligned load vs `align 1` load |
| Contiguous store | `simd_store(p: *mut T, v)` / `simd_store_unaligned(p: *mut T, v)` / `simd_store_nontemporal(p: *mut T, v)` | Aligned store, `align 1` store, or `!nontemporal` streaming store |
| Indexed I/O | `simd_gather(base: *T, idx: vec[N]I, mask: vec[N]bool, passthru: vec[N]T) -> vec[N]T` | `llvm.masked.gather` (`vpgatherdd`/`vgatherdps` on AVX2) |
| Indexed I/O | `simd_scatter(base: *mut T, idx: vec[N]I, mask: vec[N]bool, vals: vec[N]T)` | `llvm.masked.scatter` |
| Comparisons | `simd_eq`, `simd_ne`, `simd_lt`, `simd_le`, `simd_gt`, `simd_ge(a, b) -> vec[N]bool` | `icmp`/`fcmp` producing lane mask |
| Mask ops | `simd_select(m, a, b)`, `simd_bitmask(m) -> u64`, `simd_any(m) -> bool`, `simd_all(m) -> bool` | `select`, `bitcast <N x i1> to iN` + `zext`, `vector.reduce.or/and` |
| Lane routing | `simd_shuffle(a: vec[N]T, b: vec[N]T, [i0, ...]) -> vec[M]T` | `shufflevector` (`M ∈ {2..64}`, indices in `-1..2N-1`, `-1` = poison) |
| Reinterpret | `simd_bitcast[vec[M]U](v: vec[N]T) -> vec[M]U` | Exact bit-width `bitcast` (`E7005` on width mismatch) |
| Math | `simd_fma(a, b, c)`, `simd_sqrt(v)`, `simd_abs(v)`, `simd_min(a, b)`, `simd_max(a, b)`, `simd_floor(v)`, `simd_ceil(v)` | `llvm.fma`, `llvm.sqrt`, `llvm.fabs`/`llvm.abs`, `minnum`/`smin`/`umin`, `maxnum`/`smax`/`umax`, `floor`, `ceil` |
| Saturating | `simd_add_sat(a, b)`, `simd_sub_sat(a, b)` | `llvm.sadd.sat` / `llvm.uadd.sat` / `llvm.ssub.sat` / `llvm.usub.sat` |
| Reductions | `simd_reduce_add`, `simd_reduce_mul`, `simd_reduce_min`, `simd_reduce_max`, `simd_reduce_and`, `simd_reduce_or`, `simd_reduce_xor` | `llvm.vector.reduce.*` horizontal reductions |

Worked example:

```stag
func dot8(a: *f32, b: *f32) -> f32 {
    va := simd_load_unaligned[vec[8]f32](a)
    vb := simd_load_unaligned[vec[8]f32](b)
    prod := simd_fma(va, vb, simd_splat[vec[8]f32](0.0f32))
    return simd_reduce_add(prod)
}

func main() -> i32 {
    xs: [8]f32 := [1.0f32, 2.0f32, 3.0f32, 4.0f32, 1.0f32, 2.0f32, 3.0f32, 4.0f32]
    ys: [8]f32 := [2.0f32; 8]
    return dot8(&xs[0], &ys[0]) as i32
}
// (1+2+3+4)*2*2 = 40
```

Expected exit code: `40`.

### 22.4 Hardware Bit-Manipulation and `bit_cast`

All bit intrinsics accept scalar integers (`i8`–`i64`, `u8`–`u64`) and integer SIMD vectors (`vec[N]I`), except `bit_pdep`/`bit_pext` (scalar integers) and `bit_bswap` (element width ≥ 16 bits; 8-bit operands are rejected with `E7005`):

| Intrinsic | Signature | Semantics / Lowering |
|---|---|---|
| `bit_clz` | `bit_clz(x: T) -> T` | Count leading zeros (`llvm.ctlz`, defined for `0` -> bitwidth) |
| `bit_ctz` | `bit_ctz(x: T) -> T` | Count trailing zeros (`llvm.cttz`, defined for `0` -> bitwidth) |
| `bit_popcnt` | `bit_popcnt(x: T) -> T` | Population count (`llvm.ctpop`) |
| `bit_bswap` | `bit_bswap(x: T) -> T` | Byte-order reversal (`llvm.bswap`, ≥16-bit elements) |
| `bit_reverse` | `bit_reverse(x: T) -> T` | Full bit-order reversal (`llvm.bitreverse`) |
| `bit_rotl` / `bit_rotr` | `bit_rotl(x: T, amt) -> T` / `bit_rotr(x: T, amt) -> T` | Funnel shift rotate (`llvm.fshl` / `llvm.fshr`) |
| `bit_pdep` / `bit_pext` | `bit_pdep(src: I, mask: I) -> I` / `bit_pext(src: I, mask: I) -> I` | Parallel bit deposit / extract (portable loop lowered to native instructions where supported) |
| `bit_cast` | `bit_cast[Dst](val: Src) -> Dst` | Zero-cost representation reinterpret; rejects size mismatch or `Drop` types at compile time (`E7005`) |

### 22.5 Raw Unaligned, Volatile, Non-Temporal, and Secure Memory Access

| Intrinsic | Signature | Semantics |
|---|---|---|
| `ptr_read_unaligned` | `ptr_read_unaligned[T](p: *T) -> T` | Load with `align 1` (safe for packed binary protocols / unaligned buffers). |
| `ptr_write_unaligned` | `ptr_write_unaligned[T](p: *mut T, v: T)` | Store with `align 1` (uses unaligned `memcpy` for >64B aggregates). |
| `ptr_read_volatile` | `ptr_read_volatile[T](p: *T) -> T` | `load volatile` — cannot be elided, hoisted, or merged (MMIO / hardware registers). |
| `ptr_write_volatile` | `ptr_write_volatile[T](p: *mut T, v: T)` | `store volatile` — preserves exact write visibility and ordering. |
| `ptr_read_nontemporal` | `ptr_read_nontemporal[T](p: *T) -> T` | Load tagged with `!nontemporal !{i32 1}` to avoid cache pollution on streaming reads. |
| `ptr_write_nontemporal` | `ptr_write_nontemporal[T](p: *mut T, v: T)` | Store tagged with `!nontemporal !{i32 1}` (`movntdq`/`stnp` on streaming writes). |
| `mem_zero_secure` | `mem_zero_secure(dst: *mut u8, count: i64)` | Volatile `memset` to `0` followed by an opaque inline-asm memory clobber (`"r,~{memory}"`) guaranteeing dead-store elimination cannot erase secret key zeroing. |

### 22.6 Hardware Hints, Optimizer Assertions, Barriers, and Constant-Time Select

| Intrinsic | Signature | Semantics |
|---|---|---|
| `prefetch_read` / `prefetch_write` | `prefetch_read(p: *T, loc: const i64)` / `prefetch_write(p: *mut T, loc: const i64)` | `llvm.prefetch` data-cache prefetch; `loc` must be a compile-time constant in `0..3` (`E7005`). |
| `assume` | `assume(cond: bool)` | `llvm.assume(cond)` — informs optimizer that `cond` is guaranteed true. |
| `assume_aligned` | `assume_aligned[P](p: P, align: const i64) -> P` | `llvm.assume(true) [ "align"(p, align) ]`; `align` must be a compile-time power of two (`E7005`). |
| `assume_range` | `assume_range[T](v: T, lo: const T, hi: const T)` | Emits `llvm.assume(v >= lo && v <= hi)` with `lo <= hi` verified at compile time (`E7005`). |
| `unreachable_unchecked` | `unreachable_unchecked() -> never` | LLVM `unreachable` terminator with zero trap code. |
| `likely` / `unlikely` | `likely(c: bool) -> bool` / `unlikely(c: bool) -> bool` | `llvm.expect.i1(c, true/false)` branch probability hint. |
| `cpu_pause` | `cpu_pause()` | Architecture spin-wait hint (`pause` on x86/x86_64, `yield` on AArch64/ARM). |
| `compiler_fence` | `compiler_fence()` | Inline-asm `"~{memory}"` barrier preventing compiler load/store reordering across the point. |
| `memory_fence` | `memory_fence()` | Hardware `fence seq_cst`. |
| `black_box` | `black_box[T](val: T) -> T` | Opaque optimization barrier preventing constant folding or dead-code elimination (ideal for microbenchmarks). |
| `select_branchless` | `select_branchless[T](c: bool, a: T, b: T) -> T` | LLVM `select` tagged with `!unpredictable` metadata to emit conditional moves (`cmov`/`csel`) instead of mispredicted branches. |
| `ct_select` | `ct_select[T](c: bool, a: T, b: T) -> T` | Data-oblivious constant-time select for integers, `bool`, and pointers: forms `mask = 0 - zext(c)` through an opaque single-register inline-asm identity (`"=r,0"`) before bitwise masking, preventing the optimizer from reintroducing secret-dependent branches. |

### 22.7 Lock-Free Hardware Atomics

Supported element types `T`: `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, `bool` (lowered to byte-sized atomic `i8` operations for LLVM verification compliance), and pointers (`*U`, `*mut U`). Read-modify-write arithmetic/bitwise operations (`atomic_fetch_*`) require integer types `I`.

| Intrinsic | Signature | Ordering |
|---|---|---|
| `atomic_load` / `atomic_load_acquire` / `atomic_load_relaxed` | `(p: *T) -> T` | `seq_cst` / `acquire` / `monotonic` |
| `atomic_store` / `atomic_store_release` / `atomic_store_relaxed` | `(p: *mut T, v: T)` | `seq_cst` / `release` / `monotonic` |
| `atomic_cas` | `atomic_cas(p: *mut T, expected: T, desired: T) -> (T, bool)` | `cmpxchg seq_cst seq_cst` returning `(previous_value, succeeded)` |
| `atomic_xchg` | `atomic_xchg(p: *mut T, v: T) -> T` | `atomicrmw xchg seq_cst` |
| `atomic_fetch_add`, `atomic_fetch_sub`, `atomic_fetch_and`, `atomic_fetch_or`, `atomic_fetch_xor` | `(p: *mut I, v: I) -> I` | `atomicrmw <op> seq_cst` returning previous value |

### 22.8 Manual `@noalias` / `@restrict`, `@musttail`, and Extended `asm`

#### Manual `@noalias` / `@restrict`

Attach `@noalias` (or its synonym `@restrict`) to pointer or slice parameters:

```stag
func saxpy(@noalias dst: *mut f32, @noalias src: *f32, a: f32, n: i64) {
    for i in 0..n {
        *ptr_offset(dst, i) = *ptr_offset(dst, i) + a * *ptr_offset(src, i)
    }
}
```

- Emits LLVM `noalias` parameter attributes and integrates into SZSM's disjointness proofs.
- Applying `@noalias` / `@restrict` to non-pointer, non-slice parameters fails with `E7002`.
- Passing provably aliasing arguments (same local, same field, or `ptr_offset` derived from the same base) to a `@noalias` parameter and another pointer/slice parameter fails statically with `E7003`.

#### Guaranteed Tail Calls (`@musttail`)

Prefix a `return` statement with `@musttail` to guarantee LLVM `musttail call` codegen (constant `O(1)` stack depth):

```stag
func ping(n: i64, acc: i64) -> i64 {
    if n <= 0 {
        return acc
    }
    @musttail return pong(n - 1, acc + 1)
}

func pong(n: i64, acc: i64) -> i64 {
    if n <= 0 {
        return acc
    }
    @musttail return ping(n - 1, acc + 2)
}
```

Static soundness checks (`E7004`):
- Requires a direct or function-pointer call expression in return position.
- Callee and caller must have identical calling convention, non-variadic status, return type, and non-ZST parameter ABI signature.
- Rejects large-aggregate (>64-byte) by-value parameters (whose indirect stack temporary would be invalidated by frame reuse; pass a pointer instead) and rejects arguments that pass `&local` from the caller's frame.
- Rejects any active `defer`, `zone`, or live `Drop` local requiring cleanup on function exit.
- Returning a large aggregate (>64 bytes) via `sret` IS supported because the caller's `sret` destination pointer is forwarded directly.

#### Extended Inline Assembly (`asm`)

Under `--unsafe`, `asm` extends the baseline form (Section 17.2) with:

- **Multiple outputs**: `out(a: "={rax}": u64, b: "={rdx}": u64)` returns a tuple `(u64, u64)` (or `(T0, T1, ...)` for N outputs, stored directly via `emitExprInto` for large tuples).
- **Read-write operands**: `inout(acc: "+r"(x))` (lowered to tied LLVM constraints `=r` + `0`).
- **Named template placeholders**: `{name}` and `${name:modifier}` resolved to positional LLVM operand indices; duplicate or undefined operand names fail with `E2055`.
- **SIMD vector operands**: `vec[N]T` values may be passed directly to register constraints (e.g., `"x"`, `"v"`).
- **`pure` modifier**: marks the inline assembly side-effect-free (allowing LLVM CSE/LICM/DCE); combining `pure` with a `"memory"` clobber fails with `E2053`.

Worked x86_64 64×64 -> 128-bit multiply example:

```stag
func mul_wide(a: u64, b: u64) -> (u64, u64) {
    return asm intel pure { "mul {rhs}" }
        out(lo: "={rax}": u64, hi: "={rdx}": u64)
        in("{rax}"(a), rhs: "r"(b))
        clobber("cc")
}
```

For `a = 1u64 << 40u64` and `b = 1u64 << 32u64`, `mul_wide(a, b)` returns `(0u64, 256u64)`.

---

## 23. Formal SMT Memory Verification (`--verify-memory=z3`), Contracts, `@trusted`, and `@critical`

### 23.1 Invocation, Solver Discovery, and Unified `--unsafe` Verification

Passing `--verify-memory=z3` replaces the default `szsm` static memory pass with an interactive SMT-LIB2 formal verification engine (`Z3MemoryVerifier`) backed by an external `z3` solver process communicating over stdio pipes.

> **Engineering Scope & Complexity Notice (`z3` vs default `szsm`):**
> `--verify-memory=z3` is designed for **small, modular, safety-critical functions and self-contained modules** (e.g., parsers, cryptographic primitives, allocators, protocol state machines) where exhaustive SMT proof across all possible inputs is required. Because SMT solving over linear/nonlinear arithmetic, arrays, and bit-vectors is NP-hard and can exhibit **exponential solver blowup** on large monolithic codebases (tens of thousands of lines, deeply nested loops, or uncontracted raw-pointer bit-manipulation code), Stag makes **no guarantee against exponential verification time or solver timeouts** under `--verify-memory=z3`. Pass `-v` / `--verbose` to inspect live per-function verification progress, VC counts, and timings.
>
> For full applications and large systems projects, the default **SZSM** verifier (`--verify-memory=szsm`) combines deterministic linear-time static analysis (escape proofs, borrow separation, CImport `nonnull`/overlap/bounds, heap UAF/double-free, path-sensitive nullability, and interval bounds) with runtime bounds/division/overflow traps, delivering equivalent practical safety in roughly **99% of real-world cases** with negligible practical difference and millisecond compile times.

Solver discovery searches in order:
1. Explicit `--z3-path=<path>` CLI argument.
2. `STAG_Z3_PATH` environment variable.
3. System `PATH` lookup for `z3` / `z3.exe`.
4. Standard installation prefixes (e.g., `C:\z3\bin\z3.exe` on Windows, `/usr/bin/z3`, `/usr/local/bin/z3`, `/opt/homebrew/bin/z3`).

If `z3` cannot be located or fails its SMT-LIB2 handshake, compilation halts with `E4011`.

`--verify-memory=z3` operates cleanly alongside `--unsafe` under a strict three-tier soundness model:
- **Tier 1 (Full Automatic Z3 Verification)**: unaligned/volatile/non-temporal raw I/O (`ptr_read_*`, `ptr_write_*`, `mem_zero_secure`), hardware hints turned into formal VCs (`assume(c)` proves `c`, `assume_range(v, lo, hi)` proves `lo <= v < hi`, `unreachable_unchecked()` proves `false`, plus exact models for `select_branchless`, `ct_select`, `assume_aligned`, `likely`/`unlikely`, `prefetch_*`, fences), bit-manipulation intrinsics (`bit_clz`, `bit_ctz`, `bit_popcnt` with exact `[0, width]` bounds, non-pointer `bit_cast`), native SIMD vectors (`simd_load*`/`simd_store*` proving `0 <= offset && offset + lanes <= cap`, `simd_bitmask` bounded to `[0, 2^lanes)`, pure lane arithmetic/reductions), lock-free atomics (`atomic_load_*` returning fresh values for concurrency soundness, `atomic_store_*`/`cas`/`xchg`/`fetch_*` proving pointer safety and havocing array memory), indexed `dispatch`/`jump`, `@noalias`, and `@musttail`.
- **Tier 2 (Manual Proof Contracts & Strictly Scoped `@trusted`)**: explicit contracts (`@requires`, `@ensures`, `@invariant`, `@decreases`), inline proof checkpoints (`@assert(expr)`), pure memory predicates (`old`, `valid_ptr`, `valid_range`, `disjoint`, `same_alloc`, `in_bounds`), and bounded universal quantifiers (`forall(i in lo..hi, pred)`), plus minimal `@trusted` boundaries (warning `W6009` if a `@trusted` body exceeds 32 statements).
- **Tier 3 (Unverifiable Constructs & Opt-In Surgical Fallback `--z3-fallback-szsm`)**: inline `asm`, computed `jump_addr`, pointer-producing `bit_cast`, and indexed `simd_gather`/`simd_scatter` cannot be modeled soundly by Z3. Outside `@trusted`, Z3 rejects them with `E4018` by default. Passing `--z3-fallback-szsm` routes **only** functions containing such Tier 3 constructs outside `@trusted` to Stag's `SZSM` static analyzer (recorded in `--emit=mem`), while all other functions remain formally verified by Z3.

```sh
stagc program.stag --verify-memory=z3 -o program
stagc program.stag --verify-memory=z3 --z3-only=parse_packet,verify_mac -o program  # verify only selected functions under Z3
stagc program.stag --verify-memory=z3 --verbose -o program     # live per-function verification progress
stagc program.stag --verify-memory=z3 --unsafe -o program      # unified Z3 + Tier 1 --unsafe verification
stagc program.stag --verify-memory=z3 --unsafe --z3-fallback-szsm -o program  # surgical SZSM fallback for Tier 3
stagc program.stag --verify-memory=z3 --z3-deep -o program     # high-effort proof search (k-induction + portfolio; hard E4018 on unknown)
stagc program.stag --verify-memory=z3 --z3-strict-unknown -o program          # hard E4018 on solver unknown in standard mode
stagc program.stag --verify-memory=z3 --emit=mem -o -          # verification certificate
stagc program.stag --verify-memory=z3 --emit=smt -o -          # full SMT-LIB2 transcript
stagc program.stag --verify-memory=z3 --z3-strict-overflow --z3-prove-termination -o program
```

**Scoped Verification (`--z3-only`) and Standard-Mode Timeout Fallback (`W4001`):**
- Passing `--z3-only=<pattern>` (repeatable or comma-separated) restricts Z3 SMT verification to functions whose name or module matches `<pattern>`; all other functions in the translation unit are verified by SZSM in linear time.
- In standard mode (without `--z3-deep` or `--z3-strict-unknown`), when Z3 returns `Unknown` or hits its timeout/rlimit on a complex function without finding a real counterexample, `stagc` emits warning `W4001` (recommending explicit `@requires`/`@invariant`/`@decreases` contracts or `--z3-deep`) and automatically verifies that function with SZSM instead of aborting the build. Genuine disproved bugs (`E4012..E4017`) always remain hard compile errors. Under `--z3-deep` or `--z3-strict-unknown`, any solver `Unknown` fails with `E4018`.

### 23.2 SMT Architecture, Theories, and Proof Obligations

Each function is symbolically executed in bottom-up call-graph topological order with recursive strongly connected components refined via a 3-round Kleene greatest-fixed-point pass. Verification conditions (VCs) are built inside a structurally hash-consed `SmtArena` (with canonical operand ordering for commutative operations) and reduced by Cone-of-Influence (COI) dependency slicing before dispatch to a persistent thread-local Z3 solver session.

| Component | Formal Model / Theory | Obligations Checked |
| :--- | :--- | :--- |
| **Pointer & Region Safety** | Object IDs (`0` = null, static globals, stack locals, zone allocations, heap allocations), lexical region depth, liveness predicates, nested record field escape tracking, coupled raw-pointer stepping invariants (`p = ptr_offset(p, k)` with `p.off - pre == i - i_init`), local record cursor field invariants (`cur.pos <= cur.limit`) | Region/zone escape including nested record fields (`E4012`), expired zone use (`E4012`), null dereference (`E4013`), capacity bounds `0 <= off < cap` (`E4014`) |
| **C Stdlib & Foreign C Boundary** | Exact byte-capacity, liveness, non-null, and disjointness models for `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strnlen`, `malloc`, `calloc`, `realloc`, `free`; GNU `const`/`pure`/`nonnull` attribute enforcement; universal liveness check on pointers crossing into C; nullable return pointer enforcement for all foreign C functions returning pointers | Allocation size `>= 0` (`E4014`), `count * sizeof(T)` overflow (`E4017`), `memcpy` overlap (`E4015`), C buffer OOB (`E4014`), use-after-free / expired-zone escape to C (`E4012`), unguarded nullable C return or `nonnull` violation (`E4013`) |
| **Alias-Aware Theory of Arrays & Content Ranges** | `QF_ALIA` `(Array Int Int)` keyed by canonical symbolic object terms; tracks `Int`, `Bool` (`0`/`1`), and pointer element `nonNull`/`live` arrays; updates may-alias arrays via `ite(wObj == otherObj, store(...), arr)`; synthesizes quantified array-content range invariants (`forall k: 0 <= arr[k] < B`) across initializing loops | Exact element read-over-write tracking, indirect lookup-table bounds `buf[lut[i]]`, pointer-array safety (`E4013`–`E4014`) |
| **Arithmetic & Bit-Vectors** | `QF_LIA` primary, CEGAR linear abstraction before `QF_NIA`, 2D/strided nonlinear bounds tautology lemmas (`(0 <= r <= R-1 && 0 <= s) => r*s <= (R-1)*s`), exact bitwise NOT (`~x` signed `-x - 1` and unsigned `(2^W - 1) - x`), targeted 64-bit `QF_BV` fallback for bitwise constraints (rejecting spurious linear bitwise models), exact truncation-toward-zero `tdiv`/`tmod` with separate pure linear remainder bounds `\|r\| < \|rhs\|` | Division/remainder by zero (`E4017`), `INT_MIN / -1` (`E4017`), `abs(INT_MIN)` (`E4017`), shift-count bounds `0 <= s < width` (`E4017`), index/offset/allocation overflow or all-arithmetic overflow with `--z3-strict-overflow` (`E4017`) |
| **Disjointness & Data Races** | Two-iteration symbolic check `k1 != k2` (`LoopCarriedIndep`) supporting flat, strided/affine, conditional guarded (`guard(k1) && guard(k2)`), pointer-offset (`*ptr_offset`), and nested 2D loops | Overlapping mutable call arguments & `mem_copy` (`E4015`), `@parallel` loop-carried write-write / write-read races (`E4015`) |
| **Ownership & RAII** | Path-sensitive `dropLive` boolean predicates per `Drop` local | Use-after-move (`E4016`), double-drop (`E4016`), and Z3-proved static `DropElision` (`AlwaysLive` / `AlwaysMoved` / `Dynamic`) |
| **Loop Invariants & Termination** | Octagonal, implicational (`flag => 0 <= v < L`), off-by-one (`v1 <= v2 + 1`), sum-bounded (`v1 + v2 <= B`), and 3-variable additive (`k == i + j`) Houdini fixed-point synthesis plus 2-step k-induction recovery under `--z3-deep` and explicit `@invariant` initiation/consecution; termination prover extracting conjuncts across `&&`/`||` and `if cond { break }` guards, two-pointer `v2 - v1`, merge-sum `max(0, r1) + max(0, r2)`, halving/shift/division, modulo-shrinking (`\|v\|`), recursive shape depth, 2- and 3-component lexicographic tuples, and explicit `@decreases` | User `@invariant` initiation and consecution (`E4014`), termination under `--z3-prove-termination` or `@decreases` (`E4018`) |
| **Bounded Acyclic Shape Analysis** | Detects self-referential records (`record Node { next: *mut Node }`), tracks per-object fields for `z.new(...)` / pointer field stores, maintains acyclic chain depth `shapeRank` (`null` -> `0`, fresh node -> `max(child.rank) + 1`), and proves `next.rank < cur.rank` while preserving `live` across `while cur != null { ... }` traversals | Null dereference (`E4013`), use-after-free / expired zone (`E4012`), and automatic traversal termination (`E4018`) |
| **Diagnostics & Counterexamples** | Human-readable Stag-syntax `violated condition:`, deduplicated goal-prioritized `counterexample:` with decoded 64-bit signed/hex bitvector values, and `active assumptions:` summary; `--z3-deep` suggestion on solver `unknown` | Clear, non-spurious failure diagnosis for `E4012`–`E4018` |
| **Union Active-Field Tracking** | `extern union` writes clear sibling field facts and record `activeUnionField` | Prevents unsound cross-field value propagation |

#### Explicit Soundness Non-Goals

The following domains are deliberately excluded from Z3 verification to maintain decidability and predictable sub-second compile times:

1. **IEEE-754 Floating-Point Arithmetic (`QF_FP`)**: floating-point expressions are soundly over-approximated as fresh unconstrained symbols (e.g., `f as i64` yields a fresh `i64` with full range axioms). Programs converting floats to array indices must explicitly bounds-check the resulting integer.
2. **Tier 3 Unverifiable Low-Level Operations (`asm`, `jump_addr`, pointer-producing `bit_cast`, `simd_gather`/`simd_scatter`)**: rejected under `--verify-memory=z3` with `E4018` unless isolated inside a minimal `@trusted { ... }` boundary or routed per-function to SZSM via `--z3-fallback-szsm`.
3. **General Cyclic Graph Separation Logic**: cyclic or arbitrary heap-graph mutations clear `isAcyclicRec` soundly rather than invoking undecidable quantified separation logic.

### 23.3 Formal Verification Contracts (`@requires`, `@ensures`, `@invariant`, `@decreases`, `@assert`)

Five pure contract constructs and six built-in memory predicates allow programmers to write explicit specifications when automatic inference is insufficient or when documenting low-level pointer/SIMD API boundaries:

| Construct | Target | Required Type | Semantics under `--verify-memory=z3` |
| :--- | :--- | :--- | :--- |
| `@requires(expr)` | `func` / method | `bool` | **Proved** at every call site (`E4014`); **assumed** on callee entry. |
| `@ensures(expr)` | `func` / method | `bool` | **Proved** at every return path (`E4014`, unless function is `@trusted`); **assumed** at call sites. May reference `result` and `old(expr)`. |
| `@invariant(expr)` | `while` / `for` / `loop` | `bool` | **Proved** for both initiation (loop entry) and consecution (every back-edge and `continue`) (`E4014`); assumed in body and post-loop state. |
| `@decreases(expr)` | `while` / `for` / `loop` | concrete integer | **Proved** `>= 0` while loop continues and strictly decreasing (`post < pre`) on every back-edge (`E4018`). |
| `@assert(expr)` | statement / expression | `bool` | **Anti-cheat proof checkpoint**: **proved** by Z3 first (`E4014` on failure); only if proved is it added as a downstream lemma. Zero runtime codegen. |
| `@nonnull(p)` | `func` / method | pointer/slice | Shorthand precondition desugaring to `@requires(valid_ptr(p))`. |
| `@bounds(p, n)` | `func` / method | pointer/slice, int | Shorthand precondition desugaring to `@requires(valid_range(p, n))`. |
| `@disjoint(p1, n1, p2, n2)` | `func` / method | pointers/slices, ints | Shorthand precondition desugaring to `@requires(disjoint(p1, n1, p2, n2))`. |

Built-in pure contract predicates (usable only inside `@requires`, `@ensures`, `@invariant`, `@assert`; zero runtime codegen):

| Predicate | Signature | Meaning |
| :--- | :--- | :--- |
| `old(expr)` | `T -> T` (`@ensures` only) | Evaluates `expr` (including `*p` and `s[i]`) in the function's entry state. |
| `valid_ptr(p)` | `ptr/slice -> bool` | `p` is live, non-null, and `0 <= p.offset < p.cap`. |
| `valid_range(p, n)` | `(ptr/slice, int) -> bool` | `n >= 0` and `(n > 0) => (p.live && p.nonNull && p.offset >= 0 && p.offset + n <= p.cap)`. |
| `disjoint(p1, n1, p2, n2)` | `(ptr/slice, int, ptr/slice, int) -> bool` | `[p1, p1+n1)` and `[p2, p2+n2)` are non-overlapping (distinct object/region, zero length, or disjoint intervals). |
| `same_alloc(p1, p2)` | `(ptr/slice, ptr/slice) -> bool` | `p1` and `p2` are non-null pointers to the same allocation object and region. |
| `in_bounds(p, idx)` | `(ptr/slice/array, int) -> bool` | `p` is live, non-null, and `0 <= p.offset + idx < p.cap`. |
| `forall(i in lo..hi, pred)` / `lo..=hi` | bounded quantifier -> `bool` | Proved via Skolemization (`lo <= sk < hi => pred(sk)`) and assumed via pattern-guided E-matching instantiation on array/pointer indices (keeps all solver queries pure `QF_ALIA`). |

All contract expressions are strictly type-checked in Semantic Analysis regardless of `--verify-memory` mode and must be **pure** (no assignments, function calls, loops, `zone` operations, `return`/`break`/`continue`, `asm`, or `jump`; violation emits `E6009`). Stag deliberately provides **no** unchecked `@assume_proof` outside `@trusted`: every `@assert(...)` must be formally proved before it can be relied upon. Contracts generate zero runtime instructions and zero overhead in compiled binaries.

```stag
@requires(n >= 0)
@ensures(result >= 0 && result <= n)
func clamp_nonneg(x: i64, n: i64) -> i64 {
    if x < 0 {
        return 0
    }
    if x > n {
        return n
    }
    return x
}

func sum_upto(n: i64) -> i64 {
    if n < 0 {
        return 0
    }
    var i: i64 = 0
    var acc: i64 = 0
    @invariant(i >= 0 && i <= n) @decreases(n - i) while i < n {
        acc = acc + i
        i = i + 1
    }
    return acc
}
```

### 23.4 Audited Verification Boundaries (`@trusted`)

`@trusted` marks a function or lexical block (`@trusted:` / `@trusted { ... }`) as an audited Z3 verification boundary:

- **What `@trusted` skips**: under `--verify-memory=z3`, Z3 VC emission is silenced inside the `@trusted` function or block. Symbolic state is still updated through the block so subsequent verified code retains exact facts.
- **Audit trail & TCB size guard**: every `@trusted` function and block is counted and listed explicitly in `--emit=mem` (`Trusted: N audited '@trusted' boundary(ies)`). Any `@trusted` function or block exceeding 32 statements emits warning `W6009` to keep the trusted computing base minimal.
- **What `@trusted` NEVER disables**:
  1. Full lexical, syntactic, type, borrow-mutability, and move semantic checking remain active.
  2. Runtime bounds, null, overflow, and division checks remain active (unless `--unchecked` is passed separately).
  3. The `--unsafe` semantic gate (`E7001`) remains active.
  4. Caller-side `@requires` verification on calls into a `@trusted` function remains active; a `@trusted` function's `@ensures` contract is exported as an audited assumption to its callers.

```stag
@trusted
@requires(n > 0)
@ensures(result >= 0 && result < n)
func external_hash_slot(key: i64, n: i64) -> i64 {
    var r: i64 = key % n
    if r < 0 {
        r = r + n
    }
    return r
}

func verified_caller(buf: []i64, key: i64) -> i64 {
    if buf.len == 0 {
        return 0
    }
    slot := external_hash_slot(key, buf.len)
    return buf[slot]    // Proved in bounds via audited @ensures(0 <= result < n)
}
```

Block form:

```stag
@trusted {
    // Audited inner operations excluded from Z3 VCs; logged in --emit=mem
    x = compute_step(x)
}
```

### 23.5 Exact Unoptimized Code Generation (`@critical`)

`@critical` marks a function or lexical block (`@critical:` / `@critical { ... }`) as an exact-execution section where compiler transformations and optimization heuristics must not alter the written instruction sequence:

- **LLVM IR guarantees**:
  - On a function: emits LLVM `optnone`, `noinline`, and `nomerge` function attributes; omits inferred memory-effect (`memory(...)`) and speculative parameter attributes; disables branch-weight (`MD_prof`) and loop vectorize/unroll metadata.
  - On a block (`@critical:` / `@critical { ... }`): self-contained blocks (no early `return`, outer `break`/`continue`, `jump`, or outer `Drop`/`zone` capture) are outlined into dedicated `internal noinline optnone nomerge` LLVM helper functions so LLVM skips all optimization passes inside the `@critical:` block while continuing to optimize the enclosing function normally under `-O1`/`-O2`/`-O3`. Blocks whose control flow escapes fall back safely to applying `optnone noinline nomerge` to the enclosing function.
- **Compiler pipeline guarantees**:
  - `HintAnalyzer` emits zero automatic hints (`@inline`, `@hot`, `@vectorize`, `@unroll`, `@likely`) inside `@critical` scopes. Combining `@critical` with explicit optimization hints (`@inline`, `@hot`, `@vectorize`, `@unroll`, `@parallel`) produces `W6008`.
  - `MemoryAnalyzer` forces every loop inside `@critical` scopes to remain `Sequential` (never auto-parallelized even under `--par=force`).
  - `CodeGen` forces runtime safety checks enabled inside `@critical` scopes regardless of `--unchecked`.
  - `SemanticAnalyzer` suppresses unused-variable (`W2002`), unused-parameter (`W2003`), and unmutated-`var` (`W2004`) warnings inside `@critical` scopes so intentional padding, dummy reads, or constant-time bookkeeping variables are preserved without spurious diagnostics.
- **Scope isolation**: code outside `@critical` remains fully controlled by normal CLI optimization flags (`-O2`, `-O3`, `--par`, `--cpu=native`).

```stag
@critical
func constant_time_verify(a: []u8, b: []u8) -> bool {
    if a.len != b.len {
        return false
    }
    var diff: u8 = 0
    var i: i64 = 0
    while i < a.len {
        diff = diff | (a[i] ^ b[i])
        i = i + 1
    }
    return diff == 0
}

func process_packet(buf: []u8) -> i64 {
    // Outer code is fully optimized at -O3
    var acc: i64 = 0
    @critical {
        // Outlined into `internal noinline optnone nomerge` helper
        var guard_step: i64 = buf.len
        acc = guard_step + 1
    }
    return acc * 2
}
```

### 23.6 Removed Experimental Feature: Relational Functional Equivalence (`@equiv`)

> [!NOTE]
> **Feature Removed.** Relational functional equivalence verification (`@equiv(ref_fn)`, `--verify-equiv`, `--z3-equiv-*`, and `@equiv_*` hints) was temporarily implemented as an experimental prototype and subsequently **removed completely** from the Stag compiler and language.
>
> **Rationale:** General relational functional equivalence across arbitrary recursive, heap-mutating, and algorithmically distinct programs is undecidable in the general case and could only be verified reliably for restricted subsets or small bounded input lengths. Stag refuses to ship partial or incomplete verification features that cannot deliver complete, predictable behavior across real-world codebases. Focus remains on complete, sound formal memory safety verification (`--verify-memory=z3`) and deterministic native compilation.

---

## 24. Diagnostic Code Reference & Editor Integration

### 24.1 Diagnostic Code Taxonomy

All diagnostics emitted by `stagc` and `stag-lsp` belong to a stable, phase-partitioned code space matching Section 19.4. Pass `--Werror` to treat all warnings as fatal errors.

| Range | Phase | Specific Codes & Examples |
| :--- | :--- | :--- |
| `E0000` | C++20 Embedding API | Invalid invocation or buffer error in `StagApi.cpp` |
| `E0001`–`E0013` | Lexer | Invalid UTF-8, unterminated string/comment, invalid escape sequence, malformed numeric literal |
| `E1001`–`E1099` | Parser | Unexpected token, rejected legacy indentation/`end` block (`E1090`), test declaration (`E1092`), inline `asm` grammar (`E1095`–`E1097`), `dispatch`/`jump` grammar (`E1098`), parser recursion limit (`E1099`) |
| `E1100`–`E1101` | Legacy Syntax | Removed legacy syntax errors |
| `E1999` | Formatter | Formatter safety verification failure (original source preserved) |
| `E2001`–`E2195` | Semantic Analysis, Module Loader & ConstEval | Missing `main` (`E2009`), undefined identifier (`E2015`), unknown module alias (`E2024`), argument mismatch (`E2025`–`E2026`), inline `asm` validation (`E2050`–`E2056`), constant evaluation (`E2076`–`E2079`), `static_assert` failure (`E2080`), missing method (`E2085`), control transfer in `defer`/`errdefer` (`E2087`), module not found / import cycle (`E2090`–`E2091`), C ABI / `extern` rules (`E2095`–`E2099`), generic inference (`E2102`), use-after-move (`E2133`), named/default args (`E2151`, `E2170`–`E2173`), duplicate test (`E2165`), semantic recursion limit (`E2195`) |
| `W2001`–`W2009` | Semantic Warnings | Unused locals/parameters/imports, unreachable statements, unmutated `var`, silently discarded `Outcome` (`W2009`) |
| `W4001` | Z3 Verifier Warning | Standard-mode solver `Unknown`/timeout fallback to SZSM (real disproved bugs `E4012..E4017` remain errors) |
| `E4001`, `E4004`–`E4010` | SZSM Memory & Region Analysis | Pointer escaping lexical `zone` or local stack frame (`E4001`), overlapping mutable borrow / `mem_copy` / C `memcpy` (`E4004`), invalid zone parameter/handle usage (`E4005`–`E4006`), definite null dereference or C `nonnull` violation (`E4007`), definite heap use-after-free / double-free / invalid `free` (`E4008`), definite array/slice/string/C buffer out-of-bounds (`E4009`), definite integer div/mod by zero, `INT_MIN / -1`, or contradicted `@assert` (`E4010`) |
| `E4011`–`E4018` | Z3 Formal Memory Verification | Missing/failed Z3 solver (`E4011`), region escape / expired zone / UAF / double-free (`E4012`), null dereference (`E4013`), index / slice / offset / raw-mem / SIMD bounds or `@requires`/`@ensures`/`@invariant`/`@assert`/`assume`/`unreachable_unchecked` failure (`E4014`), overlapping mutable call args or `@parallel` data race (`E4015`), use-after-move / double-drop (`E4016`), arithmetic / shift overflow or division-by-zero (`E4017`), solver unknown/timeout under `--z3-deep`/`--z3-strict-unknown`, unverified Tier 3 construct (`asm`, `jump_addr`, pointer `bit_cast`, `simd_gather`/`simd_scatter`), or unproved termination / `@decreases` (`E4018`) |
| `E6001`–`E6003`, `E6009` | Attribute & Contract Errors | Unknown attribute (`E6001`), invalid target construct (`E6002`), malformed argument (`E6003`), impure or invalid expression in `@requires`/`@ensures`/`@invariant`/`@decreases`/`@assert`/`forall` (`E6009`) |
| `W6001`–`W6009` | Hint & TCB Warnings | Contradictory `@inline`/`@noinline`, `@hot`/`@cold`, `@likely`/`@unlikely`, `@pure`, `@vectorize`, `@unroll`, `@parallel`, or `@critical` conflicts (`W6008`); oversized `@trusted` boundary exceeding 32 statements (`W6009`) |
| `E7001`–`E7006` | Opt-In Low-Level Extensions | Missing `--unsafe` gate (`E7001`), invalid `@noalias`/`@restrict` target (`E7002`), call-site `@noalias` violation (`E7003`), `@musttail` ABI/stack-frame/cleanup violation (`E7004`), SIMD/bit-intrinsic constant/type error (`E7005`), `dispatch`/`jump`/`dispatch_addr` scope or label error (`E7006`) |
| `E8001`–`E8007`, `E8010`, `E8012`, `E8020` | Backend, C ABI, Bitcode Bridge & Linker | Target lookup/machine creation (`E8001`–`E8002`), object/asm write (`E8003`–`E8005`), missing linker (`E8006`), linker failure (`E8007`), C ABI lowering error (`E8010`), parallel runtime compilation failure (`E8012`), `static inline` C bitcode compilation/linking failure (`E8020`) |
| `E9001`–`E9002` | Internal Verification | Post-codegen (`E9001`) or post-optimization (`E9002`) LLVM IR verification failure |

### 24.2 Visual Studio Code Extension & Project Repositories

- **VS Code Marketplace**: [https://marketplace.visualstudio.com/items?itemName=stag-lang.stag-lang](https://marketplace.visualstudio.com/items?itemName=stag-lang.stag-lang) (`code --install-extension stag-lang.stag-lang`)
- **VS Code Extension Repository**: [https://github.com/stag-lang/stag-vscode](https://github.com/stag-lang/stag-vscode)
- **Compiler & Standard Kit Repository**: [https://github.com/stag-lang/stag](https://github.com/stag-lang/stag)
- **Website & Documentation**: [https://stag-lang.github.io](https://stag-lang.github.io)



