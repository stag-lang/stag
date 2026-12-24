# Contributing to Stag

Thank you for your interest in contributing to the Stag compiler, Standard Kit, and Language Server. This document defines the engineering standards, verification workflow, and repository policies required for all contributions.

---

## Table of Contents

1. [Repository Architecture](#repository-architecture)
2. [Development Environment](#development-environment)
3. [Building and Testing](#building-and-testing)
4. [Coding Standards](#coding-standards)
5. [License Headers](#license-headers)
6. [Adding Tests and Regression Coverage](#adding-tests-and-regression-coverage)
7. [Compiler Fuzzing](#compiler-fuzzing)
8. [Pull Request Workflow and CI Gates](#pull-request-workflow-and-ci-gates)
9. [Release Process](#release-process)
10. [Reporting Bugs and Security Issues](#reporting-bugs-and-security-issues)
11. [License](#license)

---

## Repository Architecture

| Directory | Responsibility |
| :--- | :--- |
| `include/stag/` | Internal and public C++20 headers. `Stag.hpp` is the public embedding interface. |
| `src/` | Compiler pipeline (`Lexer`, `Parser`, `ModuleLoader`, `Sema`, `ConstEval`, `Hir`, `MemoryAnalysis`, `HintAnalysis`, `CodeGen`, `Optimizer`, `Backend`, `Driver`, `Formatter`, `LspServer`, `StagApi`). |
| `kit/` | The 18 embedded Standard Kit modules compiled into `stagc` at build time. |
| `kit/tests/` | Native Stag (`test "..." { ... }`) test suites — one `*_tests.stag` suite per Standard Kit module. |
| `tests/` | C++ unit tests (`stag_unit_tests`), end-to-end compiler/runtime tests (`stag_e2e_tests`), and hunted fuzzer regression tests (`stag_fuzz_tests`). |
| `tools/fuzzer/` | Standalone 6-engine coverage-guided fuzzer targeting lexer, parser, sema, HIR, codegen, optimizer, and formatter. |
| `examples/` | End-to-end runnable language examples, including multi-module and C FFI demonstrations. |
| `installer/` | Native Windows and Linux installer source and packaging scripts. |
| `scripts/` | Repository maintenance scripts (e.g., SPDX license header verification). |
| `docs/` | Technical documentation (`GUIDE.md`, `EMBEDDING_API.md`). |

---

## Development Environment

### Required Toolchain

- **C++20 compiler**: Clang 18+ or GCC 13+
- **CMake**: 3.20 or newer
- **Build generator**: Ninja (recommended)
- **LLVM**: LLVM 18–23 development libraries (`llvm-config` and CMake package config)
- **Python 3**: 3.9+ (for license header verification scripts)

### Platform Notes

- **Linux (Ubuntu/Debian)**: Install `clang-20`, `llvm-20-dev`, `lld-20`, `cmake`, `ninja-build`, `zlib1g-dev`, `libzstd-dev`, `libtinfo-dev`, `libffi-dev`, `libxml2-dev`.
- **macOS (arm64)**: Install `llvm`, `cmake`, `ninja` via Homebrew.
- **Windows (x64)**: Install MSYS2 UCRT64 with `mingw-w64-ucrt-x86_64-clang`, `mingw-w64-ucrt-x86_64-llvm`, `mingw-w64-ucrt-x86_64-cmake`, and `mingw-w64-ucrt-x86_64-ninja`.

---

## Building and Testing

### Configure and Build

```bash
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
```

### Run All Verification Suites

```bash
ctest --test-dir build --output-on-failure
```

This executes:
1. `stag_unit_tests` — Lexer, Parser, Sema, CodeGen, LSP, and C++20 Embedding API unit tests.
2. `stag_e2e_tests` — End-to-end compilation and execution tests across optimization levels (`-O0`–`-O3`), auto-parallelism modes, C FFI, debug info, formatter checks, and all 18 native Standard Kit test suites (`kit/tests/*_tests.stag`).
3. `stag_fuzz_tests` — Deterministic regression suite covering every previously discovered fuzzer failure.

### Run a Single Standard Kit Suite

```bash
./build/stagc --test -O2 kit/tests/table_tests.stag
```

---

## Coding Standards

### C++20 Compiler Code

- Target clean compilation with zero warnings under `-Wall -Wextra`.
- Prefer value semantics, `std::unique_ptr`, `std::string_view`, and explicit ownership over raw owning pointers.
- Never silently swallow errors or allow undefined behavior on malformed input: invalid Stag source must always produce structured diagnostics (`E1xxx`–`E8xxx`) and never crash, assert-abort, or leak memory.
- Keep public headers in `include/stag/Stag.hpp` free of LLVM headers so downstream embedders do not transitively require LLVM include paths.
- Keep diagnostics, CLI output, and documentation factual, precise, and free of marketing language.

### Stag Standard Kit, Examples, Pull Requests, and Issues

- **Official block syntax (`{ ... }`) is mandatory**: Brace-delimited blocks (`{ ... }`) are the official, canonical syntax of Stag. All pull requests, issue reproducers, Standard Kit modules (`kit/`), test suites (`kit/tests/`), and examples (`examples/`) **must** use brace-delimited blocks as enforced by `format.json` (`"block_style": "braces"`). Indentation-based (`:`) and `end`-terminated block styles emit deprecation warning `W1001`, carry no stability guarantee, and may be removed in any future release.
- Every new or modified Standard Kit module in `kit/` must maintain a matching native test suite in `kit/tests/<module>_tests.stag`.
- Prefer safe, overflow-free arithmetic and explicit error propagation via `Maybe[T]` or `Outcome[T, E]`.
- Ensure all `Drop` implementations are idempotent (reset pointers to `null` and lengths/capacities to `0`).

---

## License Headers

All Stag-authored source files (`.cpp`, `.hpp`, `.h`, `.c`, `.stag`, `.cmake`, `.yml`, `.ps1`, `.sh`, `.py`, and `CMakeLists.txt`) must carry the standard Apache-2.0 SPDX header at the top of the file.

Do **not** add Stag copyright headers to third-party code under `tools/fuzzer/third_party/`.

Verify headers across the repository before opening a pull request:

```bash
python3 scripts/apply_license_headers.py --check .
```

To insert missing headers automatically:

```bash
python3 scripts/apply_license_headers.py .
```

---

## Adding Tests and Regression Coverage

Every change must include verification matching its scope:

- **Frontend / Analysis / CodeGen fix**: Add unit tests in `tests/LexerTests.cpp`, `tests/ParserTests.cpp`, `tests/SemaTests.cpp`, or `tests/CodeGenTests.cpp`, plus an end-to-end test in `tests/EndToEndTests.cpp` when runtime behavior is affected.
- **LSP change**: Add protocol-level tests in `tests/LspTests.cpp`.
- **Public API change**: Add coverage in `tests/ApiTests.cpp` and update `docs/EMBEDDING_API.md`.
- **Standard Kit change**: Add test cases to `kit/tests/<module>_tests.stag` and verify under both `-O0` and `-O2`.
- **Fuzzer-discovered crash or miscompilation**: Add a deterministic regression case to `tests/FuzzTests.cpp`.

---

## Compiler Fuzzing

Before submitting non-trivial parser, type-checker, formatter, or codegen changes, run the multi-engine fuzzer:

```bash
cmake -S tools/fuzzer -B tools/fuzzer/build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build tools/fuzzer/build -j
./tools/fuzzer/build/stag-fuzz-hunter --runs=20000 --threads=auto
```

The fuzzer tests lexing, parsing, semantic analysis, HIR lowering, memory/parallelism analysis, LLVM IR verification, optimization, and `--fmt-experimental` round-trip idempotence. Any discovered issue is automatically minimized and recorded for inclusion in `tests/FuzzTests.cpp`.

---

## Pull Request Workflow and CI Gates

1. Fork [https://github.com/stag-lang/stag](https://github.com/stag-lang/stag) and create a focused branch from `main`.
2. Keep commits atomic and descriptive. Do **not** include `[release vX.Y.Z]` directives in feature or bugfix pull requests.
3. Verify locally:
   - `cmake --build build -j` succeeds cleanly.
   - `ctest --test-dir build --output-on-failure` passes 100%.
   - `python3 scripts/apply_license_headers.py --check .` passes.
   - `docs/` is updated if CLI flags, language semantics, Standard Kit APIs, or embedding APIs changed.
4. Open a pull request against `main`.

Every pull request must pass the automated CI matrix (`.github/workflows/ci.yml`) before merge:
- Multi-architecture builds and full `ctest` suites on **Linux x64**, **Linux arm64**, **macOS arm64**, and **Windows x64**.
- A **1,000,000-iteration** multi-engine compiler fuzzing gate.
- Maintainer human code review via the `pr-gate` check.

---

## Release Process

Maintainers publish releases through `.github/workflows/release.yml`. Ordinary pushes to `main` do not trigger a release. A release build and artifact upload runs when:

1. A maintainer creates or publishes a GitHub Release for a semantic version tag (e.g. `v0.2.1`) with their own release notes — the workflow builds and tests all four architectures and uploads all installers, archives, and `SHA256SUMS.txt` directly onto that release without modifying its notes, or
2. A commit pushed to `main` includes `[release vX.Y.Z]` / `release: vX.Y.Z`, or the `Release Build & Publish` workflow is manually dispatched with a `tag` input.

The workflow builds and runs `ctest` across all four target architectures, generates installers and portable archives, computes `SHA256SUMS.txt`, and uploads all assets to the corresponding GitHub Release.

---

## Reporting Bugs and Security Issues

- **Bugs and compiler crashes**: Open an issue at [https://github.com/stag-lang/stag/issues](https://github.com/stag-lang/stag/issues) with a minimal `.stag` reproducer, `stagc --version`, target platform, and full diagnostic output.
- **Security vulnerabilities**: Report security-sensitive issues privately via GitHub Security Advisories on [https://github.com/stag-lang/stag/security](https://github.com/stag-lang/stag/security) rather than public issues.

---

## License

By contributing to Stag, you agree that your contributions are licensed under the [Apache License, Version 2.0](LICENSE).
