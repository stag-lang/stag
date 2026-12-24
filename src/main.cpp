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

#include "stag/Driver.hpp"
#include "stag/FormatConfig.hpp"
#include "stag/Formatter.hpp"

#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

namespace {

#ifndef STAG_VERSION_STRING
#define STAG_VERSION_STRING "0.2.0"
#endif

constexpr const char *kVersionString = "stagc " STAG_VERSION_STRING;

void printUsage(std::ostream &os) {
    os << "Usage: stagc [options] <input.stag> [extra.o|extra.a|extra.lib ...]\n"
       << "       stagc --fmt-experimental [-i|--in-place] [--check] [-o <out>] <file.stag> [...]\n"
       << "\n"
       << "Options:\n"
       << "  -o <path>            Write output to <path> ('-' for stdout on text formats)\n"
       << "  -I <dir>             Add directory to module and C header search path\n"
       << "  --c-include <dir>    Add C header search directory for 'use c'\n"
       << "  -D <NAME[=VAL]>      Define C preprocessor macro for 'use c' headers\n"
       << "  --c-flag <flag>      Pass extra Clang frontend flag when importing C headers\n"
       << "  --emit-c-header <p>  Generate a C11/C++11..23 header (.h) alongside normal compilation\n"
       << "  --c-header-prefix <P>\n"
       << "                       Custom include-guard prefix for generated C/C++ header\n"
       << "  --c-header-namespace <ns>\n"
       << "                       Optional C++ namespace wrapping exported C++ helpers and symbols\n"
       << "  --kit-path <dir>     Override the embedded Standard Kit ('kit.*') directory\n"
       << "  --no-kit             Disable the embedded Standard Kit (freestanding mode)\n"
       << "  -L <dir>             Add directory to linker library search path\n"
       << "  -l <lib>             Link against library <lib>\n"
       << "  --emit=<kind>        Output kind: exe (default), obj, asm, ir, c-header, ast, hir, mem, smt, par, hints, tokens\n"
       << "  -O<level>            Optimization level: 0 (default), 1, 2, 3, s, z\n"
       << "  --debug              Fast incremental debug build (-O0, FastISel, parallel partitioned codegen)\n"
       << "  --no-cache           Disable incremental object cache\n"
       << "  --cache-dir <dir>    Override incremental build cache directory (default: <out-dir>/.stag-cache)\n"
       << "  --time-passes        Print per-phase compilation timings to stderr\n"
       << "  --cpu=<name|native>  Target CPU for SIMD/vectorization (alias: -mcpu=<name|native>)\n"
       << "  --features=<list>    Extra LLVM target CPU features, e.g. +avx2,+fma (alias: --mattr)\n"
       << "  --par[=<mode>]       Auto-parallelize proved loops: off (default), auto, force, autotune\n"
       << "  --threads=<N|auto>   Worker thread count for --par (alias: -j <N|auto>)\n"
       << "  --Werror             Treat all compiler warnings as errors (alias: --warnings-as-errors)\n"
       << "  -g                   Emit DWARF/CodeView debug information\n"
       << "  --unchecked          Disable runtime bounds, division, and overflow trap checks\n"
       << "  --verify-memory=<m>  Memory verifier engine: szsm (default) or z3 (formal SMT proof; supports --unsafe)\n"
       << "  --z3-verify          Shorthand for --verify-memory=z3\n"
       << "  --z3-path=<path>     Explicit path to Z3 executable (default: auto-detect via STAG_Z3_PATH / PATH)\n"
       << "  --z3-timeout=<ms>    Per-obligation Z3 timeout in milliseconds (default: 2000; 15000 in --z3-deep)\n"
       << "  --z3-strict-overflow With --verify-memory=z3, prove all signed arithmetic overflow-free\n"
       << "  --z3-prove-termination\n"
       << "                       With --verify-memory=z3, require formal loop termination proofs\n"
       << "  --z3-deep            With --verify-memory=z3, enable deep verification (higher solver budget,\n"
       << "                       2-step k-induction, deeper case-splitting, multi-tactic portfolio)\n"
       << "  --z3-fallback-szsm   With --verify-memory=z3, fall back per-function to SZSM static analysis\n"
       << "                       ONLY for functions containing unverifiable low-level constructs\n"
       << "                       (asm, jump_addr, bit_cast-to-ptr, simd_gather/scatter) outside @trusted\n"
       << "  --unsafe             Enable opt-in low-level extensions (computed dispatch, SIMD vectors,\n"
       << "                       unaligned/volatile/atomic/hardware intrinsics, @noalias, @musttail,\n"
       << "                       multi-output/inout asm); caller assumes full safety responsibility\n"
       << "  --allow-legacy-blocks\n"
       << "                       Permit legacy indentation and 'end' block syntax with warning W1001;\n"
       << "                       official Stag syntax is brace-delimited '{ ... }' and new compiler\n"
       << "                       features only support braces\n"
       << "  --target=<triple>    Target triple (default: host target)\n"
       << "  --verify-only        Run frontend and LLVM IR verification without writing output\n"
       << "  --test               Build and run 'test \"...\" { ... }' blocks with crash isolation\n"
       << "  --filter <substr>    With --test, run only tests whose name contains <substr>\n"
       << "  --list               With --test, list discovered test names without running them\n"
       << "  --fail-fast          With --test, stop immediately after the first failing test\n"
       << "  --fmt-experimental   [beta] Format Stag source code into canonical '{ ... }' brace style\n"
       << "                       (also converts legacy indentation/'end' files to '{ ... }')\n"
       << "  --fmt                [beta] Requires '--fmt-experimental' to enable formatter\n"
       << "  --format-config <p>  Apply style/policy rules from a format.json file (compile & --fmt-experimental)\n"
       << "  -i, --in-place       With --fmt-experimental, overwrite input file(s) in place\n"
       << "  --check              With --fmt-experimental, exit non-zero if any file is not canonically formatted\n"
       << "  --dump-ir            Print LLVM IR to stdout\n"
       << "  --no-color           Disable ANSI colors in diagnostics\n"
       << "  --version            Print version information\n"
       << "  -h, --help           Print this help message\n";
}

bool parseEmitKind(std::string_view value, stag::EmitKind &out) noexcept {
    if (value == "exe") { out = stag::EmitKind::Executable; return true; }
    if (value == "obj") { out = stag::EmitKind::Object; return true; }
    if (value == "asm") { out = stag::EmitKind::Assembly; return true; }
    if (value == "ir") { out = stag::EmitKind::LlvmIr; return true; }
    if (value == "ast") { out = stag::EmitKind::Ast; return true; }
    if (value == "hir") { out = stag::EmitKind::Hir; return true; }
    if (value == "mem") { out = stag::EmitKind::Mem; return true; }
    if (value == "smt") { out = stag::EmitKind::Smt; return true; }
    if (value == "par") { out = stag::EmitKind::Par; return true; }
    if (value == "hints") { out = stag::EmitKind::Hints; return true; }
    if (value == "tokens") { out = stag::EmitKind::Tokens; return true; }
    if (value == "c-header" || value == "cheader" || value == "h") {
        out = stag::EmitKind::CHeader;
        return true;
    }
    return false;
}

bool parseParMode(std::string_view value, stag::hir::ParMode &out) noexcept {
    if (value == "off") { out = stag::hir::ParMode::Off; return true; }
    if (value == "auto") { out = stag::hir::ParMode::Auto; return true; }
    if (value == "force") { out = stag::hir::ParMode::Force; return true; }
    if (value == "autotune") { out = stag::hir::ParMode::Autotune; return true; }
    return false;
}

bool parseThreadCount(std::string_view value, int32_t &out) noexcept {
    if (value == "auto") {
        out = 0;
        return true;
    }
    if (value.empty()) return false;
    int64_t acc = 0;
    for (char c : value) {
        if (c < '0' || c > '9') return false;
        acc = acc * 10 + (c - '0');
        if (acc > 64) return false;
    }
    if (acc < 1) return false;
    out = static_cast<int32_t>(acc);
    return true;
}

bool parseOptLevel(std::string_view value, stag::OptLevel &out) noexcept {
    if (value == "0") { out = stag::OptLevel::O0; return true; }
    if (value == "1") { out = stag::OptLevel::O1; return true; }
    if (value == "2") { out = stag::OptLevel::O2; return true; }
    if (value == "3") { out = stag::OptLevel::O3; return true; }
    if (value == "s") { out = stag::OptLevel::Os; return true; }
    if (value == "z") { out = stag::OptLevel::Oz; return true; }
    return false;
}

int runFormatterCli(const std::vector<std::string> &files, const std::string &outputPath,
                    const std::string &formatConfigPath, bool inPlace, bool checkOnly,
                    bool useColor) {
    std::cerr << "note: stagc formatter is currently in beta (--fmt-experimental)\n";
    if (files.empty()) {
        std::cerr << "error: no input file specified for '--fmt-experimental'\n";
        return 2;
    }
    if (!outputPath.empty() && files.size() > 1) {
        std::cerr << "error: '-o' cannot be combined with multiple input files in '--fmt-experimental'\n";
        return 2;
    }
    if (inPlace && checkOnly) {
        std::cerr << "error: '--in-place' and '--check' cannot be combined\n";
        return 2;
    }

    std::optional<stag::FormatOptions> explicitOpts;
    if (!formatConfigPath.empty()) {
        stag::FormatConfig cfg;
        stag::DiagnosticEngine cfgDiags;
        if (!stag::loadFormatConfigFile(formatConfigPath, cfg, cfgDiags)) {
            stag::SourceManager emptySm;
            cfgDiags.render(std::cerr, emptySm, useColor);
            return 1;
        }
        explicitOpts = stag::FormatOptions::fromConfig(cfg);
    }

    int exitCode = 0;
    for (const std::string &path : files) {
        stag::FormatOptions fmtOpts;
        if (explicitOpts.has_value()) {
            fmtOpts = *explicitOpts;
        } else if (auto discovered = stag::discoverFormatConfig(path)) {
            stag::FormatConfig cfg;
            stag::DiagnosticEngine cfgDiags;
            if (!stag::loadFormatConfigFile(*discovered, cfg, cfgDiags)) {
                stag::SourceManager emptySm;
                cfgDiags.render(std::cerr, emptySm, useColor);
                return 1;
            }
            if (cfg.enforce) {
                fmtOpts = stag::FormatOptions::fromConfig(cfg);
            }
        }

        std::ifstream ifs(path, std::ios::binary);
        if (!ifs) {
            std::cerr << "error: cannot open file '" << path << "'\n";
            return 1;
        }
        std::ostringstream ss;
        ss << ifs.rdbuf();
        std::string source = ss.str();

        // Normalize CRLF -> LF for clean comparison/formatting
        std::string normalizedSource;
        normalizedSource.reserve(source.size());
        for (size_t i = 0; i < source.size(); ++i) {
            if (source[i] == '\r' && i + 1 < source.size() && source[i + 1] == '\n') {
                continue;
            }
            normalizedSource.push_back(source[i]);
        }

        stag::SourceManager sm;
        (void)sm.addBuffer(path, normalizedSource);
        stag::DiagnosticEngine diags;
        const stag::FormatResult res = stag::formatSource(normalizedSource, path, diags, fmtOpts);
        if (!res.success) {
            diags.render(std::cerr, sm, useColor);
            return 1;
        }

        if (checkOnly) {
            if (res.formatted != normalizedSource) {
                std::cerr << path << ": needs formatting\n";
                exitCode = 1;
            }
            continue;
        }

        if (inPlace) {
            if (res.formatted != source) {
                std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
                if (!ofs) {
                    std::cerr << "error: cannot write file '" << path << "'\n";
                    return 1;
                }
                ofs << res.formatted;
                if (!ofs) {
                    std::cerr << "error: failed writing file '" << path << "'\n";
                    return 1;
                }
            }
            continue;
        }

        if (!outputPath.empty() && outputPath != "-") {
            std::ofstream ofs(outputPath, std::ios::binary | std::ios::trunc);
            if (!ofs) {
                std::cerr << "error: cannot write output file '" << outputPath << "'\n";
                return 1;
            }
            ofs << res.formatted;
            if (!ofs) {
                std::cerr << "error: failed writing output file '" << outputPath << "'\n";
                return 1;
            }
        } else {
            std::cout << res.formatted;
        }
    }
    return exitCode;
}

} // namespace

int main(int argc, char **argv) {
    stag::CompileOptions options;
    bool fmtMode = false;
    bool fmtExperimental = false;
    bool fmtInPlace = false;
    bool fmtCheck = false;
    std::vector<std::string> fmtFiles;

    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg == "-h" || arg == "--help") {
            printUsage(std::cout);
            return 0;
        }
        if (arg == "--version") {
            std::cout << kVersionString << "\n";
            return 0;
        }
        if (arg == "--fmt-experimental") {
            fmtMode = true;
            fmtExperimental = true;
            continue;
        }
        if (arg == "--fmt") {
            fmtMode = true;
            continue;
        }
        if (arg == "--format-config") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--format-config'\n";
                return 2;
            }
            options.formatConfigPath = argv[++i];
            continue;
        }
        if (arg.starts_with("--format-config=")) {
            options.formatConfigPath = std::string(arg.substr(16));
            continue;
        }
        if (arg == "-i" || arg == "--in-place") {
            fmtInPlace = true;
            continue;
        }
        if (arg == "--check") {
            fmtCheck = true;
            continue;
        }
        if (arg == "-g") {
            options.debugInfo = true;
            continue;
        }
        if (arg == "--debug") {
            options.debugFast = true;
            continue;
        }
        if (arg == "--no-cache") {
            options.noCache = true;
            continue;
        }
        if (arg == "--cache-dir") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--cache-dir'\n";
                return 2;
            }
            options.cacheDir = argv[++i];
            continue;
        }
        if (arg.starts_with("--cache-dir=")) {
            options.cacheDir = std::string(arg.substr(12));
            continue;
        }
        if (arg == "--time-passes") {
            options.timePasses = true;
            continue;
        }
        if (arg == "--unchecked") {
            options.runtimeChecks = false;
            continue;
        }
        if (arg == "--unsafe") {
            options.allowUnsafeLowLevel = true;
            continue;
        }
        if (arg == "--allow-legacy-blocks") {
            options.allowLegacyBlocks = true;
            continue;
        }
        if (arg == "--z3-strict-overflow") {
            options.z3StrictOverflow = true;
            continue;
        }
        if (arg == "--z3-prove-termination") {
            options.z3ProveTermination = true;
            continue;
        }
        if (arg == "--z3-deep" || arg == "--z3-effort=deep") {
            options.z3Deep = true;
            continue;
        }
        if (arg == "--z3-effort=standard") {
            options.z3Deep = false;
            continue;
        }
        if (arg == "--no-kit") {
            options.enableEmbeddedKit = false;
            continue;
        }
        if (arg == "--kit-path") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--kit-path'\n";
                return 2;
            }
            options.kitPath = argv[++i];
            continue;
        }
        if (arg.starts_with("--kit-path=")) {
            options.kitPath = std::string(arg.substr(11));
            continue;
        }
        if (arg == "--verify-only") {
            options.verifyOnly = true;
            continue;
        }
        if (arg == "--test") {
            options.testMode = true;
            continue;
        }
        if (arg == "--list") {
            options.testListOnly = true;
            continue;
        }
        if (arg == "--fail-fast") {
            options.testFailFast = true;
            continue;
        }
        if (arg == "--filter") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--filter'\n";
                return 2;
            }
            options.testFilter = argv[++i];
            continue;
        }
        if (arg.starts_with("--filter=")) {
            options.testFilter = std::string(arg.substr(9));
            continue;
        }
        if (arg == "--dump-ir") {
            options.dumpIr = true;
            continue;
        }
        if (arg == "--no-color") {
            options.useColor = false;
            continue;
        }
        if (arg == "--par" || arg == "--parallel") {
            options.parMode = stag::hir::ParMode::Auto;
            continue;
        }
        if (arg.starts_with("--par=")) {
            if (!parseParMode(arg.substr(6), options.parMode)) {
                std::cerr << "error: unknown --par mode '" << arg.substr(6)
                          << "' (expected off, auto, force, or autotune)\n";
                return 2;
            }
            continue;
        }
        if (arg.starts_with("--parallel=")) {
            if (!parseParMode(arg.substr(11), options.parMode)) {
                std::cerr << "error: unknown --parallel mode '" << arg.substr(11)
                          << "' (expected off, auto, force, or autotune)\n";
                return 2;
            }
            continue;
        }
        if (arg == "--threads" || arg == "-j") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '" << arg << "'\n";
                return 2;
            }
            if (!parseThreadCount(argv[++i], options.parThreads)) {
                std::cerr << "error: invalid thread count '" << argv[i]
                          << "' (expected 'auto' or integer 1..64)\n";
                return 2;
            }
            continue;
        }
        if (arg.starts_with("--threads=")) {
            if (!parseThreadCount(arg.substr(10), options.parThreads)) {
                std::cerr << "error: invalid thread count '" << arg.substr(10)
                          << "' (expected 'auto' or integer 1..64)\n";
                return 2;
            }
            continue;
        }
        if (arg == "-o") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '-o'\n";
                return 2;
            }
            options.outputPath = argv[++i];
            continue;
        }
        if (arg == "-I" || arg == "--import-path") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '" << arg << "'\n";
                return 2;
            }
            options.importPaths.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-I") && arg.size() > 2) {
            options.importPaths.emplace_back(arg.substr(2));
            continue;
        }
        if (arg == "--c-include") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing directory after '--c-include'\n";
                return 2;
            }
            options.cIncludeDirs.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("--c-include=")) {
            options.cIncludeDirs.emplace_back(arg.substr(12));
            continue;
        }
        if (arg == "--emit-c-header") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing output path after '--emit-c-header'\n";
                return 2;
            }
            options.emitCHeaderPath = argv[++i];
            continue;
        }
        if (arg.starts_with("--emit-c-header=")) {
            options.emitCHeaderPath = arg.substr(16);
            continue;
        }
        if (arg == "--c-header-prefix") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing prefix after '--c-header-prefix'\n";
                return 2;
            }
            options.cHeaderPrefix = argv[++i];
            continue;
        }
        if (arg.starts_with("--c-header-prefix=")) {
            options.cHeaderPrefix = arg.substr(18);
            continue;
        }
        if (arg == "--c-header-namespace") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing namespace after '--c-header-namespace'\n";
                return 2;
            }
            options.cHeaderNamespace = argv[++i];
            continue;
        }
        if (arg.starts_with("--c-header-namespace=")) {
            options.cHeaderNamespace = arg.substr(21);
            continue;
        }
        if (arg == "-D") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing macro definition after '-D'\n";
                return 2;
            }
            options.cDefines.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-D") && arg.size() > 2) {
            options.cDefines.emplace_back(arg.substr(2));
            continue;
        }
        if (arg == "--c-flag") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing flag after '--c-flag'\n";
                return 2;
            }
            options.extraCFlags.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("--c-flag=")) {
            options.extraCFlags.emplace_back(arg.substr(9));
            continue;
        }
        if (arg == "-L") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '-L'\n";
                return 2;
            }
            options.linkLibraryDirs.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-L") && arg.size() > 2) {
            options.linkLibraryDirs.emplace_back(arg.substr(2));
            continue;
        }
        if (arg == "-l") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '-l'\n";
                return 2;
            }
            options.linkLibraries.emplace_back(argv[++i]);
            continue;
        }
        if (arg.starts_with("-l") && arg.size() > 2) {
            options.linkLibraries.emplace_back(arg.substr(2));
            continue;
        }
        if (arg.starts_with("--emit=")) {
            if (!parseEmitKind(arg.substr(7), options.emit)) {
                std::cerr << "error: unknown emit kind '" << arg.substr(7) << "'\n";
                return 2;
            }
            continue;
        }
        if (arg == "--emit") {
            if (i + 1 >= argc || !parseEmitKind(argv[i + 1], options.emit)) {
                std::cerr << "error: invalid or missing argument after '--emit'\n";
                return 2;
            }
            ++i;
            continue;
        }
        if (arg.starts_with("-O")) {
            if (!parseOptLevel(arg.substr(2), options.optLevel)) {
                std::cerr << "error: unknown optimization level '" << arg << "'\n";
                return 2;
            }
            continue;
        }
        if (arg.starts_with("--target=")) {
            options.targetTriple = std::string(arg.substr(9));
            continue;
        }
        if (arg.starts_with("--cpu=")) {
            options.targetCpu = std::string(arg.substr(6));
            continue;
        }
        if (arg.starts_with("-mcpu=")) {
            options.targetCpu = std::string(arg.substr(6));
            continue;
        }
        if (arg == "--cpu" || arg == "-mcpu") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '" << arg << "'\n";
                return 2;
            }
            options.targetCpu = argv[++i];
            continue;
        }
        if (arg.starts_with("--features=")) {
            options.targetFeatures = std::string(arg.substr(11));
            continue;
        }
        if (arg.starts_with("--mattr=")) {
            options.targetFeatures = std::string(arg.substr(8));
            continue;
        }
        if (arg == "--Werror" || arg == "-Werror" || arg == "--warnings-as-errors") {
            options.warningsAsErrors = true;
            continue;
        }
        if (arg == "--z3-verify") {
            options.verifyMemoryZ3 = true;
            continue;
        }
        if (arg.starts_with("--verify-memory=")) {
            const std::string_view mode = arg.substr(16);
            if (mode == "z3") {
                options.verifyMemoryZ3 = true;
            } else if (mode == "szsm") {
                options.verifyMemoryZ3 = false;
            } else {
                std::cerr << "error: unknown memory verifier mode '" << mode
                          << "' (expected 'szsm' or 'z3')\n";
                return 2;
            }
            continue;
        }
        if (arg == "--verify-memory") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--verify-memory'\n";
                return 2;
            }
            const std::string_view mode(argv[++i]);
            if (mode == "z3") {
                options.verifyMemoryZ3 = true;
            } else if (mode == "szsm") {
                options.verifyMemoryZ3 = false;
            } else {
                std::cerr << "error: unknown memory verifier mode '" << mode
                          << "' (expected 'szsm' or 'z3')\n";
                return 2;
            }
            continue;
        }
        if (arg.starts_with("--z3-path=")) {
            options.z3Path = std::string(arg.substr(10));
            continue;
        }
        if (arg == "--z3-path") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--z3-path'\n";
                return 2;
            }
            options.z3Path = argv[++i];
            continue;
        }
        if (arg.starts_with("--z3-timeout=")) {
            const std::string_view val = arg.substr(13);
            uint64_t acc = 0;
            bool ok = !val.empty();
            for (char c : val) {
                if (c < '0' || c > '9') {
                    ok = false;
                    break;
                }
                acc = acc * 10 + static_cast<uint64_t>(c - '0');
                if (acc > 60000ULL) break;
            }
            if (!ok || acc < 50ULL || acc > 60000ULL) {
                std::cerr << "error: '--z3-timeout' must be an integer between 50 and 60000 ms\n";
                return 2;
            }
            options.z3TimeoutMs = static_cast<uint32_t>(acc);
            options.z3TimeoutExplicit = true;
            continue;
        }
        if (arg == "--z3-timeout") {
            if (i + 1 >= argc) {
                std::cerr << "error: missing argument after '--z3-timeout'\n";
                return 2;
            }
            const std::string_view val(argv[++i]);
            uint64_t acc = 0;
            bool ok = !val.empty();
            for (char c : val) {
                if (c < '0' || c > '9') {
                    ok = false;
                    break;
                }
                acc = acc * 10 + static_cast<uint64_t>(c - '0');
                if (acc > 60000ULL) break;
            }
            if (!ok || acc < 50ULL || acc > 60000ULL) {
                std::cerr << "error: '--z3-timeout' must be an integer between 50 and 60000 ms\n";
                return 2;
            }
            options.z3TimeoutMs = static_cast<uint32_t>(acc);
            options.z3TimeoutExplicit = true;
            continue;
        }
        if (arg == "--z3-fallback-szsm") {
            options.z3FallbackSzsm = true;
            continue;
        }
        if (arg.starts_with("-") && arg.size() > 1) {
            std::cerr << "error: unknown option '" << arg << "'\n";
            return 2;
        }
        if (fmtMode) {
            fmtFiles.emplace_back(arg);
            continue;
        }
        if (arg.ends_with(".o") || arg.ends_with(".obj") || arg.ends_with(".a") ||
            arg.ends_with(".lib")) {
            options.extraLinkInputs.emplace_back(arg);
            continue;
        }
        if (!options.inputPath.empty()) {
            std::cerr << "error: multiple .stag root files are not supported (use 'use' for modules)\n";
            return 2;
        }
        options.inputPath = std::string(arg);
    }

    if (fmtMode) {
        if (!fmtExperimental) {
            std::cerr << "error: the Stag formatter is currently in beta; "
                         "pass '--fmt-experimental' to enable it\n";
            return 2;
        }
        return runFormatterCli(fmtFiles, options.outputPath, options.formatConfigPath, fmtInPlace,
                               fmtCheck, options.useColor);
    }

    if (options.inputPath.empty()) {
        std::cerr << "error: no input file specified\n";
        printUsage(std::cerr);
        return 2;
    }

    if (options.debugFast) {
        options.optLevel = stag::OptLevel::O0;
    }

    stag::Driver driver;
    return driver.runCli(options, std::cout, std::cerr);
}
