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

#pragma once

#include "stag/Backend.hpp"
#include "stag/BuildCache.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/FormatConfig.hpp"
#include "stag/Hir.hpp"
#include "stag/Optimizer.hpp"
#include "stag/SourceManager.hpp"

#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>
#include <llvm/Target/TargetMachine.h>

#include <memory>
#include <optional>
#include <ostream>
#include <string>
#include <unordered_map>
#include <vector>

namespace stag {

enum class EmitKind : uint8_t {
    Executable,
    Object,
    Assembly,
    LlvmIr,
    Ast,
    Hir,
    Mem,
    Par,
    Hints,
    Tokens,
};

struct CompileOptions {
    std::string inputPath;
    std::string outputPath;
    std::string targetTriple;
    std::string targetCpu;      // "", "native", or explicit LLVM CPU name (e.g. "skylake", "znver4")
    std::string targetFeatures; // e.g. "+avx2,+fma"
    std::string kitPath;
    std::string formatConfigPath;
    std::optional<FormatConfig> inlineFormatConfig;
    std::vector<std::string> importPaths;
    std::vector<std::string> linkLibraryDirs;
    std::vector<std::string> linkLibraries;
    std::vector<std::string> extraLinkInputs;
    std::unordered_map<std::string, std::string> virtualFiles;
    EmitKind emit = EmitKind::Executable;
    OptLevel optLevel = OptLevel::O0;
    hir::ParMode parMode = hir::ParMode::Off;
    int32_t parThreads = 0; // 0 = auto (hardware core count)
    bool enableEmbeddedKit = true;
    bool testMode = false;
    bool testListOnly = false;
    bool testFailFast = false;
    std::string testFilter;
    bool debugInfo = false;
    bool debugFast = false;   // --debug: fast unoptimized parallel incremental build
    bool noCache = false;     // --no-cache: bypass incremental object cache
    std::string cacheDir;     // --cache-dir=<dir>: override cache directory
    bool timePasses = false;          // --time-passes: print per-phase compilation timings
    bool allowUnsafeLowLevel = false; // --allow-unsafe-lowlevel: enable opt-in low-level extensions
    bool runtimeChecks = true;
    bool warningsAsErrors = false;
    bool verifyOnly = false;
    bool dumpIr = false;
    bool useColor = true;
};

struct CompileTimings {
    double parseMs = 0.0;
    double semaMs = 0.0;
    double memMs = 0.0;
    double hintsMs = 0.0;
    double codegenMs = 0.0;
    double optMs = 0.0;
    double backendMs = 0.0;
    double linkMs = 0.0;
};

struct CompileResult {
    bool success = false;
    std::unique_ptr<llvm::Module> module;              // Populated when compiling to IR in-memory
    std::unique_ptr<llvm::TargetMachine> targetMachine; // Reused by Backend when already constructed
    std::string textOutput;                            // Populated for tokens/ast/hir/ir dumps
    std::vector<std::string> testNames;                // Populated from root-module `test "..."` declarations
    std::vector<CachedSourceFileEntry> loadedFiles;    // On-disk source & config files loaded
    CompileTimings timings;
};

class Driver {
public:
    CompileResult compileBuffer(const std::string &virtualPath, std::string source,
                                const CompileOptions &options, llvm::LLVMContext &llvmCtx,
                                SourceManager &sources, DiagnosticEngine &diags) const;

    int runCli(const CompileOptions &options, std::ostream &out, std::ostream &err) const;
};

} // namespace stag
