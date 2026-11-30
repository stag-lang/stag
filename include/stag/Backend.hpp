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

#include "stag/Diagnostics.hpp"
#include "stag/Optimizer.hpp"

#include <llvm/IR/Module.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/TargetParser/Triple.h>

#include <memory>
#include <string>
#include <vector>

namespace stag {

enum class OutputKind : uint8_t {
    ObjectFile,
    AssemblyFile,
};

bool resolveTargetLayout(const std::string &targetTriple, llvm::Triple &outTriple,
                         std::string &outDataLayoutStr, DiagnosticEngine &diags);

bool configureModuleTarget(llvm::Module &module, const std::string &targetTriple,
                           DiagnosticEngine &diags);

std::unique_ptr<llvm::TargetMachine> createTargetMachineForOptions(
    const std::string &targetTriple, OptLevel optLevel, const std::string &targetCpu,
    const std::string &targetFeatures, DiagnosticEngine &diags);

void applyTargetAttributes(llvm::Module &module, const llvm::TargetMachine &tm);

bool emitTargetFile(llvm::Module &module, const std::string &targetTriple, OptLevel optLevel,
                    OutputKind kind, const std::string &outputPath, DiagnosticEngine &diags,
                    const std::string &targetCpu = "", const std::string &targetFeatures = "");

bool linkExecutable(const std::string &objectPath, const std::string &outputPath,
                    DiagnosticEngine &diags,
                    const std::vector<std::string> &extraInputs = {},
                    const std::vector<std::string> &libDirs = {},
                    const std::vector<std::string> &libs = {},
                    const std::string &targetTriple = "", bool debugInfo = false);

} // namespace stag
