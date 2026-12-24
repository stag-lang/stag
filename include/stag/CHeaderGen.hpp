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
#include "stag/Hir.hpp"

#include <llvm/IR/DataLayout.h>
#include <llvm/IR/LLVMContext.h>

#include <string>

namespace stag {

struct CHeaderGenOptions {
    std::string inputPath;
    std::string targetTriple;
    std::string guardPrefix;  // Optional custom include-guard prefix (--c-header-prefix)
    std::string cppNamespace; // Optional C++ namespace (--c-header-namespace)
    bool z3Verified = false;  // True when compiled under --verify-memory=z3
};

// Emit a self-contained C11/C++11..23 compatible `.h` header exposing the root module's
// C-ABI functions (`extern "C"` definitions), public records/unions/choices, public statics,
// and public constants, complete with compile-time static_assert ABI layout verification.
[[nodiscard]] bool generateCHeader(const hir::Program &program, const llvm::DataLayout &dl,
                                   llvm::LLVMContext &llvmCtx, const CHeaderGenOptions &options,
                                   std::string &outHeader, DiagnosticEngine &diags);

} // namespace stag
