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

#include "stag/Type.hpp"

#include <llvm/IR/CallingConv.h>
#include <llvm/IR/DataLayout.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Type.h>
#include <llvm/TargetParser/Triple.h>

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <vector>

namespace stag {

struct TypeLayout {
    uint64_t size = 0;
    uint64_t align = 1;
};

[[nodiscard]] TypeLayout computeTypeLayout(const TypeRegistry &types, TypeId tid,
                                           const llvm::DataLayout &dl, llvm::LLVMContext &ctx);

[[nodiscard]] uint64_t computeRecordFieldOffset(const TypeRegistry &types, RecordId rid,
                                                uint32_t fieldIdx, const llvm::DataLayout &dl,
                                                llvm::LLVMContext &ctx);

enum class CAbiScalarExt : uint8_t {
    None = 0,
    SignExt,
    ZeroExt,
};

enum class CAbiPassKind : uint8_t {
    Direct,   // Pass/return directly using the original LLVM type (or single unwrapped scalar)
    Ignore,   // Zero-sized (unit/never)
    Coerce,   // Coerce aggregate into 1 or 2 LLVM types (or a 2-field struct when isStructCoerce)
    Indirect, // Pass by pointer (`byval` when useByVal is true, caller-copied `ptr` otherwise)
    SRet,     // Return via hidden first `ptr sret(%T)` argument; LLVM return type is void
};

struct CAbiArgInfo {
    CAbiPassKind kind = CAbiPassKind::Direct;
    CAbiScalarExt scalarExt = CAbiScalarExt::None;
    std::vector<llvm::Type *> coercedTypes;
    std::vector<uint64_t> coercedOffsets;
    llvm::Type *originalLlvmType = nullptr;
    uint64_t size = 0;
    uint64_t align = 1;
    uint64_t byValAlign = 0;
    uint64_t alignStack = 0;
    bool useByVal = false;
    bool inReg = false;
    bool padInRegBefore = false;
    bool isStructCoerce = false;
    bool isPackedStructCoerce = false;
};

struct CAbiSignature {
    CAbiArgInfo ret;
    std::vector<CAbiArgInfo> params;
    size_t fixedParamCount = 0;
    bool isVariadic = false;
    llvm::CallingConv::ID llvmCallingConv = llvm::CallingConv::C;
    llvm::FunctionType *llvmFnType = nullptr;
};

using LlvmTypeResolver = std::function<llvm::Type *(TypeId)>;

[[nodiscard]] bool isSupportedCAbiTarget(const llvm::Triple &triple, CallingConv cc,
                                         std::string &outReason);

[[nodiscard]] std::optional<CAbiSignature>
classifyCAbiCall(const llvm::Triple &triple, CallingConv cc, const llvm::DataLayout &dl,
                 llvm::LLVMContext &ctx, const TypeRegistry &types,
                 const std::vector<TypeId> &fixedParamTypes,
                 const std::vector<TypeId> &actualArgTypes, TypeId returnType, bool isVariadic,
                 const LlvmTypeResolver &toLlvmType, std::string &outError);

[[nodiscard]] std::optional<CAbiSignature>
classifyCAbiFunction(const llvm::Triple &triple, CallingConv cc, const llvm::DataLayout &dl,
                     llvm::LLVMContext &ctx, const TypeRegistry &types,
                     const std::vector<TypeId> &paramTypes, TypeId returnType, bool isVariadic,
                     const LlvmTypeResolver &toLlvmType, std::string &outError);

} // namespace stag
