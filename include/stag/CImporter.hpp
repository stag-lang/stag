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
#include "stag/Type.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace llvm {
class LLVMContext;
class Module;
} // namespace llvm

namespace stag {

namespace hir {
struct CInlineUnit;
} // namespace hir

struct CTypeRef {
    enum class Kind : uint8_t {
        Void = 0,
        Bool,
        I8,
        I16,
        I32,
        I64,
        U8,
        U16,
        U32,
        U64,
        F32,
        F64,
        Pointer,
        Array,
        Vector,
        Record,
        FnPtr,
    };

    Kind kind = Kind::Void;
    bool isMutable = false;          // Pointer mutability (!const)
    uint64_t arrayLength = 0;        // Array element count (or SIMD vector lane count)
    uint32_t recordIndex = 0;        // Index into CImportedModule::records
    bool isVariadic = false;         // Function pointer variadic flag
    CallingConv callingConv = CallingConv::C;
    std::shared_ptr<CTypeRef> inner; // Pointee, array element, or fn-ptr return type
    std::vector<CTypeRef> params;    // Function pointer parameter types

    static CTypeRef prim(Kind k) {
        CTypeRef t;
        t.kind = k;
        return t;
    }
    static CTypeRef ptr(CTypeRef pointee, bool mut) {
        CTypeRef t;
        t.kind = Kind::Pointer;
        t.isMutable = mut;
        t.inner = std::make_shared<CTypeRef>(std::move(pointee));
        return t;
    }
    static CTypeRef arr(CTypeRef elem, uint64_t len) {
        CTypeRef t;
        t.kind = Kind::Array;
        t.arrayLength = len;
        t.inner = std::make_shared<CTypeRef>(std::move(elem));
        return t;
    }
    static CTypeRef vec(CTypeRef elem, uint32_t lanes) {
        CTypeRef t;
        t.kind = Kind::Vector;
        t.arrayLength = lanes;
        t.inner = std::make_shared<CTypeRef>(std::move(elem));
        return t;
    }
    static CTypeRef rec(uint32_t idx) {
        CTypeRef t;
        t.kind = Kind::Record;
        t.recordIndex = idx;
        return t;
    }
};

struct CRecordField {
    std::string name;
    CTypeRef type;
    uint64_t byteOffset = 0;     // Exact byte offset from struct start (Clang layout)
    uint64_t totalBitOffset = 0; // Exact bit offset from struct start (Clang layout)
    uint32_t bitWidth = 0;       // Bitfield width in bits (0 if non-bitfield)
    bool isBitfield = false;
    bool isConst = false;
};

struct CRecordDecl {
    std::string name;         // Stag-visible type name
    std::string cTagName;     // Original C tag name (if any)
    std::string canonicalKey; // Cross-header deduplication key (USR / tag+layout identity)
    bool isUnion = false;
    bool isPacked = false;
    bool isOpaque = false;
    bool hasExplicitLayout = false; // True when exact byte/bit offsets from Clang must be used
    uint64_t sizeBytes = 0;
    uint64_t alignBytes = 1;
    std::vector<CRecordField> fields;
};

struct CTypeAliasDecl {
    std::string name;
    CTypeRef target;
};

struct CEnumConstDecl {
    std::string name;
    int64_t signedValue = 0;
    uint64_t unsignedValue = 0;
    bool isUnsigned = false;
    CTypeRef underlyingType;
};

struct CMacroConstDecl {
    enum class ValueKind : uint8_t {
        SignedInt = 0,
        UnsignedInt,
        Float64,
        String,
    };
    std::string name;
    ValueKind kind = ValueKind::SignedInt;
    int64_t signedVal = 0;
    uint64_t unsignedVal = 0;
    double floatVal = 0.0;
    std::string strVal;
};

struct CGlobalDecl {
    std::string name;
    CTypeRef type;
    bool isMutable = true;
};

struct CFunctionDecl {
    std::string name;       // Stag-visible and C symbol name
    std::string linkSymbol; // External C symbol or __stag_c_inline_<hash>_<name>
    std::vector<std::string> paramNames;
    std::vector<CTypeRef> paramTypes;
    std::vector<bool> paramNoAlias;
    std::vector<bool> paramNonNull;
    std::vector<bool> paramIsVoidPtr;
    CTypeRef returnType;
    bool isVariadic = false;
    CallingConv callingConv = CallingConv::C;
    bool isStaticInline = false;
    bool attrConst = false;
    bool attrPure = false;
    bool attrNoReturn = false;
    bool attrAlwaysInline = false;
    bool cReturnIsVoid = false;
    std::string cReturnSpelling;
    std::vector<std::string> cParamSpellings;
    std::string customInlineBody; // Optional custom C return expression body for synthesized helpers
};

struct CImportedModule {
    std::string headerPath;
    bool isSystemHeader = false;
    std::string resolvedDiskPath;
    std::string virtualContent;
    std::vector<std::pair<std::string, std::string>> virtualSiblings;
    std::vector<std::string> clangArgs;
    std::vector<std::string> includedDiskFiles;
    std::string unitHash;

    std::vector<CRecordDecl> records;
    std::vector<CTypeAliasDecl> typeAliases;
    std::vector<CEnumConstDecl> enumConsts;
    std::vector<CMacroConstDecl> macroConsts;
    std::vector<CGlobalDecl> globals;
    std::vector<CFunctionDecl> functions;
};

struct CImportOptions {
    std::string targetTriple;
    std::vector<std::string> includeDirs;
    std::vector<std::string> defines;
    std::vector<std::string> extraCFlags;
    const std::unordered_map<std::string, std::string> *virtualFiles = nullptr;
};

// Parse a C header (local quoted `"foo.h"` or system `<math.h>`) using libclang and extract
// types, structs/unions/bitfields, typedefs, enums, evaluated #define macros, globals, functions,
// GNU attributes, and static inline definitions.
std::shared_ptr<CImportedModule> importCHeader(const std::string &headerPath, bool isSystemHeader,
                                               const std::string &importerDir,
                                               const CImportOptions &options, Span importSpan,
                                               DiagnosticEngine &diags);

// Compile referenced `static inline` C functions from imported headers into LLVM bitcode via clang
// and link them directly into `targetModule` with InternalLinkage + InlineHint before LLVM
// optimization so cross-language inlining eliminates all FFI call overhead.
bool linkCInlineUnitsIntoModule(llvm::Module &targetModule, llvm::LLVMContext &llvmCtx,
                                const std::vector<hir::CInlineUnit> &units,
                                const std::string &targetTriple, DiagnosticEngine &diags);

// Default Stag module alias derived from a C header path (e.g. `"foo/my-lib.h"` -> `"my_lib"`).
std::string defaultCImportAlias(const std::string &headerPath);

} // namespace stag
