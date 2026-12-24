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

#include "stag/CHeaderGen.hpp"

#include "stag/CAbi.hpp"

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdio>
#include <filesystem>
#include <iomanip>
#include <limits>
#include <sstream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace stag {

namespace {

#ifndef STAG_VERSION_STRING
#define STAG_VERSION_STRING "0.2.0"
#endif

bool isCOrCppKeyword(std::string_view s) noexcept {
    static const std::unordered_set<std::string_view> kKw = {
        // C99/C11/C23 keywords
        "auto",       "break",        "case",         "char",         "const",
        "continue",   "default",      "do",           "double",       "else",
        "enum",       "extern",       "float",        "for",          "goto",
        "if",         "inline",       "int",          "long",         "register",
        "restrict",   "return",       "short",        "signed",       "sizeof",
        "static",     "struct",       "switch",       "typedef",      "union",
        "unsigned",   "void",         "volatile",     "while",        "_Alignas",
        "_Alignof",   "_Atomic",      "_Bool",        "_Complex",     "_Generic",
        "_Imaginary", "_Noreturn",    "_Static_assert", "_Thread_local",
        // C++11/14/17/20/23 keywords
        "alignas",    "alignof",      "and",          "and_eq",       "asm",
        "bitand",     "bitor",        "bool",         "catch",        "char8_t",
        "char16_t",   "char32_t",     "class",        "compl",        "concept",
        "consteval",  "constexpr",    "constinit",    "const_cast",   "co_await",
        "co_return",  "co_yield",     "decltype",     "delete",       "dynamic_cast",
        "explicit",   "export",       "false",        "friend",       "mutable",
        "namespace",  "new",          "noexcept",     "not",          "not_eq",
        "nullptr",    "operator",     "or",           "or_eq",        "private",
        "protected",  "public",       "reinterpret_cast", "requires", "static_assert",
        "static_cast","template",     "this",         "thread_local", "throw",
        "true",       "try",          "typeid",       "typename",     "using",
        "virtual",    "wchar_t",      "xor",          "xor_eq",
    };
    return kKw.count(s) > 0;
}

std::string sanitizeCIdent(const std::string &raw, bool allowKeywords = false) {
    std::string out;
    out.reserve(raw.size() + 4);
    for (char c : raw) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
            c == '_') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    if (out.empty() || (out[0] >= '0' && out[0] <= '9')) {
        out = "_" + out;
    }
    if (!allowKeywords && isCOrCppKeyword(out)) {
        out = "stag_" + out;
    }
    return out;
}

std::string makeGuardName(const CHeaderGenOptions &opts) {
    std::string base = opts.guardPrefix;
    if (base.empty()) {
        if (!opts.inputPath.empty()) {
            base = std::filesystem::path(opts.inputPath).stem().string();
        } else {
            base = "MODULE";
        }
    }
    std::string out = "STAG_";
    for (char c : base) {
        if (std::isalnum(static_cast<unsigned char>(c))) {
            out.push_back(static_cast<char>(std::toupper(static_cast<unsigned char>(c))));
        } else {
            if (!out.empty() && out.back() != '_') out.push_back('_');
        }
    }
    if (!out.empty() && out.back() != '_') out.push_back('_');
    out += "H";
    return out;
}

std::string escapeCString(const std::string &s) {
    std::string out;
    out.reserve(s.size() + 4);
    for (char ch : s) {
        const unsigned char c = static_cast<unsigned char>(ch);
        switch (c) {
        case '\\': out += "\\\\"; break;
        case '"': out += "\\\""; break;
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        case '\0': out += "\\0"; break;
        default:
            if (c >= 32 && c < 127) {
                out.push_back(static_cast<char>(c));
            } else {
                char buf[8];
                std::snprintf(buf, sizeof(buf), "\\x%02x", static_cast<unsigned>(c));
                out += buf;
            }
            break;
        }
    }
    return out;
}

std::string formatDoubleLiteral(double v) {
    if (std::isnan(v)) return "(0.0 / 0.0)";
    if (std::isinf(v)) return v > 0 ? "(1.0 / 0.0)" : "(-1.0 / 0.0)";
    std::ostringstream oss;
    oss << std::setprecision(17) << v;
    std::string s = oss.str();
    if (s.find('.') == std::string::npos && s.find('e') == std::string::npos &&
        s.find('E') == std::string::npos) {
        s += ".0";
    }
    return s;
}

const char *callingConvMacro(CallingConv cc) noexcept {
    switch (cc) {
    case CallingConv::Win64: return "STAG_CALLCONV_WIN64 ";
    case CallingConv::SysV64: return "STAG_CALLCONV_SYSV64 ";
    case CallingConv::StdCall: return "STAG_CALLCONV_STDCALL ";
    case CallingConv::FastCall: return "STAG_CALLCONV_FASTCALL ";
    case CallingConv::C:
    case CallingConv::Stag:
    default:
        return "";
    }
}

class HeaderEmitter {
public:
    HeaderEmitter(const hir::Program &program, const llvm::DataLayout &dl,
                  llvm::LLVMContext &llvmCtx, const CHeaderGenOptions &opts,
                  DiagnosticEngine &diags)
        : program_(program),
          types_(program.types),
          dl_(dl),
          llvmCtx_(llvmCtx),
          opts_(opts),
          diags_(diags) {}

    bool emit(std::string &outHeader) {
        if (!collectExports()) {
            return false;
        }

        // Assign deterministic C typedef names for all collected records, choices, slices,
        // array wrappers, tuple wrappers, and vectors.
        assignCNames();

        // Topologically sort all aggregate definitions by their by-value dependencies.
        std::vector<DeclItem> orderedDecls = topoSortDecls();

        std::ostringstream h;
        const std::string guard = makeGuardName(opts_);
        h << "/* Auto-generated by stagc " << STAG_VERSION_STRING
          << " — DO NOT EDIT MANUALLY. */\n";
        if (!opts_.inputPath.empty()) {
            h << "/* Source: " << opts_.inputPath << " */\n";
        }
        if (!opts_.targetTriple.empty()) {
            h << "/* Target: " << opts_.targetTriple << " */\n";
        }
        if (opts_.z3Verified) {
            h << "/* Memory Verification: Z3 SMT formal proof ("
              << program_.z3Report.provedVcs << "/" << program_.z3Report.totalVcs
              << " obligations proved) */\n";
        }
        h << "\n";
        h << "#ifndef " << guard << "\n";
        h << "#define " << guard << "\n\n";

        // Standard C / C++ includes
        h << "#ifdef __cplusplus\n";
        h << "#include <cstddef>\n";
        h << "#include <cstdint>\n";
        if (usesStr_) {
            h << "#if __cplusplus >= 201703L\n";
            h << "#include <string_view>\n";
            h << "#endif\n";
        }
        if (!collectedSlices_.empty()) {
            h << "#if __cplusplus >= 202002L\n";
            h << "#include <span>\n";
            h << "#endif\n";
        }
        h << "#else\n";
        h << "#include <stdbool.h>\n";
        h << "#include <stddef.h>\n";
        h << "#include <stdint.h>\n";
        h << "#endif\n\n";

        emitMacroPrologue(h);

        // Emit exported scalar/string constants
        emitExportedConstants(h);

        h << "#ifdef __cplusplus\n";
        h << "extern \"C\" {\n";
        h << "#endif\n\n";

        // 1. Forward declarations for all exported records (enables cyclic pointers).
        bool emittedAnyFwd = false;
        for (RecordId rid : collectedRecords_) {
            const RecordDef &rd = types_.getRecord(rid);
            if (rd.isZeroSized && !rd.isOpaque) continue;
            const std::string &cname = recordCNames_.at(rid);
            if (rd.isUnion) {
                h << "typedef union " << cname << " " << cname << ";\n";
            } else {
                h << "typedef struct " << cname << " " << cname << ";\n";
            }
            emittedAnyFwd = true;
        }
        if (emittedAnyFwd) {
            h << "\n";
        }

        // 2. Builtin `stag_str` ABI type (only when referenced).
        if (usesStr_) {
            const TypeLayout strLay = computeTypeLayout(types_, TypeRegistry::kStr, dl_, llvmCtx_);
            h << "/* Stag immutable UTF-8 string slice (`str`) */\n";
            h << "typedef struct stag_str {\n";
            h << "    const uint8_t *ptr;\n";
            h << "    int64_t len;\n";
            h << "} stag_str;\n";
            h << "STAG_STATIC_ASSERT(sizeof(stag_str) == " << strLay.size
              << ", \"ABI size mismatch for stag_str\");\n";
            h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(stag_str) == " << strLay.align
              << ", \"ABI alignment mismatch for stag_str\");\n";
            h << "#ifdef __cplusplus\n";
            h << "#define STAG_STR_LIT(lit) "
                 "(stag_str{ reinterpret_cast<const uint8_t *>(lit), "
                 "static_cast<int64_t>(sizeof(lit) - 1U) })\n";
            h << "#else\n";
            h << "#define STAG_STR_LIT(lit) "
                 "((stag_str){ (const uint8_t *)(lit), (int64_t)(sizeof(lit) - 1U) })\n";
            h << "#endif\n\n";
        }

        // 3. SIMD vector typedefs (only when referenced).
        for (TypeId vtid : collectedVectors_) {
            emitVectorTypedef(h, vtid);
        }

        // 4. Function pointer typedefs (only when referenced).
        for (TypeId ftid : collectedFnPtrs_) {
            emitFnPtrTypedef(h, ftid);
        }

        // 5. Complete definitions in exact topological order (structs, unions, choices, slices,
        //    by-value array wrappers, tuple wrappers), each with compile-time static_assert ABI
        //    layout proofs!
        for (const DeclItem &item : orderedDecls) {
            switch (item.kind) {
            case DeclKind::Record:
                emitRecordDef(h, item.recordId);
                break;
            case DeclKind::Choice:
                emitChoiceDef(h, item.choiceId);
                break;
            case DeclKind::Slice:
                emitSliceDef(h, item.typeId);
                break;
            case DeclKind::ArrayWrapper:
                emitArrayWrapperDef(h, item.typeId);
                break;
            case DeclKind::TupleWrapper:
                emitTupleWrapperDef(h, item.typeId);
                break;
            }
        }

        // 6. Exported public static variables.
        if (!exportedStatics_.empty()) {
            h << "/* Exported static variables */\n";
            for (hir::GlobalId gid : exportedStatics_) {
                const hir::ExternGlobal &g = program_.externGlobals[gid];
                const std::string cName = sanitizeCIdent(g.irName, /*allowKeywords=*/true);
                const std::string decl = formatDeclarator(
                    g.type, cName, /*isParam=*/false, /*isField=*/false, /*isConstDecl=*/!g.isMutable);
                h << "extern " << decl << ";\n";
            }
            h << "\n";
        }

        // 7. Exported C-ABI functions.
        if (!exportedFns_.empty()) {
            h << "/* Exported C-ABI functions */\n";
            for (hir::FnId fid : exportedFns_) {
                emitFunctionDecl(h, fid);
            }
            h << "\n";
        }

        h << "#ifdef __cplusplus\n";
        h << "} /* extern \"C\" */\n";
        h << "#endif\n\n";

        // 8. Optional C++ ergonomic helpers (std::string_view, std::span, constexpr constants,
        //    namespace re-exports).
        emitCppHelpers(h);

        h << "#endif /* " << guard << " */\n";
        outHeader = h.str();
        return !diags_.hasErrors();
    }

private:
    enum class DeclKind : uint8_t {
        Record,
        Choice,
        Slice,
        ArrayWrapper,
        TupleWrapper,
    };

    struct DeclItem {
        DeclKind kind = DeclKind::Record;
        RecordId recordId = kInvalidRecordId;
        ChoiceId choiceId = kInvalidChoiceId;
        TypeId typeId = TypeRegistry::kError;
    };

    const hir::Program &program_;
    const TypeRegistry &types_;
    const llvm::DataLayout &dl_;
    llvm::LLVMContext &llvmCtx_;
    const CHeaderGenOptions &opts_;
    DiagnosticEngine &diags_;

    bool usesStr_ = false;
    std::vector<hir::FnId> exportedFns_;
    std::vector<hir::GlobalId> exportedStatics_;
    std::vector<RecordId> collectedRecords_;
    std::unordered_set<RecordId> collectedRecordSet_;
    std::vector<ChoiceId> collectedChoices_;
    std::unordered_set<ChoiceId> collectedChoiceSet_;
    std::vector<TypeId> collectedSlices_;
    std::unordered_set<TypeId> collectedSliceSet_;
    std::vector<TypeId> collectedArrWrappers_;
    std::unordered_set<TypeId> collectedArrWrapperSet_;
    std::vector<TypeId> collectedTupleWrappers_;
    std::unordered_set<TypeId> collectedTupleWrapperSet_;
    std::vector<TypeId> collectedVectors_;
    std::unordered_set<TypeId> collectedVectorSet_;
    std::vector<TypeId> collectedFnPtrs_;
    std::unordered_set<TypeId> collectedFnPtrSet_;

    std::unordered_map<RecordId, std::string> recordCNames_;
    std::unordered_map<ChoiceId, std::string> choiceCNames_;
    std::unordered_map<TypeId, std::string> sliceCNames_;
    std::unordered_map<TypeId, std::string> arrWrapperCNames_;
    std::unordered_map<TypeId, std::string> tupleWrapperCNames_;
    std::unordered_map<TypeId, std::string> vectorCNames_;
    std::unordered_map<TypeId, std::string> fnPtrCNames_;

    bool collectExports() {
        bool ok = true;

        // 1. Root-module C-ABI functions with bodies (`extern "C" func ... { ... }`).
        for (hir::FnId fid : program_.rootExportedFns) {
            if (fid >= program_.functions.size()) continue;
            const hir::Function &fn = program_.functions[fid];
            if (!fn.hasBody || !fn.isExtern || fn.isCImport) continue;
            for (size_t i = 0; i < fn.paramTypes.size(); ++i) {
                if (!collectType(fn.paramTypes[i], /*asByValueParamOrRet=*/true, fn.span,
                                 "parameter " + std::to_string(i + 1) + " of exported function '" +
                                     fn.name + "'")) {
                    ok = false;
                }
            }
            if (!types_.isUnit(fn.returnType) && !types_.isNever(fn.returnType)) {
                if (!collectType(fn.returnType, /*asByValueParamOrRet=*/true, fn.span,
                                 "return type of exported function '" + fn.name + "'")) {
                    ok = false;
                }
            }
            exportedFns_.push_back(fid);
        }

        // 2. Root-module public statics.
        for (hir::GlobalId gid : program_.rootExportedStatics) {
            if (gid >= program_.externGlobals.size()) continue;
            const hir::ExternGlobal &g = program_.externGlobals[gid];
            if (g.isExtern || g.isInternal) continue;
            if (!collectType(g.type, /*asByValueParamOrRet=*/false, g.span,
                             "exported static '" + g.name + "'")) {
                ok = false;
            }
            exportedStatics_.push_back(gid);
        }

        // 3. Root-module public records/unions.
        for (RecordId rid : program_.rootExportedRecords) {
            if (rid >= types_.records().size()) continue;
            const RecordDef &rd = types_.getRecord(rid);
            if (rd.isClosure || rd.isRange || rd.isRangeInclusive) continue;
            if (rd.isZeroSized && !rd.isOpaque) continue;
            if (!collectType(rd.typeId, /*asByValueParamOrRet=*/false, rd.span,
                             "exported record '" + rd.name + "'")) {
                ok = false;
            }
        }

        // 4. Root-module public choices.
        for (ChoiceId cid : program_.rootExportedChoices) {
            if (cid >= types_.choices().size()) continue;
            const ChoiceDef &ch = types_.getChoice(cid);
            if (ch.variants.empty()) continue;
            if (!collectType(ch.typeId, /*asByValueParamOrRet=*/false, ch.span,
                             "exported choice '" + ch.name + "'")) {
                ok = false;
            }
        }

        return ok;
    }

    bool collectType(TypeId tid, bool asByValueParamOrRet, Span span, const std::string &ctx) {
        if (types_.isError(tid) || types_.isUnit(tid) || types_.isNever(tid)) {
            return true;
        }
        const TypeEntry &e = types_.get(tid);
        switch (e.kind) {
        case TypeKind::I8:
        case TypeKind::I16:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::U16:
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
        case TypeKind::Bool:
            return true;
        case TypeKind::Str:
            usesStr_ = true;
            return true;
        case TypeKind::Zone:
            diags_.error("E2098",
                         "cannot export " + ctx + " to C/C++ header: 'zone' has no C ABI "
                         "representation",
                         span, {},
                         {"remove the 'zone' parameter from the exported 'extern \"C\"' "
                          "function or create an internal zone inside the function body"});
            return false;
        case TypeKind::Pointer:
            return collectType(e.ptrInfo.pointee, /*asByValueParamOrRet=*/false, span, ctx);
        case TypeKind::Array: {
            if (e.arrayInfo.length == 0 && asByValueParamOrRet) {
                diags_.error("E2098",
                             "cannot export " + ctx +
                                 " to C/C++ header: zero-length array cannot be passed by value",
                             span);
                return false;
            }
            if (asByValueParamOrRet) {
                if (collectedArrWrapperSet_.insert(tid).second) {
                    collectedArrWrappers_.push_back(tid);
                }
            }
            return collectType(e.arrayInfo.element, /*asByValueParamOrRet=*/false, span, ctx);
        }
        case TypeKind::Vector: {
            if (collectedVectorSet_.insert(tid).second) {
                collectedVectors_.push_back(tid);
            }
            return collectType(e.vecInfo.element, /*asByValueParamOrRet=*/false, span, ctx);
        }
        case TypeKind::Slice: {
            if (collectedSliceSet_.insert(tid).second) {
                collectedSlices_.push_back(tid);
            }
            return collectType(e.sliceInfo.element, /*asByValueParamOrRet=*/false, span, ctx);
        }
        case TypeKind::Tuple: {
            if (types_.isZeroSized(tid)) {
                return true;
            }
            if (collectedTupleWrapperSet_.insert(tid).second) {
                collectedTupleWrappers_.push_back(tid);
            }
            bool ok = true;
            for (TypeId el : e.tupleInfo.elements) {
                if (!collectType(el, /*asByValueParamOrRet=*/false, span, ctx)) ok = false;
            }
            return ok;
        }
        case TypeKind::FnPtr: {
            if (!e.fnPtrInfo.isExtern) {
                diags_.error("E2098",
                             "cannot export " + ctx +
                                 " to C/C++ header: Stag-ABI function pointer must be declared "
                                 "'extern \"C\" func(...)'",
                             span, {},
                             {"change the function pointer type to 'extern \"C\" func(...)'"});
                return false;
            }
            if (collectedFnPtrSet_.insert(tid).second) {
                collectedFnPtrs_.push_back(tid);
            }
            bool ok = true;
            for (TypeId pt : e.fnPtrInfo.params) {
                if (!collectType(pt, /*asByValueParamOrRet=*/true, span, ctx)) ok = false;
            }
            if (!types_.isUnit(e.fnPtrInfo.returnType) && !types_.isNever(e.fnPtrInfo.returnType)) {
                if (!collectType(e.fnPtrInfo.returnType, /*asByValueParamOrRet=*/true, span, ctx)) {
                    ok = false;
                }
            }
            return ok;
        }
        case TypeKind::Record: {
            const RecordId rid = e.recordId;
            const RecordDef &rd = types_.getRecord(rid);
            if (rd.isClosure) {
                diags_.error("E2098",
                             "cannot export " + ctx +
                                 " to C/C++ header: capturing closure has no C ABI representation",
                             span);
                return false;
            }
            if (rd.isZeroSized && !rd.isOpaque && asByValueParamOrRet) {
                diags_.error("E2098",
                             "cannot export " + ctx +
                                 " to C/C++ header: zero-sized record '" + rd.name +
                                 "' cannot be passed or returned by value in ISO C",
                             span);
                return false;
            }
            if (!collectedRecordSet_.insert(rid).second) {
                return true;
            }
            collectedRecords_.push_back(rid);
            if (rd.isOpaque) {
                return true;
            }
            bool ok = true;
            for (const auto &f : rd.fields) {
                if (!collectType(f.type, /*asByValueParamOrRet=*/false, f.span,
                                 "field '" + f.name + "' of record '" + rd.name + "'")) {
                    ok = false;
                }
            }
            return ok;
        }
        case TypeKind::Choice: {
            const ChoiceId cid = e.choiceId;
            const ChoiceDef &ch = types_.getChoice(cid);
            if (!collectedChoiceSet_.insert(cid).second) {
                return true;
            }
            collectedChoices_.push_back(cid);
            if (ch.isTagOnly) {
                return true;
            }
            bool ok = true;
            for (const auto &v : ch.variants) {
                if (v.payloadZeroSized) continue;
                if (v.kind == VariantKind::Tuple) {
                    if (!collectType(v.tuplePayloadType, /*asByValueParamOrRet=*/false, v.span,
                                     "variant '" + v.name + "' of choice '" + ch.name + "'")) {
                        ok = false;
                    }
                } else if (v.kind == VariantKind::Record) {
                    for (const auto &f : v.fields) {
                        if (!collectType(f.type, /*asByValueParamOrRet=*/false, f.span,
                                         "field '" + f.name + "' of choice '" + ch.name + "::" +
                                             v.name + "'")) {
                            ok = false;
                        }
                    }
                }
            }
            return ok;
        }
        default:
            return true;
        }
    }

    std::string mangleTypeForCName(TypeId tid) const {
        const TypeEntry &e = types_.get(tid);
        switch (e.kind) {
        case TypeKind::I8: return "i8";
        case TypeKind::I16: return "i16";
        case TypeKind::I32: return "i32";
        case TypeKind::I64: return "i64";
        case TypeKind::U8: return "u8";
        case TypeKind::U16: return "u16";
        case TypeKind::U32: return "u32";
        case TypeKind::U64: return "u64";
        case TypeKind::F32: return "f32";
        case TypeKind::F64: return "f64";
        case TypeKind::Bool: return "bool";
        case TypeKind::Unit: return "void";
        case TypeKind::Str: return "str";
        case TypeKind::Pointer:
            return std::string(e.ptrInfo.isMutable ? "mutptr_" : "ptr_") +
                   mangleTypeForCName(e.ptrInfo.pointee);
        case TypeKind::Array:
            return "arr" + std::to_string(e.arrayInfo.length) + "_" +
                   mangleTypeForCName(e.arrayInfo.element);
        case TypeKind::Vector:
            return "vec" + std::to_string(e.vecInfo.lanes) + "_" +
                   mangleTypeForCName(e.vecInfo.element);
        case TypeKind::Slice:
            return std::string(e.sliceInfo.isMutable ? "mutslice_" : "slice_") +
                   mangleTypeForCName(e.sliceInfo.element);
        case TypeKind::Record:
            if (auto it = recordCNames_.find(e.recordId); it != recordCNames_.end()) {
                return it->second;
            }
            return sanitizeCIdent(types_.getRecord(e.recordId).name);
        case TypeKind::Choice:
            if (auto it = choiceCNames_.find(e.choiceId); it != choiceCNames_.end()) {
                return it->second;
            }
            return sanitizeCIdent(types_.getChoice(e.choiceId).name);
        case TypeKind::Tuple: {
            std::string s = "tup";
            for (TypeId el : e.tupleInfo.elements) {
                s += "_" + mangleTypeForCName(el);
            }
            return s;
        }
        case TypeKind::FnPtr:
            return "fn_" + std::to_string(tid);
        default:
            return "t" + std::to_string(tid);
        }
    }

    void assignCNames() {
        std::unordered_set<std::string> used;
        auto claim = [&](std::string base) -> std::string {
            std::string cand = sanitizeCIdent(base);
            if (used.insert(cand).second) return cand;
            for (uint32_t k = 2; ; ++k) {
                std::string next = cand + "_" + std::to_string(k);
                if (used.insert(next).second) return next;
            }
        };

        for (RecordId rid : collectedRecords_) {
            const RecordDef &rd = types_.getRecord(rid);
            recordCNames_[rid] = claim(rd.name);
        }
        for (ChoiceId cid : collectedChoices_) {
            const ChoiceDef &ch = types_.getChoice(cid);
            choiceCNames_[cid] = claim(ch.name);
        }
        for (TypeId tid : collectedVectors_) {
            const TypeEntry &e = types_.get(tid);
            vectorCNames_[tid] =
                claim("stag_vec_" + std::to_string(e.vecInfo.lanes) + "_" +
                      mangleTypeForCName(e.vecInfo.element));
        }
        for (TypeId tid : collectedFnPtrs_) {
            fnPtrCNames_[tid] = claim("stag_fn_" + std::to_string(tid));
        }
        for (TypeId tid : collectedSlices_) {
            const TypeEntry &e = types_.get(tid);
            const std::string pfx = e.sliceInfo.isMutable ? "stag_mut_slice_" : "stag_slice_";
            sliceCNames_[tid] = claim(pfx + mangleTypeForCName(e.sliceInfo.element));
        }
        for (TypeId tid : collectedArrWrappers_) {
            const TypeEntry &e = types_.get(tid);
            arrWrapperCNames_[tid] =
                claim("stag_arr_" + std::to_string(e.arrayInfo.length) + "_" +
                      mangleTypeForCName(e.arrayInfo.element));
        }
        for (TypeId tid : collectedTupleWrappers_) {
            tupleWrapperCNames_[tid] = claim("stag_" + mangleTypeForCName(tid));
        }
    }

    std::vector<DeclItem> topoSortDecls() const {
        std::vector<DeclItem> result;
        std::unordered_set<RecordId> recDone;
        std::unordered_set<ChoiceId> chDone;
        std::unordered_set<TypeId> sliceDone;
        std::unordered_set<TypeId> arrDone;
        std::unordered_set<TypeId> tupDone;
        std::unordered_set<RecordId> recVisiting;
        std::unordered_set<ChoiceId> chVisiting;

        auto visitTypeByVal = [&](auto &self, TypeId tid) -> void {
            if (types_.isError(tid) || types_.isUnit(tid) || types_.isNever(tid)) return;
            const TypeEntry &e = types_.get(tid);
            switch (e.kind) {
            case TypeKind::Pointer:
                // Pointers only need forward declarations, which are already emitted!
                return;
            case TypeKind::Array:
                self(self, e.arrayInfo.element);
                return;
            case TypeKind::Slice:
                if (sliceDone.insert(tid).second) {
                    result.push_back(DeclItem{DeclKind::Slice, kInvalidRecordId, kInvalidChoiceId, tid});
                }
                return;
            case TypeKind::Tuple:
                if (types_.isZeroSized(tid)) return;
                if (tupDone.insert(tid).second) {
                    for (TypeId el : e.tupleInfo.elements) self(self, el);
                    result.push_back(
                        DeclItem{DeclKind::TupleWrapper, kInvalidRecordId, kInvalidChoiceId, tid});
                }
                return;
            case TypeKind::Record: {
                const RecordId rid = e.recordId;
                const RecordDef &rd = types_.getRecord(rid);
                if (rd.isOpaque || rd.isZeroSized) return;
                if (recDone.count(rid) > 0 || recVisiting.count(rid) > 0) return;
                recVisiting.insert(rid);
                for (const auto &f : rd.fields) {
                    self(self, f.type);
                }
                recVisiting.erase(rid);
                recDone.insert(rid);
                result.push_back(DeclItem{DeclKind::Record, rid, kInvalidChoiceId, tid});
                return;
            }
            case TypeKind::Choice: {
                const ChoiceId cid = e.choiceId;
                const ChoiceDef &ch = types_.getChoice(cid);
                if (chDone.count(cid) > 0 || chVisiting.count(cid) > 0) return;
                chVisiting.insert(cid);
                if (!ch.isTagOnly) {
                    for (const auto &v : ch.variants) {
                        if (v.payloadZeroSized) continue;
                        if (v.kind == VariantKind::Tuple) {
                            self(self, v.tuplePayloadType);
                        } else if (v.kind == VariantKind::Record) {
                            for (const auto &f : v.fields) self(self, f.type);
                        }
                    }
                }
                chVisiting.erase(cid);
                chDone.insert(cid);
                result.push_back(DeclItem{DeclKind::Choice, kInvalidRecordId, cid, tid});
                return;
            }
            default:
                return;
            }
        };

        for (RecordId rid : collectedRecords_) {
            const RecordDef &rd = types_.getRecord(rid);
            if (!rd.isOpaque && !rd.isZeroSized) {
                visitTypeByVal(visitTypeByVal, rd.typeId);
            }
        }
        for (ChoiceId cid : collectedChoices_) {
            visitTypeByVal(visitTypeByVal, types_.getChoice(cid).typeId);
        }
        for (TypeId tid : collectedSlices_) {
            visitTypeByVal(visitTypeByVal, tid);
        }
        for (TypeId tid : collectedArrWrappers_) {
            if (arrDone.insert(tid).second) {
                visitTypeByVal(visitTypeByVal, types_.get(tid).arrayInfo.element);
                result.push_back(
                    DeclItem{DeclKind::ArrayWrapper, kInvalidRecordId, kInvalidChoiceId, tid});
            }
        }
        for (TypeId tid : collectedTupleWrappers_) {
            visitTypeByVal(visitTypeByVal, tid);
        }
        return result;
    }

    std::string formatBaseType(TypeId tid, bool asByValueParamOrRet) const {
        if (types_.isUnit(tid) || types_.isNever(tid)) return "void";
        const TypeEntry &e = types_.get(tid);
        switch (e.kind) {
        case TypeKind::I8: return "int8_t";
        case TypeKind::I16: return "int16_t";
        case TypeKind::I32: return "int32_t";
        case TypeKind::I64: return "int64_t";
        case TypeKind::U8: return "uint8_t";
        case TypeKind::U16: return "uint16_t";
        case TypeKind::U32: return "uint32_t";
        case TypeKind::U64: return "uint64_t";
        case TypeKind::F32: return "float";
        case TypeKind::F64: return "double";
        case TypeKind::Bool: return "bool";
        case TypeKind::Str: return "stag_str";
        case TypeKind::Pointer: {
            const TypeId pt = e.ptrInfo.pointee;
            const std::string inner = formatBaseType(pt, /*asByValueParamOrRet=*/false);
            if (e.ptrInfo.isMutable) {
                return inner + " *";
            }
            // Place `const` properly for pointee pointers (`const T *` vs `T * const *`).
            if (types_.isPointer(pt)) {
                return inner + " const *";
            }
            return "const " + inner + " *";
        }
        case TypeKind::Array: {
            if (asByValueParamOrRet) {
                return arrWrapperCNames_.at(tid);
            }
            return formatBaseType(e.arrayInfo.element, false);
        }
        case TypeKind::Vector:
            return vectorCNames_.at(tid);
        case TypeKind::Slice:
            return sliceCNames_.at(tid);
        case TypeKind::Tuple:
            return types_.isZeroSized(tid) ? "void" : tupleWrapperCNames_.at(tid);
        case TypeKind::FnPtr:
            return fnPtrCNames_.at(tid);
        case TypeKind::Record:
            return recordCNames_.at(e.recordId);
        case TypeKind::Choice:
            return choiceCNames_.at(e.choiceId);
        default:
            return "void";
        }
    }

    std::string formatDeclarator(TypeId tid, const std::string &ident, bool isParam, bool isField,
                                 bool isConstDecl = false) const {
        const TypeEntry &e = types_.get(tid);
        if (e.kind == TypeKind::Array && !isParam) {
            // Collect nested array dimensions `[N][M]...` in C declarator order.
            std::string dims;
            TypeId cur = tid;
            while (types_.isArray(cur)) {
                const auto &ai = types_.get(cur).arrayInfo;
                if (ai.length == 0) {
                    dims += "[]";
                } else {
                    dims += "[" + std::to_string(ai.length) + "]";
                }
                cur = ai.element;
            }
            std::string base = formatBaseType(cur, false);
            if (isConstDecl) base = "const " + base;
            if (!base.empty() && base.back() == '*') {
                return base + ident + dims;
            }
            return base + " " + ident + dims;
        }
        (void)isField;
        std::string base = formatBaseType(tid, /*asByValueParamOrRet=*/isParam);
        if (isConstDecl) {
            if (types_.isPointer(tid)) {
                base += " const";
            } else {
                base = "const " + base;
            }
        }
        if (ident.empty()) return base;
        if (!base.empty() && base.back() == '*') {
            return base + ident;
        }
        return base + " " + ident;
    }

    void emitMacroPrologue(std::ostringstream &h) const {
        h << "/* Portable C11 / C++11..23 ABI macros */\n";
        h << "#if defined(__cplusplus) && (__cplusplus >= 201103L || (defined(_MSC_VER) && _MSC_VER >= 1900))\n";
        h << "#  define STAG_STATIC_ASSERT(cond, msg) static_assert((cond), msg)\n";
        h << "#  define STAG_ALIGNOF(T) alignof(T)\n";
        h << "#  define STAG_ALIGNAS(N) alignas(N)\n";
        h << "#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 202311L\n";
        h << "#  define STAG_STATIC_ASSERT(cond, msg) static_assert((cond), msg)\n";
        h << "#  define STAG_ALIGNOF(T) alignof(T)\n";
        h << "#  define STAG_ALIGNAS(N) alignas(N)\n";
        h << "#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L\n";
        h << "#  define STAG_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)\n";
        h << "#  define STAG_ALIGNOF(T) _Alignof(T)\n";
        h << "#  define STAG_ALIGNAS(N) _Alignas(N)\n";
        h << "#else\n";
        h << "#  define STAG_STATIC_ASSERT(cond, msg) typedef char stag_sa_##__LINE__[(cond) ? 1 : -1]\n";
        h << "#  define STAG_ALIGNOF(T) offsetof(struct { char c; T t; }, t)\n";
        h << "#  if defined(_MSC_VER)\n";
        h << "#    define STAG_ALIGNAS(N) __declspec(align(N))\n";
        h << "#  elif defined(__GNUC__) || defined(__clang__)\n";
        h << "#    define STAG_ALIGNAS(N) __attribute__((aligned(N)))\n";
        h << "#  else\n";
        h << "#    define STAG_ALIGNAS(N)\n";
        h << "#  endif\n";
        h << "#endif\n\n";

        h << "#if defined(__GNUC__) || defined(__clang__)\n";
        h << "#  define STAG_PURE __attribute__((const))\n";
        h << "#  define STAG_READONLY __attribute__((pure))\n";
        h << "#  define STAG_NORETURN __attribute__((noreturn))\n";
        h << "#  define STAG_NONNULL(args) __attribute__((nonnull args))\n";
        h << "#  define STAG_CALLCONV_WIN64 __attribute__((ms_abi))\n";
        h << "#  define STAG_CALLCONV_SYSV64 __attribute__((sysv_abi))\n";
        h << "#  define STAG_CALLCONV_STDCALL __attribute__((stdcall))\n";
        h << "#  define STAG_CALLCONV_FASTCALL __attribute__((fastcall))\n";
        h << "#elif defined(_MSC_VER)\n";
        h << "#  define STAG_PURE\n";
        h << "#  define STAG_READONLY\n";
        h << "#  define STAG_NORETURN __declspec(noreturn)\n";
        h << "#  define STAG_NONNULL(args)\n";
        h << "#  define STAG_CALLCONV_WIN64\n";
        h << "#  define STAG_CALLCONV_SYSV64\n";
        h << "#  define STAG_CALLCONV_STDCALL __stdcall\n";
        h << "#  define STAG_CALLCONV_FASTCALL __fastcall\n";
        h << "#else\n";
        h << "#  define STAG_PURE\n";
        h << "#  define STAG_READONLY\n";
        h << "#  define STAG_NORETURN\n";
        h << "#  define STAG_NONNULL(args)\n";
        h << "#  define STAG_CALLCONV_WIN64\n";
        h << "#  define STAG_CALLCONV_SYSV64\n";
        h << "#  define STAG_CALLCONV_STDCALL\n";
        h << "#  define STAG_CALLCONV_FASTCALL\n";
        h << "#endif\n\n";
    }

    void emitExportedConstants(std::ostringstream &h) const {
        if (program_.exportedConsts.empty()) return;
        h << "/* Exported compile-time constants */\n";
        for (const auto &ec : program_.exportedConsts) {
            const std::string cname = sanitizeCIdent(ec.name, /*allowKeywords=*/true);
            switch (ec.value.kind) {
            case ConstKind::Int: {
                if (types_.isSignedInt(ec.type)) {
                    const int64_t v = static_cast<int64_t>(ec.value.intBits);
                    if (ec.type == TypeRegistry::kI64) {
                        if (v == std::numeric_limits<int64_t>::min()) {
                            h << "#define " << cname << " (INT64_MIN)\n";
                        } else {
                            h << "#define " << cname << " INT64_C(" << v << ")\n";
                        }
                    } else if (ec.type == TypeRegistry::kI32) {
                        if (v == std::numeric_limits<int32_t>::min()) {
                            h << "#define " << cname << " (INT32_MIN)\n";
                        } else {
                            h << "#define " << cname << " INT32_C(" << v << ")\n";
                        }
                    } else {
                        h << "#define " << cname << " ((" << formatBaseType(ec.type, false) << ")("
                          << v << "))\n";
                    }
                } else {
                    const uint64_t uv = ec.value.intBits;
                    if (ec.type == TypeRegistry::kU64) {
                        h << "#define " << cname << " UINT64_C(" << uv << ")\n";
                    } else if (ec.type == TypeRegistry::kU32) {
                        h << "#define " << cname << " UINT32_C(" << uv << ")\n";
                    } else {
                        h << "#define " << cname << " ((" << formatBaseType(ec.type, false) << ")("
                          << uv << "U))\n";
                    }
                }
                break;
            }
            case ConstKind::Float:
                if (ec.type == TypeRegistry::kF32) {
                    h << "#define " << cname << " ((float)" << formatDoubleLiteral(ec.value.floatVal)
                      << ")\n";
                } else {
                    h << "#define " << cname << " (" << formatDoubleLiteral(ec.value.floatVal)
                      << ")\n";
                }
                break;
            case ConstKind::Bool:
                h << "#define " << cname << " (" << (ec.value.boolVal ? "true" : "false") << ")\n";
                break;
            case ConstKind::Str:
                h << "#define " << cname << " \"" << escapeCString(ec.value.strVal) << "\"\n";
                break;
            default:
                break;
            }
        }
        h << "\n";
    }

    void emitVectorTypedef(std::ostringstream &h, TypeId vtid) const {
        const TypeEntry &e = types_.get(vtid);
        const TypeLayout lay = computeTypeLayout(types_, vtid, dl_, llvmCtx_);
        const std::string &vname = vectorCNames_.at(vtid);
        const std::string elemC = formatBaseType(e.vecInfo.element, false);
        h << "#if defined(__GNUC__) || defined(__clang__)\n";
        h << "typedef " << elemC << " " << vname << " __attribute__((vector_size(" << lay.size
          << ")));\n";
        h << "#else\n";
        h << "typedef struct " << vname << " { STAG_ALIGNAS(" << lay.align << ") " << elemC
          << " lanes[" << e.vecInfo.lanes << "]; } " << vname << ";\n";
        h << "#endif\n";
        h << "STAG_STATIC_ASSERT(sizeof(" << vname << ") == " << lay.size
          << ", \"ABI size mismatch for " << vname << "\");\n\n";
    }

    void emitFnPtrTypedef(std::ostringstream &h, TypeId ftid) const {
        const TypeEntry &e = types_.get(ftid);
        const auto &fp = e.fnPtrInfo;
        const std::string &fname = fnPtrCNames_.at(ftid);
        const std::string retC = formatBaseType(fp.returnType, /*asByValueParamOrRet=*/true);
        h << "typedef " << retC << " (" << callingConvMacro(fp.callingConv) << "*" << fname
          << ")(";
        if (fp.params.empty()) {
            h << (fp.isVariadic ? "..." : "void");
        } else {
            for (size_t i = 0; i < fp.params.size(); ++i) {
                if (i > 0) h << ", ";
                h << formatDeclarator(fp.params[i], "", /*isParam=*/true, /*isField=*/false);
            }
            if (fp.isVariadic) h << ", ...";
        }
        h << ");\n\n";
    }

    void emitRecordDef(std::ostringstream &h, RecordId rid) const {
        const RecordDef &rd = types_.getRecord(rid);
        if (rd.isOpaque || rd.isZeroSized) return;
        const std::string &cname = recordCNames_.at(rid);
        const TypeLayout lay = computeTypeLayout(types_, rd.typeId, dl_, llvmCtx_);

        if (rd.isUnion) {
            h << "union " << cname << " {\n";
            if (rd.hasExplicitCLayout && rd.cAlignBytes > 1) {
                h << "    STAG_ALIGNAS(" << rd.cAlignBytes << ") uint8_t _stag_raw["
                  << rd.cSizeBytes << "];\n";
            }
            for (const auto &f : rd.fields) {
                if (types_.isZeroSized(f.type)) continue;
                const std::string fn = sanitizeCIdent(f.name);
                if (f.isBitfield) {
                    h << "    " << formatBaseType(f.type, false) << " " << fn << " : "
                      << f.bitWidth << ";\n";
                } else {
                    h << "    "
                      << formatDeclarator(f.type, fn, /*isParam=*/false, /*isField=*/true,
                                          f.isConst)
                      << ";\n";
                }
            }
            h << "};\n";
            h << "STAG_STATIC_ASSERT(sizeof(" << cname << ") == " << lay.size
              << ", \"ABI size mismatch for " << cname << "\");\n";
            h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(" << cname << ") == " << lay.align
              << ", \"ABI alignment mismatch for " << cname << "\");\n\n";
            return;
        }

        if (rd.isPacked) {
            h << "#pragma pack(push, 1)\n";
        }
        h << "struct " << cname << " {\n";

        if (rd.hasExplicitCLayout) {
            // Re-exported C record: preserve exact Clang layout with explicit byte padding if needed.
            uint64_t curOff = 0;
            uint32_t padSeq = 0;
            bool emittedFirstAlign = false;
            for (const auto &f : rd.fields) {
                if (types_.isZeroSized(f.type)) continue;
                if (f.isBitfield) {
                    const std::string fn = sanitizeCIdent(f.name);
                    h << "    " << formatBaseType(f.type, false) << " " << fn << " : "
                      << f.bitWidth << ";\n";
                    curOff = (f.cTotalBitOffset + f.bitWidth + 7ULL) / 8ULL;
                    continue;
                }
                if (f.cByteOffset > curOff) {
                    h << "    uint8_t _stag_pad_" << padSeq++ << "[" << (f.cByteOffset - curOff)
                      << "];\n";
                    curOff = f.cByteOffset;
                }
                const std::string fn = sanitizeCIdent(f.name);
                if (!emittedFirstAlign && rd.cAlignBytes > 1 && !rd.isPacked) {
                    h << "    STAG_ALIGNAS(" << rd.cAlignBytes << ") ";
                    emittedFirstAlign = true;
                } else {
                    h << "    ";
                }
                h << formatDeclarator(f.type, fn, /*isParam=*/false, /*isField=*/true, f.isConst)
                  << ";\n";
                const TypeLayout fl = computeTypeLayout(types_, f.type, dl_, llvmCtx_);
                curOff = f.cByteOffset + fl.size;
            }
            if (rd.cSizeBytes > curOff) {
                h << "    uint8_t _stag_tail_pad[" << (rd.cSizeBytes - curOff) << "];\n";
            }
        } else {
            for (const auto &f : rd.fields) {
                if (types_.isZeroSized(f.type)) continue;
                const std::string fn = sanitizeCIdent(f.name);
                h << "    "
                  << formatDeclarator(f.type, fn, /*isParam=*/false, /*isField=*/true, f.isConst)
                  << ";\n";
            }
        }

        h << "};\n";
        if (rd.isPacked) {
            h << "#pragma pack(pop)\n";
        }
        h << "STAG_STATIC_ASSERT(sizeof(" << cname << ") == " << lay.size
          << ", \"ABI size mismatch for " << cname << "\");\n";
        h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(" << cname << ") == " << lay.align
          << ", \"ABI alignment mismatch for " << cname << "\");\n";
        for (uint32_t fi = 0; fi < rd.fields.size(); ++fi) {
            const auto &f = rd.fields[fi];
            if (f.isBitfield || types_.isZeroSized(f.type)) continue;
            const uint64_t off = computeRecordFieldOffset(types_, rid, fi, dl_, llvmCtx_);
            const std::string fn = sanitizeCIdent(f.name);
            h << "STAG_STATIC_ASSERT(offsetof(" << cname << ", " << fn << ") == " << off
              << ", \"ABI offset mismatch for " << cname << "." << fn << "\");\n";
        }
        h << "\n";
    }

    void emitChoiceDef(std::ostringstream &h, ChoiceId cid) const {
        const ChoiceDef &ch = types_.getChoice(cid);
        const std::string &cname = choiceCNames_.at(cid);
        const TypeLayout lay = computeTypeLayout(types_, ch.typeId, dl_, llvmCtx_);

        if (ch.isTagOnly) {
            h << "typedef int32_t " << cname << ";\n";
            h << "enum " << cname << "_Values {\n";
            for (size_t vi = 0; vi < ch.variants.size(); ++vi) {
                const std::string vn = sanitizeCIdent(cname + "_" + ch.variants[vi].name, true);
                h << "    " << vn << " = " << vi << (vi + 1 < ch.variants.size() ? "," : "")
                  << "\n";
            }
            h << "};\n";
            h << "STAG_STATIC_ASSERT(sizeof(" << cname << ") == " << lay.size
              << ", \"ABI size mismatch for " << cname << "\");\n\n";
            return;
        }

        // Tagged payload choice matching `CodeGen::finalizeChoice`:
        // `{ uint32_t tag; [slotCount x (uint64_t | align16)] payload; }`
        h << "typedef enum " << cname << "_Tag {\n";
        for (size_t vi = 0; vi < ch.variants.size(); ++vi) {
            const std::string vn = sanitizeCIdent(cname + "_" + ch.variants[vi].name, true);
            h << "    " << vn << " = " << vi << (vi + 1 < ch.variants.size() ? "," : "") << "\n";
        }
        h << "} " << cname << "_Tag;\n";

        uint64_t maxPayloadBytes = 0;
        uint64_t maxAlign = 1;
        for (const auto &v : ch.variants) {
            if (v.payloadZeroSized) continue;
            if (v.kind == VariantKind::Tuple) {
                const TypeLayout vl = computeTypeLayout(types_, v.tuplePayloadType, dl_, llvmCtx_);
                maxPayloadBytes = std::max(maxPayloadBytes, vl.size);
                maxAlign = std::max(maxAlign, vl.align);
            } else if (v.kind == VariantKind::Record) {
                // Compute struct layout of record variant fields.
                uint64_t off = 0;
                uint64_t rAlign = 1;
                for (const auto &f : v.fields) {
                    if (types_.isZeroSized(f.type)) continue;
                    const TypeLayout fl = computeTypeLayout(types_, f.type, dl_, llvmCtx_);
                    rAlign = std::max(rAlign, fl.align);
                    off = (off + fl.align - 1ULL) & ~(fl.align - 1ULL);
                    off += fl.size;
                }
                const uint64_t rSize = (off + rAlign - 1ULL) & ~(rAlign - 1ULL);
                maxPayloadBytes = std::max(maxPayloadBytes, rSize);
                maxAlign = std::max(maxAlign, rAlign);
            }
        }
        const uint64_t slotBytes = (maxAlign >= 16ULL) ? 16ULL : 8ULL;
        const uint64_t slotCount =
            std::max<uint64_t>(1ULL, (maxPayloadBytes + slotBytes - 1ULL) / slotBytes);
        llvm::Type *slotLlvmTy = (slotBytes == 16ULL) ? llvm::Type::getInt128Ty(llvmCtx_)
                                                      : llvm::Type::getInt64Ty(llvmCtx_);
        const uint64_t slotAbiAlign = dl_.getABITypeAlign(slotLlvmTy).value();
        const uint64_t payloadOff =
            (4ULL + slotAbiAlign - 1ULL) & ~(slotAbiAlign - 1ULL);

        // Emit named payload structs for record-style variants.
        for (const auto &v : ch.variants) {
            if (v.kind == VariantKind::Record && !v.payloadZeroSized) {
                const std::string vStruct = sanitizeCIdent(cname + "_" + v.name + "_Payload", true);
                h << "typedef struct " << vStruct << " {\n";
                for (const auto &f : v.fields) {
                    if (types_.isZeroSized(f.type)) continue;
                    h << "    "
                      << formatDeclarator(f.type, sanitizeCIdent(f.name), false, true, false)
                      << ";\n";
                }
                h << "} " << vStruct << ";\n";
            }
        }

        h << "typedef struct " << cname << " {\n";
        h << "    uint32_t tag;\n";
        h << "    union {\n";
        if (slotBytes == 16ULL) {
            h << "        STAG_ALIGNAS(" << slotAbiAlign << ") uint8_t _stag_slots["
              << (slotCount * 16ULL) << "];\n";
        } else {
            h << "        uint64_t _stag_slots[" << slotCount << "];\n";
        }
        for (const auto &v : ch.variants) {
            if (v.payloadZeroSized) continue;
            const std::string vn = sanitizeCIdent(v.name);
            if (v.kind == VariantKind::Tuple) {
                h << "        "
                  << formatDeclarator(v.tuplePayloadType, vn, false, true, false) << ";\n";
            } else if (v.kind == VariantKind::Record) {
                const std::string vStruct = sanitizeCIdent(cname + "_" + v.name + "_Payload", true);
                h << "        " << vStruct << " " << vn << ";\n";
            }
        }
        h << "    } payload;\n";
        h << "} " << cname << ";\n";
        h << "STAG_STATIC_ASSERT(sizeof(" << cname << ") == " << lay.size
          << ", \"ABI size mismatch for " << cname << "\");\n";
        h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(" << cname << ") == " << lay.align
          << ", \"ABI alignment mismatch for " << cname << "\");\n";
        h << "STAG_STATIC_ASSERT(offsetof(" << cname << ", payload) == " << payloadOff
          << ", \"ABI payload offset mismatch for " << cname << "\");\n\n";
    }

    void emitSliceDef(std::ostringstream &h, TypeId stid) const {
        const TypeEntry &e = types_.get(stid);
        const TypeLayout lay = computeTypeLayout(types_, stid, dl_, llvmCtx_);
        const std::string &sname = sliceCNames_.at(stid);
        const std::string elemC = formatBaseType(e.sliceInfo.element, false);
        const std::string ptrC = e.sliceInfo.isMutable
                                     ? (elemC + " *ptr")
                                     : (types_.isPointer(e.sliceInfo.element)
                                            ? (elemC + " const *ptr")
                                            : ("const " + elemC + " *ptr"));
        h << "typedef struct " << sname << " {\n";
        h << "    " << ptrC << ";\n";
        h << "    int64_t len;\n";
        h << "} " << sname << ";\n";
        h << "STAG_STATIC_ASSERT(sizeof(" << sname << ") == " << lay.size
          << ", \"ABI size mismatch for " << sname << "\");\n";
        h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(" << sname << ") == " << lay.align
          << ", \"ABI alignment mismatch for " << sname << "\");\n\n";
    }

    void emitArrayWrapperDef(std::ostringstream &h, TypeId atid) const {
        const TypeLayout lay = computeTypeLayout(types_, atid, dl_, llvmCtx_);
        const std::string &aname = arrWrapperCNames_.at(atid);
        h << "typedef struct " << aname << " {\n";
        h << "    " << formatDeclarator(atid, "data", /*isParam=*/false, /*isField=*/true) << ";\n";
        h << "} " << aname << ";\n";
        h << "STAG_STATIC_ASSERT(sizeof(" << aname << ") == " << lay.size
          << ", \"ABI size mismatch for " << aname << "\");\n";
        h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(" << aname << ") == " << lay.align
          << ", \"ABI alignment mismatch for " << aname << "\");\n\n";
    }

    void emitTupleWrapperDef(std::ostringstream &h, TypeId ttid) const {
        const TypeEntry &e = types_.get(ttid);
        const TypeLayout lay = computeTypeLayout(types_, ttid, dl_, llvmCtx_);
        const std::string &tname = tupleWrapperCNames_.at(ttid);
        h << "typedef struct " << tname << " {\n";
        uint32_t idx = 0;
        for (TypeId el : e.tupleInfo.elements) {
            if (types_.isZeroSized(el)) {
                ++idx;
                continue;
            }
            h << "    " << formatDeclarator(el, "f" + std::to_string(idx), false, true) << ";\n";
            ++idx;
        }
        h << "} " << tname << ";\n";
        h << "STAG_STATIC_ASSERT(sizeof(" << tname << ") == " << lay.size
          << ", \"ABI size mismatch for " << tname << "\");\n";
        h << "STAG_STATIC_ASSERT(STAG_ALIGNOF(" << tname << ") == " << lay.align
          << ", \"ABI alignment mismatch for " << tname << "\");\n\n";
    }

    void emitFunctionDecl(std::ostringstream &h, hir::FnId fid) const {
        const hir::Function &fn = program_.functions[fid];
        std::string attrs;
        if (fid < program_.fnMemorySummaries.size()) {
            const auto &sum = program_.fnMemorySummaries[fid];
            if (sum.effect == hir::MemoryEffectKind::Pure && !fn.isVariadic) {
                attrs += "STAG_PURE ";
            } else if (sum.effect == hir::MemoryEffectKind::ReadOnly && !fn.isVariadic) {
                attrs += "STAG_READONLY ";
            }
        }
        if (types_.isNever(fn.returnType) || fn.cAttrNoReturn) {
            attrs += "STAG_NORETURN ";
        }

        // Collect parameter names from HIR locals.
        std::vector<std::string> paramNames(fn.paramTypes.size());
        for (const auto &ld : fn.locals) {
            if (ld.isParam && ld.paramIndex < paramNames.size()) {
                paramNames[ld.paramIndex] = sanitizeCIdent(ld.name);
            }
        }
        for (size_t i = 0; i < paramNames.size(); ++i) {
            if (paramNames[i].empty()) paramNames[i] = "arg" + std::to_string(i);
        }

        const std::string retC = formatBaseType(fn.returnType, /*asByValueParamOrRet=*/true);
        h << attrs << retC << " " << callingConvMacro(fn.callingConv) << fn.irName << "(";
        if (fn.paramTypes.empty()) {
            h << (fn.isVariadic ? "..." : "void");
        } else {
            for (size_t i = 0; i < fn.paramTypes.size(); ++i) {
                if (i > 0) h << ", ";
                h << formatDeclarator(fn.paramTypes[i], paramNames[i], /*isParam=*/true,
                                      /*isField=*/false);
            }
            if (fn.isVariadic) h << ", ...";
        }
        h << ");\n";
    }

    void emitCppHelpers(std::ostringstream &h) const {
        const bool hasNs = !opts_.cppNamespace.empty();
        const bool needHelpers = usesStr_ || !collectedSlices_.empty() || hasNs;
        if (!needHelpers) return;

        const std::string ns = hasNs ? sanitizeCIdent(opts_.cppNamespace) : "stag";
        h << "#ifdef __cplusplus\n";
        h << "namespace " << ns << " {\n\n";

        if (usesStr_) {
            h << "#if __cplusplus >= 201703L\n";
            h << "inline stag_str make_str(std::string_view sv) noexcept {\n";
            h << "    return stag_str{ reinterpret_cast<const uint8_t *>(sv.data()), "
                 "static_cast<int64_t>(sv.size()) };\n";
            h << "}\n";
            h << "inline std::string_view to_string_view(stag_str s) noexcept {\n";
            h << "    return std::string_view(reinterpret_cast<const char *>(s.ptr), "
                 "s.len > 0 ? static_cast<size_t>(s.len) : 0U);\n";
            h << "}\n";
            h << "#endif\n\n";
        }

        if (!collectedSlices_.empty()) {
            h << "#if __cplusplus >= 202002L\n";
            for (TypeId stid : collectedSlices_) {
                const TypeEntry &e = types_.get(stid);
                const std::string &sname = sliceCNames_.at(stid);
                const std::string elemC = formatBaseType(e.sliceInfo.element, false);
                if (e.sliceInfo.isMutable) {
                    h << "inline " << sname << " make_" << sname << "(std::span<" << elemC
                      << "> sp) noexcept {\n";
                    h << "    return " << sname
                      << "{ sp.data(), static_cast<int64_t>(sp.size()) };\n";
                    h << "}\n";
                    h << "inline std::span<" << elemC << "> to_span(" << sname
                      << " s) noexcept {\n";
                    h << "    return std::span<" << elemC
                      << ">(s.ptr, s.len > 0 ? static_cast<size_t>(s.len) : 0U);\n";
                    h << "}\n";
                } else {
                    h << "inline " << sname << " make_" << sname << "(std::span<const " << elemC
                      << "> sp) noexcept {\n";
                    h << "    return " << sname
                      << "{ sp.data(), static_cast<int64_t>(sp.size()) };\n";
                    h << "}\n";
                    h << "inline std::span<const " << elemC << "> to_span(" << sname
                      << " s) noexcept {\n";
                    h << "    return std::span<const " << elemC
                      << ">(s.ptr, s.len > 0 ? static_cast<size_t>(s.len) : 0U);\n";
                    h << "}\n";
                }
            }
            h << "#endif\n\n";
        }

        if (hasNs) {
            for (RecordId rid : collectedRecords_) {
                const RecordDef &rd = types_.getRecord(rid);
                if (rd.isZeroSized && !rd.isOpaque) continue;
                h << "using ::" << recordCNames_.at(rid) << ";\n";
            }
            for (ChoiceId cid : collectedChoices_) {
                h << "using ::" << choiceCNames_.at(cid) << ";\n";
            }
            for (hir::FnId fid : exportedFns_) {
                h << "using ::" << program_.functions[fid].irName << ";\n";
            }
            if (!collectedRecords_.empty() || !collectedChoices_.empty() || !exportedFns_.empty()) {
                h << "\n";
            }
        }

        h << "} /* namespace " << ns << " */\n";
        h << "#endif /* __cplusplus */\n\n";
    }
};

} // namespace

bool generateCHeader(const hir::Program &program, const llvm::DataLayout &dl,
                     llvm::LLVMContext &llvmCtx, const CHeaderGenOptions &options,
                     std::string &outHeader, DiagnosticEngine &diags) {
    HeaderEmitter emitter(program, dl, llvmCtx, options, diags);
    return emitter.emit(outHeader);
}

} // namespace stag
