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

#include "stag/CAbi.hpp"

#include <algorithm>
#include <unordered_set>

namespace stag {

namespace {

enum class ResolvedAbiKind : uint8_t {
    Unsupported = 0,
    Win64,
    SysV64,
    AArch64,
    RiscV64,
    X86_32,
    Arm32Hf,
    Wasm32,
};

uint64_t alignUp(uint64_t val, uint64_t align) noexcept {
    if (align <= 1) return val;
    return (val + align - 1ULL) & ~(align - 1ULL);
}

bool isPowerOfTwoLe8(uint64_t sz) noexcept {
    return sz == 1 || sz == 2 || sz == 4 || sz == 8;
}

bool isArm32HardFloat(const llvm::Triple &triple) noexcept {
    if (!triple.isARM()) return false;
    const auto env = triple.getEnvironment();
    return env == llvm::Triple::GNUEABIHF || env == llvm::Triple::EABIHF ||
           env == llvm::Triple::MuslEABIHF;
}

ResolvedAbiKind resolveAbiKind(const llvm::Triple &triple, CallingConv cc, std::string &outReason) {
    if (cc == CallingConv::Stag) {
        outReason = "internal Stag calling convention cannot be lowered as a C ABI";
        return ResolvedAbiKind::Unsupported;
    }

    if (cc == CallingConv::Win64) {
        if (triple.getArch() != llvm::Triple::x86_64) {
            outReason = "'win64' calling convention is only supported on x86_64 targets (target is '" +
                        triple.str() + "')";
            return ResolvedAbiKind::Unsupported;
        }
        return ResolvedAbiKind::Win64;
    }

    if (cc == CallingConv::SysV64) {
        if (triple.getArch() != llvm::Triple::x86_64) {
            outReason =
                "'sysv64' calling convention is only supported on x86_64 targets (target is '" +
                triple.str() + "')";
            return ResolvedAbiKind::Unsupported;
        }
        return ResolvedAbiKind::SysV64;
    }

    if (cc == CallingConv::StdCall || cc == CallingConv::FastCall) {
        if (triple.getArch() != llvm::Triple::x86) {
            outReason = "'" + std::string(callingConvName(cc)) +
                        "' calling convention is only supported on 32-bit x86 targets (target is '" +
                        triple.str() + "')";
            return ResolvedAbiKind::Unsupported;
        }
        return ResolvedAbiKind::X86_32;
    }

    // cc == CallingConv::C
    if (triple.getArch() == llvm::Triple::x86_64) {
        return triple.isOSWindows() ? ResolvedAbiKind::Win64 : ResolvedAbiKind::SysV64;
    }
    if (triple.isAArch64()) {
        return ResolvedAbiKind::AArch64;
    }
    if (triple.isRISCV64()) {
        return ResolvedAbiKind::RiscV64;
    }
    if (triple.getArch() == llvm::Triple::x86) {
        return ResolvedAbiKind::X86_32;
    }
    if (isArm32HardFloat(triple)) {
        return ResolvedAbiKind::Arm32Hf;
    }
    if (triple.isWasm() && triple.isArch32Bit()) {
        return ResolvedAbiKind::Wasm32;
    }

    outReason = "C ABI lowering is not implemented for target triple '" + triple.str() +
                "' (supported targets: x86_64 Windows/SysV, AArch64, RISC-V 64 LP64D, x86-32, "
                "ARMv7 hard-float, wasm32)";
    return ResolvedAbiKind::Unsupported;
}

llvm::CallingConv::ID resolveLlvmCallingConv(const llvm::Triple &triple, CallingConv cc) noexcept {
    switch (cc) {
    case CallingConv::Win64:
        return triple.isOSWindows() ? llvm::CallingConv::C : llvm::CallingConv::Win64;
    case CallingConv::SysV64:
        return triple.isOSWindows() ? llvm::CallingConv::X86_64_SysV : llvm::CallingConv::C;
    case CallingConv::StdCall:
        return llvm::CallingConv::X86_StdCall;
    case CallingConv::FastCall:
        return llvm::CallingConv::X86_FastCall;
    case CallingConv::C:
    case CallingConv::Stag:
        return llvm::CallingConv::C;
    }
    return llvm::CallingConv::C;
}

TypeLayout computeTypeLayoutImpl(const TypeRegistry &types, TypeId tid, const llvm::DataLayout &dl,
                                 llvm::LLVMContext &ctx,
                                 std::unordered_set<RecordId> &visitingRecs,
                                 std::unordered_set<ChoiceId> &visitingChoices) {
    const TypeEntry &e = types.get(tid);
    switch (e.kind) {
    case TypeKind::I8:
    case TypeKind::U8:
    case TypeKind::Bool:
        return {1, dl.getABITypeAlign(llvm::Type::getInt8Ty(ctx)).value()};
    case TypeKind::I16:
    case TypeKind::U16:
        return {2, dl.getABITypeAlign(llvm::Type::getInt16Ty(ctx)).value()};
    case TypeKind::I32:
    case TypeKind::U32:
        return {4, dl.getABITypeAlign(llvm::Type::getInt32Ty(ctx)).value()};
    case TypeKind::F32:
        return {4, dl.getABITypeAlign(llvm::Type::getFloatTy(ctx)).value()};
    case TypeKind::I64:
    case TypeKind::U64:
        return {8, dl.getABITypeAlign(llvm::Type::getInt64Ty(ctx)).value()};
    case TypeKind::F64:
        return {8, dl.getABITypeAlign(llvm::Type::getDoubleTy(ctx)).value()};
    case TypeKind::Pointer:
    case TypeKind::FnPtr:
        return {dl.getPointerSize(0), dl.getPointerABIAlignment(0).value()};
    case TypeKind::Zone:
        return {4096 + 40, 16};
    case TypeKind::Str:
    case TypeKind::Slice: {
        const uint64_t ptrSz = dl.getPointerSize(0);
        const uint64_t ptrAl = dl.getPointerABIAlignment(0).value();
        const uint64_t i64Al = dl.getABITypeAlign(llvm::Type::getInt64Ty(ctx)).value();
        const uint64_t al = std::max(ptrAl, i64Al);
        const uint64_t offLen = alignUp(ptrSz, i64Al);
        return {alignUp(offLen + 8ULL, al), al};
    }
    case TypeKind::Array: {
        const TypeLayout el =
            computeTypeLayoutImpl(types, e.arrayInfo.element, dl, ctx, visitingRecs, visitingChoices);
        if (e.arrayInfo.length == 0 || el.size == 0) return {0, 1};
        return {el.size * e.arrayInfo.length, el.align};
    }
    case TypeKind::Vector: {
        llvm::Type *elemTy = nullptr;
        switch (types.kindOf(e.vecInfo.element)) {
        case TypeKind::I8:
        case TypeKind::U8: elemTy = llvm::Type::getInt8Ty(ctx); break;
        case TypeKind::I16:
        case TypeKind::U16: elemTy = llvm::Type::getInt16Ty(ctx); break;
        case TypeKind::I32:
        case TypeKind::U32: elemTy = llvm::Type::getInt32Ty(ctx); break;
        case TypeKind::I64:
        case TypeKind::U64: elemTy = llvm::Type::getInt64Ty(ctx); break;
        case TypeKind::F32: elemTy = llvm::Type::getFloatTy(ctx); break;
        case TypeKind::F64: elemTy = llvm::Type::getDoubleTy(ctx); break;
        case TypeKind::Bool: elemTy = llvm::Type::getInt1Ty(ctx); break;
        default: return {0, 1};
        }
        auto *vTy = llvm::FixedVectorType::get(elemTy, e.vecInfo.lanes);
        return {dl.getTypeAllocSize(vTy).getFixedValue(), dl.getABITypeAlign(vTy).value()};
    }
    case TypeKind::Tuple: {
        uint64_t offset = 0;
        uint64_t maxAlign = 1;
        for (TypeId elTid : e.tupleInfo.elements) {
            if (types.isZeroSized(elTid)) continue;
            const TypeLayout el =
                computeTypeLayoutImpl(types, elTid, dl, ctx, visitingRecs, visitingChoices);
            offset = alignUp(offset, el.align);
            offset += el.size;
            maxAlign = std::max(maxAlign, el.align);
        }
        return {alignUp(offset, maxAlign), maxAlign};
    }
    case TypeKind::Record: {
        const RecordDef &rec = types.getRecord(e.recordId);
        if (rec.isOpaque || rec.hasCycle || (!rec.isExtern && rec.isZeroSized)) {
            return {0, 1};
        }
        if (rec.hasExplicitCLayout && rec.cSizeBytes > 0) {
            return {rec.cSizeBytes, std::max<uint64_t>(1ULL, rec.cAlignBytes)};
        }
        if (!visitingRecs.insert(e.recordId).second) {
            return {0, 1};
        }

        TypeLayout result{0, 1};
        if (rec.isUnion) {
            uint64_t maxSize = 0;
            uint64_t maxAlign = 1;
            for (const auto &f : rec.fields) {
                if (!rec.isExtern && types.isZeroSized(f.type)) continue;
                const TypeLayout fl =
                    computeTypeLayoutImpl(types, f.type, dl, ctx, visitingRecs, visitingChoices);
                maxSize = std::max(maxSize, fl.size);
                maxAlign = std::max(maxAlign, fl.align);
            }
            const uint64_t finalAlign = rec.isPacked ? 1ULL : maxAlign;
            result = {alignUp(maxSize, finalAlign), finalAlign};
        } else {
            uint64_t offset = 0;
            uint64_t maxAlign = 1;
            for (const auto &f : rec.fields) {
                if (!rec.isExtern && types.isZeroSized(f.type)) continue;
                const TypeLayout fl =
                    computeTypeLayoutImpl(types, f.type, dl, ctx, visitingRecs, visitingChoices);
                const uint64_t fAlign = rec.isPacked ? 1ULL : fl.align;
                offset = alignUp(offset, fAlign);
                offset += fl.size;
                maxAlign = std::max(maxAlign, fAlign);
            }
            result = {alignUp(offset, maxAlign), maxAlign};
        }

        visitingRecs.erase(e.recordId);
        return result;
    }
    case TypeKind::Choice: {
        const ChoiceDef &ch = types.getChoice(e.choiceId);
        if (ch.variants.empty() || ch.hasCycle) return {0, 1};
        if (ch.isTagOnly) {
            return {4, dl.getABITypeAlign(llvm::Type::getInt32Ty(ctx)).value()};
        }
        if (!visitingChoices.insert(e.choiceId).second) {
            return {0, 1};
        }

        uint64_t maxPayloadBytes = 0;
        uint64_t maxPayloadAlign = 1;
        for (const auto &v : ch.variants) {
            if (v.payloadZeroSized) continue;
            if (v.kind == VariantKind::Tuple) {
                const TypeLayout tl = computeTypeLayoutImpl(types, v.tuplePayloadType, dl, ctx,
                                                            visitingRecs, visitingChoices);
                maxPayloadBytes = std::max(maxPayloadBytes, tl.size);
                maxPayloadAlign = std::max(maxPayloadAlign, tl.align);
            } else if (v.kind == VariantKind::Record) {
                uint64_t off = 0;
                uint64_t al = 1;
                for (const auto &f : v.fields) {
                    if (types.isZeroSized(f.type)) continue;
                    const TypeLayout fl = computeTypeLayoutImpl(types, f.type, dl, ctx,
                                                                visitingRecs, visitingChoices);
                    off = alignUp(off, fl.align);
                    off += fl.size;
                    al = std::max(al, fl.align);
                }
                maxPayloadBytes = std::max(maxPayloadBytes, alignUp(off, al));
                maxPayloadAlign = std::max(maxPayloadAlign, al);
            }
        }

        visitingChoices.erase(e.choiceId);

        const uint64_t slotBytes = (maxPayloadAlign >= 16ULL) ? 16ULL : 8ULL;
        llvm::Type *slotElemTy =
            (slotBytes == 16ULL) ? llvm::Type::getInt128Ty(ctx) : llvm::Type::getInt64Ty(ctx);
        const uint64_t slotAlign = dl.getABITypeAlign(slotElemTy).value();
        const uint64_t tagAlign = dl.getABITypeAlign(llvm::Type::getInt32Ty(ctx)).value();
        const uint64_t structAlign = std::max(tagAlign, slotAlign);
        const uint64_t slotCount =
            std::max<uint64_t>(1ULL, (maxPayloadBytes + slotBytes - 1ULL) / slotBytes);
        const uint64_t payloadOff = alignUp(4ULL, slotAlign);
        return {alignUp(payloadOff + slotCount * slotBytes, structAlign), structAlign};
    }
    case TypeKind::Unit:
    case TypeKind::Never:
    case TypeKind::Error:
        return {0, 1};
    }
    return {0, 1};
}

// Determine required scalar signext/zeroext attribute for a target ABI.
CAbiScalarExt classifyScalarExt(ResolvedAbiKind abi, const llvm::Triple &triple,
                                TypeId tid) noexcept {
    switch (abi) {
    case ResolvedAbiKind::Win64:
        return (tid == TypeRegistry::kBool) ? CAbiScalarExt::ZeroExt : CAbiScalarExt::None;

    case ResolvedAbiKind::AArch64:
        if (triple.isOSDarwin()) {
            if (tid == TypeRegistry::kI8 || tid == TypeRegistry::kI16) return CAbiScalarExt::SignExt;
            if (tid == TypeRegistry::kU8 || tid == TypeRegistry::kU16 || tid == TypeRegistry::kBool)
                return CAbiScalarExt::ZeroExt;
        }
        return CAbiScalarExt::None;

    case ResolvedAbiKind::RiscV64:
        // RISC-V 64 psABI: i8, i16, i32, and even u32 are sign-extended in 64-bit registers!
        if (tid == TypeRegistry::kI8 || tid == TypeRegistry::kI16 ||
            tid == TypeRegistry::kI32 || tid == TypeRegistry::kU32) {
            return CAbiScalarExt::SignExt;
        }
        if (tid == TypeRegistry::kU8 || tid == TypeRegistry::kU16 || tid == TypeRegistry::kBool) {
            return CAbiScalarExt::ZeroExt;
        }
        return CAbiScalarExt::None;

    case ResolvedAbiKind::SysV64:
    case ResolvedAbiKind::X86_32:
    case ResolvedAbiKind::Arm32Hf:
    case ResolvedAbiKind::Wasm32:
        if (tid == TypeRegistry::kI8 || tid == TypeRegistry::kI16) return CAbiScalarExt::SignExt;
        if (tid == TypeRegistry::kU8 || tid == TypeRegistry::kU16 || tid == TypeRegistry::kBool)
            return CAbiScalarExt::ZeroExt;
        return CAbiScalarExt::None;

    case ResolvedAbiKind::Unsupported:
        return CAbiScalarExt::None;
    }
    return CAbiScalarExt::None;
}

// ---------------------------------------------------------------------------
// System V AMD64 Classifier (including unions, misaligned packed fields,
// exact float padding, and GPR/SSE register-exhaustion tracking).
// ---------------------------------------------------------------------------
enum class SysVClass : uint8_t {
    NoClass = 0,
    Sse = 1,
    Integer = 2,
};

SysVClass mergeSysVClass(SysVClass a, SysVClass b) noexcept {
    if (a == b) return a;
    if (a == SysVClass::NoClass) return b;
    if (b == SysVClass::NoClass) return a;
    if (a == SysVClass::Integer || b == SysVClass::Integer) return SysVClass::Integer;
    return SysVClass::Sse;
}

struct EightbyteInfo {
    SysVClass cls = SysVClass::NoClass;
    bool allF32 = true;
    uint32_t f32Count = 0;
    uint64_t maxEndOffset = 0; // Exclusive byte offset within this eightbyte (1..8)
    uint32_t fieldCount = 0;
    bool fromUnion = false;
    uint64_t singleFieldOffset = 0;
    uint64_t singleFieldSize = 0;
    bool singleFieldIsPtr = false;
};

// Returns false if any scalar field is misaligned relative to its natural alignment (forces MEMORY).
bool classifySysVFields(const TypeRegistry &types, TypeId tid, const llvm::DataLayout &dl,
                        llvm::LLVMContext &ctx, uint64_t baseOffset, bool inUnion,
                        EightbyteInfo eb[2]) {
    const TypeEntry &e = types.get(tid);
    const TypeLayout lay = computeTypeLayout(types, tid, dl, ctx);
    if (lay.size == 0) return true;

    auto markByteRange = [&](uint64_t off, uint64_t sz, SysVClass cls, bool isF32, bool isPtr) {
        if (sz == 0) return;
        const uint64_t firstChunk = off / 8ULL;
        const uint64_t lastChunk = (off + sz - 1ULL) / 8ULL;
        for (uint64_t c = firstChunk; c <= lastChunk && c < 2ULL; ++c) {
            eb[c].cls = mergeSysVClass(eb[c].cls, cls);
            const uint64_t chunkStart = (off > c * 8ULL) ? (off - c * 8ULL) : 0ULL;
            const uint64_t chunkEnd = std::min<uint64_t>(8ULL, (off + sz) - c * 8ULL);
            eb[c].maxEndOffset = std::max(eb[c].maxEndOffset, chunkEnd);
            ++eb[c].fieldCount;
            if (inUnion) {
                eb[c].fromUnion = true;
            }
            if (eb[c].fieldCount == 1) {
                eb[c].singleFieldOffset = chunkStart;
                eb[c].singleFieldSize = chunkEnd - chunkStart;
                eb[c].singleFieldIsPtr = isPtr && (firstChunk == lastChunk);
            } else {
                eb[c].singleFieldIsPtr = false;
            }
            if (isF32) {
                ++eb[c].f32Count;
            } else {
                eb[c].allF32 = false;
            }
        }
    };

    switch (e.kind) {
    case TypeKind::I8:
    case TypeKind::I16:
    case TypeKind::I32:
    case TypeKind::I64:
    case TypeKind::U8:
    case TypeKind::U16:
    case TypeKind::U32:
    case TypeKind::U64:
    case TypeKind::Bool:
        if (lay.align > 1 && (baseOffset % lay.align) != 0) return false;
        markByteRange(baseOffset, lay.size, SysVClass::Integer, false, false);
        return true;
    case TypeKind::Pointer:
    case TypeKind::FnPtr:
        if (lay.align > 1 && (baseOffset % lay.align) != 0) return false;
        markByteRange(baseOffset, lay.size, SysVClass::Integer, false, true);
        return true;
    case TypeKind::F32:
        if ((baseOffset % 4ULL) != 0) return false;
        markByteRange(baseOffset, 4, SysVClass::Sse, true, false);
        return true;
    case TypeKind::F64:
        if ((baseOffset % 8ULL) != 0) return false;
        markByteRange(baseOffset, 8, SysVClass::Sse, false, false);
        return true;
    case TypeKind::Array: {
        const TypeLayout el = computeTypeLayout(types, e.arrayInfo.element, dl, ctx);
        for (uint64_t i = 0; i < e.arrayInfo.length; ++i) {
            if (!classifySysVFields(types, e.arrayInfo.element, dl, ctx, baseOffset + i * el.size,
                                    inUnion, eb)) {
                return false;
            }
        }
        return true;
    }
    case TypeKind::Record: {
        const RecordDef &rec = types.getRecord(e.recordId);
        if (rec.hasExplicitCLayout) {
            for (const auto &f : rec.fields) {
                if (!rec.isExtern && types.isZeroSized(f.type)) continue;
                if (f.isBitfield) {
                    const uint64_t byteStart = f.cTotalBitOffset / 8ULL;
                    const uint64_t byteEnd = (f.cTotalBitOffset + f.bitWidth + 7ULL) / 8ULL;
                    markByteRange(baseOffset + byteStart,
                                  std::max<uint64_t>(1ULL, byteEnd - byteStart), SysVClass::Integer,
                                  false, false);
                    continue;
                }
                if (!classifySysVFields(types, f.type, dl, ctx, baseOffset + f.cByteOffset,
                                        inUnion || rec.isUnion, eb)) {
                    return false;
                }
            }
            return true;
        }
        if (rec.isUnion) {
            for (const auto &f : rec.fields) {
                if (!rec.isExtern && types.isZeroSized(f.type)) continue;
                if (!classifySysVFields(types, f.type, dl, ctx, baseOffset, /*inUnion=*/true, eb)) {
                    return false;
                }
            }
            return true;
        }
        uint64_t cur = 0;
        for (const auto &f : rec.fields) {
            if (!rec.isExtern && types.isZeroSized(f.type)) continue;
            const TypeLayout fl = computeTypeLayout(types, f.type, dl, ctx);
            const uint64_t stepAlign = rec.isPacked ? 1ULL : fl.align;
            cur = alignUp(cur, stepAlign);
            if (!classifySysVFields(types, f.type, dl, ctx, baseOffset + cur, inUnion, eb)) {
                return false;
            }
            cur += fl.size;
        }
        return true;
    }
    default:
        markByteRange(baseOffset, lay.size, SysVClass::Integer, false, false);
        return true;
    }
}

llvm::Type *sysVEightbyteToLlvmType(llvm::LLVMContext &ctx, const EightbyteInfo &eb,
                                    uint64_t chunkBytes) {
    if (eb.cls == SysVClass::Sse) {
        if (eb.allF32 && eb.f32Count == 1 && eb.maxEndOffset <= 4ULL) {
            return llvm::Type::getFloatTy(ctx);
        }
        if (eb.allF32 && eb.f32Count >= 1 && eb.maxEndOffset <= 8ULL) {
            return llvm::FixedVectorType::get(llvm::Type::getFloatTy(ctx), 2);
        }
        return llvm::Type::getDoubleTy(ctx);
    }
    if (!eb.fromUnion && eb.fieldCount == 1 && eb.singleFieldOffset == 0) {
        if (eb.singleFieldIsPtr) {
            return llvm::PointerType::getUnqual(ctx);
        }
        const uint64_t bits =
            std::max<uint64_t>(8ULL, std::min<uint64_t>(64ULL, eb.singleFieldSize * 8ULL));
        return llvm::IntegerType::get(ctx, static_cast<unsigned>(bits));
    }
    const uint64_t bits = std::max<uint64_t>(8ULL, std::min<uint64_t>(64ULL, chunkBytes * 8ULL));
    return llvm::IntegerType::get(ctx, static_cast<unsigned>(bits));
}

// ---------------------------------------------------------------------------
// HFA Detector (AArch64 AAPCS64 & ARM32 AAPCS-VFP, including unions).
// ---------------------------------------------------------------------------
bool detectHfa(const TypeRegistry &types, TypeId tid, const llvm::DataLayout &dl,
               llvm::LLVMContext &ctx, TypeId &baseFloatTy, uint32_t &count) {
    const TypeEntry &e = types.get(tid);
    if (e.kind == TypeKind::F32 || e.kind == TypeKind::F64) {
        if (baseFloatTy == TypeRegistry::kError) {
            baseFloatTy = tid;
        } else if (baseFloatTy != tid) {
            return false;
        }
        ++count;
        return count <= 4;
    }
    if (e.kind == TypeKind::Array) {
        if (e.arrayInfo.length == 0 || e.arrayInfo.length > 4) return false;
        for (uint64_t i = 0; i < e.arrayInfo.length; ++i) {
            if (!detectHfa(types, e.arrayInfo.element, dl, ctx, baseFloatTy, count)) {
                return false;
            }
        }
        return true;
    }
    if (e.kind == TypeKind::Record) {
        const RecordDef &rec = types.getRecord(e.recordId);
        if (rec.fields.empty() || rec.isOpaque) return false;
        if (rec.isUnion) {
            // Union HFA: every member must be HFA with the same fundamental float type;
            // total count is the max member count (<= 4) and union size must match count * elemSz.
            uint32_t maxMemberCount = 0;
            for (const auto &f : rec.fields) {
                uint32_t memberCount = 0;
                if (!detectHfa(types, f.type, dl, ctx, baseFloatTy, memberCount)) {
                    return false;
                }
                maxMemberCount = std::max(maxMemberCount, memberCount);
            }
            const TypeLayout total = computeTypeLayout(types, tid, dl, ctx);
            const uint64_t elemSz = (baseFloatTy == TypeRegistry::kF32) ? 4ULL : 8ULL;
            if (maxMemberCount == 0 || maxMemberCount > 4 || total.size != elemSz * maxMemberCount) {
                return false;
            }
            count += maxMemberCount;
            return count <= 4;
        }
        uint32_t beforeCount = count;
        for (const auto &f : rec.fields) {
            if (!detectHfa(types, f.type, dl, ctx, baseFloatTy, count)) {
                return false;
            }
        }
        const uint32_t added = count - beforeCount;
        const TypeLayout total = computeTypeLayout(types, tid, dl, ctx);
        const uint64_t elemSz = (baseFloatTy == TypeRegistry::kF32) ? 4ULL : 8ULL;
        return added >= 1 && count <= 4 && total.size == elemSz * added;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Single-Field Unwrapper (WASM32 & MinGW x86-32 float/double struct return).
// ---------------------------------------------------------------------------
std::optional<TypeId> unwrapSinglePrimitiveField(const TypeRegistry &types, TypeId tid) {
    const TypeEntry &e = types.get(tid);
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
    case TypeKind::Pointer:
    case TypeKind::FnPtr:
        return tid;
    case TypeKind::Array:
        if (e.arrayInfo.length == 1) {
            return unwrapSinglePrimitiveField(types, e.arrayInfo.element);
        }
        return std::nullopt;
    case TypeKind::Record: {
        const RecordDef &rec = types.getRecord(e.recordId);
        if (rec.isUnion || rec.isOpaque || rec.fields.size() != 1) {
            return std::nullopt;
        }
        return unwrapSinglePrimitiveField(types, rec.fields[0].type);
    }
    default:
        return std::nullopt;
    }
}

// ---------------------------------------------------------------------------
// RISC-V 64 LP64D Hardware Floating-Point Aggregate Flattener (max 2 fields).
// ---------------------------------------------------------------------------
struct RvFlatField {
    TypeId type = TypeRegistry::kError;
    uint64_t offset = 0;
    bool isFloat = false;
};

bool flattenRiscVFields(const TypeRegistry &types, TypeId tid, const llvm::DataLayout &dl,
                        llvm::LLVMContext &ctx, uint64_t baseOffset,
                        std::vector<RvFlatField> &out) {
    if (out.size() > 2) return false;
    const TypeEntry &e = types.get(tid);
    switch (e.kind) {
    case TypeKind::F32:
    case TypeKind::F64:
        out.push_back(RvFlatField{tid, baseOffset, true});
        return out.size() <= 2;
    case TypeKind::I8:
    case TypeKind::I16:
    case TypeKind::I32:
    case TypeKind::I64:
    case TypeKind::U8:
    case TypeKind::U16:
    case TypeKind::U32:
    case TypeKind::U64:
    case TypeKind::Bool:
    case TypeKind::Pointer:
    case TypeKind::FnPtr:
        out.push_back(RvFlatField{tid, baseOffset, false});
        return out.size() <= 2;
    case TypeKind::Array: {
        if (e.arrayInfo.length == 0 || e.arrayInfo.length > 2) return false;
        const TypeLayout el = computeTypeLayout(types, e.arrayInfo.element, dl, ctx);
        for (uint64_t i = 0; i < e.arrayInfo.length; ++i) {
            if (!flattenRiscVFields(types, e.arrayInfo.element, dl, ctx, baseOffset + i * el.size,
                                    out)) {
                return false;
            }
        }
        return true;
    }
    case TypeKind::Record: {
        const RecordDef &rec = types.getRecord(e.recordId);
        // Unions never use RISC-V hardware FP struct calling convention.
        if (rec.isUnion || rec.isOpaque || rec.fields.empty()) return false;
        uint64_t cur = 0;
        for (const auto &f : rec.fields) {
            const TypeLayout fl = computeTypeLayout(types, f.type, dl, ctx);
            const uint64_t stepAlign = rec.isPacked ? 1ULL : fl.align;
            cur = alignUp(cur, stepAlign);
            if (!flattenRiscVFields(types, f.type, dl, ctx, baseOffset + cur, out)) {
                return false;
            }
            cur += fl.size;
        }
        return true;
    }
    default:
        return false;
    }
}

struct AbiRegState {
    uint32_t freeInt = 0;
    uint32_t freeFp = 0;
    uint32_t fastCallInRegLeft = 0;
};

CAbiArgInfo classifyAggregateForAbi(ResolvedAbiKind abi, const llvm::Triple &triple,
                                    CallingConv cc, const llvm::DataLayout &dl,
                                    llvm::LLVMContext &ctx, const TypeRegistry &types, TypeId tid,
                                    llvm::Type *origLlvmTy, bool isReturn,
                                    const LlvmTypeResolver &toLlvmType, AbiRegState &regs) {
    const TypeLayout lay = computeTypeLayout(types, tid, dl, ctx);
    CAbiArgInfo info;
    info.originalLlvmType = origLlvmTy;
    info.size = lay.size;
    info.align = lay.align;

    if (lay.size == 0) {
        info.kind = CAbiPassKind::Ignore;
        return info;
    }

    switch (abi) {
    case ResolvedAbiKind::Win64: {
        if (isPowerOfTwoLe8(lay.size)) {
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(
                llvm::IntegerType::get(ctx, static_cast<unsigned>(lay.size * 8ULL)));
            info.coercedOffsets.push_back(0);
            return info;
        }
        info.kind = isReturn ? CAbiPassKind::SRet : CAbiPassKind::Indirect;
        info.useByVal = false;
        return info;
    }

    case ResolvedAbiKind::SysV64: {
        auto makeMemory = [&]() {
            info.kind = isReturn ? CAbiPassKind::SRet : CAbiPassKind::Indirect;
            info.useByVal = !isReturn;
            info.byValAlign = std::max<uint64_t>(8ULL, lay.align);
            return info;
        };

        if (lay.size > 16ULL) {
            return makeMemory();
        }

        EightbyteInfo eb[2];
        if (!classifySysVFields(types, tid, dl, ctx, 0, /*inUnion=*/false, eb)) {
            // Contains an unaligned field -> MEMORY class per SysV AMD64 ABI §3.2.3.
            return makeMemory();
        }

        const uint64_t c0Bytes = std::min<uint64_t>(8ULL, lay.size);
        llvm::Type *t0 = sysVEightbyteToLlvmType(ctx, eb[0], c0Bytes);

        if (lay.size <= 8ULL) {
            const uint32_t needInt = (eb[0].cls == SysVClass::Integer) ? 1U : 0U;
            const uint32_t needSse = (eb[0].cls == SysVClass::Sse) ? 1U : 0U;
            // Per Clang X86_64ABIInfo: a single INTEGER eightbyte passes coerced (iN) even when
            // GPRs are exhausted (occupies one 8-byte stack slot); SSE eightbytes demote to byval.
            if (!isReturn && needSse > regs.freeFp) {
                return makeMemory();
            }
            if (!isReturn) {
                regs.freeInt = (needInt <= regs.freeInt) ? (regs.freeInt - needInt) : 0U;
                regs.freeFp -= needSse;
            }
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(t0);
            info.coercedOffsets.push_back(0);
            return info;
        }

        const uint64_t c1Bytes = lay.size - 8ULL;
        llvm::Type *t1 = sysVEightbyteToLlvmType(ctx, eb[1], c1Bytes);

        // If t0 is narrower than 8B and t1 has alignment < 8 (e.g. `float` or `i32`),
        // widen t0 to 8B so `{ t0, t1 }` aligns element 1 at byte offset 8.
        if (dl.getTypeAllocSize(t0).getFixedValue() < 8ULL &&
            dl.getABITypeAlign(t1).value() < 8ULL) {
            t0 = (eb[0].cls == SysVClass::Sse) ? static_cast<llvm::Type *>(llvm::Type::getDoubleTy(ctx))
                                               : static_cast<llvm::Type *>(llvm::Type::getInt64Ty(ctx));
        }

        const uint32_t needInt = ((eb[0].cls == SysVClass::Integer) ? 1U : 0U) +
                                 ((eb[1].cls == SysVClass::Integer) ? 1U : 0U);
        const uint32_t needSse = ((eb[0].cls == SysVClass::Sse) ? 1U : 0U) +
                                 ((eb[1].cls == SysVClass::Sse) ? 1U : 0U);
        if (!isReturn && (needInt > regs.freeInt || needSse > regs.freeFp)) {
            return makeMemory();
        }
        if (!isReturn) {
            regs.freeInt -= needInt;
            regs.freeFp -= needSse;
        }

        info.kind = CAbiPassKind::Coerce;
        info.coercedTypes = {t0, t1};
        info.coercedOffsets = {0, 8};
        info.isStructCoerce = isReturn;
        return info;
    }

    case ResolvedAbiKind::AArch64: {
        TypeId hfaBase = TypeRegistry::kError;
        uint32_t hfaCount = 0;
        if (detectHfa(types, tid, dl, ctx, hfaBase, hfaCount)) {
            llvm::Type *elTy = (hfaBase == TypeRegistry::kF32) ? llvm::Type::getFloatTy(ctx)
                                                               : llvm::Type::getDoubleTy(ctx);
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(llvm::ArrayType::get(elTy, hfaCount));
            info.coercedOffsets.push_back(0);
            if (!isReturn && !triple.isOSDarwin() && !triple.isOSWindows()) {
                info.alignStack = 8;
            }
            return info;
        }
        if (lay.size <= 8ULL) {
            info.kind = CAbiPassKind::Coerce;
            if (isReturn) {
                info.coercedTypes.push_back(
                    llvm::IntegerType::get(ctx, static_cast<unsigned>(lay.size * 8ULL)));
            } else {
                info.coercedTypes.push_back(llvm::Type::getInt64Ty(ctx));
            }
            info.coercedOffsets.push_back(0);
            return info;
        }
        if (lay.size <= 16ULL) {
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx), 2));
            info.coercedOffsets.push_back(0);
            return info;
        }
        info.kind = isReturn ? CAbiPassKind::SRet : CAbiPassKind::Indirect;
        info.useByVal = false;
        return info;
    }

    case ResolvedAbiKind::RiscV64: {
        // 1. Hardware FP calling convention (LP64D): 1 float, 2 floats, or 1 int (<=8B) + 1 float.
        if (lay.size <= 16ULL) {
            std::vector<RvFlatField> flat;
            if (flattenRiscVFields(types, tid, dl, ctx, 0, flat) && !flat.empty()) {
                uint32_t needFp = 0;
                uint32_t needInt = 0;
                for (const auto &f : flat) {
                    if (f.isFloat) ++needFp;
                    else ++needInt;
                }
                const bool eligibleFp = (needFp >= 1) && (flat.size() <= 2);
                const bool regsOk = isReturn || (needFp <= regs.freeFp && needInt <= regs.freeInt);
                if (eligibleFp && regsOk) {
                    if (!isReturn) {
                        regs.freeFp -= needFp;
                        regs.freeInt -= needInt;
                    }
                    info.kind = CAbiPassKind::Coerce;
                    for (const auto &f : flat) {
                        info.coercedTypes.push_back(toLlvmType(f.type));
                        info.coercedOffsets.push_back(f.offset);
                    }
                    info.isStructCoerce = isReturn && (flat.size() == 2);
                    if (info.isStructCoerce) {
                        const uint64_t t0Sz =
                            dl.getTypeAllocSize(info.coercedTypes[0]).getFixedValue();
                        const uint64_t t1Al = dl.getABITypeAlign(info.coercedTypes[1]).value();
                        if (info.coercedOffsets[1] != alignUp(t0Sz, t1Al)) {
                            info.isPackedStructCoerce = true;
                        }
                    }
                    return info;
                }
            }
        }

        // 2. Integer convention fallback on RV64.
        if (lay.size <= 8ULL) {
            if (!isReturn && regs.freeInt > 0) --regs.freeInt;
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(
                llvm::IntegerType::get(ctx, static_cast<unsigned>(lay.size * 8ULL)));
            info.coercedOffsets.push_back(0);
            return info;
        }
        if (lay.size <= 16ULL) {
            if (!isReturn) {
                regs.freeInt = (regs.freeInt >= 2) ? (regs.freeInt - 2) : 0;
            }
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx), 2));
            info.coercedOffsets.push_back(0);
            return info;
        }
        if (!isReturn && regs.freeInt > 0) --regs.freeInt;
        info.kind = isReturn ? CAbiPassKind::SRet : CAbiPassKind::Indirect;
        info.useByVal = false;
        return info;
    }

    case ResolvedAbiKind::X86_32: {
        if (isReturn) {
            if (triple.isOSWindows()) {
                // On MinGW (Windows GNU), single-float/double non-union struct returns in x87 ST(0).
                if (!triple.isWindowsMSVCEnvironment()) {
                    if (auto single = unwrapSinglePrimitiveField(types, tid)) {
                        if (*single == TypeRegistry::kF32 || *single == TypeRegistry::kF64) {
                            info.kind = CAbiPassKind::Coerce;
                            info.coercedTypes.push_back(toLlvmType(*single));
                            info.coercedOffsets.push_back(0);
                            return info;
                        }
                    }
                }
                if (isPowerOfTwoLe8(lay.size)) {
                    info.kind = CAbiPassKind::Coerce;
                    info.coercedTypes.push_back(
                        llvm::IntegerType::get(ctx, static_cast<unsigned>(lay.size * 8ULL)));
                    info.coercedOffsets.push_back(0);
                    return info;
                }
            }
            info.kind = CAbiPassKind::SRet;
            return info;
        }

        // x86-32 parameters: C aggregates (including align-8 structs on MSVC/MinGW/Linux)
        // pass on the stack by value with 4-byte slot alignment.
        info.kind = CAbiPassKind::Indirect;
        info.useByVal = true;
        info.byValAlign = 4;

        // Under GCC/MinGW fastcall (non-MSVC), stack-passed aggregates still consume
        // ceil(size / 4) ECX/EDX register slots. If ECX is consumed while EDX remains free,
        // emit a dummy `i32 inreg` pad argument so the next eligible scalar lands in EDX.
        if (cc == CallingConv::FastCall && !triple.isWindowsMSVCEnvironment() &&
            regs.fastCallInRegLeft > 0) {
            const uint64_t slots = (lay.size + 3ULL) / 4ULL;
            if (regs.fastCallInRegLeft == 2 && slots == 1) {
                info.padInRegBefore = true;
                regs.fastCallInRegLeft = 1;
            } else {
                regs.fastCallInRegLeft = (slots >= regs.fastCallInRegLeft)
                                             ? 0U
                                             : (regs.fastCallInRegLeft - static_cast<uint32_t>(slots));
            }
        }
        return info;
    }

    case ResolvedAbiKind::Arm32Hf: {
        TypeId hfaBase = TypeRegistry::kError;
        uint32_t hfaCount = 0;
        if (detectHfa(types, tid, dl, ctx, hfaBase, hfaCount)) {
            llvm::Type *elTy = (hfaBase == TypeRegistry::kF32) ? llvm::Type::getFloatTy(ctx)
                                                               : llvm::Type::getDoubleTy(ctx);
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(llvm::ArrayType::get(elTy, hfaCount));
            info.coercedOffsets.push_back(0);
            return info;
        }
        if (isReturn) {
            if (lay.size <= 4ULL) {
                const uint64_t bits = (lay.size == 1ULL) ? 8ULL : (lay.size == 2ULL ? 16ULL : 32ULL);
                info.kind = CAbiPassKind::Coerce;
                info.coercedTypes.push_back(llvm::IntegerType::get(ctx, static_cast<unsigned>(bits)));
                info.coercedOffsets.push_back(0);
                return info;
            }
            info.kind = CAbiPassKind::SRet;
            return info;
        }
        info.kind = CAbiPassKind::Coerce;
        if (lay.align >= 8ULL) {
            const uint64_t words = (lay.size + 7ULL) / 8ULL;
            info.coercedTypes.push_back(llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx), words));
        } else {
            const uint64_t words = (lay.size + 3ULL) / 4ULL;
            info.coercedTypes.push_back(llvm::ArrayType::get(llvm::Type::getInt32Ty(ctx), words));
        }
        info.coercedOffsets.push_back(0);
        return info;
    }

    case ResolvedAbiKind::Wasm32: {
        if (auto single = unwrapSinglePrimitiveField(types, tid)) {
            info.kind = CAbiPassKind::Coerce;
            info.coercedTypes.push_back(toLlvmType(*single));
            info.coercedOffsets.push_back(0);
            return info;
        }
        info.kind = isReturn ? CAbiPassKind::SRet : CAbiPassKind::Indirect;
        info.useByVal = !isReturn;
        info.byValAlign = lay.align;
        return info;
    }

    case ResolvedAbiKind::Unsupported:
        break;
    }

    info.kind = CAbiPassKind::Ignore;
    return info;
}

} // namespace

TypeLayout computeTypeLayout(const TypeRegistry &types, TypeId tid, const llvm::DataLayout &dl,
                             llvm::LLVMContext &ctx) {
    std::unordered_set<RecordId> visitingRecs;
    std::unordered_set<ChoiceId> visitingChoices;
    return computeTypeLayoutImpl(types, tid, dl, ctx, visitingRecs, visitingChoices);
}

uint64_t computeRecordFieldOffset(const TypeRegistry &types, RecordId rid, uint32_t fieldIdx,
                                  const llvm::DataLayout &dl, llvm::LLVMContext &ctx) {
    const RecordDef &rec = types.getRecord(rid);
    if (rec.isUnion || rec.isOpaque || fieldIdx >= rec.fields.size()) {
        return 0;
    }
    uint64_t offset = 0;
    for (uint32_t i = 0; i < fieldIdx; ++i) {
        if (!rec.isExtern && types.isZeroSized(rec.fields[i].type)) continue;
        const TypeLayout fl = computeTypeLayout(types, rec.fields[i].type, dl, ctx);
        const uint64_t fAlign = rec.isPacked ? 1ULL : fl.align;
        offset = alignUp(offset, fAlign);
        offset += fl.size;
    }
    if (!rec.isExtern && types.isZeroSized(rec.fields[fieldIdx].type)) {
        return offset;
    }
    const TypeLayout targetFl = computeTypeLayout(types, rec.fields[fieldIdx].type, dl, ctx);
    return alignUp(offset, rec.isPacked ? 1ULL : targetFl.align);
}

bool isSupportedCAbiTarget(const llvm::Triple &triple, CallingConv cc, std::string &outReason) {
    return resolveAbiKind(triple, cc, outReason) != ResolvedAbiKind::Unsupported;
}

std::optional<CAbiSignature>
classifyCAbiCall(const llvm::Triple &triple, CallingConv cc, const llvm::DataLayout &dl,
                 llvm::LLVMContext &ctx, const TypeRegistry &types,
                 const std::vector<TypeId> &fixedParamTypes,
                 const std::vector<TypeId> &actualArgTypes, TypeId returnType, bool isVariadic,
                 const LlvmTypeResolver &toLlvmType, std::string &outError) {
    const ResolvedAbiKind abi = resolveAbiKind(triple, cc, outError);
    if (abi == ResolvedAbiKind::Unsupported) {
        return std::nullopt;
    }

    CAbiSignature sig;
    sig.isVariadic = isVariadic;
    sig.fixedParamCount = fixedParamTypes.size();
    sig.llvmCallingConv = resolveLlvmCallingConv(triple, cc);

    AbiRegState regs;
    if (abi == ResolvedAbiKind::SysV64) {
        regs.freeInt = 6;
        regs.freeFp = 8;
    } else if (abi == ResolvedAbiKind::RiscV64) {
        regs.freeInt = 8;
        regs.freeFp = 8;
    } else if (abi == ResolvedAbiKind::X86_32 && cc == CallingConv::FastCall && !isVariadic) {
        regs.fastCallInRegLeft = 2;
    }

    // Classify return type.
    if (types.isZeroSized(returnType)) {
        sig.ret.kind = CAbiPassKind::Ignore;
    } else if (types.isRecord(returnType)) {
        AbiRegState retDummyRegs;
        sig.ret = classifyAggregateForAbi(abi, triple, cc, dl, ctx, types, returnType,
                                          toLlvmType(returnType), /*isReturn=*/true, toLlvmType,
                                          retDummyRegs);
    } else {
        sig.ret.kind = CAbiPassKind::Direct;
        sig.ret.scalarExt = classifyScalarExt(abi, triple, returnType);
        llvm::Type *ty = toLlvmType(returnType);
        sig.ret.originalLlvmType = ty;
        sig.ret.coercedTypes.push_back(ty);
        sig.ret.coercedOffsets.push_back(0);
        const TypeLayout lay = computeTypeLayout(types, returnType, dl, ctx);
        sig.ret.size = lay.size;
        sig.ret.align = lay.align;
    }

    std::vector<llvm::Type *> fixedLlvmParams;
    if (sig.ret.kind == CAbiPassKind::SRet) {
        fixedLlvmParams.push_back(llvm::PointerType::getUnqual(ctx));
        if (regs.freeInt > 0) --regs.freeInt;
    }

    sig.params.reserve(actualArgTypes.size());
    for (size_t i = 0; i < actualArgTypes.size(); ++i) {
        const TypeId pTy = actualArgTypes[i];
        const bool isFixed = (i < fixedParamTypes.size());
        CAbiArgInfo pInfo;

        if (types.isZeroSized(pTy)) {
            pInfo.kind = CAbiPassKind::Ignore;
        } else if (types.isRecord(pTy)) {
            // Variadic aggregates on RISC-V 64 always use the integer calling convention
            // (never hardware FP registers per RV64 psABI).
            AbiRegState *regStatePtr = &regs;
            AbiRegState noFpRegs = regs;
            if (!isFixed && abi == ResolvedAbiKind::RiscV64) {
                noFpRegs.freeFp = 0;
                regStatePtr = &noFpRegs;
            }
            pInfo = classifyAggregateForAbi(abi, triple, cc, dl, ctx, types, pTy, toLlvmType(pTy),
                                            /*isReturn=*/false, toLlvmType, *regStatePtr);
            if (!isFixed && abi == ResolvedAbiKind::RiscV64) {
                regs.freeInt = noFpRegs.freeInt;
            }
            if (isFixed) {
                if (pInfo.padInRegBefore) {
                    fixedLlvmParams.push_back(llvm::Type::getInt32Ty(ctx));
                }
                if (pInfo.kind == CAbiPassKind::Coerce) {
                    for (llvm::Type *ct : pInfo.coercedTypes) {
                        fixedLlvmParams.push_back(ct);
                    }
                } else if (pInfo.kind == CAbiPassKind::Indirect) {
                    fixedLlvmParams.push_back(llvm::PointerType::getUnqual(ctx));
                }
            }
        } else {
            pInfo.kind = CAbiPassKind::Direct;
            pInfo.scalarExt = classifyScalarExt(abi, triple, pTy);
            llvm::Type *ty = toLlvmType(pTy);
            pInfo.originalLlvmType = ty;
            pInfo.coercedTypes.push_back(ty);
            pInfo.coercedOffsets.push_back(0);
            const TypeLayout lay = computeTypeLayout(types, pTy, dl, ctx);
            pInfo.size = lay.size;
            pInfo.align = lay.align;

            if (types.isConcreteFloat(pTy)) {
                if (!isFixed && abi == ResolvedAbiKind::RiscV64) {
                    if (regs.freeInt > 0) --regs.freeInt;
                } else if (regs.freeFp > 0) {
                    --regs.freeFp;
                }
            } else {
                if (regs.freeInt > 0) --regs.freeInt;
                if (abi == ResolvedAbiKind::X86_32 && cc == CallingConv::FastCall &&
                    regs.fastCallInRegLeft > 0 && lay.size <= 4ULL) {
                    pInfo.inReg = true;
                    --regs.fastCallInRegLeft;
                }
            }

            if (isFixed) {
                fixedLlvmParams.push_back(ty);
            }
        }

        sig.params.push_back(std::move(pInfo));
    }

    llvm::Type *llvmRetTy = llvm::Type::getVoidTy(ctx);
    if (sig.ret.kind == CAbiPassKind::Direct) {
        llvmRetTy = sig.ret.coercedTypes[0];
    } else if (sig.ret.kind == CAbiPassKind::Coerce) {
        if (sig.ret.isStructCoerce) {
            llvmRetTy =
                llvm::StructType::get(ctx, sig.ret.coercedTypes, sig.ret.isPackedStructCoerce);
        } else {
            llvmRetTy = sig.ret.coercedTypes[0];
        }
    }

    sig.llvmFnType = llvm::FunctionType::get(llvmRetTy, fixedLlvmParams, isVariadic);
    return sig;
}

std::optional<CAbiSignature>
classifyCAbiFunction(const llvm::Triple &triple, CallingConv cc, const llvm::DataLayout &dl,
                     llvm::LLVMContext &ctx, const TypeRegistry &types,
                     const std::vector<TypeId> &paramTypes, TypeId returnType, bool isVariadic,
                     const LlvmTypeResolver &toLlvmType, std::string &outError) {
    return classifyCAbiCall(triple, cc, dl, ctx, types, paramTypes, paramTypes, returnType,
                            isVariadic, toLlvmType, outError);
}

} // namespace stag
