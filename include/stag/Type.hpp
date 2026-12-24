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

#include "stag/SourceManager.hpp"

#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace stag {

using TypeId = uint32_t;
using RecordId = uint32_t;
using ChoiceId = uint32_t;

inline constexpr RecordId kInvalidRecordId = std::numeric_limits<uint32_t>::max();
inline constexpr ChoiceId kInvalidChoiceId = std::numeric_limits<uint32_t>::max();
inline constexpr uint64_t kMaxArrayLength = 1048576ULL;

enum class TypeKind : uint8_t {
    Error = 0,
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
    Bool,
    Unit,
    Never,
    Str,
    Pointer,
    Array,
    Vector,
    Slice,
    Record,
    Choice,
    Tuple,
    FnPtr,
    Zone,
};

enum class CallingConv : uint8_t {
    Stag = 0,  // Native Stag calling convention
    C,        // Default C ABI for the active target triple
    Win64,    // Windows x64 ABI (x86_64)
    SysV64,   // System V AMD64 ABI (x86_64)
    StdCall,  // x86-32 stdcall
    FastCall, // x86-32 fastcall
};

[[nodiscard]] std::string_view callingConvName(CallingConv cc) noexcept;

struct FnPtrTypeInfo {
    std::vector<TypeId> params;
    TypeId returnType = 12; // TypeRegistry::kUnit
    bool isExtern = false;
    bool isVariadic = false;
    CallingConv callingConv = CallingConv::Stag;
};

struct PointerTypeInfo {
    TypeId pointee = 0;
    bool isMutable = false; // false = ^T, true = *mut T
};

struct ArrayTypeInfo {
    TypeId element = 0;
    uint64_t length = 0;
};

struct VectorTypeInfo {
    TypeId element = 0;
    uint32_t lanes = 0;
};

struct SliceTypeInfo {
    TypeId element = 0;
    bool isMutable = false; // false = []T, true = []mut T
};

struct TupleTypeInfo {
    std::vector<TypeId> elements;
};

struct RecordFieldInfo {
    std::string name;
    TypeId type = 0;
    Span span;
    uint64_t cByteOffset = 0;     // Exact byte offset from libclang (valid when hasExplicitCLayout)
    uint64_t cTotalBitOffset = 0; // Exact bit offset from libclang (for C bitfields & layout)
    uint32_t bitWidth = 0;        // Non-zero for C bitfields (1..64)
    bool isBitfield = false;
    bool isConst = false;         // True for C `const` struct fields
};

struct RecordDef {
    RecordId id = kInvalidRecordId;
    std::string name;
    std::string irName;
    std::vector<RecordFieldInfo> fields;
    TypeId typeId = 0;
    Span span;
    bool isExtern = false;
    bool isOpaque = false;
    bool isUnion = false;
    bool isPacked = false;
    bool hasExplicitCLayout = false;
    uint64_t cSizeBytes = 0;
    uint64_t cAlignBytes = 1;
    bool isZeroSized = false;
    bool hasCycle = false;
    bool bodyResolved = false;
    bool isClosure = false;
    bool isRange = false;
    bool isRangeInclusive = false;
    bool isGenericInstantiation = false;
    uint32_t genericOriginMod = 0;
    std::string genericOriginName;
    std::vector<TypeId> genericTypeArgs;
};

enum class VariantKind : uint8_t {
    Unit,
    Tuple,  // Single payload: Variant(T)
    Record, // Named fields: Variant { f: T, ... }
};

struct ChoiceVariantInfo {
    std::string name;
    VariantKind kind = VariantKind::Unit;
    TypeId tuplePayloadType = 0; // Valid when kind == Tuple
    std::vector<RecordFieldInfo> fields; // Valid when kind == Record
    Span span;
    bool payloadZeroSized = true;
};

struct ChoiceDef {
    ChoiceId id = kInvalidChoiceId;
    std::string name;
    std::string irName;
    std::vector<ChoiceVariantInfo> variants;
    TypeId typeId = 0;
    Span span;
    bool isTagOnly = true; // True iff all variants have zero-sized/unit payloads
    bool hasCycle = false;
    bool bodyResolved = false;
    bool isGenericInstantiation = false;
    uint32_t genericOriginMod = 0;
    std::string genericOriginName;
    std::vector<TypeId> genericTypeArgs;
    bool isErrorUnion = false;
    std::vector<TypeId> errorUnionMembers;
};

struct TypeEntry {
    TypeKind kind = TypeKind::Error;
    PointerTypeInfo ptrInfo{};
    ArrayTypeInfo arrayInfo{};
    VectorTypeInfo vecInfo{};
    SliceTypeInfo sliceInfo{};
    TupleTypeInfo tupleInfo{};
    FnPtrTypeInfo fnPtrInfo{};
    RecordId recordId = kInvalidRecordId;
    ChoiceId choiceId = kInvalidChoiceId;
};

class TypeRegistry {
public:
    static constexpr TypeId kError = 0;
    static constexpr TypeId kI8 = 1;
    static constexpr TypeId kI16 = 2;
    static constexpr TypeId kI32 = 3;
    static constexpr TypeId kI64 = 4;
    static constexpr TypeId kU8 = 5;
    static constexpr TypeId kU16 = 6;
    static constexpr TypeId kU32 = 7;
    static constexpr TypeId kU64 = 8;
    static constexpr TypeId kF32 = 9;
    static constexpr TypeId kF64 = 10;
    static constexpr TypeId kBool = 11;
    static constexpr TypeId kUnit = 12;
    static constexpr TypeId kNever = 13;
    static constexpr TypeId kStr = 14;
    static constexpr TypeId kZone = 15;

    TypeRegistry();

    TypeId getPointer(TypeId pointee, bool isMutable);
    TypeId getArray(TypeId element, uint64_t length);
    TypeId getVector(TypeId element, uint32_t lanes);
    TypeId getSlice(TypeId element, bool isMutable);
    TypeId getTuple(std::vector<TypeId> elements);
    TypeId getFnPtr(std::vector<TypeId> params, TypeId returnType, bool isExtern, bool isVariadic,
                    CallingConv callingConv = CallingConv::Stag);
    TypeId getErrorUnion(std::vector<TypeId> members, Span span = {});
    RecordId registerRecord(std::string name, Span span, std::string irName = "",
                            bool isExtern = false, bool isOpaque = false, bool isUnion = false,
                            bool isPacked = false);
    void setRecordFields(RecordId id, std::vector<RecordFieldInfo> fields);
    ChoiceId registerChoice(std::string name, Span span, std::string irName = "");
    void setChoiceVariants(ChoiceId id, std::vector<ChoiceVariantInfo> variants);
    void computeAggregateLayoutFlags();

    [[nodiscard]] const TypeEntry &get(TypeId id) const noexcept;
    [[nodiscard]] const RecordDef &getRecord(RecordId id) const noexcept;
    [[nodiscard]] RecordDef &getRecordMut(RecordId id) noexcept;
    [[nodiscard]] const std::vector<RecordDef> &records() const noexcept { return records_; }
    [[nodiscard]] const ChoiceDef &getChoice(ChoiceId id) const noexcept;
    [[nodiscard]] ChoiceDef &getChoiceMut(ChoiceId id) noexcept;
    [[nodiscard]] const std::vector<ChoiceDef> &choices() const noexcept { return choices_; }

    [[nodiscard]] TypeKind kindOf(TypeId id) const noexcept { return get(id).kind; }
    [[nodiscard]] bool isError(TypeId id) const noexcept { return id == kError; }
    [[nodiscard]] bool isNever(TypeId id) const noexcept { return id == kNever; }
    [[nodiscard]] bool isUnit(TypeId id) const noexcept { return id == kUnit; }
    [[nodiscard]] bool isBool(TypeId id) const noexcept { return id == kBool; }
    [[nodiscard]] bool isStr(TypeId id) const noexcept { return id == kStr; }
    [[nodiscard]] bool isSignedInt(TypeId id) const noexcept {
        return id == kI8 || id == kI16 || id == kI32 || id == kI64;
    }
    [[nodiscard]] bool isUnsignedInt(TypeId id) const noexcept {
        return id == kU8 || id == kU16 || id == kU32 || id == kU64;
    }
    [[nodiscard]] bool isConcreteInt(TypeId id) const noexcept {
        return isSignedInt(id) || isUnsignedInt(id);
    }
    [[nodiscard]] bool isConcreteFloat(TypeId id) const noexcept {
        return id == kF32 || id == kF64;
    }
    [[nodiscard]] bool isNumeric(TypeId id) const noexcept {
        return isConcreteInt(id) || isConcreteFloat(id);
    }
    [[nodiscard]] bool isPointer(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Pointer;
    }
    [[nodiscard]] bool isArray(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Array;
    }
    [[nodiscard]] bool isVector(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Vector;
    }
    [[nodiscard]] bool isValidVectorElement(TypeId id) const noexcept {
        return isConcreteInt(id) || isConcreteFloat(id) || isBool(id);
    }
    [[nodiscard]] bool isSlice(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Slice;
    }
    [[nodiscard]] bool isRecord(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Record;
    }
    [[nodiscard]] bool isChoice(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Choice;
    }
    [[nodiscard]] bool isErrorUnion(TypeId id) const noexcept {
        const TypeEntry &e = get(id);
        return e.kind == TypeKind::Choice && e.choiceId < choices_.size() &&
               choices_[e.choiceId].isErrorUnion;
    }
    [[nodiscard]] std::optional<uint32_t> findErrorUnionMember(TypeId unionTy,
                                                               TypeId memberTy) const noexcept;
    [[nodiscard]] bool isTuple(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Tuple;
    }
    [[nodiscard]] bool isFnPtr(TypeId id) const noexcept {
        return get(id).kind == TypeKind::FnPtr;
    }
    [[nodiscard]] bool isZone(TypeId id) const noexcept {
        return get(id).kind == TypeKind::Zone;
    }
    [[nodiscard]] bool isOpaqueRecord(TypeId id) const noexcept {
        const TypeEntry &e = get(id);
        return e.kind == TypeKind::Record && e.recordId < records_.size() &&
               records_[e.recordId].isOpaque;
    }
    [[nodiscard]] bool isUnionRecord(TypeId id) const noexcept {
        const TypeEntry &e = get(id);
        return e.kind == TypeKind::Record && e.recordId < records_.size() &&
               records_[e.recordId].isUnion;
    }
    [[nodiscard]] bool isPackedRecord(TypeId id) const noexcept {
        const TypeEntry &e = get(id);
        return e.kind == TypeKind::Record && e.recordId < records_.size() &&
               records_[e.recordId].isPacked;
    }
    [[nodiscard]] bool isZeroSized(TypeId id) const noexcept;
    [[nodiscard]] uint32_t bitWidth(TypeId id) const noexcept;

    [[nodiscard]] std::string format(TypeId id) const;

    [[nodiscard]] bool fitsUnsignedRange(uint64_t magnitude, TypeId targetInt) const noexcept;
    [[nodiscard]] bool fitsSignedRange(uint64_t magnitude, bool isNegative,
                                       TypeId targetInt) const noexcept;

private:
    std::vector<TypeEntry> types_;
    std::vector<RecordDef> records_;
    std::vector<ChoiceDef> choices_;
    std::unordered_map<uint64_t, TypeId> ptrCache_;
    std::unordered_map<uint64_t, TypeId> sliceCache_;
    std::unordered_map<uint64_t, TypeId> arrayCache_;
    std::unordered_map<uint64_t, TypeId> vecCache_;
    std::map<std::vector<TypeId>, TypeId> errorUnionCache_;
};

} // namespace stag
