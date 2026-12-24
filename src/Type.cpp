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

#include "stag/Type.hpp"

#include <algorithm>
#include <limits>

namespace stag {

namespace {

uint64_t hashPair(uint64_t a, uint64_t b) noexcept {
    uint64_t x = a * 0x9E3779B97F4A7C15ULL ^ (b + 0xBF58476D1CE4E5B9ULL);
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

} // namespace

TypeRegistry::TypeRegistry() {
    types_.resize(16);
    types_[kError].kind = TypeKind::Error;
    types_[kI8].kind = TypeKind::I8;
    types_[kI16].kind = TypeKind::I16;
    types_[kI32].kind = TypeKind::I32;
    types_[kI64].kind = TypeKind::I64;
    types_[kU8].kind = TypeKind::U8;
    types_[kU16].kind = TypeKind::U16;
    types_[kU32].kind = TypeKind::U32;
    types_[kU64].kind = TypeKind::U64;
    types_[kF32].kind = TypeKind::F32;
    types_[kF64].kind = TypeKind::F64;
    types_[kBool].kind = TypeKind::Bool;
    types_[kUnit].kind = TypeKind::Unit;
    types_[kNever].kind = TypeKind::Never;
    types_[kStr].kind = TypeKind::Str;
    types_[kZone].kind = TypeKind::Zone;
}

TypeId TypeRegistry::getPointer(TypeId pointee, bool isMutable) {
    const uint64_t key = (static_cast<uint64_t>(pointee) << 1) | (isMutable ? 1ULL : 0ULL);
    if (auto it = ptrCache_.find(key); it != ptrCache_.end()) {
        return it->second;
    }
    const TypeId id = static_cast<TypeId>(types_.size());
    TypeEntry entry;
    entry.kind = TypeKind::Pointer;
    entry.ptrInfo = PointerTypeInfo{pointee, isMutable};
    types_.push_back(entry);
    ptrCache_.emplace(key, id);
    return id;
}

TypeId TypeRegistry::getSlice(TypeId element, bool isMutable) {
    const uint64_t key = (static_cast<uint64_t>(element) << 1) | (isMutable ? 1ULL : 0ULL);
    if (auto it = sliceCache_.find(key); it != sliceCache_.end()) {
        return it->second;
    }
    const TypeId id = static_cast<TypeId>(types_.size());
    TypeEntry entry;
    entry.kind = TypeKind::Slice;
    entry.sliceInfo = SliceTypeInfo{element, isMutable};
    types_.push_back(entry);
    sliceCache_.emplace(key, id);
    return id;
}

TypeId TypeRegistry::getArray(TypeId element, uint64_t length) {
    const uint64_t h = hashPair(element, length);
    if (auto it = arrayCache_.find(h); it != arrayCache_.end()) {
        const TypeEntry &existing = types_[it->second];
        if (existing.kind == TypeKind::Array && existing.arrayInfo.element == element &&
            existing.arrayInfo.length == length) {
            return it->second;
        }
    }
    for (TypeId i = 16; i < types_.size(); ++i) {
        if (types_[i].kind == TypeKind::Array && types_[i].arrayInfo.element == element &&
            types_[i].arrayInfo.length == length) {
            return i;
        }
    }
    const TypeId id = static_cast<TypeId>(types_.size());
    TypeEntry entry;
    entry.kind = TypeKind::Array;
    entry.arrayInfo = ArrayTypeInfo{element, length};
    types_.push_back(entry);
    arrayCache_.emplace(h, id);
    return id;
}

TypeId TypeRegistry::getVector(TypeId element, uint32_t lanes) {
    const uint64_t key = (static_cast<uint64_t>(element) << 32) | static_cast<uint64_t>(lanes);
    if (auto it = vecCache_.find(key); it != vecCache_.end()) {
        return it->second;
    }
    const TypeId id = static_cast<TypeId>(types_.size());
    TypeEntry entry;
    entry.kind = TypeKind::Vector;
    entry.vecInfo = VectorTypeInfo{element, lanes};
    types_.push_back(entry);
    vecCache_.emplace(key, id);
    return id;
}

TypeId TypeRegistry::getTuple(std::vector<TypeId> elements) {
    for (TypeId i = 16; i < types_.size(); ++i) {
        if (types_[i].kind == TypeKind::Tuple && types_[i].tupleInfo.elements == elements) {
            return i;
        }
    }
    const TypeId id = static_cast<TypeId>(types_.size());
    TypeEntry entry;
    entry.kind = TypeKind::Tuple;
    entry.tupleInfo = TupleTypeInfo{std::move(elements)};
    types_.push_back(std::move(entry));
    return id;
}

std::string_view callingConvName(CallingConv cc) noexcept {
    switch (cc) {
    case CallingConv::Stag: return "Stag";
    case CallingConv::C: return "C";
    case CallingConv::Win64: return "win64";
    case CallingConv::SysV64: return "sysv64";
    case CallingConv::StdCall: return "stdcall";
    case CallingConv::FastCall: return "fastcall";
    }
    return "C";
}

TypeId TypeRegistry::getFnPtr(std::vector<TypeId> params, TypeId returnType, bool isExtern,
                              bool isVariadic, CallingConv callingConv) {
    if (isExtern && callingConv == CallingConv::Stag) {
        callingConv = CallingConv::C;
    } else if (!isExtern) {
        callingConv = CallingConv::Stag;
    }
    for (TypeId i = 16; i < types_.size(); ++i) {
        if (types_[i].kind == TypeKind::FnPtr) {
            const auto &f = types_[i].fnPtrInfo;
            if (f.returnType == returnType && f.isExtern == isExtern &&
                f.isVariadic == isVariadic && f.callingConv == callingConv &&
                f.params == params) {
                return i;
            }
        }
    }
    const TypeId id = static_cast<TypeId>(types_.size());
    TypeEntry entry;
    entry.kind = TypeKind::FnPtr;
    entry.fnPtrInfo = FnPtrTypeInfo{std::move(params), returnType, isExtern, isVariadic, callingConv};
    types_.push_back(std::move(entry));
    return id;
}

TypeId TypeRegistry::getErrorUnion(std::vector<TypeId> members, Span span) {
    std::vector<TypeId> flat;
    flat.reserve(members.size());
    for (TypeId m : members) {
        if (m == kError) {
            return kError;
        }
        if (isErrorUnion(m)) {
            const auto &inner = getChoice(get(m).choiceId).errorUnionMembers;
            flat.insert(flat.end(), inner.begin(), inner.end());
        } else {
            flat.push_back(m);
        }
    }
    std::sort(flat.begin(), flat.end());
    flat.erase(std::unique(flat.begin(), flat.end()), flat.end());
    if (flat.empty()) {
        return kError;
    }
    if (flat.size() == 1) {
        return flat[0];
    }
    if (auto it = errorUnionCache_.find(flat); it != errorUnionCache_.end()) {
        return it->second;
    }

    std::string dispName;
    std::string irName = "__stag_eu";
    for (size_t i = 0; i < flat.size(); ++i) {
        if (i > 0) dispName += " | ";
        dispName += format(flat[i]);
        irName += "_" + std::to_string(flat[i]);
    }
    const ChoiceId cid = registerChoice(std::move(dispName), span, std::move(irName));
    std::vector<ChoiceVariantInfo> variants;
    variants.reserve(flat.size());
    for (size_t i = 0; i < flat.size(); ++i) {
        ChoiceVariantInfo vi;
        vi.name = format(flat[i]);
        vi.kind = VariantKind::Tuple;
        vi.tuplePayloadType = flat[i];
        vi.span = span;
        vi.payloadZeroSized = isZeroSized(flat[i]);
        variants.push_back(std::move(vi));
    }
    setChoiceVariants(cid, std::move(variants));
    ChoiceDef &def = choices_[cid];
    def.isErrorUnion = true;
    def.errorUnionMembers = flat;
    def.isTagOnly = true;
    for (const auto &v : def.variants) {
        if (!v.payloadZeroSized) {
            def.isTagOnly = false;
            break;
        }
    }
    const TypeId tid = def.typeId;
    errorUnionCache_.emplace(std::move(flat), tid);
    return tid;
}

std::optional<uint32_t> TypeRegistry::findErrorUnionMember(TypeId unionTy,
                                                           TypeId memberTy) const noexcept {
    if (!isErrorUnion(unionTy)) return std::nullopt;
    const auto &members = getChoice(get(unionTy).choiceId).errorUnionMembers;
    for (uint32_t i = 0; i < members.size(); ++i) {
        if (members[i] == memberTy) {
            return i;
        }
    }
    return std::nullopt;
}

RecordId TypeRegistry::registerRecord(std::string name, Span span, std::string irName,
                                      bool isExtern, bool isOpaque, bool isUnion, bool isPacked) {
    const RecordId rid = static_cast<RecordId>(records_.size());
    const TypeId tid = static_cast<TypeId>(types_.size());

    TypeEntry entry;
    entry.kind = TypeKind::Record;
    entry.recordId = rid;
    types_.push_back(entry);

    RecordDef def;
    def.id = rid;
    def.irName = irName.empty() ? name : std::move(irName);
    def.name = std::move(name);
    def.typeId = tid;
    def.span = span;
    def.isExtern = isExtern;
    def.isOpaque = isOpaque;
    def.isUnion = isUnion;
    def.isPacked = isPacked;
    records_.push_back(std::move(def));
    return rid;
}

void TypeRegistry::setRecordFields(RecordId id, std::vector<RecordFieldInfo> fields) {
    if (id < records_.size()) {
        records_[id].fields = std::move(fields);
        records_[id].bodyResolved = true;
    }
}

ChoiceId TypeRegistry::registerChoice(std::string name, Span span, std::string irName) {
    const ChoiceId cid = static_cast<ChoiceId>(choices_.size());
    const TypeId tid = static_cast<TypeId>(types_.size());

    TypeEntry entry;
    entry.kind = TypeKind::Choice;
    entry.choiceId = cid;
    types_.push_back(entry);

    ChoiceDef def;
    def.id = cid;
    def.irName = irName.empty() ? name : std::move(irName);
    def.name = std::move(name);
    def.typeId = tid;
    def.span = span;
    choices_.push_back(std::move(def));
    return cid;
}

void TypeRegistry::setChoiceVariants(ChoiceId id, std::vector<ChoiceVariantInfo> variants) {
    if (id < choices_.size()) {
        choices_[id].variants = std::move(variants);
        choices_[id].bodyResolved = true;
    }
}

void TypeRegistry::computeAggregateLayoutFlags() {
    for (auto &rec : records_) {
        rec.isZeroSized = !rec.isOpaque && !(rec.hasExplicitCLayout && rec.cSizeBytes > 0);
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (auto &rec : records_) {
            if (!rec.isZeroSized) {
                continue;
            }
            for (const auto &f : rec.fields) {
                if (!isZeroSized(f.type)) {
                    rec.isZeroSized = false;
                    changed = true;
                    break;
                }
            }
        }
    }

    // A `choice` with >= 1 variant is never zero-sized (always carries at least a tag).
    for (auto &ch : choices_) {
        ch.isTagOnly = true;
        for (auto &v : ch.variants) {
            if (v.kind == VariantKind::Unit) {
                v.payloadZeroSized = true;
            } else if (v.kind == VariantKind::Tuple) {
                v.payloadZeroSized = isZeroSized(v.tuplePayloadType);
            } else {
                v.payloadZeroSized = true;
                for (const auto &f : v.fields) {
                    if (!isZeroSized(f.type)) {
                        v.payloadZeroSized = false;
                        break;
                    }
                }
            }
            if (!v.payloadZeroSized) {
                ch.isTagOnly = false;
            }
        }
    }
}

const TypeEntry &TypeRegistry::get(TypeId id) const noexcept {
    if (id >= types_.size()) {
        return types_[kError];
    }
    return types_[id];
}

const RecordDef &TypeRegistry::getRecord(RecordId id) const noexcept {
    return records_[id];
}

RecordDef &TypeRegistry::getRecordMut(RecordId id) noexcept {
    return records_[id];
}

const ChoiceDef &TypeRegistry::getChoice(ChoiceId id) const noexcept {
    return choices_[id];
}

ChoiceDef &TypeRegistry::getChoiceMut(ChoiceId id) noexcept {
    return choices_[id];
}

bool TypeRegistry::isZeroSized(TypeId id) const noexcept {
    const TypeEntry &e = get(id);
    switch (e.kind) {
    case TypeKind::Unit:
    case TypeKind::Never:
        return true;
    case TypeKind::Array:
        return e.arrayInfo.length == 0 || isZeroSized(e.arrayInfo.element);
    case TypeKind::Record:
        return e.recordId < records_.size() && records_[e.recordId].isZeroSized;
    case TypeKind::Choice:
        return e.choiceId < choices_.size() && choices_[e.choiceId].variants.empty();
    case TypeKind::Tuple:
        for (TypeId el : e.tupleInfo.elements) {
            if (!isZeroSized(el)) return false;
        }
        return true;
    default:
        return false;
    }
}

uint32_t TypeRegistry::bitWidth(TypeId id) const noexcept {
    switch (id) {
    case kBool: return 1;
    case kI8:
    case kU8: return 8;
    case kI16:
    case kU16: return 16;
    case kI32:
    case kU32:
    case kF32: return 32;
    case kI64:
    case kU64:
    case kF64: return 64;
    default: return 0;
    }
}

std::string TypeRegistry::format(TypeId id) const {
    const TypeEntry &e = get(id);
    switch (e.kind) {
    case TypeKind::Error: return "<error>";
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
    case TypeKind::Unit: return "unit";
    case TypeKind::Never: return "never";
    case TypeKind::Str: return "str";
    case TypeKind::Pointer:
        return std::string(e.ptrInfo.isMutable ? "*mut " : "*") + format(e.ptrInfo.pointee);
    case TypeKind::Array:
        return "[" + std::to_string(e.arrayInfo.length) + "]" + format(e.arrayInfo.element);
    case TypeKind::Vector:
        return "vec[" + std::to_string(e.vecInfo.lanes) + "]" + format(e.vecInfo.element);
    case TypeKind::Slice:
        return std::string(e.sliceInfo.isMutable ? "[]mut " : "[]") + format(e.sliceInfo.element);
    case TypeKind::Record:
        if (e.recordId < records_.size()) {
            return records_[e.recordId].name;
        }
        return "<record>";
    case TypeKind::Choice:
        if (e.choiceId < choices_.size()) {
            return choices_[e.choiceId].name;
        }
        return "<choice>";
    case TypeKind::Tuple: {
        std::string s = "(";
        for (size_t i = 0; i < e.tupleInfo.elements.size(); ++i) {
            if (i > 0) s += ", ";
            s += format(e.tupleInfo.elements[i]);
        }
        s += ")";
        return s;
    }
    case TypeKind::FnPtr: {
        std::string s;
        if (e.fnPtrInfo.isExtern) {
            if (e.fnPtrInfo.callingConv == CallingConv::C ||
                e.fnPtrInfo.callingConv == CallingConv::Stag) {
                s = "extern func(";
            } else {
                s = "extern \"" + std::string(callingConvName(e.fnPtrInfo.callingConv)) + "\" func(";
            }
        } else {
            s = "func(";
        }
        for (size_t i = 0; i < e.fnPtrInfo.params.size(); ++i) {
            if (i > 0) s += ", ";
            s += format(e.fnPtrInfo.params[i]);
        }
        if (e.fnPtrInfo.isVariadic) {
            if (!e.fnPtrInfo.params.empty()) s += ", ";
            s += "...";
        }
        s += ")";
        if (e.fnPtrInfo.returnType != kUnit) {
            s += " -> " + format(e.fnPtrInfo.returnType);
        }
        return s;
    }
    case TypeKind::Zone: return "zone";
    }
    return "<unknown>";
}

bool TypeRegistry::fitsUnsignedRange(uint64_t magnitude, TypeId targetInt) const noexcept {
    switch (targetInt) {
    case kU8: return magnitude <= std::numeric_limits<uint8_t>::max();
    case kU16: return magnitude <= std::numeric_limits<uint16_t>::max();
    case kU32: return magnitude <= std::numeric_limits<uint32_t>::max();
    case kU64: return true;
    default: return false;
    }
}

bool TypeRegistry::fitsSignedRange(uint64_t magnitude, bool isNegative,
                                   TypeId targetInt) const noexcept {
    switch (targetInt) {
    case kI8: return isNegative ? (magnitude <= 128ULL) : (magnitude <= 127ULL);
    case kI16: return isNegative ? (magnitude <= 32768ULL) : (magnitude <= 32767ULL);
    case kI32: return isNegative ? (magnitude <= 2147483648ULL) : (magnitude <= 2147483647ULL);
    case kI64:
        return isNegative ? (magnitude <= 9223372036854775808ULL)
                          : (magnitude <= 9223372036854775807ULL);
    default:
        return false;
    }
}

} // namespace stag
