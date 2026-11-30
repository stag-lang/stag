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

#include <cstdint>
#include <limits>
#include <string>
#include <vector>

namespace stag {

enum class ConstKind : uint8_t {
    Error = 0,
    Unit,
    Bool,
    Int,
    Float,
    Str,
    NullPtr,
    FnPtr,
    Array,
    Record,
    Tuple,
    Choice,
};

struct ConstValue {
    ConstKind kind = ConstKind::Error;
    TypeId type = TypeRegistry::kError;
    uint64_t intBits = 0;
    double floatVal = 0.0;
    bool boolVal = false;
    std::string strVal;
    uint32_t fnId = std::numeric_limits<uint32_t>::max();
    uint32_t activeIndex = 0; // Choice variant index, or active field index for extern union
    std::vector<ConstValue> elements;

    [[nodiscard]] bool isValid() const noexcept { return kind != ConstKind::Error; }

    static ConstValue makeUnit() {
        ConstValue v;
        v.kind = ConstKind::Unit;
        v.type = TypeRegistry::kUnit;
        return v;
    }
    static ConstValue makeBool(bool b) {
        ConstValue v;
        v.kind = ConstKind::Bool;
        v.type = TypeRegistry::kBool;
        v.boolVal = b;
        return v;
    }
    static ConstValue makeInt(TypeId ty, uint64_t bits) {
        ConstValue v;
        v.kind = ConstKind::Int;
        v.type = ty;
        v.intBits = bits;
        return v;
    }
    static ConstValue makeFloat(TypeId ty, double d) {
        ConstValue v;
        v.kind = ConstKind::Float;
        v.type = ty;
        v.floatVal = d;
        return v;
    }
    static ConstValue makeStr(std::string s) {
        ConstValue v;
        v.kind = ConstKind::Str;
        v.type = TypeRegistry::kStr;
        v.strVal = std::move(s);
        return v;
    }
    static ConstValue makeNull(TypeId ptrOrFnTy) {
        ConstValue v;
        v.kind = ConstKind::NullPtr;
        v.type = ptrOrFnTy;
        return v;
    }
    static ConstValue makeFnPtr(TypeId fnPtrTy, uint32_t id) {
        ConstValue v;
        v.kind = ConstKind::FnPtr;
        v.type = fnPtrTy;
        v.fnId = id;
        return v;
    }
    static ConstValue makeArray(TypeId arrTy, std::vector<ConstValue> elems) {
        ConstValue v;
        v.kind = ConstKind::Array;
        v.type = arrTy;
        v.elements = std::move(elems);
        return v;
    }
    static ConstValue makeRecord(TypeId recTy, std::vector<ConstValue> fields,
                                 uint32_t unionActiveField = 0) {
        ConstValue v;
        v.kind = ConstKind::Record;
        v.type = recTy;
        v.activeIndex = unionActiveField;
        v.elements = std::move(fields);
        return v;
    }
    static ConstValue makeTuple(TypeId tupTy, std::vector<ConstValue> elems) {
        ConstValue v;
        v.kind = ConstKind::Tuple;
        v.type = tupTy;
        v.elements = std::move(elems);
        return v;
    }
    static ConstValue makeChoice(TypeId chTy, uint32_t variantIdx,
                                 std::vector<ConstValue> payload = {}) {
        ConstValue v;
        v.kind = ConstKind::Choice;
        v.type = chTy;
        v.activeIndex = variantIdx;
        v.elements = std::move(payload);
        return v;
    }
};

} // namespace stag
