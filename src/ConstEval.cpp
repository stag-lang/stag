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

#include "stag/ConstEval.hpp"

#include <algorithm>
#include <bit>
#include <cfloat>
#include <cmath>
#include <cstring>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>

namespace stag {

namespace {

enum class FlowKind : uint8_t {
    Normal = 0,
    Return,
    Break,
    Continue,
    Error,
};

struct PlaceStep {
    bool isField = true; // true = record field, false = array element
    uint32_t index = 0;
};

struct LocalPtr {
    size_t frameIdx = 0;
    hir::LocalId localId = hir::kInvalidLocalId;
    std::vector<PlaceStep> steps;
    bool valid = false;
};

struct EvalVal {
    ConstValue cv;
    LocalPtr ptr;

    static EvalVal fromConst(ConstValue c) {
        EvalVal e;
        e.cv = std::move(c);
        return e;
    }
    static EvalVal fromLocalPtr(TypeId ptrTy, LocalPtr p) {
        EvalVal e;
        e.cv.kind = ConstKind::NullPtr;
        e.cv.type = ptrTy;
        e.ptr = std::move(p);
        e.ptr.valid = true;
        return e;
    }
};

struct FlowResult {
    FlowKind kind = FlowKind::Normal;
    EvalVal value;
    hir::LoopId targetLoop = hir::kInvalidLoopId;

    static FlowResult ok(EvalVal v) { return FlowResult{FlowKind::Normal, std::move(v), hir::kInvalidLoopId}; }
    static FlowResult err() { return FlowResult{FlowKind::Error, {}, hir::kInvalidLoopId}; }
};

uint64_t maskForBits(uint32_t bits) noexcept {
    if (bits >= 64) return ~0ULL;
    return (1ULL << bits) - 1ULL;
}

int64_t signExtend(uint64_t bits, uint32_t width) noexcept {
    const uint64_t masked = bits & maskForBits(width);
    if (width >= 64) return static_cast<int64_t>(masked);
    const uint64_t signBit = 1ULL << (width - 1U);
    if ((masked & signBit) != 0ULL) {
        return static_cast<int64_t>(masked | ~maskForBits(width));
    }
    return static_cast<int64_t>(masked);
}

bool fitsSignedWidth(int64_t val, uint32_t width) noexcept {
    if (width >= 64) return true;
    const int64_t minV = -(int64_t{1} << (width - 1U));
    const int64_t maxV = (int64_t{1} << (width - 1U)) - 1;
    return val >= minV && val <= maxV;
}

bool fitsF32FiniteRange(double v) noexcept {
    return std::isfinite(v) && std::fabs(v) <= static_cast<double>(FLT_MAX);
}

double roundToF32NoUb(double v) noexcept {
    if (std::isnan(v)) return std::numeric_limits<double>::quiet_NaN();
    if (!std::isfinite(v) || std::fabs(v) > static_cast<double>(FLT_MAX)) {
        return std::signbit(v) ? -std::numeric_limits<double>::infinity()
                               : std::numeric_limits<double>::infinity();
    }
    return static_cast<double>(static_cast<float>(v));
}

bool constValueEquals(const ConstValue &a, const ConstValue &b) noexcept {
    if (a.kind != b.kind || a.type != b.type) return false;
    switch (a.kind) {
    case ConstKind::Error:
    case ConstKind::Unit:
    case ConstKind::NullPtr:
        return true;
    case ConstKind::Bool:
        return a.boolVal == b.boolVal;
    case ConstKind::Int:
        return a.intBits == b.intBits;
    case ConstKind::Float: {
        uint64_t ba = 0, bb = 0;
        std::memcpy(&ba, &a.floatVal, sizeof(ba));
        std::memcpy(&bb, &b.floatVal, sizeof(bb));
        return ba == bb;
    }
    case ConstKind::Str:
        return a.strVal == b.strVal;
    case ConstKind::FnPtr:
        return a.fnId == b.fnId;
    case ConstKind::Array:
    case ConstKind::Tuple:
    case ConstKind::Record:
    case ConstKind::Choice:
        if (a.activeIndex != b.activeIndex || a.elements.size() != b.elements.size()) return false;
        for (size_t i = 0; i < a.elements.size(); ++i) {
            if (!constValueEquals(a.elements[i], b.elements[i])) return false;
        }
        return true;
    }
    return false;
}

uint64_t hashMix64(uint64_t h, uint64_t v) noexcept {
    h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    return h;
}

uint64_t hashConstValue(const ConstValue &v, uint32_t depth = 0) noexcept {
    uint64_t h = hashMix64(static_cast<uint64_t>(v.kind), static_cast<uint64_t>(v.type));
    if (depth > 32) return h;
    switch (v.kind) {
    case ConstKind::Bool:
        return hashMix64(h, v.boolVal ? 1ULL : 0ULL);
    case ConstKind::Int:
        return hashMix64(h, v.intBits);
    case ConstKind::Float: {
        uint64_t fb = 0;
        std::memcpy(&fb, &v.floatVal, sizeof(fb));
        return hashMix64(h, fb);
    }
    case ConstKind::Str:
        for (char ch : v.strVal) h = hashMix64(h, static_cast<uint64_t>(static_cast<unsigned char>(ch)));
        return h;
    case ConstKind::FnPtr:
        return hashMix64(h, v.fnId);
    case ConstKind::Array:
    case ConstKind::Tuple:
    case ConstKind::Record:
    case ConstKind::Choice:
        h = hashMix64(h, v.activeIndex);
        h = hashMix64(h, v.elements.size());
        for (const auto &e : v.elements) {
            h = hashMix64(h, hashConstValue(e, depth + 1));
        }
        return h;
    default:
        return h;
    }
}

uint64_t countConstCells(const ConstValue &v, uint32_t depth = 0) noexcept {
    if (depth > 32) return 1ULL;
    uint64_t c = 1ULL;
    if (v.kind == ConstKind::Str) {
        c += (v.strVal.size() / 8ULL);
    }
    for (const auto &e : v.elements) {
        c += countConstCells(e, depth + 1);
    }
    return c;
}

bool localPtrEquals(const LocalPtr &a, const LocalPtr &b) noexcept {
    if (a.valid != b.valid) return false;
    if (!a.valid) return true;
    if (a.frameIdx != b.frameIdx || a.localId != b.localId || a.steps.size() != b.steps.size()) {
        return false;
    }
    for (size_t i = 0; i < a.steps.size(); ++i) {
        if (a.steps[i].isField != b.steps[i].isField || a.steps[i].index != b.steps[i].index) {
            return false;
        }
    }
    return true;
}

uint64_t hashLocalPtr(const LocalPtr &p) noexcept {
    if (!p.valid) return 0ULL;
    uint64_t h = hashMix64(p.frameIdx, p.localId);
    for (const auto &s : p.steps) {
        h = hashMix64(h, (static_cast<uint64_t>(s.index) << 1) | (s.isField ? 1ULL : 0ULL));
    }
    return h;
}

class EvalSession {
public:
    EvalSession(const hir::Program &program, DiagnosticEngine &diags,
                const ConstEvaluator::EnsureFnBodyFn &ensureFnBody,
                const ConstEvalLimits &limits) noexcept
        : program_(program), diags_(diags), ensureFnBody_(ensureFnBody), limits_(limits) {}

    std::optional<ConstValue> runRoot(const hir::Expr &expr, Span rootSpan) {
        frames_.emplace_back(); // Synthetic root frame
        localPtrMap_.emplace_back();
        FlowResult res = evalExpr(expr);
        frames_.pop_back();
        localPtrMap_.pop_back();
        if (res.kind == FlowKind::Error) {
            return std::nullopt;
        }
        if (res.kind != FlowKind::Normal) {
            diags_.error("E2078", "unexpected control flow transfer in constant expression",
                         rootSpan);
            return std::nullopt;
        }
        if (res.value.ptr.valid) {
            diags_.error("E2078", "pointer to local variable cannot escape compile-time evaluation",
                         rootSpan);
            return std::nullopt;
        }
        return std::move(res.value.cv);
    }

private:
    struct Frame {
        const hir::Function *fn = nullptr;
        std::vector<ConstValue> locals;
        std::vector<std::vector<const hir::Expr *>> deferStack;
        std::vector<std::pair<hir::LoopId, size_t>> loopDeferDepths;
    };

    const TypeRegistry &types() const noexcept { return program_.types; }

    bool tick(Span span) {
        if (++steps_ > limits_.maxSteps) {
            diags_.error("E2079",
                         "compile-time evaluation exceeded maximum step limit (" +
                             std::to_string(limits_.maxSteps) +
                             "; possible infinite loop)",
                         span);
            return false;
        }
        return true;
    }

    bool chargeCells(uint64_t n, Span span) {
        if (n > limits_.maxCells || totalCells_ > limits_.maxCells - n) {
            diags_.error("E2079",
                         "compile-time evaluation exceeded maximum value-cell budget (" +
                             std::to_string(limits_.maxCells) + " cells)",
                         span);
            return false;
        }
        totalCells_ += n;
        return true;
    }

    struct LoopStateSnapshot {
        std::vector<std::vector<ConstValue>> frameLocals;
        std::vector<std::vector<LocalPtr>> framePtrs;

        bool operator==(const LoopStateSnapshot &o) const noexcept {
            if (frameLocals.size() != o.frameLocals.size() ||
                framePtrs.size() != o.framePtrs.size()) {
                return false;
            }
            for (size_t i = 0; i < frameLocals.size(); ++i) {
                if (frameLocals[i].size() != o.frameLocals[i].size()) return false;
                for (size_t j = 0; j < frameLocals[i].size(); ++j) {
                    if (!constValueEquals(frameLocals[i][j], o.frameLocals[i][j])) return false;
                }
            }
            for (size_t i = 0; i < framePtrs.size(); ++i) {
                if (framePtrs[i].size() != o.framePtrs[i].size()) return false;
                for (size_t j = 0; j < framePtrs[i].size(); ++j) {
                    if (!localPtrEquals(framePtrs[i][j], o.framePtrs[i][j])) return false;
                }
            }
            return true;
        }
    };

    uint64_t hashAllFrames() const noexcept {
        uint64_t h = hashMix64(0x517cc1b727220a95ULL, frames_.size());
        for (const auto &fr : frames_) {
            h = hashMix64(h, fr.locals.size());
            for (const auto &lv : fr.locals) {
                h = hashMix64(h, hashConstValue(lv));
            }
        }
        for (const auto &pm : localPtrMap_) {
            h = hashMix64(h, pm.size());
            for (const auto &lp : pm) {
                h = hashMix64(h, hashLocalPtr(lp));
            }
        }
        return h;
    }

    LoopStateSnapshot captureAllFrames() const {
        LoopStateSnapshot snap;
        snap.frameLocals.reserve(frames_.size());
        for (const auto &fr : frames_) {
            snap.frameLocals.push_back(fr.locals);
        }
        snap.framePtrs = localPtrMap_;
        return snap;
    }

    struct CallKey {
        hir::FnId fnId = hir::kInvalidFnId;
        std::vector<ConstValue> args;

        bool operator==(const CallKey &o) const noexcept {
            if (fnId != o.fnId || args.size() != o.args.size()) return false;
            for (size_t i = 0; i < args.size(); ++i) {
                if (!constValueEquals(args[i], o.args[i])) return false;
            }
            return true;
        }
    };

    struct CallKeyHash {
        size_t operator()(const CallKey &k) const noexcept {
            uint64_t h = hashMix64(0x9e3779b97f4a7c15ULL, k.fnId);
            h = hashMix64(h, k.args.size());
            for (const auto &a : k.args) {
                h = hashMix64(h, hashConstValue(a));
            }
            return static_cast<size_t>(h);
        }
    };

    ConstValue makeDefaultValue(TypeId tid) const {
        if (types().isUnit(tid) || types().isNever(tid)) return ConstValue::makeUnit();
        if (types().isBool(tid)) return ConstValue::makeBool(false);
        if (types().isConcreteInt(tid)) return ConstValue::makeInt(tid, 0);
        if (types().isConcreteFloat(tid)) return ConstValue::makeFloat(tid, 0.0);
        if (types().isStr(tid)) return ConstValue::makeStr("");
        if (types().isPointer(tid) || types().isFnPtr(tid)) return ConstValue::makeNull(tid);
        if (types().isArray(tid)) {
            const auto &ai = types().get(tid).arrayInfo;
            std::vector<ConstValue> elems(static_cast<size_t>(ai.length), makeDefaultValue(ai.element));
            return ConstValue::makeArray(tid, std::move(elems));
        }
        if (types().isRecord(tid)) {
            const RecordDef &rec = types().getRecord(types().get(tid).recordId);
            std::vector<ConstValue> fields;
            fields.reserve(rec.fields.size());
            for (const auto &f : rec.fields) {
                fields.push_back(makeDefaultValue(f.type));
            }
            return ConstValue::makeRecord(tid, std::move(fields), 0);
        }
        if (types().isTuple(tid)) {
            const auto &elTypes = types().get(tid).tupleInfo.elements;
            std::vector<ConstValue> elems;
            elems.reserve(elTypes.size());
            for (TypeId et : elTypes) {
                elems.push_back(makeDefaultValue(et));
            }
            return ConstValue::makeTuple(tid, std::move(elems));
        }
        if (types().isChoice(tid)) {
            return ConstValue::makeChoice(tid, 0, {});
        }
        return ConstValue::makeUnit();
    }

    ConstValue *resolveLocalPtr(const LocalPtr &p, Span span) {
        if (!p.valid || p.frameIdx >= frames_.size()) {
            diags_.error("E2078", "cannot dereference null or dangling pointer at compile time",
                         span);
            return nullptr;
        }
        auto &frame = frames_[p.frameIdx];
        if (p.localId >= frame.locals.size()) {
            diags_.error("E2078", "invalid local slot in compile-time pointer", span);
            return nullptr;
        }
        ConstValue *cur = &frame.locals[p.localId];
        for (const auto &step : p.steps) {
            if (step.isField) {
                if (cur->kind == ConstKind::Tuple) {
                    if (step.index >= cur->elements.size()) {
                        diags_.error("E2078", "tuple index out of bounds in compile-time evaluation",
                                     span);
                        return nullptr;
                    }
                    cur = &cur->elements[step.index];
                    continue;
                }
                if (cur->kind != ConstKind::Record) {
                    diags_.error("E2078", "invalid field access in compile-time evaluation", span);
                    return nullptr;
                }
                const RecordDef &rec = types().getRecord(types().get(cur->type).recordId);
                if (rec.isUnion) {
                    if (step.index != cur->activeIndex || step.index >= cur->elements.size()) {
                        diags_.error("E2078",
                                     "reading inactive field of 'extern union' is not allowed in "
                                     "compile-time evaluation",
                                     span);
                        return nullptr;
                    }
                }
                if (step.index >= cur->elements.size()) {
                    diags_.error("E2078", "field index out of bounds in compile-time evaluation",
                                 span);
                    return nullptr;
                }
                cur = &cur->elements[step.index];
            } else {
                if (cur->kind != ConstKind::Array || step.index >= cur->elements.size()) {
                    diags_.error("E2078",
                                 "array index " + std::to_string(step.index) +
                                     " out of bounds in compile-time evaluation",
                                 span);
                    return nullptr;
                }
                cur = &cur->elements[step.index];
            }
        }
        return cur;
    }

    bool resolvePlace(const hir::Expr &place, LocalPtr &outPtr) {
        if (const auto *lr = std::get_if<hir::LocalRef>(&place.node)) {
            outPtr.frameIdx = frames_.size() - 1;
            outPtr.localId = lr->local;
            outPtr.steps.clear();
            outPtr.valid = true;
            return true;
        }
        if (const auto *dr = std::get_if<hir::DerefExpr>(&place.node)) {
            FlowResult pv = evalExpr(*dr->operand);
            if (pv.kind != FlowKind::Normal) return false;
            if (!pv.value.ptr.valid) {
                diags_.error("E2078", "cannot dereference null pointer in compile-time evaluation",
                             place.span);
                return false;
            }
            outPtr = std::move(pv.value.ptr);
            return true;
        }
        if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&place.node)) {
            if (fa->autoDeref) {
                FlowResult pv = evalExpr(*fa->base);
                if (pv.kind != FlowKind::Normal) return false;
                if (!pv.value.ptr.valid) {
                    diags_.error("E2078",
                                 "cannot dereference null pointer in compile-time field access",
                                 place.span);
                    return false;
                }
                outPtr = std::move(pv.value.ptr);
            } else {
                if (!resolvePlace(*fa->base, outPtr)) return false;
            }
            outPtr.steps.push_back(PlaceStep{true, fa->fieldIndex});
            return true;
        }
        if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&place.node)) {
            if (ti->autoDeref) {
                FlowResult pv = evalExpr(*ti->base);
                if (pv.kind != FlowKind::Normal) return false;
                if (!pv.value.ptr.valid) {
                    diags_.error("E2078",
                                 "cannot dereference null pointer in compile-time tuple access",
                                 place.span);
                    return false;
                }
                outPtr = std::move(pv.value.ptr);
            } else {
                if (!resolvePlace(*ti->base, outPtr)) return false;
            }
            outPtr.steps.push_back(PlaceStep{true, ti->index});
            return true;
        }
        if (const auto *ix = std::get_if<hir::IndexExpr>(&place.node)) {
            if (!types().isArray(ix->containerType)) {
                diags_.error("E2078",
                             "indexing non-array slices is not supported as a mutable place at "
                             "compile time",
                             place.span);
                return false;
            }
            if (ix->autoDeref) {
                FlowResult pv = evalExpr(*ix->base);
                if (pv.kind != FlowKind::Normal) return false;
                if (!pv.value.ptr.valid) {
                    diags_.error("E2078", "cannot dereference null pointer at compile time",
                                 place.span);
                    return false;
                }
                outPtr = std::move(pv.value.ptr);
            } else {
                if (!resolvePlace(*ix->base, outPtr)) return false;
            }
            FlowResult iv = evalExpr(*ix->index);
            if (iv.kind != FlowKind::Normal) return false;
            const int64_t idx = signExtend(iv.value.cv.intBits, types().bitWidth(ix->index->type));
            const uint64_t arrLen = types().get(ix->containerType).arrayInfo.length;
            if (idx < 0 || static_cast<uint64_t>(idx) >= arrLen) {
                diags_.error("E2078",
                             "compile-time array index " + std::to_string(idx) +
                                 " out of bounds for length " + std::to_string(arrLen),
                             place.span);
                return false;
            }
            outPtr.steps.push_back(PlaceStep{false, static_cast<uint32_t>(idx)});
            return true;
        }
        diags_.error("E2078",
                     "cannot take address of or mutate this place in compile-time evaluation",
                     place.span);
        return false;
    }

    FlowResult runDefersDownTo(size_t targetDepth) {
        auto &ds = frames_.back().deferStack;
        std::vector<const hir::Expr *> toRun;
        for (size_t s = ds.size(); s > targetDepth; --s) {
            const auto &acts = ds[s - 1];
            for (auto it = acts.rbegin(); it != acts.rend(); ++it) {
                toRun.push_back(*it);
            }
        }
        for (const hir::Expr *act : toRun) {
            if (act != nullptr) {
                FlowResult r = evalExpr(*act);
                if (r.kind != FlowKind::Normal) {
                    return r;
                }
            }
        }
        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
    }

    FlowResult evalBinaryOp(ast::BinaryOp op, TypeId opTy, const EvalVal &lv, const EvalVal &rv,
                            Span span) {
        if (types().isUnit(opTy)) {
            if (op == ast::BinaryOp::Eq) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(true)));
            if (op == ast::BinaryOp::Ne) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(false)));
        }
        if (types().isBool(opTy)) {
            const bool a = lv.cv.boolVal;
            const bool b = rv.cv.boolVal;
            if (op == ast::BinaryOp::Eq) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a == b)));
            if (op == ast::BinaryOp::Ne) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a != b)));
        }
        if (types().isStr(opTy)) {
            if (op == ast::BinaryOp::Eq)
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lv.cv.strVal == rv.cv.strVal)));
            if (op == ast::BinaryOp::Ne)
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lv.cv.strVal != rv.cv.strVal)));
            if (op == ast::BinaryOp::Lt)
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lv.cv.strVal < rv.cv.strVal)));
            if (op == ast::BinaryOp::Le)
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lv.cv.strVal <= rv.cv.strVal)));
            if (op == ast::BinaryOp::Gt)
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lv.cv.strVal > rv.cv.strVal)));
            if (op == ast::BinaryOp::Ge)
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lv.cv.strVal >= rv.cv.strVal)));
        }
        if (types().isChoice(opTy) || types().isArray(opTy) || types().isTuple(opTy) ||
            types().isRecord(opTy)) {
            const bool eq = constValueEquals(lv.cv, rv.cv);
            if (op == ast::BinaryOp::Eq) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(eq)));
            if (op == ast::BinaryOp::Ne) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(!eq)));
        }
        if (types().isFnPtr(opTy)) {
            const bool eq = (lv.cv.kind == rv.cv.kind) &&
                            (lv.cv.kind == ConstKind::NullPtr || lv.cv.fnId == rv.cv.fnId);
            if (op == ast::BinaryOp::Eq) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(eq)));
            if (op == ast::BinaryOp::Ne) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(!eq)));
        }
        if (types().isPointer(opTy)) {
            const bool aNull = !lv.ptr.valid;
            const bool bNull = !rv.ptr.valid;
            bool eq = false;
            if (aNull && bNull) {
                eq = true;
            } else if (!aNull && !bNull) {
                eq = (lv.ptr.frameIdx == rv.ptr.frameIdx && lv.ptr.localId == rv.ptr.localId &&
                      lv.ptr.steps.size() == rv.ptr.steps.size());
                if (eq) {
                    for (size_t i = 0; i < lv.ptr.steps.size(); ++i) {
                        if (lv.ptr.steps[i].isField != rv.ptr.steps[i].isField ||
                            lv.ptr.steps[i].index != rv.ptr.steps[i].index) {
                            eq = false;
                            break;
                        }
                    }
                }
            }
            if (op == ast::BinaryOp::Eq) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(eq)));
            if (op == ast::BinaryOp::Ne) return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(!eq)));
        }
        if (types().isConcreteFloat(opTy)) {
            const double a = lv.cv.floatVal;
            const double b = rv.cv.floatVal;
            auto wrapF = [&](double r) {
                const double out = (opTy == TypeRegistry::kF32) ? roundToF32NoUb(r) : r;
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFloat(opTy, out)));
            };
            switch (op) {
            case ast::BinaryOp::Add: return wrapF(a + b);
            case ast::BinaryOp::Sub: return wrapF(a - b);
            case ast::BinaryOp::Mul: return wrapF(a * b);
            case ast::BinaryOp::Div: return wrapF(a / b);
            case ast::BinaryOp::Rem: return wrapF(std::fmod(a, b));
            case ast::BinaryOp::Eq: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a == b)));
            case ast::BinaryOp::Ne: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a != b)));
            case ast::BinaryOp::Lt: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a < b)));
            case ast::BinaryOp::Le: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a <= b)));
            case ast::BinaryOp::Gt: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a > b)));
            case ast::BinaryOp::Ge: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(a >= b)));
            default: break;
            }
        }
        if (types().isConcreteInt(opTy)) {
            const uint32_t bits = types().bitWidth(opTy);
            const uint64_t mask = maskForBits(bits);
            const bool isSigned = types().isSignedInt(opTy);
            const uint64_t lu = lv.cv.intBits & mask;
            const uint64_t ru = rv.cv.intBits & mask;
            const int64_t ls = signExtend(lu, bits);
            const int64_t rs = signExtend(ru, bits);

            auto retInt = [&](uint64_t raw) {
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(opTy, raw & mask)));
            };

            switch (op) {
            case ast::BinaryOp::Add:
                if (isSigned) {
                    int64_t r = 0;
                    if (__builtin_add_overflow(ls, rs, &r) || !fitsSignedWidth(r, bits)) {
                        diags_.error("E2076", "integer overflow in compile-time addition", span);
                        return FlowResult::err();
                    }
                    return retInt(static_cast<uint64_t>(r));
                } else {
                    uint64_t r = 0;
                    if (__builtin_add_overflow(lu, ru, &r) || (r & ~mask) != 0ULL) {
                        diags_.error("E2076", "unsigned integer overflow in compile-time addition",
                                     span);
                        return FlowResult::err();
                    }
                    return retInt(r);
                }
            case ast::BinaryOp::Sub:
                if (isSigned) {
                    int64_t r = 0;
                    if (__builtin_sub_overflow(ls, rs, &r) || !fitsSignedWidth(r, bits)) {
                        diags_.error("E2076", "integer overflow in compile-time subtraction", span);
                        return FlowResult::err();
                    }
                    return retInt(static_cast<uint64_t>(r));
                } else {
                    if (lu < ru) {
                        diags_.error("E2076",
                                     "unsigned integer underflow in compile-time subtraction",
                                     span);
                        return FlowResult::err();
                    }
                    return retInt(lu - ru);
                }
            case ast::BinaryOp::Mul:
                if (isSigned) {
                    int64_t r = 0;
                    if (__builtin_mul_overflow(ls, rs, &r) || !fitsSignedWidth(r, bits)) {
                        diags_.error("E2076", "integer overflow in compile-time multiplication",
                                     span);
                        return FlowResult::err();
                    }
                    return retInt(static_cast<uint64_t>(r));
                } else {
                    uint64_t r = 0;
                    if (__builtin_mul_overflow(lu, ru, &r) || (r & ~mask) != 0ULL) {
                        diags_.error("E2076",
                                     "unsigned integer overflow in compile-time multiplication",
                                     span);
                        return FlowResult::err();
                    }
                    return retInt(r);
                }
            case ast::BinaryOp::Div:
                if (ru == 0ULL) {
                    diags_.error("E2076", "division by zero in compile-time evaluation", span);
                    return FlowResult::err();
                }
                if (isSigned) {
                    const int64_t minV =
                        (bits == 64) ? std::numeric_limits<int64_t>::min() : -(int64_t{1} << (bits - 1U));
                    if (ls == minV && rs == -1) {
                        diags_.error("E2076", "signed division overflow in compile-time evaluation",
                                     span);
                        return FlowResult::err();
                    }
                    return retInt(static_cast<uint64_t>(ls / rs));
                }
                return retInt(lu / ru);
            case ast::BinaryOp::Rem:
                if (ru == 0ULL) {
                    diags_.error("E2076", "remainder by zero in compile-time evaluation", span);
                    return FlowResult::err();
                }
                if (isSigned) {
                    const int64_t minV =
                        (bits == 64) ? std::numeric_limits<int64_t>::min() : -(int64_t{1} << (bits - 1U));
                    if (ls == minV && rs == -1) {
                        diags_.error("E2076",
                                     "signed remainder overflow in compile-time evaluation", span);
                        return FlowResult::err();
                    }
                    return retInt(static_cast<uint64_t>(ls % rs));
                }
                return retInt(lu % ru);
            case ast::BinaryOp::BitAnd: return retInt(lu & ru);
            case ast::BinaryOp::BitOr: return retInt(lu | ru);
            case ast::BinaryOp::BitXor: return retInt(lu ^ ru);
            case ast::BinaryOp::Shl: {
                if ((isSigned && rs < 0) || ru >= bits) {
                    diags_.error("E2076", "shift amount out of range in compile-time evaluation",
                                 span);
                    return FlowResult::err();
                }
                return retInt(lu << ru);
            }
            case ast::BinaryOp::Shr: {
                if ((isSigned && rs < 0) || ru >= bits) {
                    diags_.error("E2076", "shift amount out of range in compile-time evaluation",
                                 span);
                    return FlowResult::err();
                }
                if (isSigned) {
                    return retInt(static_cast<uint64_t>(ls >> ru));
                }
                return retInt(lu >> ru);
            }
            case ast::BinaryOp::Eq: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lu == ru)));
            case ast::BinaryOp::Ne: return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(lu != ru)));
            case ast::BinaryOp::Lt:
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(isSigned ? (ls < rs) : (lu < ru))));
            case ast::BinaryOp::Le:
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(isSigned ? (ls <= rs) : (lu <= ru))));
            case ast::BinaryOp::Gt:
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(isSigned ? (ls > rs) : (lu > ru))));
            case ast::BinaryOp::Ge:
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(isSigned ? (ls >= rs) : (lu >= ru))));
            default: break;
            }
        }
        diags_.error("E2078", "unsupported binary operation in compile-time evaluation", span);
        return FlowResult::err();
    }

    FlowResult invokeConstFn(hir::FnId fnId, const std::vector<EvalVal> &args, Span callSpan) {
        if (fnId >= program_.functions.size()) {
            diags_.error("E2078", "invalid function call in compile-time evaluation", callSpan);
            return FlowResult::err();
        }
        if (frames_.size() >= limits_.maxCallDepth) {
            diags_.error("E2079",
                         "compile-time evaluation exceeded maximum call depth (" +
                             std::to_string(limits_.maxCallDepth) + ")",
                         callSpan);
            return FlowResult::err();
        }
        if (ensureFnBody_ && !ensureFnBody_(fnId)) {
            return FlowResult::err();
        }
        const hir::Function &fn = program_.functions[fnId];
        if (!fn.isConst || fn.isExtern || !fn.hasBody || !fn.body) {
            diags_.error("E2078",
                         "cannot call non-const function '" + fn.name +
                             "' in compile-time evaluation",
                         callSpan, {}, {"mark '" + fn.name + "' as 'const func' to allow compile-time calls"});
            return FlowResult::err();
        }

        // Pure value call (no pointer arguments): check exact recursion cycle & memoization cache!
        bool hasPtrArg = false;
        for (const auto &a : args) {
            if (a.ptr.valid) {
                hasPtrArg = true;
                break;
            }
        }
        std::optional<CallKey> pureKey;
        if (!hasPtrArg) {
            CallKey key;
            key.fnId = fnId;
            key.args.reserve(args.size());
            for (const auto &a : args) key.args.push_back(a.cv);

            // 1. Exact recursion cycle check (direct or mutual recursion with identical arguments).
            for (const auto &active : activeCalls_) {
                if (active == key) {
                    diags_.error("E2079",
                                 "compile-time call to 'const func " + fn.name +
                                     "' entered an infinite recursion cycle with identical arguments",
                                 callSpan);
                    return FlowResult::err();
                }
            }
            // 2. Memoization cache lookup (turns overlapping subproblems like fib(45) into O(N)).
            if (auto it = memoCache_.find(key); it != memoCache_.end()) {
                return FlowResult::ok(EvalVal::fromConst(it->second));
            }
            pureKey = std::move(key);
        }

        Frame frame;
        frame.fn = &fn;
        frame.locals.resize(fn.locals.size());
        size_t argCursor = 0;
        for (const auto &loc : fn.locals) {
            if (loc.isParam) {
                if (argCursor < args.size()) {
                    frame.locals[loc.id] = args[argCursor].cv;
                    ++argCursor;
                }
            } else {
                frame.locals[loc.id] = makeDefaultValue(loc.type);
            }
        }
        // Track pointer-typed params in a side map so `&self` / `&mut self` const fn methods work!
        std::vector<LocalPtr> paramPtrs(fn.locals.size());
        argCursor = 0;
        for (const auto &loc : fn.locals) {
            if (loc.isParam && argCursor < args.size()) {
                if (args[argCursor].ptr.valid) {
                    paramPtrs[loc.id] = args[argCursor].ptr;
                }
                ++argCursor;
            }
        }

        frames_.push_back(std::move(frame));
        localPtrMap_.push_back(std::move(paramPtrs));
        if (pureKey.has_value()) {
            activeCalls_.push_back(*pureKey);
        }

        FlowResult bodyRes = evalExpr(*fn.body);

        if (pureKey.has_value()) {
            activeCalls_.pop_back();
        }
        frames_.pop_back();
        localPtrMap_.pop_back();

        if (bodyRes.kind == FlowKind::Error) {
            return FlowResult::err();
        }
        if (bodyRes.kind == FlowKind::Return || bodyRes.kind == FlowKind::Normal) {
            if (pureKey.has_value() && !bodyRes.value.ptr.valid && bodyRes.value.cv.isValid() &&
                memoCache_.size() < limits_.maxMemoEntries) {
                memoCache_.emplace(std::move(*pureKey), bodyRes.value.cv);
            }
            return FlowResult::ok(std::move(bodyRes.value));
        }
        diags_.error("E2078", "unexpected break/continue escaped const func '" + fn.name + "'",
                     callSpan);
        return FlowResult::err();
    }

    FlowResult evalExpr(const hir::Expr &expr) {
        if (!tick(expr.span)) {
            return FlowResult::err();
        }
        if (evalDepth_ >= 256) {
            diags_.error("E2078", "maximum compile-time expression nesting depth exceeded",
                         expr.span);
            return FlowResult::err();
        }
        struct EvalDepthGuard {
            uint32_t &d;
            explicit EvalDepthGuard(uint32_t &r) : d(r) { ++d; }
            ~EvalDepthGuard() { --d; }
        } edg(evalDepth_);

        return std::visit(
            [&](const auto &node) -> FlowResult {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, hir::IntConst>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(expr.type, node.bits)));
                } else if constexpr (std::is_same_v<T, hir::FloatConst>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFloat(expr.type, node.value)));
                } else if constexpr (std::is_same_v<T, hir::BoolConst>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(node.value)));
                } else if constexpr (std::is_same_v<T, hir::UnitConst>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                } else if constexpr (std::is_same_v<T, hir::NullConst>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeNull(expr.type)));
                } else if constexpr (std::is_same_v<T, hir::StrConst>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeStr(node.value)));
                } else if constexpr (std::is_same_v<T, hir::FnRef>) {
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFnPtr(expr.type, node.fn)));
                } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                    if (node.global < program_.externGlobals.size()) {
                        const auto &g = program_.externGlobals[node.global];
                        if (!g.isExtern && !g.isMutable && g.init.has_value()) {
                            return FlowResult::ok(EvalVal::fromConst(*g.init));
                        }
                    }
                    diags_.error("E2078",
                                 "cannot read mutable or extern global variable in compile-time "
                                 "evaluation",
                                 expr.span);
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                    auto &f = frames_.back();
                    if (node.local >= f.locals.size()) {
                        diags_.error("E2078", "unbound local variable in compile-time evaluation",
                                     expr.span);
                        return FlowResult::err();
                    }
                    if (!localPtrMap_.empty() && node.local < localPtrMap_.back().size() &&
                        localPtrMap_.back()[node.local].valid) {
                        return FlowResult::ok(
                            EvalVal::fromLocalPtr(expr.type, localPtrMap_.back()[node.local]));
                    }
                    return FlowResult::ok(EvalVal::fromConst(f.locals[node.local]));
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                    FlowResult op = evalExpr(*node.operand);
                    if (op.kind != FlowKind::Normal) return op;
                    const TypeId ty = expr.type;
                    switch (node.op) {
                    case ast::UnaryOp::Pos: return op;
                    case ast::UnaryOp::Not:
                        return FlowResult::ok(
                            EvalVal::fromConst(ConstValue::makeBool(!op.value.cv.boolVal)));
                    case ast::UnaryOp::BitNot: {
                        const uint64_t mask = maskForBits(types().bitWidth(ty));
                        return FlowResult::ok(EvalVal::fromConst(
                            ConstValue::makeInt(ty, (~op.value.cv.intBits) & mask)));
                    }
                    case ast::UnaryOp::Neg:
                        if (types().isConcreteFloat(ty)) {
                            return FlowResult::ok(EvalVal::fromConst(
                                ConstValue::makeFloat(ty, -op.value.cv.floatVal)));
                        } else {
                            const uint32_t bits = types().bitWidth(ty);
                            const int64_t v = signExtend(op.value.cv.intBits, bits);
                            const int64_t minV = (bits == 64) ? std::numeric_limits<int64_t>::min()
                                                              : -(int64_t{1} << (bits - 1U));
                            if (v == minV) {
                                diags_.error("E2076",
                                             "signed integer overflow in compile-time negation",
                                             expr.span);
                                return FlowResult::err();
                            }
                            return FlowResult::ok(EvalVal::fromConst(
                                ConstValue::makeInt(ty, static_cast<uint64_t>(-v) & maskForBits(bits))));
                        }
                    }
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                    if (node.allowRvalueTemp &&
                        !std::holds_alternative<hir::LocalRef>(node.operand->node) &&
                        !std::holds_alternative<hir::FieldAccessExpr>(node.operand->node) &&
                        !std::holds_alternative<hir::IndexExpr>(node.operand->node) &&
                        !std::holds_alternative<hir::DerefExpr>(node.operand->node)) {
                        FlowResult r = evalExpr(*node.operand);
                        if (r.kind != FlowKind::Normal) return r;
                        auto &f = frames_.back();
                        const hir::LocalId tmpId = static_cast<hir::LocalId>(f.locals.size());
                        f.locals.push_back(std::move(r.value.cv));
                        if (!localPtrMap_.empty()) {
                            localPtrMap_.back().emplace_back();
                        }
                        LocalPtr lp{frames_.size() - 1, tmpId, {}, true};
                        return FlowResult::ok(EvalVal::fromLocalPtr(expr.type, std::move(lp)));
                    }
                    LocalPtr lp;
                    if (!resolvePlace(*node.operand, lp)) return FlowResult::err();
                    return FlowResult::ok(EvalVal::fromLocalPtr(expr.type, std::move(lp)));
                } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                    FlowResult pv = evalExpr(*node.operand);
                    if (pv.kind != FlowKind::Normal) return pv;
                    ConstValue *target = resolveLocalPtr(pv.value.ptr, expr.span);
                    if (!target) return FlowResult::err();
                    return FlowResult::ok(EvalVal::fromConst(*target));
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                    ConstValue baseVal;
                    if (node.autoDeref) {
                        FlowResult pv = evalExpr(*node.base);
                        if (pv.kind != FlowKind::Normal) return pv;
                        ConstValue *target = resolveLocalPtr(pv.value.ptr, expr.span);
                        if (!target) return FlowResult::err();
                        baseVal = *target;
                    } else {
                        FlowResult bv = evalExpr(*node.base);
                        if (bv.kind != FlowKind::Normal) return bv;
                        baseVal = std::move(bv.value.cv);
                    }
                    const RecordDef &rec = types().getRecord(node.recordId);
                    if (rec.isUnion && node.fieldIndex != baseVal.activeIndex) {
                        diags_.error("E2078",
                                     "reading inactive field of 'extern union' is not allowed at "
                                     "compile time",
                                     expr.span);
                        return FlowResult::err();
                    }
                    if (baseVal.kind != ConstKind::Record ||
                        node.fieldIndex >= baseVal.elements.size()) {
                        diags_.error("E2078", "invalid field access at compile time", expr.span);
                        return FlowResult::err();
                    }
                    return FlowResult::ok(EvalVal::fromConst(baseVal.elements[node.fieldIndex]));
                } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                    ConstValue baseVal;
                    if (node.autoDeref) {
                        FlowResult pv = evalExpr(*node.base);
                        if (pv.kind != FlowKind::Normal) return pv;
                        ConstValue *target = resolveLocalPtr(pv.value.ptr, expr.span);
                        if (!target) return FlowResult::err();
                        baseVal = *target;
                    } else {
                        FlowResult bv = evalExpr(*node.base);
                        if (bv.kind != FlowKind::Normal) return bv;
                        baseVal = std::move(bv.value.cv);
                    }
                    if (baseVal.kind != ConstKind::Tuple ||
                        node.index >= baseVal.elements.size()) {
                        diags_.error("E2078", "invalid tuple index access at compile time",
                                     expr.span);
                        return FlowResult::err();
                    }
                    return FlowResult::ok(EvalVal::fromConst(baseVal.elements[node.index]));
                } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                    std::vector<ConstValue> elems;
                    elems.reserve(node.elements.size());
                    for (const auto &el : node.elements) {
                        FlowResult ev = evalExpr(*el);
                        if (ev.kind != FlowKind::Normal) return ev;
                        if (ev.value.ptr.valid) {
                            diags_.error("E2078",
                                         "cannot store local pointer inside tuple at compile time",
                                         el->span);
                            return FlowResult::err();
                        }
                        elems.push_back(std::move(ev.value.cv));
                    }
                    return FlowResult::ok(
                        EvalVal::fromConst(ConstValue::makeTuple(expr.type, std::move(elems))));
                } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                    if (node.isPtr) {
                        diags_.error("E2078", "'.ptr' is not supported in compile-time evaluation",
                                     expr.span);
                        return FlowResult::err();
                    }
                    FlowResult bv = evalExpr(*node.base);
                    if (bv.kind != FlowKind::Normal) return bv;
                    const ConstValue *src = &bv.value.cv;
                    if (node.autoDeref) {
                        src = resolveLocalPtr(bv.value.ptr, expr.span);
                        if (!src) return FlowResult::err();
                    }
                    if (src->kind == ConstKind::Str) {
                        return FlowResult::ok(EvalVal::fromConst(
                            ConstValue::makeInt(TypeRegistry::kI64,
                                                static_cast<uint64_t>(src->strVal.size()))));
                    }
                    if (src->kind == ConstKind::Array) {
                        return FlowResult::ok(EvalVal::fromConst(
                            ConstValue::makeInt(TypeRegistry::kI64,
                                                static_cast<uint64_t>(src->elements.size()))));
                    }
                    diags_.error("E2078", "'.len' not available on this value at compile time",
                                 expr.span);
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    FlowResult bv = evalExpr(*node.base);
                    if (bv.kind != FlowKind::Normal) return bv;
                    const ConstValue *src = &bv.value.cv;
                    if (node.autoDeref) {
                        src = resolveLocalPtr(bv.value.ptr, expr.span);
                        if (!src) return FlowResult::err();
                    }
                    FlowResult iv = evalExpr(*node.index);
                    if (iv.kind != FlowKind::Normal) return iv;
                    const int64_t idx =
                        signExtend(iv.value.cv.intBits, types().bitWidth(node.index->type));
                    if (src->kind == ConstKind::Str) {
                        if (idx < 0 || static_cast<size_t>(idx) >= src->strVal.size()) {
                            diags_.error("E2078",
                                         "string index " + std::to_string(idx) +
                                             " out of bounds for length " +
                                             std::to_string(src->strVal.size()),
                                         expr.span);
                            return FlowResult::err();
                        }
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(
                            TypeRegistry::kU8,
                            static_cast<uint8_t>(src->strVal[static_cast<size_t>(idx)]))));
                    }
                    if (src->kind == ConstKind::Array) {
                        if (idx < 0 || static_cast<size_t>(idx) >= src->elements.size()) {
                            diags_.error("E2078",
                                         "array index " + std::to_string(idx) +
                                             " out of bounds for length " +
                                             std::to_string(src->elements.size()),
                                         expr.span);
                            return FlowResult::err();
                        }
                        return FlowResult::ok(
                            EvalVal::fromConst(src->elements[static_cast<size_t>(idx)]));
                    }
                    diags_.error("E2078", "indexing this value is not supported at compile time",
                                 expr.span);
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                    const bool isStrSlice = types().isStr(node.baseContainerType);
                    const bool isArrOrSlice = types().isArray(node.baseContainerType) ||
                                              types().isSlice(node.baseContainerType);
                    if (!isStrSlice && !isArrOrSlice) {
                        diags_.error("E2078",
                                     "unsupported slice container in compile-time evaluation",
                                     expr.span);
                        return FlowResult::err();
                    }
                    FlowResult bv = evalExpr(*node.base);
                    if (bv.kind != FlowKind::Normal) return bv;
                    const ConstValue *src = &bv.value.cv;
                    if (node.autoDeref) {
                        src = resolveLocalPtr(bv.value.ptr, expr.span);
                        if (!src) return FlowResult::err();
                    }
                    const int64_t len = isStrSlice ? static_cast<int64_t>(src->strVal.size())
                                                   : static_cast<int64_t>(src->elements.size());
                    int64_t lo = 0;
                    int64_t hi = len;
                    if (node.start) {
                        FlowResult sv = evalExpr(*node.start);
                        if (sv.kind != FlowKind::Normal) return sv;
                        lo = signExtend(sv.value.cv.intBits, types().bitWidth(node.start->type));
                    }
                    if (node.end) {
                        FlowResult ev = evalExpr(*node.end);
                        if (ev.kind != FlowKind::Normal) return ev;
                        hi = signExtend(ev.value.cv.intBits, types().bitWidth(node.end->type));
                        if (node.inclusive) {
                            if (hi == std::numeric_limits<int64_t>::max()) {
                                diags_.error("E2078",
                                             "inclusive slice range overflow at compile time",
                                             expr.span);
                                return FlowResult::err();
                            }
                            hi += 1;
                        }
                    }
                    if (lo < 0 || hi < lo || hi > len) {
                        diags_.error("E2078", "slice range out of bounds at compile time",
                                     expr.span);
                        return FlowResult::err();
                    }
                    if (isStrSlice) {
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeStr(
                            src->strVal.substr(static_cast<size_t>(lo),
                                               static_cast<size_t>(hi - lo)))));
                    }
                    const size_t sliceCount = static_cast<size_t>(hi - lo);
                    if (!chargeCells(sliceCount + 1ULL, expr.span)) {
                        return FlowResult::err();
                    }
                    std::vector<ConstValue> sub;
                    sub.reserve(sliceCount);
                    for (int64_t k = lo; k < hi; ++k) {
                        sub.push_back(src->elements[static_cast<size_t>(k)]);
                    }
                    return FlowResult::ok(
                        EvalVal::fromConst(ConstValue::makeArray(expr.type, std::move(sub))));
                } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                    const RecordDef &rec = types().getRecord(node.recordId);
                    std::vector<ConstValue> fields;
                    fields.reserve(rec.fields.size());
                    for (const auto &f : rec.fields) {
                        fields.push_back(makeDefaultValue(f.type));
                    }
                    uint32_t activeField = 0;
                    for (const auto &[fIdx, fExpr] : node.fieldInits) {
                        FlowResult fv = evalExpr(*fExpr);
                        if (fv.kind != FlowKind::Normal) return fv;
                        if (fv.value.ptr.valid) {
                            diags_.error("E2078",
                                         "cannot store local pointer inside record value at "
                                         "compile time",
                                         fExpr->span);
                            return FlowResult::err();
                        }
                        if (fIdx < fields.size()) {
                            fields[fIdx] = std::move(fv.value.cv);
                            activeField = fIdx;
                        }
                    }
                    return FlowResult::ok(EvalVal::fromConst(
                        ConstValue::makeRecord(expr.type, std::move(fields), activeField)));
                } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                    const ChoiceDef &ch = types().getChoice(node.choiceId);
                    const ChoiceVariantInfo &vInfo = ch.variants[node.variantIndex];
                    std::vector<ConstValue> payload;
                    if (vInfo.kind == VariantKind::Tuple && node.tuplePayload) {
                        FlowResult pv = evalExpr(*node.tuplePayload);
                        if (pv.kind != FlowKind::Normal) return pv;
                        if (pv.value.ptr.valid) {
                            diags_.error("E2078",
                                         "cannot store local pointer inside choice variant at "
                                         "compile time",
                                         node.tuplePayload->span);
                            return FlowResult::err();
                        }
                        payload.push_back(std::move(pv.value.cv));
                    } else if (vInfo.kind == VariantKind::Record) {
                        payload.reserve(vInfo.fields.size());
                        for (const auto &f : vInfo.fields) {
                            payload.push_back(makeDefaultValue(f.type));
                        }
                        for (const auto &[fIdx, fExpr] : node.fieldInits) {
                            FlowResult fv = evalExpr(*fExpr);
                            if (fv.kind != FlowKind::Normal) return fv;
                            if (fv.value.ptr.valid) {
                                diags_.error("E2078",
                                             "cannot store local pointer inside choice variant at "
                                             "compile time",
                                             fExpr->span);
                                return FlowResult::err();
                            }
                            if (fIdx < payload.size()) {
                                payload[fIdx] = std::move(fv.value.cv);
                            }
                        }
                    }
                    return FlowResult::ok(EvalVal::fromConst(
                        ConstValue::makeChoice(expr.type, node.variantIndex, std::move(payload))));
                } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                    std::vector<ConstValue> elems;
                    elems.reserve(node.elements.size());
                    for (const auto &el : node.elements) {
                        FlowResult ev = evalExpr(*el);
                        if (ev.kind != FlowKind::Normal) return ev;
                        if (ev.value.ptr.valid) {
                            diags_.error("E2078",
                                         "cannot store local pointer inside array at compile time",
                                         el->span);
                            return FlowResult::err();
                        }
                        elems.push_back(std::move(ev.value.cv));
                    }
                    return FlowResult::ok(
                        EvalVal::fromConst(ConstValue::makeArray(expr.type, std::move(elems))));
                } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                    FlowResult val = evalExpr(*node.value);
                    if (val.kind != FlowKind::Normal) return val;
                    if (val.value.ptr.valid) {
                        diags_.error("E2078",
                                     "cannot store local pointer inside array at compile time",
                                     node.value->span);
                        return FlowResult::err();
                    }
                    const uint64_t elemCells = countConstCells(val.value.cv);
                    if (node.count > limits_.maxCells ||
                        (elemCells > 0 && node.count > limits_.maxCells / elemCells) ||
                        !chargeCells(node.count * elemCells, expr.span)) {
                        return FlowResult::err();
                    }
                    std::vector<ConstValue> elems(static_cast<size_t>(node.count), val.value.cv);
                    return FlowResult::ok(
                        EvalVal::fromConst(ConstValue::makeArray(expr.type, std::move(elems))));
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    if (node.op == ast::BinaryOp::LogAnd || node.op == ast::BinaryOp::LogOr) {
                        FlowResult lv = evalExpr(*node.lhs);
                        if (lv.kind != FlowKind::Normal) return lv;
                        if (node.op == ast::BinaryOp::LogAnd && !lv.value.cv.boolVal) {
                            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(false)));
                        }
                        if (node.op == ast::BinaryOp::LogOr && lv.value.cv.boolVal) {
                            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(true)));
                        }
                        return evalExpr(*node.rhs);
                    }
                    FlowResult lv = evalExpr(*node.lhs);
                    if (lv.kind != FlowKind::Normal) return lv;
                    FlowResult rv = evalExpr(*node.rhs);
                    if (rv.kind != FlowKind::Normal) return rv;
                    return evalBinaryOp(node.op, node.lhs->type, lv.value, rv.value, expr.span);
                } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                    LocalPtr targetPtr;
                    if (!resolvePlace(*node.target, targetPtr)) return FlowResult::err();
                    FlowResult rv = evalExpr(*node.value);
                    if (rv.kind != FlowKind::Normal) return rv;
                    if (targetPtr.steps.empty() && !localPtrMap_.empty() &&
                        targetPtr.frameIdx == frames_.size() - 1 &&
                        targetPtr.localId < localPtrMap_.back().size()) {
                        if (rv.value.ptr.valid) {
                            localPtrMap_.back()[targetPtr.localId] = rv.value.ptr;
                        } else {
                            localPtrMap_.back()[targetPtr.localId].valid = false;
                        }
                    }
                    ConstValue *slot = resolveLocalPtr(targetPtr, node.target->span);
                    if (!slot) return FlowResult::err();
                    if (node.op == ast::AssignOp::Assign) {
                        *slot = std::move(rv.value.cv);
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                    }
                    ast::BinaryOp binOp = ast::BinaryOp::Add;
                    switch (node.op) {
                    case ast::AssignOp::AddAssign: binOp = ast::BinaryOp::Add; break;
                    case ast::AssignOp::SubAssign: binOp = ast::BinaryOp::Sub; break;
                    case ast::AssignOp::MulAssign: binOp = ast::BinaryOp::Mul; break;
                    case ast::AssignOp::DivAssign: binOp = ast::BinaryOp::Div; break;
                    case ast::AssignOp::RemAssign: binOp = ast::BinaryOp::Rem; break;
                    case ast::AssignOp::BitAndAssign: binOp = ast::BinaryOp::BitAnd; break;
                    case ast::AssignOp::BitOrAssign: binOp = ast::BinaryOp::BitOr; break;
                    case ast::AssignOp::BitXorAssign: binOp = ast::BinaryOp::BitXor; break;
                    case ast::AssignOp::ShlAssign: binOp = ast::BinaryOp::Shl; break;
                    case ast::AssignOp::ShrAssign: binOp = ast::BinaryOp::Shr; break;
                    case ast::AssignOp::Assign: break;
                    }
                    FlowResult updated = evalBinaryOp(binOp, node.target->type,
                                                      EvalVal::fromConst(*slot), rv.value, expr.span);
                    if (updated.kind != FlowKind::Normal) return updated;
                    *slot = std::move(updated.value.cv);
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    FlowResult inner = evalExpr(*node.expr);
                    if (inner.kind != FlowKind::Normal) return inner;
                    const TypeId from = node.expr->type;
                    const TypeId to = node.targetType;
                    if (from == to) return inner;
                    if (types().isConcreteInt(from) && types().isConcreteInt(to)) {
                        const uint32_t fromBits = types().bitWidth(from);
                        const uint32_t toBits = types().bitWidth(to);
                        uint64_t raw = inner.value.cv.intBits & maskForBits(fromBits);
                        if (toBits > fromBits && types().isSignedInt(from)) {
                            raw = static_cast<uint64_t>(signExtend(raw, fromBits));
                        }
                        return FlowResult::ok(EvalVal::fromConst(
                            ConstValue::makeInt(to, raw & maskForBits(toBits))));
                    }
                    if (types().isBool(from) && types().isConcreteInt(to)) {
                        return FlowResult::ok(EvalVal::fromConst(
                            ConstValue::makeInt(to, inner.value.cv.boolVal ? 1ULL : 0ULL)));
                    }
                    if (types().isConcreteInt(from) && types().isBool(to)) {
                        const uint64_t raw = inner.value.cv.intBits & maskForBits(types().bitWidth(from));
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(raw != 0ULL)));
                    }
                    if (types().isConcreteInt(from) && types().isConcreteFloat(to)) {
                        double fv = 0.0;
                        if (types().isSignedInt(from)) {
                            fv = static_cast<double>(
                                signExtend(inner.value.cv.intBits, types().bitWidth(from)));
                        } else {
                            fv = static_cast<double>(
                                inner.value.cv.intBits & maskForBits(types().bitWidth(from)));
                        }
                        if (to == TypeRegistry::kF32) fv = roundToF32NoUb(fv);
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFloat(to, fv)));
                    }
                    if (types().isConcreteFloat(from) && types().isConcreteFloat(to)) {
                        double fv = inner.value.cv.floatVal;
                        if (to == TypeRegistry::kF32) {
                            if (!fitsF32FiniteRange(fv)) {
                                diags_.error("E2077",
                                             "floating-point cast overflows 'f32' at compile time",
                                             expr.span);
                                return FlowResult::err();
                            }
                            fv = roundToF32NoUb(fv);
                        }
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFloat(to, fv)));
                    }
                    if (types().isConcreteFloat(from) && types().isConcreteInt(to)) {
                        const double fv = inner.value.cv.floatVal;
                        if (!std::isfinite(fv)) {
                            diags_.error("E2077",
                                         "cannot cast non-finite float to integer at compile time",
                                         expr.span);
                            return FlowResult::err();
                        }
                        const double t = std::trunc(fv);
                        const uint32_t toBits = types().bitWidth(to);
                        if (types().isSignedInt(to)) {
                            const double minD = (toBits == 64) ? -9223372036854775808.0
                                                               : -std::ldexp(1.0, static_cast<int>(toBits - 1U));
                            const double maxExcl = (toBits == 64)
                                                       ? 9223372036854775808.0
                                                       : std::ldexp(1.0, static_cast<int>(toBits - 1U));
                            if (t < minD || t >= maxExcl) {
                                diags_.error("E2077",
                                             "float-to-integer cast out of range for '" +
                                                 types().format(to) + "' at compile time",
                                             expr.span);
                                return FlowResult::err();
                            }
                            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(
                                to, static_cast<uint64_t>(static_cast<int64_t>(t)) & maskForBits(toBits))));
                        } else {
                            const double maxExcl = (toBits == 64)
                                                       ? 18446744073709551616.0
                                                       : std::ldexp(1.0, static_cast<int>(toBits));
                            if (t < 0.0 || t >= maxExcl) {
                                diags_.error("E2077",
                                             "float-to-unsigned-integer cast out of range for '" +
                                                 types().format(to) + "' at compile time",
                                             expr.span);
                                return FlowResult::err();
                            }
                            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(
                                to, static_cast<uint64_t>(t) & maskForBits(toBits))));
                        }
                    }
                    if ((types().isPointer(from) || types().isFnPtr(from)) && types().isBool(to)) {
                        const bool nonNull = (inner.value.cv.kind == ConstKind::FnPtr) ||
                                             inner.value.ptr.valid;
                        return FlowResult::ok(EvalVal::fromConst(ConstValue::makeBool(nonNull)));
                    }
                    if (types().isPointer(from) && types().isPointer(to)) {
                        if (!inner.value.ptr.valid) {
                            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeNull(to)));
                        }
                    }
                    diags_.error("E2078",
                                 "unsupported cast '" + types().format(from) + "' as '" +
                                     types().format(to) + "' in compile-time evaluation",
                                 expr.span);
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    std::vector<EvalVal> args;
                    args.reserve(node.args.size());
                    for (const auto &a : node.args) {
                        FlowResult av = evalExpr(*a);
                        if (av.kind != FlowKind::Normal) return av;
                        args.push_back(std::move(av.value));
                    }
                    return invokeConstFn(node.callee, args, expr.span);
                } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                    FlowResult cv = evalExpr(*node.callee);
                    if (cv.kind != FlowKind::Normal) return cv;
                    if (cv.value.cv.kind != ConstKind::FnPtr) {
                        diags_.error("E2078",
                                     "cannot call null or non-constant function pointer at compile "
                                     "time",
                                     expr.span);
                        return FlowResult::err();
                    }
                    std::vector<EvalVal> args;
                    args.reserve(node.args.size());
                    for (const auto &a : node.args) {
                        FlowResult av = evalExpr(*a);
                        if (av.kind != FlowKind::Normal) return av;
                        args.push_back(std::move(av.value));
                    }
                    return invokeConstFn(cv.value.cv.fnId, args, expr.span);
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    frames_.back().deferStack.emplace_back();
                    FlowResult res = FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                    for (const auto &st : node.stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            FlowResult iv = evalExpr(*b->init);
                            if (iv.kind != FlowKind::Normal) {
                                res = std::move(iv);
                                break;
                            }
                            auto &f = frames_.back();
                            if (b->local >= f.locals.size()) {
                                f.locals.resize(b->local + 1);
                                if (!localPtrMap_.empty()) {
                                    localPtrMap_.back().resize(b->local + 1);
                                }
                            }
                            f.locals[b->local] = std::move(iv.value.cv);
                            if (!localPtrMap_.empty()) {
                                localPtrMap_.back()[b->local] = iv.value.ptr;
                            }
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            FlowResult ev = evalExpr(*es->expr);
                            if (ev.kind != FlowKind::Normal) {
                                res = std::move(ev);
                                break;
                            }
                        } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                            if (df->action) {
                                frames_.back().deferStack.back().push_back(df->action.get());
                            }
                        }
                    }
                    if (res.kind == FlowKind::Normal && node.tail) {
                        res = evalExpr(*node.tail);
                    }
                    auto scopeDefers = std::move(frames_.back().deferStack.back());
                    frames_.back().deferStack.pop_back();
                    if (res.kind == FlowKind::Normal) {
                        for (auto it = scopeDefers.rbegin(); it != scopeDefers.rend(); ++it) {
                            if (*it != nullptr) {
                                FlowResult dr = evalExpr(**it);
                                if (dr.kind != FlowKind::Normal) return dr;
                            }
                        }
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    FlowResult cond = evalExpr(*node.condition);
                    if (cond.kind != FlowKind::Normal) return cond;
                    if (cond.value.cv.boolVal) {
                        return evalExpr(*node.thenBranch);
                    }
                    if (node.elseBranch) {
                        return evalExpr(*node.elseBranch);
                    }
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                    for (const auto &arm : node.arms) {
                        if (arm.isElse) {
                            return evalExpr(*arm.body);
                        }
                        FlowResult cv = evalExpr(*arm.condition);
                        if (cv.kind != FlowKind::Normal) return cv;
                        if (cv.value.cv.boolVal) {
                            return evalExpr(*arm.body);
                        }
                    }
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                    FlowResult subj = evalExpr(*node.subject);
                    if (subj.kind != FlowKind::Normal) return subj;
                    for (const auto &arm : node.arms) {
                        bool matched = false;
                        switch (arm.kind) {
                        case hir::MatchArmKind::Else:
                            matched = true;
                            break;
                        case hir::MatchArmKind::Int: {
                            const uint64_t mask = maskForBits(types().bitWidth(node.subject->type));
                            matched = ((subj.value.cv.intBits & mask) == (arm.intBits & mask));
                            break;
                        }
                        case hir::MatchArmKind::Bool:
                            matched = (subj.value.cv.boolVal == arm.boolVal);
                            break;
                        case hir::MatchArmKind::Str:
                            matched = (subj.value.cv.strVal == arm.strVal);
                            break;
                        case hir::MatchArmKind::ChoiceVariant:
                            matched = (subj.value.cv.kind == ConstKind::Choice &&
                                       subj.value.cv.activeIndex == arm.variantIndex);
                            break;
                        }
                        if (!matched) continue;

                        if (arm.kind == hir::MatchArmKind::ChoiceVariant) {
                            auto &f = frames_.back();
                            if (arm.tupleBindLocal.has_value() && !subj.value.cv.elements.empty()) {
                                const hir::LocalId lid = *arm.tupleBindLocal;
                                if (lid >= f.locals.size()) {
                                    f.locals.resize(lid + 1);
                                    localPtrMap_.back().resize(lid + 1);
                                }
                                f.locals[lid] = subj.value.cv.elements[0];
                            }
                            for (const auto &[fIdx, lid] : arm.recordFieldBinds) {
                                if (fIdx < subj.value.cv.elements.size()) {
                                    if (lid >= f.locals.size()) {
                                        f.locals.resize(lid + 1);
                                        localPtrMap_.back().resize(lid + 1);
                                    }
                                    f.locals[lid] = subj.value.cv.elements[fIdx];
                                }
                            }
                        }
                        return evalExpr(*arm.body);
                    }
                    return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                    const size_t baseDeferDepth = frames_.back().deferStack.size();
                    frames_.back().loopDeferDepths.emplace_back(node.id, baseDeferDepth);
                    FlowResult loopResult = FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));

                    // Exact finite-state loop cycle detection: deterministic const evaluation
                    // visiting the exact same local/pointer state twice at the same loop header is
                    // a mathematical proof of non-termination (zero false positives).
                    std::unordered_map<uint64_t, std::vector<LoopStateSnapshot>> seenStates;
                    uint32_t trackedStateCount = 0;

                    while (true) {
                        if (!tick(expr.span)) {
                            loopResult = FlowResult::err();
                            break;
                        }
                        if (trackedStateCount < limits_.maxTrackedLoopStates) {
                            const uint64_t stateHash = hashAllFrames();
                            auto &bucket = seenStates[stateHash];
                            LoopStateSnapshot curSnap = captureAllFrames();
                            bool repeated = false;
                            for (const auto &prev : bucket) {
                                if (prev == curSnap) {
                                    repeated = true;
                                    break;
                                }
                            }
                            if (repeated) {
                                diags_.error(
                                    "E2079",
                                    "compile-time loop entered a repeating state cycle "
                                    "(proven non-terminating)",
                                    expr.span);
                                loopResult = FlowResult::err();
                                break;
                            }
                            bucket.push_back(std::move(curSnap));
                            ++trackedStateCount;
                        }
                        if (node.condition) {
                            FlowResult cv = evalExpr(*node.condition);
                            if (cv.kind != FlowKind::Normal) {
                                loopResult = std::move(cv);
                                break;
                            }
                            if (!cv.value.cv.boolVal) {
                                loopResult = FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
                                break;
                            }
                        }
                        FlowResult br = evalExpr(*node.body);
                        if (br.kind == FlowKind::Normal) {
                            continue;
                        }
                        if (br.kind == FlowKind::Continue && br.targetLoop == node.id) {
                            continue;
                        }
                        if (br.kind == FlowKind::Break && br.targetLoop == node.id) {
                            loopResult = FlowResult::ok(std::move(br.value));
                            break;
                        }
                        loopResult = std::move(br);
                        break;
                    }

                    frames_.back().loopDeferDepths.pop_back();
                    return loopResult;
                } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                    EvalVal val = EvalVal::fromConst(ConstValue::makeUnit());
                    if (node.value) {
                        FlowResult vr = evalExpr(*node.value);
                        if (vr.kind != FlowKind::Normal) return vr;
                        val = std::move(vr.value);
                    }
                    size_t targetDepth = 0;
                    for (auto it = frames_.back().loopDeferDepths.rbegin();
                         it != frames_.back().loopDeferDepths.rend(); ++it) {
                        if (it->first == node.target) {
                            targetDepth = it->second;
                            break;
                        }
                    }
                    FlowResult dr = runDefersDownTo(targetDepth);
                    if (dr.kind != FlowKind::Normal) return dr;
                    return FlowResult{FlowKind::Break, std::move(val), node.target};
                } else if constexpr (std::is_same_v<T, hir::ContinueExpr>) {
                    size_t targetDepth = 0;
                    for (auto it = frames_.back().loopDeferDepths.rbegin();
                         it != frames_.back().loopDeferDepths.rend(); ++it) {
                        if (it->first == node.target) {
                            targetDepth = it->second;
                            break;
                        }
                    }
                    FlowResult dr = runDefersDownTo(targetDepth);
                    if (dr.kind != FlowKind::Normal) return dr;
                    return FlowResult{FlowKind::Continue, {}, node.target};
                } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                    EvalVal val = EvalVal::fromConst(ConstValue::makeUnit());
                    if (node.value) {
                        FlowResult vr = evalExpr(*node.value);
                        if (vr.kind != FlowKind::Normal) return vr;
                        val = std::move(vr.value);
                    }
                    FlowResult dr = runDefersDownTo(0);
                    if (dr.kind != FlowKind::Normal) return dr;
                    return FlowResult{FlowKind::Return, std::move(val), hir::kInvalidLoopId};
                } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                    diags_.error("E2078",
                                 "inline 'asm' blocks cannot be executed in compile-time "
                                 "evaluation",
                                 expr.span);
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    return evalPureIntrinsic(node, expr.type, expr.span);
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr> ||
                                     std::is_same_v<T, hir::ZoneExpr> ||
                                     std::is_same_v<T, hir::ZoneOpExpr> ||
                                     std::is_same_v<T, hir::DispatchExpr> ||
                                     std::is_same_v<T, hir::JumpExpr> ||
                                     std::is_same_v<T, hir::DispatchAddrExpr>) {
                    diags_.error("E2078",
                                 "low-level pointer/zone/memory operations cannot be executed in "
                                 "compile-time evaluation",
                                 expr.span);
                    return FlowResult::err();
                } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr> ||
                                     std::is_same_v<T, hir::ContractPredExpr> ||
                                     std::is_same_v<T, hir::ForallExpr>) {
                    return FlowResult{FlowKind::Normal, EvalVal::fromConst(ConstValue::makeUnit()),
                                      hir::kInvalidLoopId};
                }
            },
            expr.node);
    }

    FlowResult evalPureIntrinsic(const hir::IntrinsicExpr &node, TypeId resultTy, Span span) {
        auto evalArgs = [&](std::vector<EvalVal> &out) -> FlowResult {
            out.reserve(node.args.size());
            for (const auto &a : node.args) {
                FlowResult r = evalExpr(*a);
                if (r.kind != FlowKind::Normal) return r;
                out.push_back(std::move(r.value));
            }
            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
        };

        auto wrapF = [&](double r) {
            const double out = (resultTy == TypeRegistry::kF32) ? roundToF32NoUb(r) : r;
            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFloat(resultTy, out)));
        };

        switch (node.kind) {
        case hir::IntrinsicKind::ExpectLikely:
        case hir::IntrinsicKind::ExpectUnlikely:
        case hir::IntrinsicKind::BlackBox: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.empty()) return FlowResult::err();
            return FlowResult::ok(std::move(args[0]));
        }
        case hir::IntrinsicKind::SelectBranchless:
        case hir::IntrinsicKind::CtSelect: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.size() < 3) return FlowResult::err();
            return FlowResult::ok(args[0].cv.boolVal ? std::move(args[1]) : std::move(args[2]));
        }
        case hir::IntrinsicKind::Assume: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (!args.empty() && !args[0].cv.boolVal) {
                diags_.error("E2077", "'assume(false)' violated during compile-time evaluation",
                             span);
                return FlowResult::err();
            }
            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
        }
        case hir::IntrinsicKind::ErrorTracePush:
            // Zero-cost runtime error trace push is a benign no-op during compile-time `?` evaluation.
            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeUnit()));
        case hir::IntrinsicKind::UnreachableUnchecked:
            diags_.error("E2077",
                         "'unreachable_unchecked()' reached during compile-time evaluation", span);
            return FlowResult::err();
        case hir::IntrinsicKind::MathSqrt:
        case hir::IntrinsicKind::MathAbs:
        case hir::IntrinsicKind::MathFloor:
        case hir::IntrinsicKind::MathCeil:
        case hir::IntrinsicKind::MathRound:
        case hir::IntrinsicKind::MathTrunc:
        case hir::IntrinsicKind::MathSin:
        case hir::IntrinsicKind::MathCos:
        case hir::IntrinsicKind::MathExp:
        case hir::IntrinsicKind::MathLog:
        case hir::IntrinsicKind::MathLog10: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.empty()) return FlowResult::err();
            const double x = args[0].cv.floatVal;
            switch (node.kind) {
            case hir::IntrinsicKind::MathSqrt: return wrapF(std::sqrt(x));
            case hir::IntrinsicKind::MathAbs: return wrapF(std::fabs(x));
            case hir::IntrinsicKind::MathFloor: return wrapF(std::floor(x));
            case hir::IntrinsicKind::MathCeil: return wrapF(std::ceil(x));
            case hir::IntrinsicKind::MathRound: return wrapF(std::round(x));
            case hir::IntrinsicKind::MathTrunc: return wrapF(std::trunc(x));
            case hir::IntrinsicKind::MathSin: return wrapF(std::sin(x));
            case hir::IntrinsicKind::MathCos: return wrapF(std::cos(x));
            case hir::IntrinsicKind::MathExp: return wrapF(std::exp(x));
            case hir::IntrinsicKind::MathLog: return wrapF(std::log(x));
            case hir::IntrinsicKind::MathLog10: return wrapF(std::log10(x));
            default: break;
            }
            return FlowResult::err();
        }
        case hir::IntrinsicKind::MathMin:
        case hir::IntrinsicKind::MathMax:
        case hir::IntrinsicKind::MathPow: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.size() < 2) return FlowResult::err();
            const double a = args[0].cv.floatVal;
            const double b = args[1].cv.floatVal;
            if (node.kind == hir::IntrinsicKind::MathMin) return wrapF(std::fmin(a, b));
            if (node.kind == hir::IntrinsicKind::MathMax) return wrapF(std::fmax(a, b));
            return wrapF(std::pow(a, b));
        }
        case hir::IntrinsicKind::MathFma: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.size() < 3) return FlowResult::err();
            return wrapF(std::fma(args[0].cv.floatVal, args[1].cv.floatVal, args[2].cv.floatVal));
        }
        case hir::IntrinsicKind::BitClz:
        case hir::IntrinsicKind::BitCtz:
        case hir::IntrinsicKind::BitPopcnt:
        case hir::IntrinsicKind::BitBswap:
        case hir::IntrinsicKind::BitReverse: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.empty() || !types().isConcreteInt(resultTy)) return FlowResult::err();
            const uint32_t bits = types().bitWidth(resultTy);
            const uint64_t mask = maskForBits(bits);
            const uint64_t x = args[0].cv.intBits & mask;
            uint64_t res = 0;
            if (node.kind == hir::IntrinsicKind::BitClz) {
                res = (x == 0) ? bits : static_cast<uint64_t>(static_cast<uint32_t>(std::countl_zero(x)) - (64U - bits));
            } else if (node.kind == hir::IntrinsicKind::BitCtz) {
                res = (x == 0) ? bits : static_cast<uint64_t>(std::countr_zero(x));
            } else if (node.kind == hir::IntrinsicKind::BitPopcnt) {
                res = static_cast<uint64_t>(std::popcount(x));
            } else if (node.kind == hir::IntrinsicKind::BitBswap) {
                const uint32_t bytes = bits / 8U;
                for (uint32_t i = 0; i < bytes; ++i) {
                    res |= ((x >> (i * 8U)) & 0xFFULL) << ((bytes - 1U - i) * 8U);
                }
            } else {
                for (uint32_t i = 0; i < bits; ++i) {
                    if (((x >> i) & 1ULL) != 0ULL) res |= (1ULL << (bits - 1U - i));
                }
            }
            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(resultTy, res & mask)));
        }
        case hir::IntrinsicKind::BitRotl:
        case hir::IntrinsicKind::BitRotr:
        case hir::IntrinsicKind::BitPdep:
        case hir::IntrinsicKind::BitPext: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.size() < 2 || !types().isConcreteInt(resultTy)) return FlowResult::err();
            const uint32_t bits = types().bitWidth(resultTy);
            const uint64_t mask = maskForBits(bits);
            const uint64_t x = args[0].cv.intBits & mask;
            const uint64_t y = args[1].cv.intBits & mask;
            uint64_t res = 0;
            if (node.kind == hir::IntrinsicKind::BitRotl) {
                const uint32_t s = static_cast<uint32_t>(y % bits);
                res = (s == 0) ? x : (((x << s) | (x >> (bits - s))) & mask);
            } else if (node.kind == hir::IntrinsicKind::BitRotr) {
                const uint32_t s = static_cast<uint32_t>(y % bits);
                res = (s == 0) ? x : (((x >> s) | (x << (bits - s))) & mask);
            } else if (node.kind == hir::IntrinsicKind::BitPdep) {
                uint64_t k = 0;
                for (uint32_t i = 0; i < bits; ++i) {
                    if (((y >> i) & 1ULL) != 0ULL) {
                        if (((x >> k) & 1ULL) != 0ULL) res |= (1ULL << i);
                        ++k;
                    }
                }
            } else {
                uint64_t k = 0;
                for (uint32_t i = 0; i < bits; ++i) {
                    if (((y >> i) & 1ULL) != 0ULL) {
                        if (((x >> i) & 1ULL) != 0ULL) res |= (1ULL << k);
                        ++k;
                    }
                }
            }
            return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(resultTy, res & mask)));
        }
        case hir::IntrinsicKind::BitCast: {
            std::vector<EvalVal> args;
            FlowResult ar = evalArgs(args);
            if (ar.kind != FlowKind::Normal) return ar;
            if (args.empty()) return FlowResult::err();
            const TypeId fromTy = node.args[0]->type;
            if (types().isConcreteInt(fromTy) && types().isConcreteInt(resultTy) &&
                types().bitWidth(fromTy) == types().bitWidth(resultTy)) {
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(
                    resultTy, args[0].cv.intBits & maskForBits(types().bitWidth(resultTy)))));
            }
            if (fromTy == TypeRegistry::kF32 && types().isConcreteInt(resultTy) &&
                types().bitWidth(resultTy) == 32) {
                const float f = static_cast<float>(args[0].cv.floatVal);
                uint32_t bits32 = 0;
                std::memcpy(&bits32, &f, sizeof(bits32));
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(resultTy, bits32)));
            }
            if (types().isConcreteInt(fromTy) && types().bitWidth(fromTy) == 32 &&
                resultTy == TypeRegistry::kF32) {
                const uint32_t bits32 = static_cast<uint32_t>(args[0].cv.intBits & 0xFFFFFFFFULL);
                float f = 0.0f;
                std::memcpy(&f, &bits32, sizeof(f));
                return FlowResult::ok(
                    EvalVal::fromConst(ConstValue::makeFloat(resultTy, static_cast<double>(f))));
            }
            if (fromTy == TypeRegistry::kF64 && types().isConcreteInt(resultTy) &&
                types().bitWidth(resultTy) == 64) {
                uint64_t bits64 = 0;
                std::memcpy(&bits64, &args[0].cv.floatVal, sizeof(bits64));
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeInt(resultTy, bits64)));
            }
            if (types().isConcreteInt(fromTy) && types().bitWidth(fromTy) == 64 &&
                resultTy == TypeRegistry::kF64) {
                double d = 0.0;
                std::memcpy(&d, &args[0].cv.intBits, sizeof(d));
                return FlowResult::ok(EvalVal::fromConst(ConstValue::makeFloat(resultTy, d)));
            }
            diags_.error("E2078",
                         "unsupported 'bit_cast' types in compile-time evaluation", span);
            return FlowResult::err();
        }
        default:
            diags_.error("E2078",
                         "low-level pointer/zone/memory intrinsic cannot be executed in "
                         "compile-time evaluation",
                         span);
            return FlowResult::err();
        }
    }

    const hir::Program &program_;
    DiagnosticEngine &diags_;
    const ConstEvaluator::EnsureFnBodyFn &ensureFnBody_;
    ConstEvalLimits limits_;
    std::vector<Frame> frames_;
    std::vector<std::vector<LocalPtr>> localPtrMap_;
    std::vector<CallKey> activeCalls_;
    std::unordered_map<CallKey, ConstValue, CallKeyHash> memoCache_;
    uint64_t steps_ = 0;
    uint64_t totalCells_ = 0;
    uint32_t evalDepth_ = 0;
};

// ============================================================================
// Opportunistic Compile-Time Constant Folding over HIR (fast, bounded, safe)
// ============================================================================

bool isLiteralLeaf(const hir::Expr &e) noexcept {
    return std::holds_alternative<hir::IntConst>(e.node) ||
           std::holds_alternative<hir::FloatConst>(e.node) ||
           std::holds_alternative<hir::BoolConst>(e.node) ||
           std::holds_alternative<hir::StrConst>(e.node) ||
           std::holds_alternative<hir::UnitConst>(e.node) ||
           std::holds_alternative<hir::NullConst>(e.node);
}

bool isPureFoldableCandidate(const hir::Expr &e, const hir::Program &prog, uint32_t depth = 0) {
    if (depth > 32) return false;
    return std::visit(
        [&](const auto &n) -> bool {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::IntConst> ||
                          std::is_same_v<T, hir::FloatConst> ||
                          std::is_same_v<T, hir::BoolConst> ||
                          std::is_same_v<T, hir::StrConst> ||
                          std::is_same_v<T, hir::UnitConst> ||
                          std::is_same_v<T, hir::NullConst> ||
                          std::is_same_v<T, hir::FnRef>) {
                return true;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                return n.operand && isPureFoldableCandidate(*n.operand, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                return n.lhs && n.rhs &&
                       isPureFoldableCandidate(*n.lhs, prog, depth + 1) &&
                       isPureFoldableCandidate(*n.rhs, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return n.expr && isPureFoldableCandidate(*n.expr, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                return !n.autoDeref && n.base &&
                       isPureFoldableCandidate(*n.base, prog, depth + 1) &&
                       (!n.start || isPureFoldableCandidate(*n.start, prog, depth + 1)) &&
                       (!n.end || isPureFoldableCandidate(*n.end, prog, depth + 1));
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                if (n.callee >= prog.functions.size()) return false;
                const auto &cf = prog.functions[n.callee];
                if (!cf.isConst || cf.isExtern || !cf.hasBody || !cf.body) return false;
                for (const auto &a : n.args) {
                    if (!a || !isPureFoldableCandidate(*a, prog, depth + 1)) return false;
                }
                return true;
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                switch (n.kind) {
                case hir::IntrinsicKind::BitClz:
                case hir::IntrinsicKind::BitCtz:
                case hir::IntrinsicKind::BitPopcnt:
                case hir::IntrinsicKind::BitBswap:
                case hir::IntrinsicKind::BitReverse:
                case hir::IntrinsicKind::BitRotl:
                case hir::IntrinsicKind::BitRotr:
                case hir::IntrinsicKind::BitPdep:
                case hir::IntrinsicKind::BitPext:
                case hir::IntrinsicKind::BitCast:
                case hir::IntrinsicKind::MathSqrt:
                case hir::IntrinsicKind::MathAbs:
                case hir::IntrinsicKind::MathFloor:
                case hir::IntrinsicKind::MathCeil:
                case hir::IntrinsicKind::MathRound:
                case hir::IntrinsicKind::MathTrunc:
                case hir::IntrinsicKind::MathFma:
                case hir::IntrinsicKind::MathMin:
                case hir::IntrinsicKind::MathMax:
                case hir::IntrinsicKind::MathSin:
                case hir::IntrinsicKind::MathCos:
                case hir::IntrinsicKind::MathExp:
                case hir::IntrinsicKind::MathLog:
                case hir::IntrinsicKind::MathLog10:
                case hir::IntrinsicKind::MathPow:
                case hir::IntrinsicKind::SelectBranchless:
                case hir::IntrinsicKind::CtSelect:
                    for (const auto &a : n.args) {
                        if (!a || !isPureFoldableCandidate(*a, prog, depth + 1)) return false;
                    }
                    return true;
                default:
                    return false;
                }
            } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                return !n.isPtr && !n.autoDeref && n.base &&
                       isPureFoldableCandidate(*n.base, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                return !n.autoDeref && n.base && n.index &&
                       isPureFoldableCandidate(*n.base, prog, depth + 1) &&
                       isPureFoldableCandidate(*n.index, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                if (n.elements.size() > 64) return false;
                for (const auto &el : n.elements) {
                    if (!el || !isPureFoldableCandidate(*el, prog, depth + 1)) return false;
                }
                return true;
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                for (const auto &el : n.elements) {
                    if (!el || !isPureFoldableCandidate(*el, prog, depth + 1)) return false;
                }
                return true;
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                for (const auto &[_, fe] : n.fieldInits) {
                    if (!fe || !isPureFoldableCandidate(*fe, prog, depth + 1)) return false;
                }
                return true;
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                return !n.autoDeref && n.base && isPureFoldableCandidate(*n.base, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                return !n.autoDeref && n.base && isPureFoldableCandidate(*n.base, prog, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                return n.condition && n.thenBranch && n.elseBranch &&
                       isPureFoldableCandidate(*n.condition, prog, depth + 1) &&
                       isPureFoldableCandidate(*n.thenBranch, prog, depth + 1) &&
                       isPureFoldableCandidate(*n.elseBranch, prog, depth + 1);
            }
            return false;
        },
        e.node);
}

bool materializeScalarConstIntoExpr(const ConstValue &cv, hir::Expr &target) {
    switch (cv.kind) {
    case ConstKind::Int:
        target.node = hir::IntConst{cv.intBits};
        return true;
    case ConstKind::Float:
        if (!std::isfinite(cv.floatVal)) return false;
        target.node = hir::FloatConst{cv.floatVal};
        return true;
    case ConstKind::Bool:
        target.node = hir::BoolConst{cv.boolVal};
        return true;
    case ConstKind::Str:
        target.node = hir::StrConst{cv.strVal};
        return true;
    default:
        return false;
    }
}

void foldHirExpr(hir::Expr &expr, const hir::Program &prog, const ConstEvalLimits &limits,
                 uint32_t depth = 0) {
    if (depth > 128) return;

    // 1. Respect @critical blocks untouched.
    if (const auto *blk = std::get_if<hir::BlockExpr>(&expr.node)) {
        if (blk->isCritical) return;
    }

    // 2. Try folding this entire expression first if it is a non-trivial pure candidate producing a scalar/str.
    if (!isLiteralLeaf(expr) &&
        (prog.types.isConcreteInt(expr.type) || prog.types.isConcreteFloat(expr.type) ||
         prog.types.isBool(expr.type) || prog.types.isStr(expr.type)) &&
        isPureFoldableCandidate(expr, prog)) {
        DiagnosticEngine silentDiags;
        ConstEvaluator ev(prog, silentDiags, {}, limits);
        if (auto cv = ev.evaluateExpr(expr, expr.span); cv.has_value() && !silentDiags.hasErrors()) {
            if (materializeScalarConstIntoExpr(*cv, expr)) {
                return;
            }
        }
    }

    // 3. Otherwise recurse into child expressions.
    std::visit(
        [&](auto &n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                          std::is_same_v<T, hir::DerefExpr>) {
                if (n.operand) foldHirExpr(*n.operand, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                if (n.expr) foldHirExpr(*n.expr, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                if (n.operand) foldHirExpr(*n.operand, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                if (n.lhs) foldHirExpr(*n.lhs, prog, limits, depth + 1);
                if (n.rhs) foldHirExpr(*n.rhs, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                if (n.target) foldHirExpr(*n.target, prog, limits, depth + 1);
                if (n.value) foldHirExpr(*n.value, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                for (auto &a : n.args) {
                    if (a) foldHirExpr(*a, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                if (n.callee) foldHirExpr(*n.callee, prog, limits, depth + 1);
                for (auto &a : n.args) {
                    if (a) foldHirExpr(*a, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                for (auto &a : n.args) {
                    if (a) foldHirExpr(*a, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                if (n.base) foldHirExpr(*n.base, prog, limits, depth + 1);
                if (n.index) foldHirExpr(*n.index, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                if (n.base) foldHirExpr(*n.base, prog, limits, depth + 1);
                if (n.start) foldHirExpr(*n.start, prog, limits, depth + 1);
                if (n.end) foldHirExpr(*n.end, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                 std::is_same_v<T, hir::TupleIndexExpr> ||
                                 std::is_same_v<T, hir::SlicePropExpr>) {
                if (n.base) foldHirExpr(*n.base, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr> ||
                                 std::is_same_v<T, hir::TupleLitExpr>) {
                for (auto &el : n.elements) {
                    if (el) foldHirExpr(*el, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                if (n.value) foldHirExpr(*n.value, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                for (auto &[_, fe] : n.fieldInits) {
                    if (fe) foldHirExpr(*fe, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                if (n.tuplePayload) foldHirExpr(*n.tuplePayload, prog, limits, depth + 1);
                for (auto &[_, fe] : n.fieldInits) {
                    if (fe) foldHirExpr(*fe, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (auto &st : n.stmts) {
                    if (auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                        if (b->init) foldHirExpr(*b->init, prog, limits, depth + 1);
                    } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        if (es->expr) foldHirExpr(*es->expr, prog, limits, depth + 1);
                    } else if (auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                        if (df->action) foldHirExpr(*df->action, prog, limits, depth + 1);
                    }
                }
                if (n.tail) foldHirExpr(*n.tail, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                if (n.condition) foldHirExpr(*n.condition, prog, limits, depth + 1);
                if (n.thenBranch) foldHirExpr(*n.thenBranch, prog, limits, depth + 1);
                if (n.elseBranch) foldHirExpr(*n.elseBranch, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                for (auto &arm : n.arms) {
                    if (arm.condition) foldHirExpr(*arm.condition, prog, limits, depth + 1);
                    if (arm.body) foldHirExpr(*arm.body, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                if (n.subject) foldHirExpr(*n.subject, prog, limits, depth + 1);
                for (auto &arm : n.arms) {
                    if (arm.body) foldHirExpr(*arm.body, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                if (n.condition) foldHirExpr(*n.condition, prog, limits, depth + 1);
                if (n.body) foldHirExpr(*n.body, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                                 std::is_same_v<T, hir::BreakExpr>) {
                if (n.value) foldHirExpr(*n.value, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                if (n.body) foldHirExpr(*n.body, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                if (n.arg0) foldHirExpr(*n.arg0, prog, limits, depth + 1);
                if (n.arg1) foldHirExpr(*n.arg1, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                if (n.base) foldHirExpr(*n.base, prog, limits, depth + 1);
                if (n.offset) foldHirExpr(*n.offset, prog, limits, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                if (n.indexExpr) foldHirExpr(*n.indexExpr, prog, limits, depth + 1);
                for (auto &arm : n.arms) {
                    if (arm.body) foldHirExpr(*arm.body, prog, limits, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                if (n.target) foldHirExpr(*n.target, prog, limits, depth + 1);
            }
        },
        expr.node);
}

} // namespace

std::optional<ConstValue> ConstEvaluator::evaluateExpr(const hir::Expr &expr, Span rootSpan) {
    EvalSession session(program_, diags_, ensureFnBody_, limits_);
    return session.runRoot(expr, rootSpan);
}

void foldProgramConstants(hir::Program &program) {
    ConstEvalLimits oppLimits;
    oppLimits.maxSteps = 4096ULL;
    oppLimits.maxCallDepth = 32U;
    oppLimits.maxCells = 16384ULL;
    oppLimits.maxTrackedLoopStates = 512U;
    oppLimits.maxMemoEntries = 512U;

    for (auto &fn : program.functions) {
        if (fn.isExtern || !fn.hasBody || !fn.body || fn.hints.criticalHint) {
            continue;
        }
        foldHirExpr(*fn.body, program, oppLimits);
    }
}

} // namespace stag
