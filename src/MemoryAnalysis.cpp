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

#include "stag/MemoryAnalysis.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <limits>
#include <mutex>
#include <numeric>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace stag {

namespace {

// ============================================================================
// Common Type Helpers
// ============================================================================

bool typeContainsReference(const TypeRegistry &tr, TypeId tid, uint32_t depth = 0) noexcept {
    if (depth > 64 || tr.isError(tid)) return false;
    const TypeEntry &e = tr.get(tid);
    switch (e.kind) {
    case TypeKind::Pointer:
    case TypeKind::Slice:
    case TypeKind::Str:
    case TypeKind::Zone:
        return true;
    case TypeKind::Array:
        return e.arrayInfo.length > 0 &&
               typeContainsReference(tr, e.arrayInfo.element, depth + 1);
    case TypeKind::Tuple:
        for (TypeId el : e.tupleInfo.elements) {
            if (typeContainsReference(tr, el, depth + 1)) return true;
        }
        return false;
    case TypeKind::Record: {
        const RecordDef &rec = tr.getRecord(e.recordId);
        if (rec.isOpaque || rec.hasCycle) return false;
        for (const auto &f : rec.fields) {
            if (typeContainsReference(tr, f.type, depth + 1)) return true;
        }
        return false;
    }
    case TypeKind::Choice: {
        const ChoiceDef &ch = tr.getChoice(e.choiceId);
        if (ch.hasCycle) return false;
        for (const auto &v : ch.variants) {
            if (v.kind == VariantKind::Tuple) {
                if (typeContainsReference(tr, v.tuplePayloadType, depth + 1)) return true;
            } else if (v.kind == VariantKind::Record) {
                for (const auto &f : v.fields) {
                    if (typeContainsReference(tr, f.type, depth + 1)) return true;
                }
            }
        }
        return false;
    }
    default:
        return false;
    }
}

bool isPointerOrSliceType(const TypeRegistry &tr, TypeId tid) noexcept {
    const TypeKind k = tr.kindOf(tid);
    return k == TypeKind::Pointer || k == TypeKind::Slice || k == TypeKind::Str;
}

bool isMutablePtrOrSliceType(const TypeRegistry &tr, TypeId tid) noexcept {
    const TypeEntry &e = tr.get(tid);
    if (e.kind == TypeKind::Pointer) return e.ptrInfo.isMutable;
    if (e.kind == TypeKind::Slice) return e.sliceInfo.isMutable;
    return false;
}

hir::MemoryEffectKind joinEffect(hir::MemoryEffectKind a, hir::MemoryEffectKind b) noexcept {
    using E = hir::MemoryEffectKind;
    if (a == E::GlobalEffect || b == E::GlobalEffect) return E::GlobalEffect;
    if (a == E::ArgMemReadWrite || b == E::ArgMemReadWrite) return E::ArgMemReadWrite;
    if (a == E::ReadOnly && (b == E::ArgMemRead || b == E::ReadOnly || b == E::Pure)) {
        return E::ReadOnly;
    }
    if (b == E::ReadOnly && (a == E::ArgMemRead || a == E::ReadOnly || a == E::Pure)) {
        return E::ReadOnly;
    }
    if (a == E::ArgMemRead || b == E::ArgMemRead) return E::ArgMemRead;
    return E::Pure;
}

const char *effectKindName(hir::MemoryEffectKind e) noexcept {
    switch (e) {
    case hir::MemoryEffectKind::Pure: return "Pure";
    case hir::MemoryEffectKind::ReadOnly: return "ReadOnly";
    case hir::MemoryEffectKind::ArgMemRead: return "ArgMemRead";
    case hir::MemoryEffectKind::ArgMemReadWrite: return "ArgMemReadWrite";
    case hir::MemoryEffectKind::GlobalEffect: return "GlobalEffect";
    }
    return "GlobalEffect";
}

const char *parallelKindName(hir::ParallelKind k) noexcept {
    switch (k) {
    case hir::ParallelKind::Unknown: return "Unknown";
    case hir::ParallelKind::Independent: return "PAR-PROVED: Independent";
    case hir::ParallelKind::Reduction: return "PAR-PROVED: Reduction";
    case hir::ParallelKind::Sequential: return "SEQ";
    }
    return "Unknown";
}

const char *dropElisionName(hir::DropElision d) noexcept {
    switch (d) {
    case hir::DropElision::Dynamic: return "Dynamic";
    case hir::DropElision::AlwaysLive: return "AlwaysLive (flag-elided)";
    case hir::DropElision::AlwaysMoved: return "AlwaysMoved (drop-elided)";
    }
    return "Dynamic";
}

// ============================================================================
// Structured Place & Symbolic Range Separation Algebra (Three-Valued)
// ============================================================================

enum class SepResult : uint8_t {
    Disjoint,
    MayAlias,
    MustOverlap,
};

struct SymbolicBound {
    enum class Kind : uint8_t {
        Unknown = 0,
        Const,
        LocalPlus, // local + offset
        End,       // container.len
    };
    Kind kind = Kind::Unknown;
    int64_t constant = 0;
    hir::LocalId local = hir::kInvalidLocalId;
    int64_t offset = 0;

    static SymbolicBound makeConst(int64_t c) noexcept {
        SymbolicBound b;
        b.kind = Kind::Const;
        b.constant = c;
        return b;
    }
    static SymbolicBound makeLocalPlus(hir::LocalId l, int64_t off) noexcept {
        SymbolicBound b;
        b.kind = Kind::LocalPlus;
        b.local = l;
        b.offset = off;
        return b;
    }
    static SymbolicBound makeEnd() noexcept {
        SymbolicBound b;
        b.kind = Kind::End;
        return b;
    }
};

// Returns true iff we can prove a <= b mathematically.
bool proveBoundLE(const SymbolicBound &a, const SymbolicBound &b) noexcept {
    if (a.kind == SymbolicBound::Kind::Const && b.kind == SymbolicBound::Kind::Const) {
        return a.constant <= b.constant;
    }
    if (a.kind == SymbolicBound::Kind::LocalPlus && b.kind == SymbolicBound::Kind::LocalPlus &&
        a.local == b.local) {
        return a.offset <= b.offset;
    }
    // 0 <= End is always true for valid slices (non-negative length)
    if (a.kind == SymbolicBound::Kind::Const && a.constant <= 0 &&
        b.kind == SymbolicBound::Kind::End) {
        return true;
    }
    return false;
}

// Returns true iff we can prove a < b mathematically.
bool proveBoundLT(const SymbolicBound &a, const SymbolicBound &b) noexcept {
    if (a.kind == SymbolicBound::Kind::Const && b.kind == SymbolicBound::Kind::Const) {
        return a.constant < b.constant;
    }
    if (a.kind == SymbolicBound::Kind::LocalPlus && b.kind == SymbolicBound::Kind::LocalPlus &&
        a.local == b.local) {
        return a.offset < b.offset;
    }
    return false;
}

SymbolicBound extractSymbolicBound(const hir::Expr *expr) noexcept {
    if (!expr) return SymbolicBound{};
    if (const auto *ic = std::get_if<hir::IntConst>(&expr->node)) {
        return SymbolicBound::makeConst(static_cast<int64_t>(ic->bits));
    }
    if (const auto *lr = std::get_if<hir::LocalRef>(&expr->node)) {
        return SymbolicBound::makeLocalPlus(lr->local, 0);
    }
    if (const auto *un = std::get_if<hir::UnaryExpr>(&expr->node)) {
        if (un->op == ast::UnaryOp::Neg && un->operand) {
            if (const auto *ic = std::get_if<hir::IntConst>(&un->operand->node)) {
                return SymbolicBound::makeConst(-static_cast<int64_t>(ic->bits));
            }
        }
    }
    if (const auto *bin = std::get_if<hir::BinaryExpr>(&expr->node)) {
        if (bin->op == ast::BinaryOp::Add || bin->op == ast::BinaryOp::Sub) {
            const SymbolicBound lhs = extractSymbolicBound(bin->lhs.get());
            const SymbolicBound rhs = extractSymbolicBound(bin->rhs.get());
            const int64_t sign = (bin->op == ast::BinaryOp::Add) ? 1 : -1;
            if (lhs.kind == SymbolicBound::Kind::Const && rhs.kind == SymbolicBound::Kind::Const) {
                return SymbolicBound::makeConst(lhs.constant + sign * rhs.constant);
            }
            if (lhs.kind == SymbolicBound::Kind::LocalPlus &&
                rhs.kind == SymbolicBound::Kind::Const) {
                return SymbolicBound::makeLocalPlus(lhs.local, lhs.offset + sign * rhs.constant);
            }
            if (bin->op == ast::BinaryOp::Add && lhs.kind == SymbolicBound::Kind::Const &&
                rhs.kind == SymbolicBound::Kind::LocalPlus) {
                return SymbolicBound::makeLocalPlus(rhs.local, rhs.offset + lhs.constant);
            }
        }
    }
    return SymbolicBound{};
}

struct PlaceProj {
    enum class Kind : uint8_t {
        Field,
        ConstIndex,
        DynIndex,
        SliceRange,
    };
    Kind kind = Kind::Field;
    uint32_t fieldIndex = 0;
    int64_t constIndex = 0;
    hir::LocalId dynLocal = hir::kInvalidLocalId;
    int64_t dynOffset = 0;
    SymbolicBound sliceLo;
    SymbolicBound sliceHi;
};

struct AccessPlace {
    enum class RootKind : uint8_t {
        Unknown = 0,
        Local,
        Global,
        ZoneAlloc,
    };
    RootKind rootKind = RootKind::Unknown;
    hir::LocalId rootLocal = hir::kInvalidLocalId;
    hir::GlobalId rootGlobal = hir::kInvalidGlobalId;
    hir::ZoneId rootZone = hir::kInvalidZoneId;
    uint32_t allocSite = 0;
    bool viaDeref = false;
    std::vector<PlaceProj> projs;

    bool isKnown() const noexcept { return rootKind != RootKind::Unknown; }
};

SepResult compareSliceRanges(const PlaceProj &a, const PlaceProj &b) noexcept {
    // Disjoint if a.hi <= b.lo or b.hi <= a.lo
    if (proveBoundLE(a.sliceHi, b.sliceLo) || proveBoundLE(b.sliceHi, a.sliceLo)) {
        return SepResult::Disjoint;
    }
    // Definite overlap if a.lo < b.hi and b.lo < a.hi
    if (proveBoundLT(a.sliceLo, b.sliceHi) && proveBoundLT(b.sliceLo, a.sliceHi)) {
        return SepResult::MustOverlap;
    }
    // Special case: [0..mid] vs [mid - 1..end] where b.lo < a.hi and a.lo == 0
    if (a.sliceLo.kind == SymbolicBound::Kind::Const && a.sliceLo.constant == 0 &&
        b.sliceHi.kind == SymbolicBound::Kind::End && proveBoundLT(b.sliceLo, a.sliceHi)) {
        return SepResult::MustOverlap;
    }
    if (b.sliceLo.kind == SymbolicBound::Kind::Const && b.sliceLo.constant == 0 &&
        a.sliceHi.kind == SymbolicBound::Kind::End && proveBoundLT(a.sliceLo, b.sliceHi)) {
        return SepResult::MustOverlap;
    }
    return SepResult::MayAlias;
}

SepResult comparePlaces(const AccessPlace &a, const AccessPlace &b) noexcept {
    if (!a.isKnown() || !b.isKnown()) return SepResult::MayAlias;
    if (a.rootKind != b.rootKind) return SepResult::Disjoint;
    if (a.rootKind == AccessPlace::RootKind::Local && a.rootLocal != b.rootLocal) {
        return SepResult::Disjoint;
    }
    if (a.rootKind == AccessPlace::RootKind::Global && a.rootGlobal != b.rootGlobal) {
        return SepResult::Disjoint;
    }
    if (a.rootKind == AccessPlace::RootKind::ZoneAlloc &&
        (a.rootZone != b.rootZone || a.allocSite != b.allocSite)) {
        return SepResult::Disjoint;
    }

    const size_t minLen = std::min(a.projs.size(), b.projs.size());
    for (size_t i = 0; i < minLen; ++i) {
        const PlaceProj &pa = a.projs[i];
        const PlaceProj &pb = b.projs[i];
        if (pa.kind == PlaceProj::Kind::Field && pb.kind == PlaceProj::Kind::Field) {
            if (pa.fieldIndex != pb.fieldIndex) return SepResult::Disjoint;
            continue;
        }
        if (pa.kind == PlaceProj::Kind::ConstIndex && pb.kind == PlaceProj::Kind::ConstIndex) {
            if (pa.constIndex != pb.constIndex) return SepResult::Disjoint;
            continue;
        }
        if (pa.kind == PlaceProj::Kind::DynIndex && pb.kind == PlaceProj::Kind::DynIndex) {
            if (pa.dynLocal == pb.dynLocal && pa.dynLocal != hir::kInvalidLocalId) {
                if (pa.dynOffset != pb.dynOffset) return SepResult::Disjoint;
                continue;
            }
            return SepResult::MayAlias;
        }
        if ((pa.kind == PlaceProj::Kind::ConstIndex && pb.kind == PlaceProj::Kind::DynIndex) ||
            (pa.kind == PlaceProj::Kind::DynIndex && pb.kind == PlaceProj::Kind::ConstIndex)) {
            return SepResult::MayAlias;
        }
        if (pa.kind == PlaceProj::Kind::SliceRange && pb.kind == PlaceProj::Kind::SliceRange) {
            const SepResult sr = compareSliceRanges(pa, pb);
            if (sr != SepResult::MustOverlap) return sr;
            continue;
        }
        if (pa.kind == PlaceProj::Kind::ConstIndex && pb.kind == PlaceProj::Kind::SliceRange) {
            const SymbolicBound idxB = SymbolicBound::makeConst(pa.constIndex);
            const SymbolicBound idxPlus1 = SymbolicBound::makeConst(pa.constIndex + 1);
            if (proveBoundLE(idxPlus1, pb.sliceLo) || proveBoundLE(pb.sliceHi, idxB)) {
                return SepResult::Disjoint;
            }
            if (proveBoundLE(pb.sliceLo, idxB) && proveBoundLT(idxB, pb.sliceHi)) {
                return SepResult::MustOverlap;
            }
            return SepResult::MayAlias;
        }
        if (pb.kind == PlaceProj::Kind::ConstIndex && pa.kind == PlaceProj::Kind::SliceRange) {
            const SymbolicBound idxB = SymbolicBound::makeConst(pb.constIndex);
            const SymbolicBound idxPlus1 = SymbolicBound::makeConst(pb.constIndex + 1);
            if (proveBoundLE(idxPlus1, pa.sliceLo) || proveBoundLE(pa.sliceHi, idxB)) {
                return SepResult::Disjoint;
            }
            if (proveBoundLE(pa.sliceLo, idxB) && proveBoundLT(idxB, pa.sliceHi)) {
                return SepResult::MustOverlap;
            }
            return SepResult::MayAlias;
        }
        return SepResult::MayAlias;
    }

    // Identical or one is a strict prefix of the other (e.g. `p` vs `p.x`, `arr` vs `arr[0..4]`)
    return SepResult::MustOverlap;
}

// ============================================================================
// Provenance Lattice (Pass 2: Lexical Region & Stack-Escape Prover)
// ============================================================================

struct ZoneTag {
    uint32_t depth = 0; // >= 1
    hir::ZoneId id = hir::kInvalidZoneId;
    std::string name;
};

struct Provenance {
    bool hasStackRef = false;
    Span stackSpan;
    std::vector<ZoneTag> zones;
    std::vector<uint32_t> paramOrigins;

    bool empty() const noexcept {
        return !hasStackRef && zones.empty() && paramOrigins.empty();
    }

    uint32_t maxZoneDepth() const noexcept {
        uint32_t m = 0;
        for (const auto &z : zones) {
            if (z.depth > m) m = z.depth;
        }
        return m;
    }

    const ZoneTag *deepestZone() const noexcept {
        const ZoneTag *best = nullptr;
        for (const auto &z : zones) {
            if (!best || z.depth > best->depth) best = &z;
        }
        return best;
    }

    bool mergeFrom(const Provenance &other) {
        bool changed = false;
        if (other.hasStackRef && !hasStackRef) {
            hasStackRef = true;
            stackSpan = other.stackSpan;
            changed = true;
        }
        for (const auto &z : other.zones) {
            bool found = false;
            for (const auto &ez : zones) {
                if (ez.depth == z.depth && ez.id == z.id) {
                    found = true;
                    break;
                }
            }
            if (!found) {
                zones.push_back(z);
                changed = true;
            }
        }
        for (uint32_t p : other.paramOrigins) {
            if (std::find(paramOrigins.begin(), paramOrigins.end(), p) == paramOrigins.end()) {
                paramOrigins.push_back(p);
                changed = true;
            }
        }
        return changed;
    }
};

// ============================================================================
// Pass 1: Interprocedural Effect, Capture, Return-Origin & Trap Inference
// ============================================================================

struct CallSiteArgPair {
    hir::FnId callee = hir::kInvalidFnId;
    uint32_t paramIdx = 0;
    bool nonDisjoint = false;
    bool fromGlobal = false;
};

void runEffectAndCaptureInference(hir::Program &program) {
    const size_t nFns = program.functions.size();
    program.fnMemorySummaries.assign(nFns, hir::FnMemorySummary{});

    // Initialize summaries
    for (size_t i = 0; i < nFns; ++i) {
        const auto &fn = program.functions[i];
        auto &sum = program.fnMemorySummaries[i];
        sum.fnId = fn.id;
        sum.params.resize(fn.paramTypes.size());
        for (size_t p = 0; p < fn.paramTypes.size(); ++p) {
            sum.params[p].isPointerOrSlice = isPointerOrSliceType(program.types, fn.paramTypes[p]);
        }
        if (fn.isExtern || !fn.hasBody) {
            static const std::unordered_set<std::string_view> kPureLibmExterns = {
                "sqrt", "sqrtf", "sin", "sinf", "cos", "cosf", "tan", "tanf",
                "asin", "asinf", "acos", "acosf", "atan", "atanf", "atan2", "atan2f",
                "sinh", "cosh", "tanh", "exp", "expf", "exp2", "log", "logf",
                "log2", "log10", "log10f", "pow", "powf", "cbrt", "hypot", "fmod",
                "floor", "floorf", "ceil", "ceilf", "round", "roundf", "trunc",
                "truncf", "fabs", "fabsf", "fma", "fmaf",
            };
            static const std::unordered_set<std::string_view> kReadOnlyStdlibExterns = {
                "strlen", "strnlen", "strcmp", "strncmp", "memcmp", "memchr", "strchr", "strrchr",
                "strstr", "bcmp",
            };
            static const std::unordered_set<std::string_view> kNonCapturingStdlibExterns = {
                "malloc",     "calloc",    "realloc",  "free",      "memcpy",   "memmove",
                "memset",     "memcmp",    "memchr",   "strlen",    "strnlen",  "strcmp",
                "strncmp",    "strcpy",    "strncpy",  "strcat",    "strncat",  "strchr",
                "strrchr",    "strstr",    "strtod",   "strtoll",   "strtoull", "strdup",
                "strndup",    "aligned_alloc",         "bzero",     "bcopy",    "bcmp",
                "printf",     "fprintf",   "sprintf",  "snprintf",  "vsnprintf","sscanf",
                "puts",       "fputs",     "fwrite",   "fread",     "fflush",   "fclose",
                "fopen",      "fseek",     "ftell",    "rewind",    "ferror",   "feof",
                "clearerr",   "fileno",    "remove",   "rename",    "getenv",   "system",
                "exit",       "abort",     "clock_gettime",         "gettimeofday",
                "time",       "localtime", "gmtime",   "read",      "write",    "pread",
                "pwrite",     "close",     "open",     "stat",      "fstat",    "lstat",
                "ioctl",      "fcntl",     "qsort",    "bsearch",
            };
            if (fn.isExtern && (fn.cAttrConst || kPureLibmExterns.count(fn.irName) > 0)) {
                sum.effect = hir::MemoryEffectKind::Pure;
                sum.canTrap = false;
            } else if (fn.isExtern &&
                       (fn.cAttrPure || kReadOnlyStdlibExterns.count(fn.irName) > 0)) {
                sum.effect = hir::MemoryEffectKind::ReadOnly;
                sum.canTrap = (kReadOnlyStdlibExterns.count(fn.irName) > 0);
                for (size_t p = 0; p < fn.paramTypes.size(); ++p) {
                    if (sum.params[p].isPointerOrSlice) {
                        sum.params[p].reads = true;
                        sum.params[p].writes = false;
                        sum.params[p].captured = false;
                        sum.params[p].usesPtrOffset = true;
                        sum.params[p].returned = false;
                    }
                }
            } else if (fn.isExtern && (fn.irName == "memcpy" || fn.irName == "memmove" ||
                                       fn.irName == "memset")) {
                sum.effect = hir::MemoryEffectKind::ArgMemReadWrite;
                sum.canTrap = true;
                for (size_t p = 0; p < fn.paramTypes.size(); ++p) {
                    if (!sum.params[p].isPointerOrSlice) continue;
                    sum.params[p].reads = (p == 1);
                    sum.params[p].writes = (p == 0);
                    sum.params[p].captured = false;
                    sum.params[p].usesPtrOffset = true;
                    sum.params[p].returned = (p == 0);
                }
            } else {
                sum.effect = hir::MemoryEffectKind::GlobalEffect;
                sum.canTrap = true;
                const bool knownNonCapturing =
                    fn.isExtern && kNonCapturingStdlibExterns.count(fn.irName) > 0;
                for (size_t p = 0; p < fn.paramTypes.size(); ++p) {
                    if (sum.params[p].isPointerOrSlice) {
                        sum.params[p].reads = true;
                        sum.params[p].writes = isMutablePtrOrSliceType(program.types, fn.paramTypes[p]);
                        sum.params[p].captured = !knownNonCapturing;
                        sum.params[p].usesPtrOffset = true;
                        // External C functions like fopen(path, mode) return a new handle, not path.
                        sum.params[p].returned = false;
                    }
                }
            }
        } else {
            sum.effect = hir::MemoryEffectKind::Pure;
            sum.canTrap = false;
        }
    }

    // Track address-taken functions (`hir::FnRef`)
    auto scanAddressTaken = [&](const hir::Expr &root, auto &&self) -> void {
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::FnRef>) {
                    if (n.fn < program.fnMemorySummaries.size()) {
                        program.fnMemorySummaries[n.fn].isAddressTaken = true;
                    }
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                    if (n.operand) self(*n.operand, self);
                } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                    if (n.operand) self(*n.operand, self);
                } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                    if (n.operand) self(*n.operand, self);
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                    if (n.base) self(*n.base, self);
                } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                    if (n.base) self(*n.base, self);
                } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                    for (const auto &el : n.elements) {
                        if (el) self(*el, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                    if (n.base) self(*n.base, self);
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.index) self(*n.index, self);
                } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.start) self(*n.start, self);
                    if (n.end) self(*n.end, self);
                } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                    for (const auto &[_, v] : n.fieldInits) {
                        if (v) self(*v, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                    if (n.tuplePayload) self(*n.tuplePayload, self);
                    for (const auto &[_, v] : n.fieldInits) {
                        if (v) self(*v, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                    for (const auto &el : n.elements) {
                        if (el) self(*el, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    if (n.lhs) self(*n.lhs, self);
                    if (n.rhs) self(*n.rhs, self);
                } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                    if (n.target) self(*n.target, self);
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    if (n.expr) self(*n.expr, self);
                } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                    if (n.callee) self(*n.callee, self);
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    for (const auto &st : n.stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            if (b->init) self(*b->init, self);
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (es->expr) self(*es->expr, self);
                        } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                            if (df->action) self(*df->action, self);
                        }
                    }
                    if (n.tail) self(*n.tail, self);
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    if (n.condition) self(*n.condition, self);
                    if (n.thenBranch) self(*n.thenBranch, self);
                    if (n.elseBranch) self(*n.elseBranch, self);
                } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                    for (const auto &arm : n.arms) {
                        if (arm.condition) self(*arm.condition, self);
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                    if (n.subject) self(*n.subject, self);
                    for (const auto &arm : n.arms) {
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                    if (n.condition) self(*n.condition, self);
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                    if (n.indexExpr) self(*n.indexExpr, self);
                    for (const auto &arm : n.arms) {
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                    if (n.target) self(*n.target, self);
                } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                    for (const auto &in : n.inputs) {
                        if (in) self(*in, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.offset) self(*n.offset, self);
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                    if (n.arg0) self(*n.arg0, self);
                    if (n.arg1) self(*n.arg1, self);
                }
            },
            root.node);
    };

    for (const auto &fn : program.functions) {
        if (fn.hasBody && fn.body) {
            scanAddressTaken(*fn.body, scanAddressTaken);
        }
    }

    // Fixed-point iteration across the call graph
    bool changed = true;
    uint32_t iters = 0;
    while (changed && iters < 32) {
        changed = false;
        ++iters;

        for (size_t fi = 0; fi < nFns; ++fi) {
            const auto &fn = program.functions[fi];
            if (fn.isExtern || !fn.hasBody || !fn.body) continue;

            auto &sum = program.fnMemorySummaries[fi];
            const hir::MemoryEffectKind prevEff = sum.effect;
            const bool prevTrap = sum.canTrap;
            const bool prevHasLoop = sum.hasLoop;
            const auto prevParams = sum.params;

            // Track which parameter indices each local may carry pointers from.
            std::vector<std::set<uint32_t>> localParamOrigins(fn.locals.size());
            for (const auto &loc : fn.locals) {
                if (loc.isParam && loc.paramIndex < fn.paramTypes.size() &&
                    typeContainsReference(program.types, loc.type)) {
                    localParamOrigins[loc.id].insert(loc.paramIndex);
                }
            }

            uint32_t fnZoneCount = 0;
            bool calledGlobalOrHeap = false;

            auto addEffect = [&](hir::MemoryEffectKind e) {
                sum.effect = joinEffect(sum.effect, e);
                if (e == hir::MemoryEffectKind::GlobalEffect) calledGlobalOrHeap = true;
            };

            auto markParamRead = [&](const std::set<uint32_t> &origins) {
                if (!origins.empty()) {
                    addEffect(hir::MemoryEffectKind::ArgMemRead);
                    for (uint32_t p : origins) {
                        if (p < sum.params.size()) sum.params[p].reads = true;
                    }
                } else {
                    addEffect(hir::MemoryEffectKind::ReadOnly);
                }
            };

            auto markParamWrite = [&](const std::set<uint32_t> &origins) {
                if (!origins.empty()) {
                    addEffect(hir::MemoryEffectKind::ArgMemReadWrite);
                    for (uint32_t p : origins) {
                        if (p < sum.params.size()) sum.params[p].writes = true;
                    }
                } else {
                    addEffect(hir::MemoryEffectKind::GlobalEffect);
                }
            };

            auto markParamCaptured = [&](const std::set<uint32_t> &origins) {
                for (uint32_t p : origins) {
                    if (p < sum.params.size()) sum.params[p].captured = true;
                }
            };

            auto markParamReturned = [&](const std::set<uint32_t> &origins) {
                for (uint32_t p : origins) {
                    if (p < sum.params.size()) sum.params[p].returned = true;
                }
            };

            auto markParamPtrOffset = [&](const std::set<uint32_t> &origins) {
                for (uint32_t p : origins) {
                    if (p < sum.params.size()) sum.params[p].usesPtrOffset = true;
                }
            };

            // Determine whether an expression writes to a local vs through a pointer/slice
            auto extractTargetOrigins = [&](const hir::Expr &target, auto &&evalFn)
                -> std::pair<bool, std::set<uint32_t>> {
                // Returns {isIndirectOrGlobal, paramOriginsOfContainer}
                const hir::Expr *cur = &target;
                while (cur) {
                    if (std::holds_alternative<hir::LocalRef>(cur->node)) {
                        return {false, {}};
                    }
                    if (std::holds_alternative<hir::GlobalRef>(cur->node)) {
                        return {true, {}};
                    }
                    if (const auto *d = std::get_if<hir::DerefExpr>(&cur->node)) {
                        return {true, d->operand ? evalFn(*d->operand, evalFn) : std::set<uint32_t>{}};
                    }
                    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                        if (fa->autoDeref) {
                            return {true, fa->base ? evalFn(*fa->base, evalFn) : std::set<uint32_t>{}};
                        }
                        cur = fa->base.get();
                        continue;
                    }
                    if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                        sum.canTrap = true;
                        if (ix->index) (void)evalFn(*ix->index, evalFn);
                        if (ix->autoDeref || program.types.isSlice(ix->containerType) ||
                            program.types.isStr(ix->containerType)) {
                            return {true, ix->base ? evalFn(*ix->base, evalFn) : std::set<uint32_t>{}};
                        }
                        cur = ix->base.get();
                        continue;
                    }
                    break;
                }
                return {true, {}};
            };

            auto eval = [&](const hir::Expr &e, auto &&self) -> std::set<uint32_t> {
                return std::visit(
                    [&](const auto &n) -> std::set<uint32_t> {
                        using T = std::decay_t<decltype(n)>;
                        if constexpr (std::is_same_v<T, hir::IntConst> ||
                                      std::is_same_v<T, hir::FloatConst> ||
                                      std::is_same_v<T, hir::BoolConst> ||
                                      std::is_same_v<T, hir::UnitConst> ||
                                      std::is_same_v<T, hir::NullConst> ||
                                      std::is_same_v<T, hir::StrConst> ||
                                      std::is_same_v<T, hir::FnRef> ||
                                      std::is_same_v<T, hir::ContinueExpr>) {
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                            if (n.local < localParamOrigins.size() &&
                                typeContainsReference(program.types, e.type)) {
                                return localParamOrigins[n.local];
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                            if (n.global < program.externGlobals.size() &&
                                program.externGlobals[n.global].isMutable) {
                                addEffect(hir::MemoryEffectKind::GlobalEffect);
                            } else {
                                addEffect(hir::MemoryEffectKind::ReadOnly);
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                            if (n.operand) (void)self(*n.operand, self);
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                            if (!n.operand) return {};
                            // If taking address of `*p` / `slice[i]` / `p.field`, preserve base param origin
                            const auto [indirect, origins] = extractTargetOrigins(*n.operand, self);
                            if (indirect) return origins;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                            if (!n.operand) return {};
                            auto orig = self(*n.operand, self);
                            markParamRead(orig);
                            if (typeContainsReference(program.types, e.type)) return orig;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                            if (!n.base) return {};
                            auto orig = self(*n.base, self);
                            if (n.autoDeref) markParamRead(orig);
                            if (typeContainsReference(program.types, e.type)) return orig;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                            if (!n.base) return {};
                            auto orig = self(*n.base, self);
                            if (n.autoDeref) markParamRead(orig);
                            if (typeContainsReference(program.types, e.type)) return orig;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                            std::set<uint32_t> out;
                            for (const auto &el : n.elements) {
                                if (el) {
                                    auto vo = self(*el, self);
                                    out.insert(vo.begin(), vo.end());
                                }
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                            if (!n.base) return {};
                            auto orig = self(*n.base, self);
                            if (n.autoDeref) markParamRead(orig);
                            if (n.isPtr) return orig;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                            sum.canTrap = true;
                            if (n.index) (void)self(*n.index, self);
                            auto orig = n.base ? self(*n.base, self) : std::set<uint32_t>{};
                            if (n.autoDeref || program.types.isSlice(n.containerType) ||
                                program.types.isStr(n.containerType)) {
                                markParamRead(orig);
                            }
                            if (typeContainsReference(program.types, e.type)) return orig;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                            sum.canTrap = true;
                            if (n.start) (void)self(*n.start, self);
                            if (n.end) (void)self(*n.end, self);
                            auto orig = n.base ? self(*n.base, self) : std::set<uint32_t>{};
                            if (n.autoDeref) markParamRead(orig);
                            return orig;
                        } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                            std::set<uint32_t> out;
                            for (const auto &[_, v] : n.fieldInits) {
                                if (v) {
                                    auto vo = self(*v, self);
                                    out.insert(vo.begin(), vo.end());
                                }
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                            std::set<uint32_t> out;
                            if (n.tuplePayload) {
                                auto vo = self(*n.tuplePayload, self);
                                out.insert(vo.begin(), vo.end());
                            }
                            for (const auto &[_, v] : n.fieldInits) {
                                if (v) {
                                    auto vo = self(*v, self);
                                    out.insert(vo.begin(), vo.end());
                                }
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                            std::set<uint32_t> out;
                            for (const auto &el : n.elements) {
                                if (el) {
                                    auto vo = self(*el, self);
                                    out.insert(vo.begin(), vo.end());
                                }
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                            return n.value ? self(*n.value, self) : std::set<uint32_t>{};
                        } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                            if (n.op == ast::BinaryOp::Div || n.op == ast::BinaryOp::Rem ||
                                n.op == ast::BinaryOp::Shl || n.op == ast::BinaryOp::Shr) {
                                sum.canTrap = true;
                            }
                            if (n.lhs) (void)self(*n.lhs, self);
                            if (n.rhs) (void)self(*n.rhs, self);
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                            std::set<uint32_t> valOrig =
                                n.value ? self(*n.value, self) : std::set<uint32_t>{};
                            if (n.op == ast::AssignOp::DivAssign ||
                                n.op == ast::AssignOp::RemAssign ||
                                n.op == ast::AssignOp::ShlAssign ||
                                n.op == ast::AssignOp::ShrAssign) {
                                sum.canTrap = true;
                            }
                            if (n.target) {
                                if (const auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
                                    if (lr->local < localParamOrigins.size()) {
                                        localParamOrigins[lr->local].insert(valOrig.begin(),
                                                                            valOrig.end());
                                    }
                                } else {
                                    const auto [indirect, targetOrig] =
                                        extractTargetOrigins(*n.target, self);
                                    if (indirect) {
                                        if (n.op != ast::AssignOp::Assign) {
                                            markParamRead(targetOrig);
                                        }
                                        markParamWrite(targetOrig);
                                        // Storing a param pointer into memory captures it!
                                        markParamCaptured(valOrig);
                                    }
                                }
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                            auto orig = n.expr ? self(*n.expr, self) : std::set<uint32_t>{};
                            if (program.types.isPointer(n.targetType)) return orig;
                            // Pointer-to-int cast can capture address
                            if (n.expr && program.types.isPointer(n.expr->type) &&
                                program.types.isConcreteInt(n.targetType)) {
                                markParamCaptured(orig);
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                            std::vector<std::set<uint32_t>> argOrigs;
                            argOrigs.reserve(n.args.size());
                            for (const auto &a : n.args) {
                                argOrigs.push_back(a ? self(*a, self) : std::set<uint32_t>{});
                            }
                            std::set<uint32_t> retOrig;
                            if (n.callee < program.fnMemorySummaries.size()) {
                                const auto &cs = program.fnMemorySummaries[n.callee];
                                if (cs.canTrap) sum.canTrap = true;
                                if (cs.hasLoop) sum.hasLoop = true;
                                if (cs.effect == hir::MemoryEffectKind::GlobalEffect) {
                                    addEffect(hir::MemoryEffectKind::GlobalEffect);
                                } else if (cs.effect == hir::MemoryEffectKind::ReadOnly) {
                                    addEffect(hir::MemoryEffectKind::ReadOnly);
                                }
                                for (size_t k = 0; k < argOrigs.size() && k < cs.params.size();
                                     ++k) {
                                    if (cs.params[k].reads) {
                                        if (!argOrigs[k].empty()) markParamRead(argOrigs[k]);
                                        else if (cs.effect != hir::MemoryEffectKind::Pure) {
                                            // Reading a local stack pointer is invisible outside fn
                                        }
                                    }
                                    if (cs.params[k].writes) {
                                        if (!argOrigs[k].empty()) markParamWrite(argOrigs[k]);
                                    }
                                    if (cs.params[k].captured) markParamCaptured(argOrigs[k]);
                                    if (cs.params[k].usesPtrOffset) markParamPtrOffset(argOrigs[k]);
                                    if (cs.params[k].returned) {
                                        retOrig.insert(argOrigs[k].begin(), argOrigs[k].end());
                                    }
                                }
                            } else {
                                addEffect(hir::MemoryEffectKind::GlobalEffect);
                                sum.canTrap = true;
                            }
                            return retOrig;
                        } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                            if (n.callee) (void)self(*n.callee, self);
                            for (const auto &a : n.args) {
                                if (a) markParamCaptured(self(*a, self));
                            }
                            addEffect(hir::MemoryEffectKind::GlobalEffect);
                            sum.canTrap = true;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                            for (const auto &st : n.stmts) {
                                if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                    auto vo = b->init ? self(*b->init, self) : std::set<uint32_t>{};
                                    if (b->local < localParamOrigins.size()) {
                                        localParamOrigins[b->local].insert(vo.begin(), vo.end());
                                    }
                                } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                    if (es->expr) (void)self(*es->expr, self);
                                } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                    if (df->action) (void)self(*df->action, self);
                                }
                            }
                            return n.tail ? self(*n.tail, self) : std::set<uint32_t>{};
                        } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                            if (n.condition) (void)self(*n.condition, self);
                            std::set<uint32_t> out;
                            if (n.thenBranch) {
                                auto t = self(*n.thenBranch, self);
                                out.insert(t.begin(), t.end());
                            }
                            if (n.elseBranch) {
                                auto el = self(*n.elseBranch, self);
                                out.insert(el.begin(), el.end());
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                            std::set<uint32_t> out;
                            for (const auto &arm : n.arms) {
                                if (arm.condition) (void)self(*arm.condition, self);
                                if (arm.body) {
                                    auto ao = self(*arm.body, self);
                                    out.insert(ao.begin(), ao.end());
                                }
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                            auto so = n.subject ? self(*n.subject, self) : std::set<uint32_t>{};
                            std::set<uint32_t> out;
                            for (const auto &arm : n.arms) {
                                if (arm.tupleBindLocal.has_value() &&
                                    *arm.tupleBindLocal < localParamOrigins.size()) {
                                    localParamOrigins[*arm.tupleBindLocal].insert(so.begin(),
                                                                                  so.end());
                                }
                                for (const auto &[_, lid] : arm.recordFieldBinds) {
                                    if (lid < localParamOrigins.size()) {
                                        localParamOrigins[lid].insert(so.begin(), so.end());
                                    }
                                }
                                if (arm.body) {
                                    auto ao = self(*arm.body, self);
                                    out.insert(ao.begin(), ao.end());
                                }
                            }
                            return out;
                        } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                            // Single linear pass (outer fixed-point handles convergence without 2^d blowup).
                            sum.hasLoop = true;
                            if (n.condition) (void)self(*n.condition, self);
                            if (n.body) (void)self(*n.body, self);
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                            if (n.value) (void)self(*n.value, self);
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                            if (n.value) {
                                auto ro = self(*n.value, self);
                                markParamReturned(ro);
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                            if (n.indexExpr) (void)self(*n.indexExpr, self);
                            for (const auto &arm : n.arms) {
                                if (arm.body) (void)self(*arm.body, self);
                            }
                            sum.canTrap = true;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                            if (n.target) (void)self(*n.target, self);
                            sum.canTrap = true;
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::DispatchAddrExpr>) {
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                            for (const auto &in : n.inputs) {
                                if (in) markParamCaptured(self(*in, self));
                            }
                            if (n.hasSideEffects) {
                                addEffect(hir::MemoryEffectKind::GlobalEffect);
                                sum.canTrap = true;
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                            if (n.offset) (void)self(*n.offset, self);
                            auto bo = n.base ? self(*n.base, self) : std::set<uint32_t>{};
                            markParamPtrOffset(bo);
                            return bo;
                        } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                            std::vector<std::set<uint32_t>> aOrigs;
                            for (const auto &a : n.args) {
                                aOrigs.push_back(a ? self(*a, self) : std::set<uint32_t>{});
                            }
                            switch (n.kind) {
                            case hir::IntrinsicKind::SliceFromRaw:
                            case hir::IntrinsicKind::StrFromRaw:
                                sum.canTrap = true;
                                return aOrigs.empty() ? std::set<uint32_t>{} : aOrigs[0];
                            case hir::IntrinsicKind::PtrRead:
                            case hir::IntrinsicKind::PtrReadUnaligned:
                            case hir::IntrinsicKind::PtrReadNonTemporal:
                            case hir::IntrinsicKind::SimdLoad:
                            case hir::IntrinsicKind::SimdLoadUnaligned:
                            case hir::IntrinsicKind::SimdGather:
                                if (!aOrigs.empty()) markParamRead(aOrigs[0]);
                                return (typeContainsReference(program.types, e.type) &&
                                        !aOrigs.empty())
                                           ? aOrigs[0]
                                           : std::set<uint32_t>{};
                            case hir::IntrinsicKind::PtrWrite:
                            case hir::IntrinsicKind::PtrWriteUnaligned:
                            case hir::IntrinsicKind::PtrWriteNonTemporal:
                            case hir::IntrinsicKind::SimdStore:
                            case hir::IntrinsicKind::SimdStoreUnaligned:
                            case hir::IntrinsicKind::SimdStoreNonTemporal:
                                if (!aOrigs.empty()) markParamWrite(aOrigs[0]);
                                if (aOrigs.size() >= 2) markParamCaptured(aOrigs[1]);
                                return {};
                            case hir::IntrinsicKind::SimdScatter:
                                if (!aOrigs.empty()) markParamWrite(aOrigs[0]);
                                return {};
                            case hir::IntrinsicKind::MemCopy:
                            case hir::IntrinsicKind::MemMove:
                                if (!aOrigs.empty()) markParamWrite(aOrigs[0]);
                                if (aOrigs.size() >= 2) markParamRead(aOrigs[1]);
                                return {};
                            case hir::IntrinsicKind::MemSet:
                                if (!aOrigs.empty()) markParamWrite(aOrigs[0]);
                                return {};
                            case hir::IntrinsicKind::PtrReadVolatile:
                            case hir::IntrinsicKind::AtomicLoadSeqCst:
                            case hir::IntrinsicKind::AtomicLoadAcquire:
                            case hir::IntrinsicKind::AtomicLoadRelaxed:
                                if (!aOrigs.empty()) markParamRead(aOrigs[0]);
                                sum.canTrap = true;
                                addEffect(hir::MemoryEffectKind::GlobalEffect);
                                return (typeContainsReference(program.types, e.type) &&
                                        !aOrigs.empty())
                                           ? aOrigs[0]
                                           : std::set<uint32_t>{};
                            case hir::IntrinsicKind::PtrWriteVolatile:
                            case hir::IntrinsicKind::MemZeroSecure:
                            case hir::IntrinsicKind::DropInPlace:
                            case hir::IntrinsicKind::Forget:
                            case hir::IntrinsicKind::Trap:
                            case hir::IntrinsicKind::UnreachableUnchecked:
                            case hir::IntrinsicKind::CpuPause:
                            case hir::IntrinsicKind::CompilerFence:
                            case hir::IntrinsicKind::MemoryFence:
                            case hir::IntrinsicKind::BlackBox:
                            case hir::IntrinsicKind::AtomicStoreSeqCst:
                            case hir::IntrinsicKind::AtomicStoreRelease:
                            case hir::IntrinsicKind::AtomicStoreRelaxed:
                            case hir::IntrinsicKind::AtomicCasSeqCst:
                            case hir::IntrinsicKind::AtomicXchgSeqCst:
                            case hir::IntrinsicKind::AtomicFetchAdd:
                            case hir::IntrinsicKind::AtomicFetchSub:
                            case hir::IntrinsicKind::AtomicFetchAnd:
                            case hir::IntrinsicKind::AtomicFetchOr:
                            case hir::IntrinsicKind::AtomicFetchXor:
                                if (!aOrigs.empty()) markParamWrite(aOrigs[0]);
                                sum.canTrap = true;
                                addEffect(hir::MemoryEffectKind::GlobalEffect);
                                return {};
                            case hir::IntrinsicKind::ErrorTracePush:
                            case hir::IntrinsicKind::ErrorTraceDepth:
                            case hir::IntrinsicKind::ErrorTraceClear:
                            case hir::IntrinsicKind::ErrorTraceFile:
                            case hir::IntrinsicKind::ErrorTraceLine:
                            case hir::IntrinsicKind::ErrorTraceFunc:
                                addEffect(hir::MemoryEffectKind::GlobalEffect);
                                return {};
                            case hir::IntrinsicKind::AssumeAligned:
                                return aOrigs.empty() ? std::set<uint32_t>{} : aOrigs[0];
                            case hir::IntrinsicKind::PrefetchRead:
                            case hir::IntrinsicKind::PrefetchWrite:
                            case hir::IntrinsicKind::Assume:
                            case hir::IntrinsicKind::AssumeRange:
                            case hir::IntrinsicKind::ExpectLikely:
                            case hir::IntrinsicKind::ExpectUnlikely:
                            case hir::IntrinsicKind::SelectBranchless:
                            case hir::IntrinsicKind::CtSelect:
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
                            case hir::IntrinsicKind::SimdSplat:
                            case hir::IntrinsicKind::SimdFromArray:
                            case hir::IntrinsicKind::SimdToArray:
                            case hir::IntrinsicKind::SimdEq:
                            case hir::IntrinsicKind::SimdNe:
                            case hir::IntrinsicKind::SimdLt:
                            case hir::IntrinsicKind::SimdLe:
                            case hir::IntrinsicKind::SimdGt:
                            case hir::IntrinsicKind::SimdGe:
                            case hir::IntrinsicKind::SimdSelect:
                            case hir::IntrinsicKind::SimdBitmask:
                            case hir::IntrinsicKind::SimdAny:
                            case hir::IntrinsicKind::SimdAll:
                            case hir::IntrinsicKind::SimdFma:
                            case hir::IntrinsicKind::SimdSqrt:
                            case hir::IntrinsicKind::SimdAbs:
                            case hir::IntrinsicKind::SimdMin:
                            case hir::IntrinsicKind::SimdMax:
                            case hir::IntrinsicKind::SimdFloor:
                            case hir::IntrinsicKind::SimdCeil:
                            case hir::IntrinsicKind::SimdAddSat:
                            case hir::IntrinsicKind::SimdSubSat:
                            case hir::IntrinsicKind::SimdReduceAdd:
                            case hir::IntrinsicKind::SimdReduceMul:
                            case hir::IntrinsicKind::SimdReduceMin:
                            case hir::IntrinsicKind::SimdReduceMax:
                            case hir::IntrinsicKind::SimdReduceAnd:
                            case hir::IntrinsicKind::SimdReduceOr:
                            case hir::IntrinsicKind::SimdReduceXor:
                            case hir::IntrinsicKind::SimdShuffle:
                            case hir::IntrinsicKind::SimdBitcast:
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
                                // Pure / hint / SIMD / bit-manipulation / hardware math intrinsic.
                                return {};
                            }
                            return {};
                        } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                            ++fnZoneCount;
                            // Zone may spill to heap -> cannot be marked Pure/ReadOnly if spilling
                            sum.canTrap = true;
                            return n.body ? self(*n.body, self) : std::set<uint32_t>{};
                        } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                            if (n.kind != hir::ZoneOpKind::Used) {
                                sum.canTrap = true;
                            }
                            if (n.arg0) {
                                auto ao = self(*n.arg0, self);
                                if (n.kind == hir::ZoneOpKind::CopySlice) {
                                    markParamRead(ao);
                                }
                            }
                            if (n.arg1) (void)self(*n.arg1, self);
                            if (n.handleLocal < fn.locals.size() && fn.locals[n.handleLocal].isParam) {
                                const uint32_t pIdx = fn.locals[n.handleLocal].paramIndex;
                                if (n.kind != hir::ZoneOpKind::Used) {
                                    markParamWrite({pIdx});
                                    addEffect(hir::MemoryEffectKind::GlobalEffect);
                                    return {pIdx};
                                }
                                markParamRead({pIdx});
                            }
                            return {};
                        } else {
                            return {};
                        }
                    },
                    e.node);
            };

            auto bodyRetOrig = eval(*fn.body, eval);
            markParamReturned(bodyRetOrig);

            // Drop glue for Drop-needing locals may invoke Drop::drop (possible side effects).
            for (const auto &loc : fn.locals) {
                if (program.needsDrop(loc.type)) {
                    addEffect(hir::MemoryEffectKind::GlobalEffect);
                    sum.canTrap = true;
                    break;
                }
            }

            // LLVM `memory(argmem: ...)` is ONLY sound when pointer parameters do not themselves
            // point to structs/choices/pointers containing nested pointers (e.g. `*Expr`, `*Node`).
            bool hasNestedRefParam = false;
            for (TypeId pt : fn.paramTypes) {
                if (program.types.isPointer(pt)) {
                    const TypeId pointee = program.types.get(pt).ptrInfo.pointee;
                    if (typeContainsReference(program.types, pointee)) {
                        hasNestedRefParam = true;
                        break;
                    }
                } else if (program.types.isSlice(pt)) {
                    const TypeId elem = program.types.get(pt).sliceInfo.element;
                    if (typeContainsReference(program.types, elem)) {
                        hasNestedRefParam = true;
                        break;
                    }
                }
            }
            if (hasNestedRefParam) {
                if (sum.effect == hir::MemoryEffectKind::ArgMemRead) {
                    sum.effect = hir::MemoryEffectKind::ReadOnly;
                } else if (sum.effect == hir::MemoryEffectKind::ArgMemReadWrite) {
                    sum.effect = hir::MemoryEffectKind::GlobalEffect;
                }
            }

            sum.zoneCount = fnZoneCount;
            sum.usesZoneOnly = (fnZoneCount > 0 && !calledGlobalOrHeap);

            if (sum.effect != prevEff || sum.canTrap != prevTrap || sum.hasLoop != prevHasLoop) {
                changed = true;
            } else {
                for (size_t p = 0; p < sum.params.size(); ++p) {
                    if (sum.params[p].reads != prevParams[p].reads ||
                        sum.params[p].writes != prevParams[p].writes ||
                        sum.params[p].captured != prevParams[p].captured ||
                        sum.params[p].returned != prevParams[p].returned ||
                        sum.params[p].usesPtrOffset != prevParams[p].usesPtrOffset) {
                        changed = true;
                        break;
                    }
                }
            }
        }
    }
}

// ============================================================================
// Pass 2: Lexical Region (Zone) & Stack-Escape Prover (E4001)
// ============================================================================

void runEscapeProver(const hir::Program &program, DiagnosticEngine &diags) {
    const auto &tr = program.types;

    for (const auto &fn : program.functions) {
        if (fn.isExtern || !fn.hasBody || !fn.body) continue;

        std::vector<Provenance> localProv(fn.locals.size());
        std::vector<uint32_t> localZoneDepth(fn.locals.size(), 0);
        for (const auto &loc : fn.locals) {
            if (loc.isParam && loc.paramIndex < fn.paramTypes.size() &&
                typeContainsReference(tr, loc.type)) {
                localProv[loc.id].paramOrigins.push_back(loc.paramIndex);
            }
        }

        std::vector<ZoneTag> zoneStack;
        std::unordered_map<hir::ZoneId, uint32_t> zoneDepthById;
        std::unordered_map<hir::ZoneId, std::string> zoneNameById;
        std::unordered_map<hir::ZoneId, uint32_t> paramZoneParamIdxById;
        for (const auto &loc : fn.locals) {
            if (loc.isParam && tr.isZone(loc.type) && loc.boundZoneId != hir::kInvalidZoneId) {
                zoneDepthById[loc.boundZoneId] = 0;
                zoneNameById[loc.boundZoneId] = loc.name;
                paramZoneParamIdxById[loc.boundZoneId] = loc.paramIndex;
            }
        }
        uint32_t loopNestDepth = 0;

        auto currentZoneDepth = [&]() -> uint32_t {
            return zoneStack.empty() ? 0U : zoneStack.back().depth;
        };

        auto reportZoneEscape = [&](const ZoneTag &z, const std::string &ctx, Span sp) {
            diags.error("E4001",
                        "reference to lexical zone '" + z.name + "' cannot escape " + ctx, sp, {},
                        {"copy pure values out of the zone or allocate in an outer zone"});
        };

        auto reportStackEscape = [&](const Provenance &prov, const std::string &ctx, Span sp) {
            std::vector<DiagnosticNote> notes;
            if (prov.stackSpan.end > prov.stackSpan.begin) {
                notes.push_back(DiagnosticNote{"local address taken here", prov.stackSpan});
            }
            diags.error("E4001",
                        "reference to local stack variable cannot escape " + ctx, sp,
                        std::move(notes),
                        {"return the value directly instead of a pointer/slice to a local"});
        };

        // Determine if an addressable place is rooted at a local stack variable vs deref/global/param
        enum class TargetRootKind : uint8_t {
            LocalDirect,    // `x = ...` or `x.f = ...`
            StackDeref,     // `*p = ...` where `p` is a local pointer (not param/global)
            ParamOrGlobal,  // `GLOBAL = ...` or `*param = ...`
        };

        struct TargetInfo {
            TargetRootKind kind = TargetRootKind::LocalDirect;
            hir::LocalId local = hir::kInvalidLocalId;
            uint32_t containerZoneDepth = 0; // max zone depth that target can safely hold
            bool isGlobal = false;
        };

        auto eval = [&](const hir::Expr &e, bool checkErrors, auto &&self) -> Provenance {
            auto classifyPlaceForAddrOf = [&](const hir::Expr &place) -> Provenance {
                const hir::Expr *cur = &place;
                while (cur) {
                    if (const auto *lr = std::get_if<hir::LocalRef>(&cur->node)) {
                        // Taking `&local` — stack reference at depth of this function!
                        Provenance p;
                        p.hasStackRef = true;
                        p.stackSpan = e.span;
                        // If local itself was declared inside a zone, stack frame still outlives zone,
                        // wait: local's lifetime is its enclosing block/zone! Track zone depth too.
                        if (lr->local < localZoneDepth.size() && localZoneDepth[lr->local] > 0) {
                            const uint32_t zd = localZoneDepth[lr->local];
                            for (const auto &zt : zoneStack) {
                                if (zt.depth == zd) {
                                    p.zones.push_back(zt);
                                    break;
                                }
                            }
                        }
                        return p;
                    }
                    if (std::holds_alternative<hir::GlobalRef>(cur->node)) {
                        return Provenance{}; // static address is global
                    }
                    if (const auto *d = std::get_if<hir::DerefExpr>(&cur->node)) {
                        // `&(*ptr)` inherits provenance of `ptr` (NOT a new stack ref!)
                        return d->operand ? self(*d->operand, checkErrors, self) : Provenance{};
                    }
                    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                        if (fa->autoDeref) {
                            return fa->base ? self(*fa->base, checkErrors, self) : Provenance{};
                        }
                        cur = fa->base.get();
                        continue;
                    }
                    if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                        if (ti->autoDeref) {
                            return ti->base ? self(*ti->base, checkErrors, self) : Provenance{};
                        }
                        cur = ti->base.get();
                        continue;
                    }
                    if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                        if (ix->index) (void)self(*ix->index, checkErrors, self);
                        if (ix->autoDeref || tr.isSlice(ix->containerType) ||
                            tr.isStr(ix->containerType)) {
                            return ix->base ? self(*ix->base, checkErrors, self) : Provenance{};
                        }
                        cur = ix->base.get();
                        continue;
                    }
                    break;
                }
                return Provenance{};
            };

            auto classifyAssignTarget = [&](const hir::Expr &target) -> TargetInfo {
                TargetInfo ti;
                const hir::Expr *cur = &target;
                while (cur) {
                    if (const auto *lr = std::get_if<hir::LocalRef>(&cur->node)) {
                        ti.kind = TargetRootKind::LocalDirect;
                        ti.local = lr->local;
                        ti.containerZoneDepth =
                            (lr->local < localZoneDepth.size()) ? localZoneDepth[lr->local] : 0;
                        return ti;
                    }
                    if (std::holds_alternative<hir::GlobalRef>(cur->node)) {
                        ti.kind = TargetRootKind::ParamOrGlobal;
                        ti.isGlobal = true;
                        ti.containerZoneDepth = 0;
                        return ti;
                    }
                    if (const auto *d = std::get_if<hir::DerefExpr>(&cur->node)) {
                        Provenance bp =
                            d->operand ? self(*d->operand, checkErrors, self) : Provenance{};
                        if (!bp.paramOrigins.empty() || bp.empty()) {
                            ti.kind = TargetRootKind::ParamOrGlobal;
                            ti.containerZoneDepth = bp.maxZoneDepth();
                        } else {
                            ti.kind = TargetRootKind::StackDeref;
                            ti.containerZoneDepth = bp.maxZoneDepth();
                        }
                        return ti;
                    }
                    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                        if (fa->autoDeref) {
                            Provenance bp =
                                fa->base ? self(*fa->base, checkErrors, self) : Provenance{};
                            ti.kind = (!bp.paramOrigins.empty() || bp.empty())
                                          ? TargetRootKind::ParamOrGlobal
                                          : TargetRootKind::StackDeref;
                            ti.containerZoneDepth = bp.maxZoneDepth();
                            return ti;
                        }
                        cur = fa->base.get();
                        continue;
                    }
                    if (const auto *tx = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                        if (tx->autoDeref) {
                            Provenance bp =
                                tx->base ? self(*tx->base, checkErrors, self) : Provenance{};
                            ti.kind = (!bp.paramOrigins.empty() || bp.empty())
                                          ? TargetRootKind::ParamOrGlobal
                                          : TargetRootKind::StackDeref;
                            ti.containerZoneDepth = bp.maxZoneDepth();
                            return ti;
                        }
                        cur = tx->base.get();
                        continue;
                    }
                    if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                        if (ix->index) (void)self(*ix->index, checkErrors, self);
                        if (ix->autoDeref || tr.isSlice(ix->containerType) ||
                            tr.isStr(ix->containerType)) {
                            Provenance bp =
                                ix->base ? self(*ix->base, checkErrors, self) : Provenance{};
                            ti.kind = (!bp.paramOrigins.empty() || bp.empty())
                                          ? TargetRootKind::ParamOrGlobal
                                          : TargetRootKind::StackDeref;
                            ti.containerZoneDepth = bp.maxZoneDepth();
                            return ti;
                        }
                        cur = ix->base.get();
                        continue;
                    }
                    break;
                }
                return ti;
            };

            return std::visit(
                [&](const auto &n) -> Provenance {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::IntConst> ||
                                  std::is_same_v<T, hir::FloatConst> ||
                                  std::is_same_v<T, hir::BoolConst> ||
                                  std::is_same_v<T, hir::UnitConst> ||
                                  std::is_same_v<T, hir::NullConst> ||
                                  std::is_same_v<T, hir::StrConst> ||
                                  std::is_same_v<T, hir::GlobalRef> ||
                                  std::is_same_v<T, hir::FnRef> ||
                                  std::is_same_v<T, hir::ContinueExpr>) {
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        if (!typeContainsReference(tr, e.type)) return Provenance{};
                        if (n.local < localProv.size()) return localProv[n.local];
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        if (n.operand) (void)self(*n.operand, checkErrors, self);
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (!n.operand) return Provenance{};
                        Provenance p = classifyPlaceForAddrOf(*n.operand);
                        if (n.allowRvalueTemp && p.empty()) {
                            // Materializing an rvalue into a stack temp (`self.tmp`) produces a
                            // stack-scoped reference that must not escape this function or zone.
                            (void)self(*n.operand, checkErrors, self);
                            p.hasStackRef = true;
                            p.stackSpan = e.span;
                            if (!zoneStack.empty()) {
                                p.zones.push_back(zoneStack.back());
                            }
                        }
                        return p;
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        Provenance p =
                            n.operand ? self(*n.operand, checkErrors, self) : Provenance{};
                        if (!typeContainsReference(tr, e.type)) return Provenance{};
                        // Dereferencing a pointer-to-pointer or pointer-to-record:
                        // only propagate zone/param provenance (not stack ref of the outer pointer slot).
                        if (!p.paramOrigins.empty()) {
                            Provenance out;
                            out.paramOrigins = p.paramOrigins;
                            return out;
                        }
                        return p;
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        Provenance p = n.base ? self(*n.base, checkErrors, self) : Provenance{};
                        if (!typeContainsReference(tr, e.type)) return Provenance{};
                        return p;
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        Provenance p = n.base ? self(*n.base, checkErrors, self) : Provenance{};
                        if (!typeContainsReference(tr, e.type)) return Provenance{};
                        return p;
                    } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                        Provenance out;
                        for (const auto &el : n.elements) {
                            if (el) out.mergeFrom(self(*el, checkErrors, self));
                        }
                        return typeContainsReference(tr, e.type) ? out : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        Provenance p = n.base ? self(*n.base, checkErrors, self) : Provenance{};
                        return n.isPtr ? p : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        if (n.index) (void)self(*n.index, checkErrors, self);
                        Provenance p = n.base ? self(*n.base, checkErrors, self) : Provenance{};
                        if (!typeContainsReference(tr, e.type)) return Provenance{};
                        return p;
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        if (n.start) (void)self(*n.start, checkErrors, self);
                        if (n.end) (void)self(*n.end, checkErrors, self);
                        if (!n.base) return Provenance{};
                        if (!n.autoDeref && tr.isArray(n.baseContainerType)) {
                            return classifyPlaceForAddrOf(*n.base);
                        }
                        return self(*n.base, checkErrors, self);
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        Provenance out;
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) out.mergeFrom(self(*v, checkErrors, self));
                        }
                        return typeContainsReference(tr, e.type) ? out : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        Provenance out;
                        if (n.tuplePayload) out.mergeFrom(self(*n.tuplePayload, checkErrors, self));
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) out.mergeFrom(self(*v, checkErrors, self));
                        }
                        return typeContainsReference(tr, e.type) ? out : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                        Provenance out;
                        for (const auto &el : n.elements) {
                            if (el) out.mergeFrom(self(*el, checkErrors, self));
                        }
                        return typeContainsReference(tr, e.type) ? out : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                        Provenance out = n.value ? self(*n.value, checkErrors, self) : Provenance{};
                        return typeContainsReference(tr, e.type) ? out : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        if (n.lhs) (void)self(*n.lhs, checkErrors, self);
                        if (n.rhs) (void)self(*n.rhs, checkErrors, self);
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        Provenance vp = n.value ? self(*n.value, checkErrors, self) : Provenance{};
                        if (n.target) {
                            const TargetInfo ti = classifyAssignTarget(*n.target);
                            if (ti.kind == TargetRootKind::LocalDirect) {
                                if (checkErrors) {
                                    if (const ZoneTag *dz = vp.deepestZone()) {
                                        if (dz->depth > ti.containerZoneDepth) {
                                            reportZoneEscape(*dz,
                                                             "into outer variable '" +
                                                                 fn.locals[ti.local].name + "'",
                                                             e.span);
                                        }
                                    }
                                }
                                if (ti.local < localProv.size()) {
                                    localProv[ti.local].mergeFrom(vp);
                                }
                            } else if (ti.kind == TargetRootKind::ParamOrGlobal) {
                                if (checkErrors) {
                                    if (const ZoneTag *dz = vp.deepestZone()) {
                                        if (dz->depth > ti.containerZoneDepth) {
                                            reportZoneEscape(
                                                *dz,
                                                ti.isGlobal ? "into static global"
                                                            : "through outer pointer or parameter",
                                                e.span);
                                        }
                                    } else if (vp.hasStackRef) {
                                        reportStackEscape(
                                            vp,
                                            ti.isGlobal ? "into static global"
                                                        : "through parameter pointer",
                                            e.span);
                                    }
                                }
                            } else if (ti.kind == TargetRootKind::StackDeref) {
                                if (checkErrors) {
                                    if (const ZoneTag *dz = vp.deepestZone()) {
                                        if (dz->depth > ti.containerZoneDepth) {
                                            reportZoneEscape(*dz,
                                                             "through outer pointer or slice",
                                                             e.span);
                                        }
                                    }
                                }
                            }
                        }
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        Provenance p = n.expr ? self(*n.expr, checkErrors, self) : Provenance{};
                        return typeContainsReference(tr, e.type) ? p : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        std::vector<Provenance> argProvs;
                        argProvs.reserve(n.args.size());
                        for (const auto &a : n.args) {
                            argProvs.push_back(a ? self(*a, checkErrors, self) : Provenance{});
                        }
                        Provenance out;
                        if (n.callee < program.fnMemorySummaries.size()) {
                            const auto &cs = program.fnMemorySummaries[n.callee];
                            const bool calleeIsExtern = program.functions[n.callee].isExtern;
                            for (size_t k = 0; k < argProvs.size() && k < cs.params.size(); ++k) {
                                if (cs.params[k].returned) {
                                    out.mergeFrom(argProvs[k]);
                                }
                                // Check if a native Stag callee captures a zone/stack ref into global/outer mem
                                if (checkErrors && !calleeIsExtern && cs.params[k].captured) {
                                    // If callee writes to a global, zone/stack ref cannot be captured into it.
                                    if (cs.effect == hir::MemoryEffectKind::GlobalEffect) {
                                        if (const ZoneTag *dz = argProvs[k].deepestZone()) {
                                            reportZoneEscape(*dz,
                                                             "via capturing call to '" +
                                                                 program.functions[n.callee].name +
                                                                 "'",
                                                             n.args[k]->span);
                                        }
                                    }
                                }
                            }
                        }
                        return typeContainsReference(tr, e.type) ? out : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        if (n.callee) (void)self(*n.callee, checkErrors, self);
                        for (const auto &a : n.args) {
                            if (a) (void)self(*a, checkErrors, self);
                        }
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : n.stmts) {
                            if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->local < localZoneDepth.size()) {
                                    localZoneDepth[b->local] = currentZoneDepth();
                                }
                                Provenance vp =
                                    b->init ? self(*b->init, checkErrors, self) : Provenance{};
                                if (b->local < localProv.size()) {
                                    localProv[b->local] = std::move(vp);
                                }
                            } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) (void)self(*es->expr, checkErrors, self);
                            } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action) (void)self(*df->action, checkErrors, self);
                            }
                        }
                        return n.tail ? self(*n.tail, checkErrors, self) : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.condition) (void)self(*n.condition, checkErrors, self);
                        Provenance out;
                        if (n.thenBranch) out.mergeFrom(self(*n.thenBranch, checkErrors, self));
                        if (n.elseBranch) out.mergeFrom(self(*n.elseBranch, checkErrors, self));
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        Provenance out;
                        for (const auto &arm : n.arms) {
                            if (arm.condition) (void)self(*arm.condition, checkErrors, self);
                            if (arm.body) out.mergeFrom(self(*arm.body, checkErrors, self));
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        Provenance sp =
                            n.subject ? self(*n.subject, checkErrors, self) : Provenance{};
                        Provenance out;
                        for (const auto &arm : n.arms) {
                            if (arm.tupleBindLocal.has_value() &&
                                *arm.tupleBindLocal < localProv.size()) {
                                localZoneDepth[*arm.tupleBindLocal] = currentZoneDepth();
                                if (typeContainsReference(tr, fn.locals[*arm.tupleBindLocal].type)) {
                                    localProv[*arm.tupleBindLocal] = sp;
                                }
                            }
                            for (const auto &[_, lid] : arm.recordFieldBinds) {
                                if (lid < localProv.size()) {
                                    localZoneDepth[lid] = currentZoneDepth();
                                    if (typeContainsReference(tr, fn.locals[lid].type)) {
                                        localProv[lid] = sp;
                                    }
                                }
                            }
                            if (arm.body) out.mergeFrom(self(*arm.body, checkErrors, self));
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        // Only run silent pre-pass at outermost loop (O(2N) total, never 2^d exponential!).
                        if (loopNestDepth == 0) {
                            ++loopNestDepth;
                            if (n.condition) (void)self(*n.condition, false, self);
                            if (n.body) (void)self(*n.body, false, self);
                            --loopNestDepth;
                        }
                        ++loopNestDepth;
                        if (n.condition) (void)self(*n.condition, checkErrors, self);
                        if (n.body) (void)self(*n.body, checkErrors, self);
                        --loopNestDepth;
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                        if (n.value) (void)self(*n.value, checkErrors, self);
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                        if (n.value) {
                            Provenance rp = self(*n.value, checkErrors, self);
                            if (checkErrors && typeContainsReference(tr, n.value->type)) {
                                if (const ZoneTag *dz = rp.deepestZone()) {
                                    reportZoneEscape(*dz,
                                                     "via 'return' from function '" + fn.name + "'",
                                                     e.span);
                                } else if (rp.hasStackRef) {
                                    reportStackEscape(rp,
                                                      "via 'return' from function '" + fn.name +
                                                          "'",
                                                      e.span);
                                }
                            }
                        }
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                        if (n.indexExpr) (void)self(*n.indexExpr, checkErrors, self);
                        for (const auto &arm : n.arms) {
                            if (arm.body) (void)self(*arm.body, checkErrors, self);
                        }
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        if (n.target) (void)self(*n.target, checkErrors, self);
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::DispatchAddrExpr>) {
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &in : n.inputs) {
                            if (in) (void)self(*in, checkErrors, self);
                        }
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        if (n.offset) (void)self(*n.offset, checkErrors, self);
                        return n.base ? self(*n.base, checkErrors, self) : Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        std::vector<Provenance> aps;
                        for (const auto &a : n.args) {
                            aps.push_back(a ? self(*a, checkErrors, self) : Provenance{});
                        }
                        if (n.kind == hir::IntrinsicKind::SliceFromRaw ||
                            n.kind == hir::IntrinsicKind::StrFromRaw ||
                            n.kind == hir::IntrinsicKind::PtrRead ||
                            n.kind == hir::IntrinsicKind::PtrReadUnaligned ||
                            n.kind == hir::IntrinsicKind::PtrReadVolatile ||
                            n.kind == hir::IntrinsicKind::PtrReadNonTemporal ||
                            n.kind == hir::IntrinsicKind::AssumeAligned) {
                            if (!aps.empty() && typeContainsReference(tr, e.type)) return aps[0];
                        } else if ((n.kind == hir::IntrinsicKind::PtrWrite ||
                                    n.kind == hir::IntrinsicKind::PtrWriteUnaligned ||
                                    n.kind == hir::IntrinsicKind::PtrWriteVolatile ||
                                    n.kind == hir::IntrinsicKind::PtrWriteNonTemporal) &&
                                   aps.size() >= 2 && checkErrors) {
                            const uint32_t dstDepth = aps[0].maxZoneDepth();
                            if (const ZoneTag *dz = aps[1].deepestZone()) {
                                if (dz->depth > dstDepth) {
                                    reportZoneEscape(*dz, "via raw pointer write into outer memory",
                                                     e.span);
                                }
                            }
                        }
                        return Provenance{};
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        const uint32_t newDepth = currentZoneDepth() + 1;
                        ZoneTag zt{newDepth, n.id, n.name};
                        zoneStack.push_back(zt);
                        zoneDepthById[n.id] = newDepth;
                        zoneNameById[n.id] = n.name;
                        if (n.handleLocal < localProv.size()) {
                            localProv[n.handleLocal] = Provenance{};
                            localProv[n.handleLocal].zones.push_back(zt);
                        }

                        Provenance tailProv =
                            n.body ? self(*n.body, checkErrors, self) : Provenance{};

                        if (checkErrors && typeContainsReference(tr, e.type)) {
                            for (const auto &z : tailProv.zones) {
                                if (z.depth >= newDepth) {
                                    reportZoneEscape(z,
                                                     "out of 'zone " + n.name + "' block",
                                                     n.body ? n.body->span : e.span);
                                    break;
                                }
                            }
                        }

                        zoneStack.pop_back();
                        return tailProv;
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        const uint32_t zDepth = zoneDepthById[n.zoneId];
                        if (n.arg0) {
                            Provenance a0 = self(*n.arg0, checkErrors, self);
                            if (checkErrors && n.kind == hir::ZoneOpKind::New) {
                                if (const ZoneTag *dz = a0.deepestZone()) {
                                    if (dz->depth > zDepth) {
                                        reportZoneEscape(*dz,
                                                         "into outer zone '" +
                                                             zoneNameById[n.zoneId] + "'",
                                                         n.arg0->span);
                                    }
                                }
                            }
                        }
                        if (n.arg1) (void)self(*n.arg1, checkErrors, self);
                        if (n.kind == hir::ZoneOpKind::Used) {
                            return Provenance{};
                        }
                        Provenance zp;
                        if (auto pit = paramZoneParamIdxById.find(n.zoneId);
                            pit != paramZoneParamIdxById.end()) {
                            zp.paramOrigins.push_back(pit->second);
                        } else {
                            zp.zones.push_back(ZoneTag{zDepth, n.zoneId, zoneNameById[n.zoneId]});
                        }
                        return zp;
                    } else {
                        return Provenance{};
                    }
                },
                e.node);
        };

        Provenance bodyProv = eval(*fn.body, true, eval);
        if (typeContainsReference(tr, fn.returnType)) {
            if (const ZoneTag *dz = bodyProv.deepestZone()) {
                reportZoneEscape(*dz, "as return value of function '" + fn.name + "'",
                                 fn.body->span);
            } else if (bodyProv.hasStackRef) {
                reportStackEscape(bodyProv, "as return value of function '" + fn.name + "'",
                                  fn.body->span);
            }
        }
    }
}

// ============================================================================
// Pass 3: Three-Valued Place Separation & Non-Lexical Live-Borrow Prover (E4004)
// ============================================================================

void runSeparationAndBorrowProver(hir::Program &program, DiagnosticEngine &diags) {
    const auto &tr = program.types;
    const size_t nFns = program.functions.size();

    // Track per-(fnId, paramIdx) whether ANY call site passes a non-disjoint or global-derived arg.
    std::vector<std::vector<bool>> paramHasNonDisjointCall(nFns);
    std::vector<std::vector<bool>> paramHasGlobalCall(nFns);
    std::vector<uint32_t> fnCallCount(nFns, 0);
    for (size_t i = 0; i < nFns; ++i) {
        paramHasNonDisjointCall[i].assign(program.functions[i].paramTypes.size(), false);
        paramHasGlobalCall[i].assign(program.functions[i].paramTypes.size(), false);
    }

    for (const auto &fn : program.functions) {
        if (fn.isExtern || !fn.hasBody || !fn.body) continue;

        // Maps a pointer/slice local to the AccessPlace it currently aliases (for separation & NLL).
        std::vector<AccessPlace> localAlias(fn.locals.size());
        uint32_t nextZoneAllocSite = 1;

        auto extractPlace = [&](const hir::Expr &expr, bool resolveLocalAlias,
                                auto &&self) -> AccessPlace {
            if (const auto *lr = std::get_if<hir::LocalRef>(&expr.node)) {
                if (resolveLocalAlias && lr->local < localAlias.size() &&
                    localAlias[lr->local].isKnown()) {
                    return localAlias[lr->local];
                }
                AccessPlace p;
                p.rootKind = AccessPlace::RootKind::Local;
                p.rootLocal = lr->local;
                return p;
            }
            if (const auto *gr = std::get_if<hir::GlobalRef>(&expr.node)) {
                AccessPlace p;
                p.rootKind = AccessPlace::RootKind::Global;
                p.rootGlobal = gr->global;
                return p;
            }
            if (const auto *ao = std::get_if<hir::AddrOfExpr>(&expr.node)) {
                return ao->operand ? self(*ao->operand, true, self) : AccessPlace{};
            }
            if (const auto *dr = std::get_if<hir::DerefExpr>(&expr.node)) {
                AccessPlace p = dr->operand ? self(*dr->operand, true, self) : AccessPlace{};
                p.viaDeref = true;
                return p;
            }
            if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&expr.node)) {
                AccessPlace p = fa->base ? self(*fa->base, true, self) : AccessPlace{};
                if (fa->autoDeref) p.viaDeref = true;
                if (p.isKnown()) {
                    PlaceProj pr;
                    pr.kind = PlaceProj::Kind::Field;
                    pr.fieldIndex = fa->fieldIndex;
                    p.projs.push_back(pr);
                }
                return p;
            }
            if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&expr.node)) {
                AccessPlace p = ti->base ? self(*ti->base, true, self) : AccessPlace{};
                if (ti->autoDeref) p.viaDeref = true;
                if (p.isKnown()) {
                    PlaceProj pr;
                    pr.kind = PlaceProj::Kind::Field;
                    pr.fieldIndex = ti->index;
                    p.projs.push_back(pr);
                }
                return p;
            }
            if (const auto *sp = std::get_if<hir::SlicePropExpr>(&expr.node)) {
                if (sp->isPtr && sp->base) return self(*sp->base, true, self);
                return AccessPlace{};
            }
            if (const auto *ix = std::get_if<hir::IndexExpr>(&expr.node)) {
                AccessPlace p = ix->base ? self(*ix->base, true, self) : AccessPlace{};
                if (ix->autoDeref) p.viaDeref = true;
                if (p.isKnown()) {
                    const SymbolicBound idxB = extractSymbolicBound(ix->index.get());
                    PlaceProj pr;
                    if (idxB.kind == SymbolicBound::Kind::Const) {
                        pr.kind = PlaceProj::Kind::ConstIndex;
                        pr.constIndex = idxB.constant;
                    } else if (idxB.kind == SymbolicBound::Kind::LocalPlus) {
                        pr.kind = PlaceProj::Kind::DynIndex;
                        pr.dynLocal = idxB.local;
                        pr.dynOffset = idxB.offset;
                    } else {
                        pr.kind = PlaceProj::Kind::DynIndex;
                        pr.dynLocal = hir::kInvalidLocalId;
                    }
                    p.projs.push_back(pr);
                }
                return p;
            }
            if (const auto *sl = std::get_if<hir::SliceExpr>(&expr.node)) {
                AccessPlace p = sl->base ? self(*sl->base, true, self) : AccessPlace{};
                if (sl->autoDeref) p.viaDeref = true;
                if (p.isKnown()) {
                    PlaceProj pr;
                    pr.kind = PlaceProj::Kind::SliceRange;
                    pr.sliceLo =
                        sl->start ? extractSymbolicBound(sl->start.get()) : SymbolicBound::makeConst(0);
                    pr.sliceHi =
                        sl->end ? extractSymbolicBound(sl->end.get()) : SymbolicBound::makeEnd();
                    if (sl->inclusive) {
                        if (pr.sliceHi.kind == SymbolicBound::Kind::Const) {
                            pr.sliceHi.constant += 1;
                        } else if (pr.sliceHi.kind == SymbolicBound::Kind::LocalPlus) {
                            pr.sliceHi.offset += 1;
                        }
                    }
                    p.projs.push_back(pr);
                }
                return p;
            }
            if (const auto *zo = std::get_if<hir::ZoneOpExpr>(&expr.node)) {
                if (zo->kind != hir::ZoneOpKind::Used) {
                    AccessPlace p;
                    p.rootKind = AccessPlace::RootKind::ZoneAlloc;
                    p.rootZone = zo->zoneId;
                    p.allocSite = nextZoneAllocSite++;
                    return p;
                }
            }
            return AccessPlace{};
        };

        auto exprMentionsLocal = [&](const hir::Expr &e, hir::LocalId target, auto &&self) -> bool {
            return std::visit(
                [&](const auto &n) -> bool {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        return n.local == target;
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        return n.operand && self(*n.operand, target, self);
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        return n.operand && self(*n.operand, target, self);
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        return n.operand && self(*n.operand, target, self);
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        return n.base && self(*n.base, target, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        return n.base && self(*n.base, target, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el && self(*el, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        return n.base && self(*n.base, target, self);
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        return (n.base && self(*n.base, target, self)) ||
                               (n.index && self(*n.index, target, self));
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        return (n.base && self(*n.base, target, self)) ||
                               (n.start && self(*n.start, target, self)) ||
                               (n.end && self(*n.end, target, self));
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v && self(*v, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        if (n.tuplePayload && self(*n.tuplePayload, target, self)) return true;
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v && self(*v, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el && self(*el, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                        return n.value && self(*n.value, target, self);
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        return (n.lhs && self(*n.lhs, target, self)) ||
                               (n.rhs && self(*n.rhs, target, self));
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        return (n.target && self(*n.target, target, self)) ||
                               (n.value && self(*n.value, target, self));
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        return n.expr && self(*n.expr, target, self);
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        for (const auto &a : n.args) {
                            if (a && self(*a, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        if (n.callee && self(*n.callee, target, self)) return true;
                        for (const auto &a : n.args) {
                            if (a && self(*a, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : n.stmts) {
                            if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->init && self(*b->init, target, self)) return true;
                            } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr && self(*es->expr, target, self)) return true;
                            } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action && self(*df->action, target, self)) return true;
                            }
                        }
                        return n.tail && self(*n.tail, target, self);
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        return (n.condition && self(*n.condition, target, self)) ||
                               (n.thenBranch && self(*n.thenBranch, target, self)) ||
                               (n.elseBranch && self(*n.elseBranch, target, self));
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : n.arms) {
                            if ((arm.condition && self(*arm.condition, target, self)) ||
                                (arm.body && self(*arm.body, target, self))) {
                                return true;
                            }
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject && self(*n.subject, target, self)) return true;
                        for (const auto &arm : n.arms) {
                            if (arm.body && self(*arm.body, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        return (n.condition && self(*n.condition, target, self)) ||
                               (n.body && self(*n.body, target, self));
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                        return n.value && self(*n.value, target, self);
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                        return n.value && self(*n.value, target, self);
                    } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                        if (n.indexExpr && self(*n.indexExpr, target, self)) return true;
                        for (const auto &arm : n.arms) {
                            if (arm.body && self(*arm.body, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        return n.target && self(*n.target, target, self);
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &in : n.inputs) {
                            if (in && self(*in, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        return (n.base && self(*n.base, target, self)) ||
                               (n.offset && self(*n.offset, target, self));
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        for (const auto &a : n.args) {
                            if (a && self(*a, target, self)) return true;
                        }
                        return false;
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        return n.body && self(*n.body, target, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        return (n.arg0 && self(*n.arg0, target, self)) ||
                               (n.arg1 && self(*n.arg1, target, self));
                    } else {
                        return false;
                    }
                },
                e.node);
        };

        struct ActiveBorrow {
            hir::LocalId borrowVar = hir::kInvalidLocalId;
            AccessPlace targetPlace;
            bool isMut = false;
            Span borrowSpan;
            size_t lastUseIdx = 0; // statement index in block (stmts.size() == tail)
            bool active = true;
        };

        // Extract syntactic base LocalId WITHOUT alias substitution (to recognize access THROUGH a borrow var).
        auto syntacticRootLocal = [](const hir::Expr &expr) -> hir::LocalId {
            const hir::Expr *cur = &expr;
            while (cur) {
                if (const auto *lr = std::get_if<hir::LocalRef>(&cur->node)) return lr->local;
                if (const auto *ao = std::get_if<hir::AddrOfExpr>(&cur->node)) {
                    cur = ao->operand.get();
                } else if (const auto *dr = std::get_if<hir::DerefExpr>(&cur->node)) {
                    cur = dr->operand.get();
                } else if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                    cur = fa->base.get();
                } else if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                    cur = ti->base.get();
                } else if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                    cur = ix->base.get();
                } else if (const auto *sl = std::get_if<hir::SliceExpr>(&cur->node)) {
                    cur = sl->base.get();
                } else {
                    break;
                }
            }
            return hir::kInvalidLocalId;
        };

        // Check direct reads/writes/borrows in an expression against active borrows
        auto checkBorrowConflicts = [&](const hir::Expr &e,
                                        const std::vector<ActiveBorrow> &activeBorrows,
                                        size_t curStmtIdx, auto &&self) -> void {
            if (activeBorrows.empty()) return;

            auto checkPlaceAccess = [&](const AccessPlace &acc, bool isWrite, Span sp,
                                        hir::LocalId accessingLocal) {
                if (!acc.isKnown()) return;
                for (const auto &ab : activeBorrows) {
                    if (!ab.active || curStmtIdx >= ab.lastUseIdx) continue;
                    // Access through the borrow variable itself (`*pm`, `pm.x`, `s[0]`) is always allowed!
                    if (accessingLocal == ab.borrowVar) continue;
                    if (!ab.isMut && !isWrite) continue;
                    if (comparePlaces(acc, ab.targetPlace) == SepResult::MustOverlap) {
                        const std::string targetName =
                            (ab.targetPlace.rootKind == AccessPlace::RootKind::Local &&
                             ab.targetPlace.rootLocal < fn.locals.size())
                                ? fn.locals[ab.targetPlace.rootLocal].name
                                : "<place>";
                        const std::string bName = (ab.borrowVar < fn.locals.size())
                                                      ? fn.locals[ab.borrowVar].name
                                                      : "<borrow>";
                        diags.error("E4004",
                                    std::string(isWrite ? "cannot mutate '" : "cannot access '") +
                                        targetName + "' while " +
                                        (ab.isMut ? "mutable" : "shared") + " borrow '" + bName +
                                        "' is still active",
                                    sp,
                                    {DiagnosticNote{"active borrow created here", ab.borrowSpan}},
                                    {"finish using '" + bName + "' before accessing '" +
                                     targetName + "' directly"});
                        return;
                    }
                }
            };

            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (n.value) self(*n.value, activeBorrows, curStmtIdx, self);
                        if (n.target) {
                            // If reassigning the borrow variable itself (`var r = &mut y`), skip conflict check
                            if (const auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
                                bool isBorrowVarRebind = false;
                                for (const auto &ab : activeBorrows) {
                                    if (ab.borrowVar == lr->local) {
                                        isBorrowVarRebind = true;
                                        break;
                                    }
                                }
                                if (isBorrowVarRebind) return;
                            }
                            const hir::LocalId rootLoc = syntacticRootLocal(*n.target);
                            AccessPlace tp = extractPlace(*n.target, false, extractPlace);
                            checkPlaceAccess(tp, true, n.target->span, rootLoc);
                        }
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (n.operand) {
                            const bool isMut = isMutablePtrOrSliceType(tr, e.type);
                            const hir::LocalId rootLoc = syntacticRootLocal(*n.operand);
                            AccessPlace ap = extractPlace(*n.operand, false, extractPlace);
                            checkPlaceAccess(ap, isMut, e.span, rootLoc);
                        }
                    } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        AccessPlace lp;
                        lp.rootKind = AccessPlace::RootKind::Local;
                        lp.rootLocal = n.local;
                        checkPlaceAccess(lp, false, e.span, n.local);
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        if (n.operand) self(*n.operand, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        if (n.operand) self(*n.operand, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        if (n.base) self(*n.base, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        if (n.base) self(*n.base, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, activeBorrows, curStmtIdx, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        if (n.base) self(*n.base, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        if (n.base) self(*n.base, activeBorrows, curStmtIdx, self);
                        if (n.index) self(*n.index, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        if (n.base) {
                            const bool isMut = isMutablePtrOrSliceType(tr, e.type);
                            const hir::LocalId rootLoc = syntacticRootLocal(*n.base);
                            AccessPlace sp = extractPlace(e, false, extractPlace);
                            checkPlaceAccess(sp, isMut, e.span, rootLoc);
                        }
                        if (n.start) self(*n.start, activeBorrows, curStmtIdx, self);
                        if (n.end) self(*n.end, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        if (n.lhs) self(*n.lhs, activeBorrows, curStmtIdx, self);
                        if (n.rhs) self(*n.rhs, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        for (const auto &a : n.args) {
                            if (a) self(*a, activeBorrows, curStmtIdx, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        if (n.callee) self(*n.callee, activeBorrows, curStmtIdx, self);
                        for (const auto &a : n.args) {
                            if (a) self(*a, activeBorrows, curStmtIdx, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        if (n.expr) self(*n.expr, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, activeBorrows, curStmtIdx, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        if (n.tuplePayload) self(*n.tuplePayload, activeBorrows, curStmtIdx, self);
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, activeBorrows, curStmtIdx, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, activeBorrows, curStmtIdx, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.condition) self(*n.condition, activeBorrows, curStmtIdx, self);
                        if (n.thenBranch) self(*n.thenBranch, activeBorrows, curStmtIdx, self);
                        if (n.elseBranch) self(*n.elseBranch, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                        if (n.value) self(*n.value, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                        if (n.value) self(*n.value, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        if (n.body) self(*n.body, activeBorrows, curStmtIdx, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        if (n.arg0) self(*n.arg0, activeBorrows, curStmtIdx, self);
                        if (n.arg1) self(*n.arg1, activeBorrows, curStmtIdx, self);
                    }
                },
                e.node);
        };

        auto walk = [&](const hir::Expr &e, auto &&self) -> void {
            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                        if (n.callee >= nFns) return;
                        const auto &calleeFn = program.functions[n.callee];
                        ++fnCallCount[n.callee];

                        struct ArgPlaceInfo {
                            size_t idx = 0;
                            AccessPlace place;
                            bool isMut = false;
                            Span span;
                        };
                        std::vector<ArgPlaceInfo> ptrArgs;
                        for (size_t i = 0; i < n.args.size(); ++i) {
                            if (!n.args[i]) continue;
                            if (!isPointerOrSliceType(tr, n.args[i]->type)) continue;
                            AccessPlace ap = extractPlace(*n.args[i], true, extractPlace);
                            const bool isMut = isMutablePtrOrSliceType(tr, n.args[i]->type);
                            if (i < paramHasGlobalCall[n.callee].size() &&
                                (!ap.isKnown() || ap.rootKind == AccessPlace::RootKind::Global)) {
                                paramHasGlobalCall[n.callee][i] = true;
                            }
                            ptrArgs.push_back(ArgPlaceInfo{i, std::move(ap), isMut, n.args[i]->span});
                        }

                        for (size_t i = 0; i < ptrArgs.size(); ++i) {
                            for (size_t j = i + 1; j < ptrArgs.size(); ++j) {
                                if (!ptrArgs[i].isMut && !ptrArgs[j].isMut) continue;
                                const SepResult sep =
                                    comparePlaces(ptrArgs[i].place, ptrArgs[j].place);
                                if (sep != SepResult::Disjoint) {
                                    if (ptrArgs[i].idx < paramHasNonDisjointCall[n.callee].size()) {
                                        paramHasNonDisjointCall[n.callee][ptrArgs[i].idx] = true;
                                    }
                                    if (ptrArgs[j].idx < paramHasNonDisjointCall[n.callee].size()) {
                                        paramHasNonDisjointCall[n.callee][ptrArgs[j].idx] = true;
                                    }
                                }
                                if (sep == SepResult::MustOverlap && !calleeFn.isExtern) {
                                    diags.error(
                                        "E4004",
                                        "aliasing conflict in call to '" + calleeFn.name +
                                            "': mutable access overlaps with another argument",
                                        ptrArgs[j].span,
                                        {DiagnosticNote{"conflicting argument here",
                                                        ptrArgs[i].span}},
                                        {"pass disjoint variables, distinct struct fields, or "
                                         "non-overlapping slices (e.g. 'arr[0..mid]' and "
                                         "'arr[mid..n]')"});
                                }
                            }
                        }
                        // Strict C `restrict` overlap check for non-overlapping C stdlib copy routines
                        // (`memcpy`, `strcpy`, `strncpy`), skipped inside `@trusted` functions.
                        if (!fn.hints.trustedHint && calleeFn.isExtern &&
                            (calleeFn.irName == "memcpy" || calleeFn.irName == "strcpy" ||
                             calleeFn.irName == "strncpy") &&
                            n.args.size() >= 2 && n.args[0] && n.args[1]) {
                            bool zeroLen = false;
                            if (n.args.size() >= 3 && n.args[2]) {
                                if (const auto *ic = std::get_if<hir::IntConst>(&n.args[2]->node)) {
                                    zeroLen = (ic->bits == 0);
                                }
                            }
                            if (!zeroLen) {
                                AccessPlace pDst = extractPlace(*n.args[0], true, extractPlace);
                                AccessPlace pSrc = extractPlace(*n.args[1], true, extractPlace);
                                if (comparePlaces(pDst, pSrc) == SepResult::MustOverlap) {
                                    diags.error(
                                        "E4004",
                                        "overlapping memory regions in C call to '" +
                                            calleeFn.irName +
                                            "' (undefined behavior under C restrict semantics)",
                                        n.args[1]->span,
                                        {DiagnosticNote{"destination pointer passed here",
                                                        n.args[0]->span}},
                                        {"use 'memmove' instead of '" + calleeFn.irName +
                                         "' when source and destination may overlap"});
                                }
                            }
                        }
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        std::vector<ActiveBorrow> activeBorrows;
                        const size_t nStmts = n.stmts.size();

                        auto findLastUse = [&](hir::LocalId lid, size_t startIdx) -> size_t {
                            size_t last = startIdx;
                            for (size_t k = startIdx + 1; k < nStmts; ++k) {
                                const auto &st = n.stmts[k];
                                bool used = false;
                                if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                    used = b->init && exprMentionsLocal(*b->init, lid, exprMentionsLocal);
                                } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                    used = es->expr && exprMentionsLocal(*es->expr, lid, exprMentionsLocal);
                                } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                    used = df->action && exprMentionsLocal(*df->action, lid, exprMentionsLocal);
                                }
                                if (used) last = k;
                            }
                            if (n.tail && exprMentionsLocal(*n.tail, lid, exprMentionsLocal)) {
                                last = nStmts;
                            }
                            return last;
                        };

                        for (size_t si = 0; si < nStmts; ++si) {
                            const auto &st = n.stmts[si];
                            if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->init) {
                                    checkBorrowConflicts(*b->init, activeBorrows, si,
                                                         checkBorrowConflicts);
                                    self(*b->init, self);
                                    if (b->local < localAlias.size() &&
                                        isPointerOrSliceType(tr, fn.locals[b->local].type)) {
                                        AccessPlace ap = extractPlace(*b->init, true, extractPlace);
                                        localAlias[b->local] = ap;
                                        // Register NLL active borrow if init is `&x`, `&mut x`, or `arr[..]`
                                        const bool isDirectBorrow =
                                            std::holds_alternative<hir::AddrOfExpr>(b->init->node) ||
                                            (std::holds_alternative<hir::SliceExpr>(b->init->node) &&
                                             tr.isArray(std::get<hir::SliceExpr>(b->init->node)
                                                            .baseContainerType));
                                        if (isDirectBorrow &&
                                            ap.rootKind == AccessPlace::RootKind::Local &&
                                            !ap.viaDeref) {
                                            const size_t lastUse = findLastUse(b->local, si);
                                            if (lastUse > si) {
                                                activeBorrows.push_back(ActiveBorrow{
                                                    b->local,
                                                    ap,
                                                    isMutablePtrOrSliceType(
                                                        tr, fn.locals[b->local].type),
                                                    st.span,
                                                    lastUse,
                                                    true,
                                                });
                                            }
                                        }
                                    }
                                }
                            } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) {
                                    checkBorrowConflicts(*es->expr, activeBorrows, si,
                                                         checkBorrowConflicts);
                                    // If reassigning a borrow variable, deactivate its old borrow!
                                    if (const auto *asg =
                                            std::get_if<hir::AssignExpr>(&es->expr->node)) {
                                        if (asg->target) {
                                            if (const auto *lr = std::get_if<hir::LocalRef>(
                                                    &asg->target->node)) {
                                                for (auto &ab : activeBorrows) {
                                                    if (ab.borrowVar == lr->local) {
                                                        ab.active = false;
                                                    }
                                                }
                                                if (lr->local < localAlias.size() && asg->value &&
                                                    isPointerOrSliceType(
                                                        tr, fn.locals[lr->local].type)) {
                                                    localAlias[lr->local] = extractPlace(
                                                        *asg->value, true, extractPlace);
                                                }
                                            }
                                        }
                                    }
                                    self(*es->expr, self);
                                }
                            } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action) self(*df->action, self);
                            }
                        }
                        if (n.tail) {
                            checkBorrowConflicts(*n.tail, activeBorrows, nStmts,
                                                 checkBorrowConflicts);
                            self(*n.tail, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.index) self(*n.index, self);
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.start) self(*n.start, self);
                        if (n.end) self(*n.end, self);
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        if (n.tuplePayload) self(*n.tuplePayload, self);
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        if (n.lhs) self(*n.lhs, self);
                        if (n.rhs) self(*n.rhs, self);
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (n.value) self(*n.value, self);
                        if (n.target) self(*n.target, self);
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        if (n.expr) self(*n.expr, self);
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        if (n.callee) self(*n.callee, self);
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.condition) self(*n.condition, self);
                        if (n.thenBranch) self(*n.thenBranch, self);
                        if (n.elseBranch) self(*n.elseBranch, self);
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : n.arms) {
                            if (arm.condition) self(*arm.condition, self);
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject) self(*n.subject, self);
                        for (const auto &arm : n.arms) {
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        if (n.condition) self(*n.condition, self);
                        if (n.body) self(*n.body, self);
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                        if (n.indexExpr) self(*n.indexExpr, self);
                        for (const auto &arm : n.arms) {
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        if (n.target) self(*n.target, self);
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &in : n.inputs) {
                            if (in) self(*in, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.offset) self(*n.offset, self);
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                        if (!fn.hints.trustedHint && n.kind == hir::IntrinsicKind::MemCopy &&
                            n.args.size() >= 3 && n.args[0] && n.args[1] && n.args[2]) {
                            bool zeroLen = false;
                            if (const auto *ic = std::get_if<hir::IntConst>(&n.args[2]->node)) {
                                zeroLen = (ic->bits == 0);
                            }
                            if (!zeroLen) {
                                AccessPlace pDst = extractPlace(*n.args[0], true, extractPlace);
                                AccessPlace pSrc = extractPlace(*n.args[1], true, extractPlace);
                                if (comparePlaces(pDst, pSrc) == SepResult::MustOverlap) {
                                    diags.error(
                                        "E4004",
                                        "aliasing conflict in 'mem_copy': destination and source "
                                        "regions overlap",
                                        n.args[1]->span,
                                        {DiagnosticNote{"destination pointer passed here",
                                                        n.args[0]->span}},
                                        {"use 'mem_move' when source and destination buffers may "
                                         "overlap"});
                                }
                            }
                        }
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        if (n.body) self(*n.body, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        if (n.arg0) self(*n.arg0, self);
                        if (n.arg1) self(*n.arg1, self);
                    }
                },
                e.node);
        };

        walk(*fn.body, walk);
    }

    // Finalize sound `noAliasProven` on raw pointer parameters of non-extern, non-address-taken fns
    std::unordered_set<hir::FnId> testFnIds;
    for (const auto &t : program.tests) testFnIds.insert(t.fnId);

    for (size_t i = 0; i < nFns; ++i) {
        const auto &fn = program.functions[i];
        auto &sum = program.fnMemorySummaries[i];
        if (fn.isExtern || !fn.hasBody || fn.isVariadic || sum.isAddressTaken ||
            fn.id == program.mainFn || testFnIds.count(fn.id) > 0) {
            continue;
        }
        // Only assert `noalias` if function cannot touch globals (so param cannot alias any global!)
        if (sum.effect == hir::MemoryEffectKind::GlobalEffect) continue;
        if (fnCallCount[i] == 0) continue;

        for (size_t p = 0; p < fn.paramTypes.size(); ++p) {
            const TypeId pt = fn.paramTypes[p];
            if (!isPointerOrSliceType(tr, pt)) continue;
            if (!paramHasNonDisjointCall[i][p]) {
                sum.params[p].disjointProven = true;
            }
            if (!tr.isPointer(pt)) continue;
            if (!tr.get(pt).ptrInfo.isMutable) continue;
            if (sum.params[p].captured) continue;
            if (!paramHasNonDisjointCall[i][p] && !paramHasGlobalCall[i][p]) {
                sum.params[p].noAliasProven = true;
            }
        }
    }

    // Honor explicit user-declared `@noalias` / `@restrict` annotations (--unsafe).
    for (size_t i = 0; i < nFns; ++i) {
        const auto &fn = program.functions[i];
        auto &sum = program.fnMemorySummaries[i];
        const size_t nP = std::min(fn.paramNoAlias.size(), sum.params.size());
        for (size_t p = 0; p < nP; ++p) {
            if (fn.paramNoAlias[p]) {
                sum.params[p].noAliasProven = true;
                sum.params[p].disjointProven = true;
            }
        }
    }
}

// ============================================================================
// Pass 3.5: Path-Sensitive Nullability, Heap Lifetime, CImport & Bounds Prover
// (Polynomial-time abstract interpretation: E4007, E4008, E4009, E4010)
// ============================================================================

namespace {

enum class SzNullState : uint8_t { Unknown = 0, Null, NonNull };
enum class SzHeapState : uint8_t { Unknown = 0, StackOrGlobal, ZoneAlloc, HeapLive, HeapFreed };
enum class SzBoolState : uint8_t { Unknown = 0, True, False };

struct SzIntInterval {
    int64_t lo = std::numeric_limits<int64_t>::min();
    int64_t hi = std::numeric_limits<int64_t>::max();
    bool known = false;

    static constexpr SzIntInterval top() noexcept { return SzIntInterval{}; }
    static constexpr SzIntInterval exact(int64_t v) noexcept { return SzIntInterval{v, v, true}; }
    static constexpr SzIntInterval range(int64_t a, int64_t b) noexcept {
        return (a <= b) ? SzIntInterval{a, b, true} : SzIntInterval{};
    }
    [[nodiscard]] constexpr bool isExact(int64_t &out) const noexcept {
        if (known && lo == hi) {
            out = lo;
            return true;
        }
        return false;
    }
    [[nodiscard]] constexpr bool isZero() const noexcept {
        return known && lo == 0 && hi == 0;
    }
};

[[nodiscard]] bool szCheckedAdd(int64_t a, int64_t b, int64_t &out) noexcept {
    if ((b > 0 && a > std::numeric_limits<int64_t>::max() - b) ||
        (b < 0 && a < std::numeric_limits<int64_t>::min() - b)) {
        return false;
    }
    out = a + b;
    return true;
}

[[nodiscard]] bool szCheckedSub(int64_t a, int64_t b, int64_t &out) noexcept {
    if ((b < 0 && a > std::numeric_limits<int64_t>::max() + b) ||
        (b > 0 && a < std::numeric_limits<int64_t>::min() + b)) {
        return false;
    }
    out = a - b;
    return true;
}

[[nodiscard]] bool szCheckedMul(int64_t a, int64_t b, int64_t &out) noexcept {
    if (a == 0 || b == 0) {
        out = 0;
        return true;
    }
    if ((a == -1 && b == std::numeric_limits<int64_t>::min()) ||
        (b == -1 && a == std::numeric_limits<int64_t>::min())) {
        return false;
    }
    const int64_t prod = static_cast<int64_t>(static_cast<uint64_t>(a) * static_cast<uint64_t>(b));
    if (prod / a != b) return false;
    out = prod;
    return true;
}

[[nodiscard]] SzIntInterval szIntervalForType(const TypeRegistry &tr, TypeId ty) noexcept {
    if (ty == TypeRegistry::kU8) return SzIntInterval::range(0, 255);
    if (ty == TypeRegistry::kI8) return SzIntInterval::range(-128, 127);
    if (ty == TypeRegistry::kU16) return SzIntInterval::range(0, 65535);
    if (ty == TypeRegistry::kI16) return SzIntInterval::range(-32768, 32767);
    if (ty == TypeRegistry::kU32) return SzIntInterval::range(0, 4294967295LL);
    if (ty == TypeRegistry::kI32) return SzIntInterval::range(-2147483648LL, 2147483647LL);
    (void)tr;
    return SzIntInterval::top();
}

[[nodiscard]] SzIntInterval szJoinInterval(const SzIntInterval &a,
                                           const SzIntInterval &b) noexcept {
    if (!a.known || !b.known) return SzIntInterval::top();
    return SzIntInterval::range(std::min(a.lo, b.lo), std::max(a.hi, b.hi));
}

[[nodiscard]] std::optional<int64_t> szEstimateTypeBytes(const TypeRegistry &tr, TypeId ty,
                                                         uint32_t depth = 0) noexcept {
    if (depth > 16 || ty == TypeRegistry::kError || tr.isOpaqueRecord(ty)) return std::nullopt;
    if (tr.isZeroSized(ty)) return 0;
    const TypeEntry &te = tr.get(ty);
    switch (te.kind) {
    case TypeKind::Bool:
    case TypeKind::I8:
    case TypeKind::U8:
        return 1;
    case TypeKind::I16:
    case TypeKind::U16:
        return 2;
    case TypeKind::I32:
    case TypeKind::U32:
    case TypeKind::F32:
        return 4;
    case TypeKind::I64:
    case TypeKind::U64:
    case TypeKind::F64:
    case TypeKind::Pointer:
    case TypeKind::FnPtr:
        return 8;
    case TypeKind::Slice:
    case TypeKind::Str:
        return 16;
    case TypeKind::Array: {
        auto elem = szEstimateTypeBytes(tr, te.arrayInfo.element, depth + 1);
        if (!elem.has_value() || te.arrayInfo.length > static_cast<uint64_t>(INT64_MAX)) {
            return std::nullopt;
        }
        int64_t total = 0;
        if (!szCheckedMul(*elem, static_cast<int64_t>(te.arrayInfo.length), total)) {
            return std::nullopt;
        }
        return total;
    }
    case TypeKind::Vector: {
        auto elem = szEstimateTypeBytes(tr, te.vecInfo.element, depth + 1);
        if (!elem.has_value()) return std::nullopt;
        int64_t total = 0;
        if (!szCheckedMul(*elem, static_cast<int64_t>(te.vecInfo.lanes), total)) {
            return std::nullopt;
        }
        return total;
    }
    case TypeKind::Record: {
        if (te.recordId >= tr.records().size()) return std::nullopt;
        const RecordDef &rd = tr.getRecord(te.recordId);
        if (rd.isOpaque) return std::nullopt;
        if (rd.hasExplicitCLayout && rd.cSizeBytes <= static_cast<uint64_t>(INT64_MAX)) {
            return static_cast<int64_t>(rd.cSizeBytes);
        }
        if (rd.isUnion) {
            int64_t maxSz = 0;
            for (const auto &f : rd.fields) {
                auto fsz = szEstimateTypeBytes(tr, f.type, depth + 1);
                if (!fsz.has_value()) return std::nullopt;
                maxSz = std::max(maxSz, *fsz);
            }
            return maxSz;
        }
        int64_t offset = 0;
        int64_t maxAlign = 1;
        for (const auto &f : rd.fields) {
            auto fsz = szEstimateTypeBytes(tr, f.type, depth + 1);
            if (!fsz.has_value()) return std::nullopt;
            const int64_t align = rd.isPacked ? 1 : std::clamp<int64_t>(*fsz, 1, 8);
            maxAlign = std::max(maxAlign, align);
            if (align > 1) {
                const int64_t rem = offset % align;
                if (rem != 0) {
                    if (!szCheckedAdd(offset, align - rem, offset)) return std::nullopt;
                }
            }
            if (!szCheckedAdd(offset, *fsz, offset)) return std::nullopt;
        }
        if (!rd.isPacked && maxAlign > 1) {
            const int64_t rem = offset % maxAlign;
            if (rem != 0) {
                if (!szCheckedAdd(offset, maxAlign - rem, offset)) return std::nullopt;
            }
        }
        return offset;
    }
    case TypeKind::Tuple: {
        int64_t offset = 0;
        int64_t maxAlign = 1;
        for (TypeId el : te.tupleInfo.elements) {
            auto esz = szEstimateTypeBytes(tr, el, depth + 1);
            if (!esz.has_value()) return std::nullopt;
            const int64_t align = std::clamp<int64_t>(*esz, 1, 8);
            maxAlign = std::max(maxAlign, align);
            if (align > 1) {
                const int64_t rem = offset % align;
                if (rem != 0 && !szCheckedAdd(offset, align - rem, offset)) return std::nullopt;
            }
            if (!szCheckedAdd(offset, *esz, offset)) return std::nullopt;
        }
        if (maxAlign > 1) {
            const int64_t rem = offset % maxAlign;
            if (rem != 0 && !szCheckedAdd(offset, maxAlign - rem, offset)) return std::nullopt;
        }
        return offset;
    }
    default:
        return std::nullopt;
    }
}

struct SzAbsVal {
    SzNullState nullState = SzNullState::Unknown;
    SzHeapState heapState = SzHeapState::Unknown;
    SzBoolState boolState = SzBoolState::Unknown;
    SzIntInterval interval = SzIntInterval::top();
    std::optional<int64_t> maxByteCap;  // Sound upper bound on allocation bytes (for OOB checks)
    std::optional<int64_t> exactElemLen; // Exact known element count (for [N]T, str lit, slices)
    hir::LocalId aliasRoot = hir::kInvalidLocalId;
    Span nullSpan;
    Span freedSpan;
};

struct SzAbsState {
    std::vector<SzAbsVal> locals;
    bool reachable = true;
};

[[nodiscard]] SzAbsVal szJoinVal(const SzAbsVal &a, const SzAbsVal &b) noexcept {
    SzAbsVal out;
    out.nullState = (a.nullState == b.nullState) ? a.nullState : SzNullState::Unknown;
    out.heapState = (a.heapState == b.heapState) ? a.heapState : SzHeapState::Unknown;
    out.boolState = (a.boolState == b.boolState) ? a.boolState : SzBoolState::Unknown;
    out.interval = szJoinInterval(a.interval, b.interval);
    if (a.maxByteCap.has_value() && b.maxByteCap.has_value()) {
        out.maxByteCap = std::max(*a.maxByteCap, *b.maxByteCap);
    }
    if (a.exactElemLen.has_value() && b.exactElemLen.has_value() &&
        *a.exactElemLen == *b.exactElemLen) {
        out.exactElemLen = a.exactElemLen;
    }
    out.aliasRoot = (a.aliasRoot == b.aliasRoot) ? a.aliasRoot : hir::kInvalidLocalId;
    out.nullSpan = (out.nullState == SzNullState::Null) ? a.nullSpan : Span{};
    out.freedSpan = (out.heapState == SzHeapState::HeapFreed) ? a.freedSpan : Span{};
    return out;
}

[[nodiscard]] SzAbsState szJoinState(const SzAbsState &a, const SzAbsState &b) {
    if (!a.reachable) return b;
    if (!b.reachable) return a;
    SzAbsState out;
    out.reachable = true;
    const size_t n = std::min(a.locals.size(), b.locals.size());
    out.locals.resize(n);
    for (size_t i = 0; i < n; ++i) {
        out.locals[i] = szJoinVal(a.locals[i], b.locals[i]);
    }
    return out;
}

[[nodiscard]] bool isCStdlibNonNullArg(std::string_view fnName, size_t argIdx) noexcept {
    if (fnName == "memcpy" || fnName == "memmove" || fnName == "memcmp" || fnName == "strcmp" ||
        fnName == "strncmp" || fnName == "strcpy" || fnName == "strncpy" || fnName == "strcat" ||
        fnName == "strncat" || fnName == "strstr") {
        return argIdx == 0 || argIdx == 1;
    }
    if (fnName == "memset" || fnName == "strlen" || fnName == "strnlen" || fnName == "memchr" ||
        fnName == "strchr" || fnName == "strrchr" || fnName == "bzero") {
        return argIdx == 0;
    }
    return false;
}

[[nodiscard]] hir::LocalId szRootLocal(const hir::Expr &e) noexcept {
    const hir::Expr *cur = &e;
    for (int depth = 0; depth < 32 && cur; ++depth) {
        if (const auto *lr = std::get_if<hir::LocalRef>(&cur->node)) return lr->local;
        if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
            if (fa->autoDeref) return hir::kInvalidLocalId;
            cur = fa->base.get();
        } else if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
            if (ti->autoDeref) return hir::kInvalidLocalId;
            cur = ti->base.get();
        } else if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
            if (ix->autoDeref) return hir::kInvalidLocalId;
            cur = ix->base.get();
        } else {
            return hir::kInvalidLocalId;
        }
    }
    return hir::kInvalidLocalId;
}

void collectLoopModifiedLocalsSz(const hir::Expr *e,
                                 std::unordered_set<hir::LocalId> &modified,
                                 bool &mayFreeAny) {
    if (!e) return;
    std::visit(
        [&](const auto &n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                if (n.target) {
                    const hir::LocalId root = szRootLocal(*n.target);
                    if (root != hir::kInvalidLocalId) modified.insert(root);
                    collectLoopModifiedLocalsSz(n.target.get(), modified, mayFreeAny);
                }
                collectLoopModifiedLocalsSz(n.value.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                if (n.operand) {
                    const hir::LocalId root = szRootLocal(*n.operand);
                    if (root != hir::kInvalidLocalId) modified.insert(root);
                    collectLoopModifiedLocalsSz(n.operand.get(), modified, mayFreeAny);
                }
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                mayFreeAny = true;
                for (const auto &a : n.args) collectLoopModifiedLocalsSz(a.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                mayFreeAny = true;
                collectLoopModifiedLocalsSz(n.callee.get(), modified, mayFreeAny);
                for (const auto &a : n.args) collectLoopModifiedLocalsSz(a.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (const auto &st : n.stmts) {
                    if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                        modified.insert(b->local);
                        collectLoopModifiedLocalsSz(b->init.get(), modified, mayFreeAny);
                    } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        collectLoopModifiedLocalsSz(es->expr.get(), modified, mayFreeAny);
                    } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                        collectLoopModifiedLocalsSz(df->action.get(), modified, mayFreeAny);
                    }
                }
                collectLoopModifiedLocalsSz(n.tail.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                collectLoopModifiedLocalsSz(n.condition.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.thenBranch.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.elseBranch.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                for (const auto &arm : n.arms) {
                    collectLoopModifiedLocalsSz(arm.condition.get(), modified, mayFreeAny);
                    collectLoopModifiedLocalsSz(arm.body.get(), modified, mayFreeAny);
                }
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                collectLoopModifiedLocalsSz(n.subject.get(), modified, mayFreeAny);
                for (const auto &arm : n.arms) {
                    if (arm.tupleBindLocal.has_value()) modified.insert(*arm.tupleBindLocal);
                    for (const auto &[_, lid] : arm.recordFieldBinds) modified.insert(lid);
                    collectLoopModifiedLocalsSz(arm.body.get(), modified, mayFreeAny);
                }
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                collectLoopModifiedLocalsSz(n.condition.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.body.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                collectLoopModifiedLocalsSz(n.body.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                collectLoopModifiedLocalsSz(n.arg0.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.arg1.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                 std::is_same_v<T, hir::DerefExpr>) {
                collectLoopModifiedLocalsSz(n.operand.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                collectLoopModifiedLocalsSz(n.lhs.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.rhs.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                collectLoopModifiedLocalsSz(n.expr.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                collectLoopModifiedLocalsSz(n.base.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.index.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                collectLoopModifiedLocalsSz(n.base.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.start.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.end.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                 std::is_same_v<T, hir::TupleIndexExpr> ||
                                 std::is_same_v<T, hir::SlicePropExpr>) {
                collectLoopModifiedLocalsSz(n.base.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                collectLoopModifiedLocalsSz(n.base.get(), modified, mayFreeAny);
                collectLoopModifiedLocalsSz(n.offset.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                for (const auto &a : n.args) collectLoopModifiedLocalsSz(a.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                collectLoopModifiedLocalsSz(n.indexExpr.get(), modified, mayFreeAny);
                for (const auto &arm : n.arms) collectLoopModifiedLocalsSz(arm.body.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                                 std::is_same_v<T, hir::BreakExpr>) {
                collectLoopModifiedLocalsSz(n.value.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr> ||
                                 std::is_same_v<T, hir::TupleLitExpr>) {
                for (const auto &el : n.elements) collectLoopModifiedLocalsSz(el.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                collectLoopModifiedLocalsSz(n.value.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                for (const auto &[_, fe] : n.fieldInits) collectLoopModifiedLocalsSz(fe.get(), modified, mayFreeAny);
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                collectLoopModifiedLocalsSz(n.tuplePayload.get(), modified, mayFreeAny);
                for (const auto &[_, fe] : n.fieldInits) collectLoopModifiedLocalsSz(fe.get(), modified, mayFreeAny);
            }
        },
        e->node);
}

} // namespace

void runPathSensitiveSafetyProver(hir::Program &program, DiagnosticEngine &diags) {
    const TypeRegistry &tr = program.types;

    for (const auto &fn : program.functions) {
        if (fn.isExtern || !fn.hasBody || !fn.body || fn.hints.trustedHint) continue;

        const size_t nLocs = fn.locals.size();
        SzAbsState initState;
        initState.locals.resize(nLocs);
        for (size_t i = 0; i < nLocs; ++i) {
            const TypeId lt = fn.locals[i].type;
            initState.locals[i].interval = szIntervalForType(tr, lt);
            if (tr.isArray(lt)) {
                const uint64_t len = tr.get(lt).arrayInfo.length;
                if (len <= static_cast<uint64_t>(INT64_MAX)) {
                    initState.locals[i].exactElemLen = static_cast<int64_t>(len);
                }
                initState.locals[i].maxByteCap = szEstimateTypeBytes(tr, lt);
            }
        }

        uint32_t trustedDepth = 0;
        std::unordered_set<uint64_t> emittedDiagKeys;
        auto emitOnce = [&](const char *code, std::string msg, Span sp,
                            std::vector<DiagnosticNote> notes = {},
                            std::vector<std::string> helps = {}) {
            if (trustedDepth > 0) return;
            const uint64_t key = (static_cast<uint64_t>(sp.fileId) << 40U) ^
                                 (static_cast<uint64_t>(sp.begin) << 8U) ^
                                 static_cast<uint64_t>(code[4]);
            if (!emittedDiagKeys.insert(key).second) return;
            diags.error(code, std::move(msg), sp, std::move(notes), std::move(helps));
        };

        auto checkPtrUsable = [&](const SzAbsVal &pv, std::string_view ctxDesc, Span sp,
                                  bool checkNull = true) {
            if (trustedDepth > 0) return;
            if (pv.heapState == SzHeapState::HeapFreed) {
                std::vector<DiagnosticNote> notes;
                if (pv.freedSpan.isValid()) {
                    notes.push_back(DiagnosticNote{"heap pointer was freed here", pv.freedSpan});
                }
                emitOnce("E4008",
                         std::string("use-after-free in ") + std::string(ctxDesc) +
                             ": pointer refers to freed heap memory",
                         sp, std::move(notes),
                         {"do not dereference, offset, or pass a pointer after 'free'"});
                return;
            }
            if (checkNull && pv.nullState == SzNullState::Null) {
                std::vector<DiagnosticNote> notes;
                if (pv.nullSpan.isValid()) {
                    notes.push_back(DiagnosticNote{"pointer became null here", pv.nullSpan});
                }
                emitOnce("E4007",
                         std::string("definite null pointer dereference in ") + std::string(ctxDesc),
                         sp, std::move(notes),
                         {"guard pointer access with 'if ptr != null { ... }'"});
            }
        };

        auto evalIntBinary = [&](ast::BinaryOp op, const SzIntInterval &a,
                                 const SzIntInterval &b, TypeId resTy) -> SzIntInterval {
            if (!a.known && !b.known) return szIntervalForType(tr, resTy);
            if (op == ast::BinaryOp::BitAnd) {
                if (b.known && b.lo >= 0 && b.hi >= 0) {
                    if (a.known && a.lo == a.hi && b.lo == b.hi) {
                        return SzIntInterval::exact(a.lo & b.lo);
                    }
                    return SzIntInterval::range(0, b.hi);
                }
                if (a.known && a.lo >= 0 && a.hi >= 0) {
                    return SzIntInterval::range(0, a.hi);
                }
                return szIntervalForType(tr, resTy);
            }
            if (op == ast::BinaryOp::Rem) {
                int64_t bv = 0;
                if (b.isExact(bv) && bv > 0) {
                    int64_t av = 0;
                    if (a.isExact(av)) return SzIntInterval::exact(av % bv);
                    if (a.known && a.lo >= 0) return SzIntInterval::range(0, bv - 1);
                    return SzIntInterval::range(-(bv - 1), bv - 1);
                }
                return szIntervalForType(tr, resTy);
            }
            if (!a.known || !b.known) return szIntervalForType(tr, resTy);
            int64_t lo = 0;
            int64_t hi = 0;
            switch (op) {
            case ast::BinaryOp::Add:
                if (szCheckedAdd(a.lo, b.lo, lo) && szCheckedAdd(a.hi, b.hi, hi)) {
                    return SzIntInterval::range(lo, hi);
                }
                return szIntervalForType(tr, resTy);
            case ast::BinaryOp::Sub:
                if (szCheckedSub(a.lo, b.hi, lo) && szCheckedSub(a.hi, b.lo, hi)) {
                    return SzIntInterval::range(lo, hi);
                }
                return szIntervalForType(tr, resTy);
            case ast::BinaryOp::Mul: {
                int64_t p1 = 0, p2 = 0, p3 = 0, p4 = 0;
                if (szCheckedMul(a.lo, b.lo, p1) && szCheckedMul(a.lo, b.hi, p2) &&
                    szCheckedMul(a.hi, b.lo, p3) && szCheckedMul(a.hi, b.hi, p4)) {
                    return SzIntInterval::range(std::min({p1, p2, p3, p4}),
                                                std::max({p1, p2, p3, p4}));
                }
                return szIntervalForType(tr, resTy);
            }
            case ast::BinaryOp::Div: {
                int64_t av = 0, bv = 0;
                if (a.isExact(av) && b.isExact(bv) && bv != 0 &&
                    !(av == std::numeric_limits<int64_t>::min() && bv == -1)) {
                    return SzIntInterval::exact(av / bv);
                }
                if (b.lo > 0) {
                    return SzIntInterval::range(a.lo / b.hi, a.hi / b.lo);
                }
                return szIntervalForType(tr, resTy);
            }
            case ast::BinaryOp::Shr: {
                int64_t bv = 0;
                if (b.isExact(bv) && bv >= 0 && bv < 63 && a.lo >= 0) {
                    return SzIntInterval::range(a.lo >> bv, a.hi >> bv);
                }
                return szIntervalForType(tr, resTy);
            }
            case ast::BinaryOp::Shl: {
                int64_t av = 0, bv = 0;
                if (a.isExact(av) && b.isExact(bv) && bv >= 0 && bv < 63 && av >= 0) {
                    const uint64_t shifted = static_cast<uint64_t>(av) << static_cast<uint32_t>(bv);
                    if (shifted <= static_cast<uint64_t>(INT64_MAX)) {
                        return SzIntInterval::exact(static_cast<int64_t>(shifted));
                    }
                }
                return szIntervalForType(tr, resTy);
            }
            default:
                return szIntervalForType(tr, resTy);
            }
        };

        auto evalCmp = [&](ast::BinaryOp op, const SzAbsVal &lhs, const SzAbsVal &rhs,
                           TypeId operandTy) -> SzBoolState {
            if (tr.isPointer(operandTy)) {
                if (op == ast::BinaryOp::Eq) {
                    if (lhs.nullState == SzNullState::Null && rhs.nullState == SzNullState::Null) {
                        return SzBoolState::True;
                    }
                    if ((lhs.nullState == SzNullState::Null && rhs.nullState == SzNullState::NonNull) ||
                        (lhs.nullState == SzNullState::NonNull && rhs.nullState == SzNullState::Null)) {
                        return SzBoolState::False;
                    }
                } else if (op == ast::BinaryOp::Ne) {
                    if (lhs.nullState == SzNullState::Null && rhs.nullState == SzNullState::Null) {
                        return SzBoolState::False;
                    }
                    if ((lhs.nullState == SzNullState::Null && rhs.nullState == SzNullState::NonNull) ||
                        (lhs.nullState == SzNullState::NonNull && rhs.nullState == SzNullState::Null)) {
                        return SzBoolState::True;
                    }
                }
                return SzBoolState::Unknown;
            }
            if (!lhs.interval.known || !rhs.interval.known) return SzBoolState::Unknown;
            const auto &a = lhs.interval;
            const auto &b = rhs.interval;
            switch (op) {
            case ast::BinaryOp::Lt:
                if (a.hi < b.lo) return SzBoolState::True;
                if (a.lo >= b.hi) return SzBoolState::False;
                return SzBoolState::Unknown;
            case ast::BinaryOp::Le:
                if (a.hi <= b.lo) return SzBoolState::True;
                if (a.lo > b.hi) return SzBoolState::False;
                return SzBoolState::Unknown;
            case ast::BinaryOp::Gt:
                if (a.lo > b.hi) return SzBoolState::True;
                if (a.hi <= b.lo) return SzBoolState::False;
                return SzBoolState::Unknown;
            case ast::BinaryOp::Ge:
                if (a.lo >= b.hi) return SzBoolState::True;
                if (a.hi < b.lo) return SzBoolState::False;
                return SzBoolState::Unknown;
            case ast::BinaryOp::Eq:
                if (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) return SzBoolState::True;
                if (a.hi < b.lo || b.hi < a.lo) return SzBoolState::False;
                return SzBoolState::Unknown;
            case ast::BinaryOp::Ne:
                if (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) return SzBoolState::False;
                if (a.hi < b.lo || b.hi < a.lo) return SzBoolState::True;
                return SzBoolState::Unknown;
            default:
                return SzBoolState::Unknown;
            }
        };

        auto refineLocalInterval = [&](SzAbsState &st, hir::LocalId lid, int64_t newLo,
                                       int64_t newHi) {
            if (lid >= st.locals.size()) return;
            auto &iv = st.locals[lid].interval;
            const int64_t lo = iv.known ? std::max(iv.lo, newLo) : newLo;
            const int64_t hi = iv.known ? std::min(iv.hi, newHi) : newHi;
            if (lo > hi) {
                st.reachable = false;
                return;
            }
            iv = SzIntInterval{lo, hi, true};
        };

        auto refineCondition = [&](const hir::Expr &cond, bool assumeTrue, SzAbsState &st,
                                   auto &&selfRef) -> void {
            if (!st.reachable) return;
            if (const auto *bc = std::get_if<hir::BoolConst>(&cond.node)) {
                if (bc->value != assumeTrue) st.reachable = false;
                return;
            }
            if (const auto *u = std::get_if<hir::UnaryExpr>(&cond.node)) {
                if (u->op == ast::UnaryOp::Not && u->operand) {
                    selfRef(*u->operand, !assumeTrue, st, selfRef);
                }
                return;
            }
            const auto *b = std::get_if<hir::BinaryExpr>(&cond.node);
            if (!b || !b->lhs || !b->rhs) return;
            if (b->op == ast::BinaryOp::LogAnd) {
                if (assumeTrue) {
                    selfRef(*b->lhs, true, st, selfRef);
                    selfRef(*b->rhs, true, st, selfRef);
                }
                return;
            }
            if (b->op == ast::BinaryOp::LogOr) {
                if (!assumeTrue) {
                    selfRef(*b->lhs, false, st, selfRef);
                    selfRef(*b->rhs, false, st, selfRef);
                }
                return;
            }

            // Flip operator when assumeTrue == false
            ast::BinaryOp effOp = b->op;
            if (!assumeTrue) {
                switch (b->op) {
                case ast::BinaryOp::Eq: effOp = ast::BinaryOp::Ne; break;
                case ast::BinaryOp::Ne: effOp = ast::BinaryOp::Eq; break;
                case ast::BinaryOp::Lt: effOp = ast::BinaryOp::Ge; break;
                case ast::BinaryOp::Le: effOp = ast::BinaryOp::Gt; break;
                case ast::BinaryOp::Gt: effOp = ast::BinaryOp::Le; break;
                case ast::BinaryOp::Ge: effOp = ast::BinaryOp::Lt; break;
                default: return;
                }
            }

            // 1. Pointer nullability refinement (`p == null` / `p != null` / `null == p`)
            if (effOp == ast::BinaryOp::Eq || effOp == ast::BinaryOp::Ne) {
                auto checkPtrNull = [&](const hir::Expr &pe, const hir::Expr &ne) -> bool {
                    if (!std::holds_alternative<hir::NullConst>(ne.node)) return false;
                    if (const auto *lr = std::get_if<hir::LocalRef>(&pe.node)) {
                        if (lr->local < st.locals.size()) {
                            const SzNullState target = (effOp == ast::BinaryOp::Eq)
                                                           ? SzNullState::Null
                                                           : SzNullState::NonNull;
                            if ((st.locals[lr->local].nullState == SzNullState::Null &&
                                 target == SzNullState::NonNull) ||
                                (st.locals[lr->local].nullState == SzNullState::NonNull &&
                                 target == SzNullState::Null)) {
                                st.reachable = false;
                            } else {
                                st.locals[lr->local].nullState = target;
                                if (target == SzNullState::Null) {
                                    st.locals[lr->local].nullSpan = cond.span;
                                }
                            }
                        }
                        return true;
                    }
                    return false;
                };
                if (checkPtrNull(*b->lhs, *b->rhs) || checkPtrNull(*b->rhs, *b->lhs)) return;
            }

            // 2. Integer interval refinement (`x < C`, `x <= C`, `x >= C`, `x == C`, etc.)
            auto extractConstI64 = [&](const hir::Expr &ce, int64_t &out) -> bool {
                if (const auto *ic = std::get_if<hir::IntConst>(&ce.node)) {
                    if (tr.isUnsignedInt(ce.type) &&
                        ic->bits > static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                        return false;
                    }
                    out = static_cast<int64_t>(ic->bits);
                    return true;
                }
                if (const auto *lr = std::get_if<hir::LocalRef>(&ce.node)) {
                    if (lr->local < st.locals.size()) {
                        return st.locals[lr->local].interval.isExact(out);
                    }
                }
                if (const auto *sp = std::get_if<hir::SlicePropExpr>(&ce.node)) {
                    if (!sp->isPtr && sp->base) {
                        if (tr.isArray(sp->base->type)) {
                            const uint64_t len = tr.get(sp->base->type).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                out = static_cast<int64_t>(len);
                                return true;
                            }
                        }
                        if (const auto *lr = std::get_if<hir::LocalRef>(&sp->base->node)) {
                            if (lr->local < st.locals.size() &&
                                st.locals[lr->local].exactElemLen.has_value()) {
                                out = *st.locals[lr->local].exactElemLen;
                                return true;
                            }
                        }
                    }
                }
                return false;
            };

            auto applyRel = [&](hir::LocalId lid, ast::BinaryOp rel, int64_t c) {
                switch (rel) {
                case ast::BinaryOp::Eq:
                    refineLocalInterval(st, lid, c, c);
                    break;
                case ast::BinaryOp::Lt:
                    if (c > std::numeric_limits<int64_t>::min()) {
                        refineLocalInterval(st, lid, std::numeric_limits<int64_t>::min(), c - 1);
                    } else {
                        st.reachable = false;
                    }
                    break;
                case ast::BinaryOp::Le:
                    refineLocalInterval(st, lid, std::numeric_limits<int64_t>::min(), c);
                    break;
                case ast::BinaryOp::Gt:
                    if (c < std::numeric_limits<int64_t>::max()) {
                        refineLocalInterval(st, lid, c + 1, std::numeric_limits<int64_t>::max());
                    } else {
                        st.reachable = false;
                    }
                    break;
                case ast::BinaryOp::Ge:
                    refineLocalInterval(st, lid, c, std::numeric_limits<int64_t>::max());
                    break;
                case ast::BinaryOp::Ne:
                    if (lid < st.locals.size()) {
                        int64_t ev = 0;
                        if (st.locals[lid].interval.isExact(ev) && ev == c) {
                            st.reachable = false;
                        }
                    }
                    break;
                default:
                    break;
                }
            };

            int64_t cVal = 0;
            if (const auto *lr = std::get_if<hir::LocalRef>(&b->lhs->node)) {
                if (extractConstI64(*b->rhs, cVal)) {
                    applyRel(lr->local, effOp, cVal);
                    return;
                }
            }
            if (const auto *rr = std::get_if<hir::LocalRef>(&b->rhs->node)) {
                if (extractConstI64(*b->lhs, cVal)) {
                    ast::BinaryOp flipped = effOp;
                    if (effOp == ast::BinaryOp::Lt) flipped = ast::BinaryOp::Gt;
                    else if (effOp == ast::BinaryOp::Le) flipped = ast::BinaryOp::Ge;
                    else if (effOp == ast::BinaryOp::Gt) flipped = ast::BinaryOp::Lt;
                    else if (effOp == ast::BinaryOp::Ge) flipped = ast::BinaryOp::Le;
                    applyRel(rr->local, flipped, cVal);
                }
            }
        };

        auto evalExpr = [&](const hir::Expr &e, SzAbsState &st, auto &&self) -> SzAbsVal {
            if (!st.reachable) return SzAbsVal{};
            return std::visit(
                [&](const auto &n) -> SzAbsVal {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::IntConst>) {
                        SzAbsVal v;
                        if (tr.isUnsignedInt(e.type)) {
                            if (n.bits <= static_cast<uint64_t>(INT64_MAX)) {
                                v.interval = SzIntInterval::exact(static_cast<int64_t>(n.bits));
                            }
                        } else {
                            // Sign-extend based on bit width
                            const uint32_t bw = tr.bitWidth(e.type);
                            int64_t sv = static_cast<int64_t>(n.bits);
                            if (bw == 8) sv = static_cast<int8_t>(n.bits & 0xFFU);
                            else if (bw == 16) sv = static_cast<int16_t>(n.bits & 0xFFFFU);
                            else if (bw == 32) sv = static_cast<int32_t>(n.bits & 0xFFFFFFFFU);
                            v.interval = SzIntInterval::exact(sv);
                        }
                        return v;
                    } else if constexpr (std::is_same_v<T, hir::BoolConst>) {
                        SzAbsVal v;
                        v.boolState = n.value ? SzBoolState::True : SzBoolState::False;
                        return v;
                    } else if constexpr (std::is_same_v<T, hir::NullConst>) {
                        SzAbsVal v;
                        v.nullState = SzNullState::Null;
                        v.nullSpan = e.span;
                        return v;
                    } else if constexpr (std::is_same_v<T, hir::StrConst>) {
                        SzAbsVal v;
                        v.nullState = SzNullState::NonNull;
                        v.heapState = SzHeapState::StackOrGlobal;
                        v.exactElemLen = static_cast<int64_t>(n.value.size());
                        v.maxByteCap = static_cast<int64_t>(n.value.size());
                        return v;
                    } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        if (n.local < st.locals.size()) {
                            SzAbsVal v = st.locals[n.local];
                            if (v.aliasRoot == hir::kInvalidLocalId) v.aliasRoot = n.local;
                            return v;
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                        SzAbsVal v;
                        v.interval = szIntervalForType(tr, e.type);
                        if (tr.isArray(e.type)) {
                            const uint64_t len = tr.get(e.type).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                v.exactElemLen = static_cast<int64_t>(len);
                            }
                            v.maxByteCap = szEstimateTypeBytes(tr, e.type);
                        }
                        return v;
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        SzAbsVal opv = n.operand ? self(*n.operand, st, self) : SzAbsVal{};
                        SzAbsVal out;
                        if (n.op == ast::UnaryOp::Not) {
                            if (opv.boolState == SzBoolState::True) out.boolState = SzBoolState::False;
                            else if (opv.boolState == SzBoolState::False) out.boolState = SzBoolState::True;
                        } else if (n.op == ast::UnaryOp::Neg && tr.isConcreteInt(e.type)) {
                            if (opv.interval.known &&
                                opv.interval.lo > std::numeric_limits<int64_t>::min()) {
                                out.interval = SzIntInterval::range(-opv.interval.hi, -opv.interval.lo);
                            } else {
                                out.interval = szIntervalForType(tr, e.type);
                            }
                        } else if (n.op == ast::UnaryOp::BitNot && tr.isConcreteInt(e.type)) {
                            int64_t av = 0;
                            if (opv.interval.isExact(av)) {
                                out.interval = SzIntInterval::exact(~av);
                            } else {
                                out.interval = szIntervalForType(tr, e.type);
                            }
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        SzAbsVal out;
                        out.nullState = SzNullState::NonNull;
                        out.heapState = SzHeapState::StackOrGlobal;
                        if (n.operand) {
                            // If taking address of `&mut local`, invalidate its local abstract state
                            // because subsequent writes through the pointer can mutate it.
                            if (const auto *lr = std::get_if<hir::LocalRef>(&n.operand->node)) {
                                out.maxByteCap = szEstimateTypeBytes(tr, n.operand->type);
                                if (tr.isArray(n.operand->type)) {
                                    const uint64_t len = tr.get(n.operand->type).arrayInfo.length;
                                    if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                        out.exactElemLen = static_cast<int64_t>(len);
                                    }
                                }
                                if (isMutablePtrOrSliceType(tr, e.type) &&
                                    lr->local < st.locals.size()) {
                                    st.locals[lr->local].nullState = SzNullState::Unknown;
                                    st.locals[lr->local].heapState = SzHeapState::Unknown;
                                    st.locals[lr->local].interval =
                                        szIntervalForType(tr, fn.locals[lr->local].type);
                                    st.locals[lr->local].aliasRoot = hir::kInvalidLocalId;
                                }
                            } else if (const auto *ix =
                                           std::get_if<hir::IndexExpr>(&n.operand->node)) {
                                SzAbsVal bv = ix->base ? self(*ix->base, st, self) : SzAbsVal{};
                                SzAbsVal iv = ix->index ? self(*ix->index, st, self) : SzAbsVal{};
                                int64_t idxVal = 0;
                                if (iv.interval.isExact(idxVal) && idxVal == 0) {
                                    out.maxByteCap = bv.maxByteCap;
                                    out.exactElemLen = bv.exactElemLen;
                                }
                                if (bv.heapState == SzHeapState::HeapLive ||
                                    bv.heapState == SzHeapState::HeapFreed) {
                                    out.heapState = bv.heapState;
                                    out.freedSpan = bv.freedSpan;
                                }
                            } else {
                                (void)self(*n.operand, st, self);
                                out.maxByteCap = szEstimateTypeBytes(tr, n.operand->type);
                            }
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        SzAbsVal pv = n.operand ? self(*n.operand, st, self) : SzAbsVal{};
                        checkPtrUsable(pv, "pointer dereference '*'", e.span, true);
                        SzAbsVal out;
                        out.interval = szIntervalForType(tr, e.type);
                        if (tr.isArray(e.type)) {
                            const uint64_t len = tr.get(e.type).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                out.exactElemLen = static_cast<int64_t>(len);
                            }
                            out.maxByteCap = szEstimateTypeBytes(tr, e.type);
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        SzAbsVal bv = n.base ? self(*n.base, st, self) : SzAbsVal{};
                        if (n.autoDeref) {
                            checkPtrUsable(bv, "field access through pointer", e.span, true);
                        }
                        SzAbsVal out;
                        out.interval = szIntervalForType(tr, e.type);
                        if (n.recordId < tr.records().size()) {
                            const RecordDef &rd = tr.getRecord(n.recordId);
                            if (n.fieldIndex < rd.fields.size()) {
                                const RecordFieldInfo &fi = rd.fields[n.fieldIndex];
                                if (fi.isBitfield && fi.bitWidth > 0 && fi.bitWidth < 63) {
                                    if (tr.isUnsignedInt(e.type)) {
                                        const int64_t mx =
                                            static_cast<int64_t>((1ULL << fi.bitWidth) - 1ULL);
                                        out.interval = SzIntInterval::range(0, mx);
                                    } else if (tr.isSignedInt(e.type)) {
                                        const int64_t half =
                                            static_cast<int64_t>(1ULL << (fi.bitWidth - 1U));
                                        out.interval = SzIntInterval::range(-half, half - 1);
                                    }
                                }
                            }
                        }
                        if (tr.isArray(e.type)) {
                            const uint64_t len = tr.get(e.type).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                out.exactElemLen = static_cast<int64_t>(len);
                            }
                            out.maxByteCap = szEstimateTypeBytes(tr, e.type);
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        SzAbsVal bv = n.base ? self(*n.base, st, self) : SzAbsVal{};
                        if (n.autoDeref) {
                            checkPtrUsable(bv, "tuple field access through pointer", e.span, true);
                        }
                        SzAbsVal out;
                        out.interval = szIntervalForType(tr, e.type);
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        SzAbsVal bv = n.base ? self(*n.base, st, self) : SzAbsVal{};
                        if (n.autoDeref) {
                            checkPtrUsable(bv, "slice property access through pointer", e.span, true);
                        }
                        SzAbsVal out;
                        if (!n.isPtr) {
                            if (bv.exactElemLen.has_value()) {
                                out.interval = SzIntInterval::exact(*bv.exactElemLen);
                            } else if (n.base && tr.isArray(n.base->type)) {
                                const uint64_t len = tr.get(n.base->type).arrayInfo.length;
                                if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                    out.interval = SzIntInterval::exact(static_cast<int64_t>(len));
                                }
                            } else {
                                out.interval = SzIntInterval::range(0, INT64_MAX);
                            }
                        } else {
                            out.heapState = bv.heapState;
                            out.freedSpan = bv.freedSpan;
                            out.maxByteCap = bv.maxByteCap;
                            out.exactElemLen = bv.exactElemLen;
                            out.aliasRoot = bv.aliasRoot;
                            if (n.base && tr.isArray(n.base->type)) {
                                out.nullState = SzNullState::NonNull;
                            } else if (bv.nullState == SzNullState::NonNull &&
                                       bv.exactElemLen.has_value() && *bv.exactElemLen > 0) {
                                out.nullState = SzNullState::NonNull;
                            }
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        SzAbsVal bv = n.base ? self(*n.base, st, self) : SzAbsVal{};
                        SzAbsVal iv = n.index ? self(*n.index, st, self) : SzAbsVal{};
                        if (n.autoDeref) {
                            checkPtrUsable(bv, "indexing through pointer", e.span, true);
                        } else if (bv.heapState == SzHeapState::HeapFreed) {
                            checkPtrUsable(bv, "slice/array indexing", e.span, false);
                        }
                        std::optional<int64_t> knownLen = bv.exactElemLen;
                        if (!knownLen.has_value() && tr.isArray(n.containerType)) {
                            const uint64_t len = tr.get(n.containerType).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                knownLen = static_cast<int64_t>(len);
                            }
                        }
                        if (iv.interval.known) {
                            if (iv.interval.hi < 0) {
                                emitOnce("E4009",
                                         "index provably out of bounds: index in [" +
                                             std::to_string(iv.interval.lo) + ", " +
                                             std::to_string(iv.interval.hi) +
                                             "] is always negative",
                                         n.index ? n.index->span : e.span);
                            } else if (knownLen.has_value() && iv.interval.lo >= *knownLen) {
                                emitOnce("E4009",
                                         "index provably out of bounds: index in [" +
                                             std::to_string(iv.interval.lo) + ", " +
                                             std::to_string(iv.interval.hi) +
                                             "] exceeds container length " +
                                             std::to_string(*knownLen),
                                         n.index ? n.index->span : e.span);
                            }
                        }
                        SzAbsVal out;
                        out.interval = szIntervalForType(tr, e.type);
                        if (tr.isArray(e.type)) {
                            const uint64_t len = tr.get(e.type).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                out.exactElemLen = static_cast<int64_t>(len);
                            }
                            out.maxByteCap = szEstimateTypeBytes(tr, e.type);
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        SzAbsVal bv = n.base ? self(*n.base, st, self) : SzAbsVal{};
                        if (n.autoDeref) {
                            checkPtrUsable(bv, "slicing through pointer", e.span, true);
                        } else if (bv.heapState == SzHeapState::HeapFreed) {
                            checkPtrUsable(bv, "slicing", e.span, false);
                        }
                        std::optional<int64_t> knownLen = bv.exactElemLen;
                        if (!knownLen.has_value() && tr.isArray(n.baseContainerType)) {
                            const uint64_t len = tr.get(n.baseContainerType).arrayInfo.length;
                            if (len <= static_cast<uint64_t>(INT64_MAX)) {
                                knownLen = static_cast<int64_t>(len);
                            }
                        }
                        SzAbsVal sv = n.start ? self(*n.start, st, self) : SzAbsVal{};
                        SzAbsVal ev = n.end ? self(*n.end, st, self) : SzAbsVal{};
                        SzIntInterval loIv = n.start ? sv.interval : SzIntInterval::exact(0);
                        SzIntInterval hiIv = SzIntInterval::top();
                        if (n.end) {
                            hiIv = ev.interval;
                            if (n.inclusive && hiIv.known) {
                                int64_t a = 0, b = 0;
                                if (szCheckedAdd(hiIv.lo, 1, a) && szCheckedAdd(hiIv.hi, 1, b)) {
                                    hiIv = SzIntInterval::range(a, b);
                                } else {
                                    hiIv = SzIntInterval::top();
                                }
                            }
                        } else if (knownLen.has_value()) {
                            hiIv = SzIntInterval::exact(*knownLen);
                        }

                        if (loIv.known && loIv.hi < 0) {
                            emitOnce("E4009",
                                     "slice start index is provably negative (in [" +
                                         std::to_string(loIv.lo) + ", " +
                                         std::to_string(loIv.hi) + "])",
                                     n.start ? n.start->span : e.span);
                        }
                        if (hiIv.known && hiIv.hi < 0) {
                            emitOnce("E4009",
                                     "slice end index is provably negative",
                                     n.end ? n.end->span : e.span);
                        }
                        if (loIv.known && hiIv.known && loIv.lo > hiIv.hi) {
                            emitOnce("E4009",
                                     "slice range is provably inverted: start >= " +
                                         std::to_string(loIv.lo) + " exceeds end <= " +
                                         std::to_string(hiIv.hi),
                                     e.span);
                        }
                        if (knownLen.has_value()) {
                            if (loIv.known && loIv.lo > *knownLen) {
                                emitOnce("E4009",
                                         "slice start exceeds container length " +
                                             std::to_string(*knownLen),
                                         n.start ? n.start->span : e.span);
                            }
                            if (hiIv.known && hiIv.lo > *knownLen) {
                                emitOnce("E4009",
                                         "slice end provably exceeds container length " +
                                             std::to_string(*knownLen),
                                         n.end ? n.end->span : e.span);
                            }
                        }

                        SzAbsVal out;
                        out.heapState = bv.heapState;
                        out.freedSpan = bv.freedSpan;
                        out.aliasRoot = bv.aliasRoot;
                        int64_t loC = 0, hiC = 0;
                        if (loIv.isExact(loC) && hiIv.isExact(hiC) && hiC >= loC) {
                            out.exactElemLen = hiC - loC;
                            if (tr.isSlice(e.type)) {
                                if (auto esz = szEstimateTypeBytes(
                                        tr, tr.get(e.type).sliceInfo.element)) {
                                    int64_t cap = 0;
                                    if (szCheckedMul(*out.exactElemLen, *esz, cap)) {
                                        out.maxByteCap = cap;
                                    }
                                }
                            } else if (tr.isStr(e.type)) {
                                out.maxByteCap = *out.exactElemLen;
                            }
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) (void)self(*el, st, self);
                        }
                        SzAbsVal out;
                        out.exactElemLen = static_cast<int64_t>(n.elements.size());
                        out.maxByteCap = szEstimateTypeBytes(tr, e.type);
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                        if (n.value) (void)self(*n.value, st, self);
                        SzAbsVal out;
                        if (n.count <= static_cast<uint64_t>(INT64_MAX)) {
                            out.exactElemLen = static_cast<int64_t>(n.count);
                        }
                        out.maxByteCap = szEstimateTypeBytes(tr, e.type);
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) (void)self(*el, st, self);
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        for (const auto &[_, fe] : n.fieldInits) {
                            if (fe) (void)self(*fe, st, self);
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        if (n.tuplePayload) (void)self(*n.tuplePayload, st, self);
                        for (const auto &[_, fe] : n.fieldInits) {
                            if (fe) (void)self(*fe, st, self);
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        if (n.op == ast::BinaryOp::LogAnd) {
                            SzAbsVal lv = n.lhs ? self(*n.lhs, st, self) : SzAbsVal{};
                            if (lv.boolState == SzBoolState::False) {
                                SzAbsVal out;
                                out.boolState = SzBoolState::False;
                                return out;
                            }
                            SzAbsState rhsSt = st;
                            if (n.lhs) refineCondition(*n.lhs, true, rhsSt, refineCondition);
                            SzAbsVal rv = (n.rhs && rhsSt.reachable) ? self(*n.rhs, rhsSt, self)
                                                                     : SzAbsVal{};
                            // Note: short-circuit RHS side effects only run if LHS was true
                            if (lv.boolState == SzBoolState::True) {
                                st = std::move(rhsSt);
                                return rv;
                            }
                            st = szJoinState(st, rhsSt);
                            SzAbsVal out;
                            if (rv.boolState == SzBoolState::False) out.boolState = SzBoolState::False;
                            return out;
                        }
                        if (n.op == ast::BinaryOp::LogOr) {
                            SzAbsVal lv = n.lhs ? self(*n.lhs, st, self) : SzAbsVal{};
                            if (lv.boolState == SzBoolState::True) {
                                SzAbsVal out;
                                out.boolState = SzBoolState::True;
                                return out;
                            }
                            SzAbsState rhsSt = st;
                            if (n.lhs) refineCondition(*n.lhs, false, rhsSt, refineCondition);
                            SzAbsVal rv = (n.rhs && rhsSt.reachable) ? self(*n.rhs, rhsSt, self)
                                                                     : SzAbsVal{};
                            if (lv.boolState == SzBoolState::False) {
                                st = std::move(rhsSt);
                                return rv;
                            }
                            st = szJoinState(st, rhsSt);
                            SzAbsVal out;
                            if (rv.boolState == SzBoolState::True) out.boolState = SzBoolState::True;
                            return out;
                        }

                        SzAbsVal lv = n.lhs ? self(*n.lhs, st, self) : SzAbsVal{};
                        SzAbsVal rv = n.rhs ? self(*n.rhs, st, self) : SzAbsVal{};

                        if (tr.isConcreteInt(e.type)) {
                            if (n.op == ast::BinaryOp::Div || n.op == ast::BinaryOp::Rem) {
                                if (rv.interval.isZero()) {
                                    emitOnce("E4010",
                                             std::string("definite integer ") +
                                                 (n.op == ast::BinaryOp::Div ? "division"
                                                                             : "remainder") +
                                                 " by zero",
                                             n.rhs ? n.rhs->span : e.span);
                                } else if (tr.isSignedInt(e.type)) {
                                    int64_t av = 0, bv = 0;
                                    const uint32_t bw = tr.bitWidth(e.type);
                                    const int64_t typeMin =
                                        (bw == 8) ? -128LL
                                        : (bw == 16) ? -32768LL
                                        : (bw == 32) ? -2147483648LL
                                                     : std::numeric_limits<int64_t>::min();
                                    if (lv.interval.isExact(av) && rv.interval.isExact(bv) &&
                                        av == typeMin && bv == -1) {
                                        emitOnce("E4010",
                                                 "definite signed integer overflow in "
                                                 "division/remainder (INT_MIN / -1)",
                                                 e.span);
                                    }
                                }
                            }
                            SzAbsVal out;
                            out.interval = evalIntBinary(n.op, lv.interval, rv.interval, e.type);
                            return out;
                        }
                        if (tr.isBool(e.type) && n.lhs) {
                            SzAbsVal out;
                            out.boolState = evalCmp(n.op, lv, rv, n.lhs->type);
                            return out;
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        SzAbsVal vv = n.value ? self(*n.value, st, self) : SzAbsVal{};
                        if (n.target) {
                            if (const auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
                                if (lr->local < st.locals.size()) {
                                    if (n.op == ast::AssignOp::Assign) {
                                        st.locals[lr->local] = vv;
                                        if (vv.aliasRoot == hir::kInvalidLocalId) {
                                            st.locals[lr->local].aliasRoot = lr->local;
                                        }
                                    } else {
                                        // Compound assignment (+=, -=, etc.)
                                        ast::BinaryOp bop = ast::BinaryOp::Add;
                                        switch (n.op) {
                                        case ast::AssignOp::AddAssign: bop = ast::BinaryOp::Add; break;
                                        case ast::AssignOp::SubAssign: bop = ast::BinaryOp::Sub; break;
                                        case ast::AssignOp::MulAssign: bop = ast::BinaryOp::Mul; break;
                                        case ast::AssignOp::DivAssign: bop = ast::BinaryOp::Div; break;
                                        case ast::AssignOp::RemAssign: bop = ast::BinaryOp::Rem; break;
                                        case ast::AssignOp::BitAndAssign: bop = ast::BinaryOp::BitAnd; break;
                                        case ast::AssignOp::BitOrAssign: bop = ast::BinaryOp::BitOr; break;
                                        case ast::AssignOp::BitXorAssign: bop = ast::BinaryOp::BitXor; break;
                                        case ast::AssignOp::ShlAssign: bop = ast::BinaryOp::Shl; break;
                                        case ast::AssignOp::ShrAssign: bop = ast::BinaryOp::Shr; break;
                                        default: break;
                                        }
                                        if (tr.isConcreteInt(n.target->type)) {
                                            if ((bop == ast::BinaryOp::Div || bop == ast::BinaryOp::Rem) &&
                                                vv.interval.isZero()) {
                                                emitOnce("E4010",
                                                         "definite integer division/remainder by zero",
                                                         n.value ? n.value->span : e.span);
                                            }
                                            st.locals[lr->local].interval =
                                                evalIntBinary(bop, st.locals[lr->local].interval,
                                                              vv.interval, n.target->type);
                                        }
                                    }
                                }
                            } else {
                                (void)self(*n.target, st, self);
                            }
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        SzAbsVal iv = n.expr ? self(*n.expr, st, self) : SzAbsVal{};
                        SzAbsVal out;
                        if (tr.isPointer(n.targetType)) {
                            if (n.expr && tr.isPointer(n.expr->type)) {
                                out = iv;
                            } else if (n.expr && tr.isConcreteInt(n.expr->type)) {
                                int64_t cv = 0;
                                if (iv.interval.isExact(cv)) {
                                    out.nullState = (cv == 0) ? SzNullState::Null
                                                              : SzNullState::NonNull;
                                    if (cv == 0) out.nullSpan = e.span;
                                }
                            }
                        } else if (tr.isConcreteInt(n.targetType)) {
                            if (n.expr && tr.isConcreteInt(n.expr->type) && iv.interval.known) {
                                const SzIntInterval tb = szIntervalForType(tr, n.targetType);
                                if (!tb.known ||
                                    (iv.interval.lo >= tb.lo && iv.interval.hi <= tb.hi)) {
                                    out.interval = iv.interval;
                                } else {
                                    out.interval = tb;
                                }
                            } else {
                                out.interval = szIntervalForType(tr, n.targetType);
                            }
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        SzAbsVal bv = n.base ? self(*n.base, st, self) : SzAbsVal{};
                        SzAbsVal ov = n.offset ? self(*n.offset, st, self) : SzAbsVal{};
                        if (bv.heapState == SzHeapState::HeapFreed) {
                            checkPtrUsable(bv, "'ptr_offset'", e.span, false);
                        }
                        SzAbsVal out = bv;
                        out.maxByteCap = std::nullopt;
                        out.exactElemLen = std::nullopt;
                        int64_t offVal = 0;
                        if (ov.interval.isExact(offVal)) {
                            if (offVal == 0) {
                                out.maxByteCap = bv.maxByteCap;
                                out.exactElemLen = bv.exactElemLen;
                            } else if (offVal > 0 && bv.maxByteCap.has_value()) {
                                if (auto esz = szEstimateTypeBytes(tr, n.pointeeType)) {
                                    int64_t delta = 0;
                                    if (szCheckedMul(offVal, *esz, delta) && delta <= *bv.maxByteCap) {
                                        out.maxByteCap = *bv.maxByteCap - delta;
                                    }
                                }
                            }
                            if (bv.nullState == SzNullState::Null && offVal != 0) {
                                emitOnce("E4007",
                                         "definite pointer arithmetic on null pointer ('ptr_offset')",
                                         e.span);
                            }
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        std::vector<SzAbsVal> avs;
                        avs.reserve(n.args.size());
                        for (const auto &a : n.args) {
                            avs.push_back(a ? self(*a, st, self) : SzAbsVal{});
                        }
                        auto checkByteTransfer = [&](const SzAbsVal &buf, const SzIntInterval &bytes,
                                                     const char *role, const char *opName,
                                                     Span sp) {
                            if (trustedDepth > 0) return;
                            if (bytes.known && bytes.hi < 0) {
                                emitOnce("E4009",
                                         std::string("negative transfer length in '") + opName + "'",
                                         sp);
                                return;
                            }
                            if (buf.maxByteCap.has_value() && bytes.known &&
                                bytes.lo > *buf.maxByteCap) {
                                emitOnce("E4009",
                                         std::string("buffer overflow in '") + opName + "': " +
                                             role + " transfer of at least " +
                                             std::to_string(bytes.lo) +
                                             " bytes exceeds buffer capacity of " +
                                             std::to_string(*buf.maxByteCap) + " bytes",
                                         sp);
                            }
                        };

                        switch (n.kind) {
                        case hir::IntrinsicKind::Trap:
                        case hir::IntrinsicKind::UnreachableUnchecked:
                            st.reachable = false;
                            return SzAbsVal{};
                        case hir::IntrinsicKind::PtrRead:
                        case hir::IntrinsicKind::PtrReadUnaligned:
                        case hir::IntrinsicKind::PtrReadVolatile:
                        case hir::IntrinsicKind::PtrReadNonTemporal:
                        case hir::IntrinsicKind::SimdLoad:
                        case hir::IntrinsicKind::SimdLoadUnaligned:
                        case hir::IntrinsicKind::AtomicLoadSeqCst:
                        case hir::IntrinsicKind::AtomicLoadAcquire:
                        case hir::IntrinsicKind::AtomicLoadRelaxed:
                            if (!avs.empty()) checkPtrUsable(avs[0], "raw/SIMD/atomic load", e.span, true);
                            return SzAbsVal{};
                        case hir::IntrinsicKind::PtrWrite:
                        case hir::IntrinsicKind::PtrWriteUnaligned:
                        case hir::IntrinsicKind::PtrWriteVolatile:
                        case hir::IntrinsicKind::PtrWriteNonTemporal:
                        case hir::IntrinsicKind::SimdStore:
                        case hir::IntrinsicKind::SimdStoreUnaligned:
                        case hir::IntrinsicKind::SimdStoreNonTemporal:
                        case hir::IntrinsicKind::AtomicStoreSeqCst:
                        case hir::IntrinsicKind::AtomicStoreRelease:
                        case hir::IntrinsicKind::AtomicStoreRelaxed:
                        case hir::IntrinsicKind::AtomicCasSeqCst:
                        case hir::IntrinsicKind::AtomicXchgSeqCst:
                        case hir::IntrinsicKind::AtomicFetchAdd:
                        case hir::IntrinsicKind::AtomicFetchSub:
                        case hir::IntrinsicKind::AtomicFetchAnd:
                        case hir::IntrinsicKind::AtomicFetchOr:
                        case hir::IntrinsicKind::AtomicFetchXor:
                        case hir::IntrinsicKind::DropInPlace:
                            if (!avs.empty()) checkPtrUsable(avs[0], "raw/SIMD/atomic store", e.span, true);
                            return SzAbsVal{};
                        case hir::IntrinsicKind::ErrorTracePush:
                        case hir::IntrinsicKind::ErrorTraceDepth:
                        case hir::IntrinsicKind::ErrorTraceClear:
                        case hir::IntrinsicKind::ErrorTraceFile:
                        case hir::IntrinsicKind::ErrorTraceLine:
                        case hir::IntrinsicKind::ErrorTraceFunc:
                            return SzAbsVal{};
                        case hir::IntrinsicKind::MemCopy:
                        case hir::IntrinsicKind::MemMove: {
                            const char *opName =
                                (n.kind == hir::IntrinsicKind::MemCopy) ? "mem_copy" : "mem_move";
                            if (avs.size() >= 3) {
                                const bool checkNull = !avs[2].interval.isZero();
                                checkPtrUsable(avs[0], opName, n.args[0]->span, checkNull);
                                checkPtrUsable(avs[1], opName, n.args[1]->span, checkNull);
                                if (auto esz = szEstimateTypeBytes(tr, n.elemType)) {
                                    SzIntInterval bytes =
                                        evalIntBinary(ast::BinaryOp::Mul, avs[2].interval,
                                                      SzIntInterval::exact(*esz), TypeRegistry::kI64);
                                    checkByteTransfer(avs[0], bytes, "destination", opName, e.span);
                                    checkByteTransfer(avs[1], bytes, "source", opName, e.span);
                                }
                            }
                            return SzAbsVal{};
                        }
                        case hir::IntrinsicKind::MemSet:
                        case hir::IntrinsicKind::MemZeroSecure: {
                            const char *opName =
                                (n.kind == hir::IntrinsicKind::MemSet) ? "mem_set" : "mem_zero_secure";
                            const size_t cntIdx =
                                (n.kind == hir::IntrinsicKind::MemSet) ? 2U : 1U;
                            if (avs.size() > cntIdx) {
                                const bool checkNull = !avs[cntIdx].interval.isZero();
                                checkPtrUsable(avs[0], opName, n.args[0]->span, checkNull);
                                checkByteTransfer(avs[0], avs[cntIdx].interval, "destination",
                                                  opName, e.span);
                            }
                            return SzAbsVal{};
                        }
                        case hir::IntrinsicKind::SliceFromRaw:
                        case hir::IntrinsicKind::StrFromRaw: {
                            SzAbsVal out;
                            if (avs.size() >= 2) {
                                if (avs[0].heapState == SzHeapState::HeapFreed) {
                                    checkPtrUsable(avs[0], "slice_from_raw", e.span, false);
                                }
                                if (avs[0].nullState == SzNullState::Null &&
                                    avs[1].interval.known && avs[1].interval.lo > 0) {
                                    emitOnce("E4007",
                                             "non-empty slice constructed from definite null pointer",
                                             e.span);
                                }
                                if (avs[1].interval.known && avs[1].interval.hi < 0) {
                                    emitOnce("E4009", "negative length passed to 'slice_from_raw'",
                                             n.args[1]->span);
                                }
                                out.heapState = avs[0].heapState;
                                out.freedSpan = avs[0].freedSpan;
                                out.aliasRoot = avs[0].aliasRoot;
                                out.maxByteCap = avs[0].maxByteCap;
                                int64_t lenC = 0;
                                if (avs[1].interval.isExact(lenC) && lenC >= 0) {
                                    out.exactElemLen = lenC;
                                }
                            }
                            return out;
                        }
                        case hir::IntrinsicKind::AssumeAligned:
                            return avs.empty() ? SzAbsVal{} : avs[0];
                        case hir::IntrinsicKind::Assume:
                            if (!n.args.empty() && n.args[0]) {
                                refineCondition(*n.args[0], true, st, refineCondition);
                            }
                            return SzAbsVal{};
                        case hir::IntrinsicKind::AssumeRange:
                            if (n.args.size() >= 3 && n.args[0]) {
                                int64_t loC = 0, hiC = 0;
                                if (avs[1].interval.isExact(loC) && avs[2].interval.isExact(hiC)) {
                                    if (const auto *lr =
                                            std::get_if<hir::LocalRef>(&n.args[0]->node)) {
                                        refineLocalInterval(st, lr->local, loC, hiC);
                                    }
                                }
                            }
                            return SzAbsVal{};
                        case hir::IntrinsicKind::ExpectLikely:
                        case hir::IntrinsicKind::ExpectUnlikely:
                            return avs.empty() ? SzAbsVal{} : avs[0];
                        default:
                            return SzAbsVal{};
                        }
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        std::vector<SzAbsVal> avs;
                        avs.reserve(n.args.size());
                        for (const auto &a : n.args) {
                            avs.push_back(a ? self(*a, st, self) : SzAbsVal{});
                        }
                        if (n.callee >= program.functions.size()) return SzAbsVal{};
                        const auto &callee = program.functions[n.callee];

                        // 1. Check freed pointers passed to any function call (UAF / double-free)
                        const bool isFreeCall =
                            callee.isExtern &&
                            (callee.irName == "free" || callee.irName == "cfree");
                        const bool isReallocCall = callee.isExtern && callee.irName == "realloc";

                        for (size_t k = 0; k < avs.size(); ++k) {
                            if (avs[k].heapState == SzHeapState::HeapFreed) {
                                if (isFreeCall && k == 0) {
                                    std::vector<DiagnosticNote> notes;
                                    if (avs[0].freedSpan.isValid()) {
                                        notes.push_back(DiagnosticNote{"first 'free' occurred here",
                                                                       avs[0].freedSpan});
                                    }
                                    emitOnce("E4008",
                                             "double free: heap pointer was already freed",
                                             n.args[0]->span, std::move(notes),
                                             {"set pointer to 'null' after freeing or free each "
                                              "allocation exactly once"});
                                } else {
                                    checkPtrUsable(avs[k], "call to '" + callee.name + "'",
                                                   n.args[k]->span, false);
                                }
                            }
                        }

                        // 2. Check invalid free/realloc on stack/global/zone pointers
                        if ((isFreeCall || isReallocCall) && !avs.empty()) {
                            if (avs[0].heapState == SzHeapState::StackOrGlobal ||
                                avs[0].heapState == SzHeapState::ZoneAlloc) {
                                emitOnce("E4008",
                                         std::string("invalid pointer passed to '") +
                                             callee.irName +
                                             "': pointer does not refer to a heap allocation",
                                         n.args[0]->span, {},
                                         {"only pointers returned by heap allocators ('malloc', "
                                          "'calloc', 'realloc') may be passed to '" +
                                          callee.irName + "'"});
                            }
                        }

                        // 3. Check CImport `__attribute__((nonnull))` and C stdlib non-null params
                        if (callee.isExtern) {
                            for (size_t k = 0; k < avs.size(); ++k) {
                                const bool reqNonNull =
                                    (k < callee.cParamNonNull.size() && callee.cParamNonNull[k]) ||
                                    isCStdlibNonNullArg(callee.irName, k);
                                if (reqNonNull && avs[k].nullState == SzNullState::Null) {
                                    std::string pLabel =
                                        (k < callee.cParamNames.size() &&
                                         !callee.cParamNames[k].empty())
                                            ? ("'" + callee.cParamNames[k] + "'")
                                            : ("#" + std::to_string(k + 1));
                                    std::vector<DiagnosticNote> notes;
                                    if (avs[k].nullSpan.isValid()) {
                                        notes.push_back(DiagnosticNote{"pointer became null here",
                                                                       avs[k].nullSpan});
                                    }
                                    emitOnce("E4007",
                                             "null pointer passed to non-null C parameter " +
                                                 pLabel + " of '" + callee.name + "'",
                                             n.args[k]->span, std::move(notes),
                                             {"check that the pointer is non-null before calling '" +
                                              callee.name + "'"});
                                }
                            }

                            // 4. C stdlib buffer bounds checks (`memcpy`, `memmove`, `memset`, `memcmp`, `strncpy`)
                            if ((callee.irName == "memcpy" || callee.irName == "memmove" ||
                                 callee.irName == "memcmp" || callee.irName == "strncpy") &&
                                avs.size() >= 3 && avs[2].interval.known) {
                                if (avs[2].interval.hi < 0) {
                                    emitOnce("E4009",
                                             "negative byte count passed to C function '" +
                                                 callee.irName + "'",
                                             n.args[2]->span);
                                } else {
                                    if (avs[0].maxByteCap.has_value() &&
                                        avs[2].interval.lo > *avs[0].maxByteCap) {
                                        emitOnce("E4009",
                                                 "buffer overflow in C call to '" + callee.irName +
                                                     "': write of at least " +
                                                     std::to_string(avs[2].interval.lo) +
                                                     " bytes exceeds destination capacity of " +
                                                     std::to_string(*avs[0].maxByteCap) + " bytes",
                                                 e.span);
                                    }
                                    if (avs[1].maxByteCap.has_value() &&
                                        avs[2].interval.lo > *avs[1].maxByteCap) {
                                        emitOnce("E4009",
                                                 "buffer over-read in C call to '" + callee.irName +
                                                     "': read of at least " +
                                                     std::to_string(avs[2].interval.lo) +
                                                     " bytes exceeds source capacity of " +
                                                     std::to_string(*avs[1].maxByteCap) + " bytes",
                                                 e.span);
                                    }
                                }
                            } else if (callee.irName == "memset" && avs.size() >= 3 &&
                                       avs[2].interval.known) {
                                if (avs[2].interval.hi < 0) {
                                    emitOnce("E4009", "negative byte count passed to 'memset'",
                                             n.args[2]->span);
                                } else if (avs[0].maxByteCap.has_value() &&
                                           avs[2].interval.lo > *avs[0].maxByteCap) {
                                    emitOnce("E4009",
                                             "buffer overflow in C call to 'memset': write of at "
                                             "least " +
                                                 std::to_string(avs[2].interval.lo) +
                                                 " bytes exceeds destination capacity of " +
                                                 std::to_string(*avs[0].maxByteCap) + " bytes",
                                             e.span);
                                }
                            }

                            // 5. Update heap lifetime state on `free` / `realloc` / `malloc` / `calloc`
                            if (isFreeCall && !avs.empty() &&
                                avs[0].nullState != SzNullState::Null) {
                                const hir::LocalId root = avs[0].aliasRoot;
                                if (root != hir::kInvalidLocalId) {
                                    for (size_t i = 0; i < st.locals.size(); ++i) {
                                        if (i == root || st.locals[i].aliasRoot == root) {
                                            st.locals[i].heapState = SzHeapState::HeapFreed;
                                            st.locals[i].freedSpan = e.span;
                                        }
                                    }
                                }
                            } else if (isReallocCall && !avs.empty()) {
                                const hir::LocalId root = avs[0].aliasRoot;
                                if (root != hir::kInvalidLocalId) {
                                    for (size_t i = 0; i < st.locals.size(); ++i) {
                                        if (i == root || st.locals[i].aliasRoot == root) {
                                            st.locals[i].heapState = SzHeapState::Unknown;
                                        }
                                    }
                                }
                            }

                            if (callee.cAttrNoReturn || callee.irName == "exit" ||
                                callee.irName == "_exit" || callee.irName == "abort") {
                                st.reachable = false;
                                return SzAbsVal{};
                            }

                            if (callee.irName == "malloc" || callee.irName == "aligned_alloc") {
                                SzAbsVal out;
                                out.heapState = SzHeapState::HeapLive;
                                out.nullState = SzNullState::Unknown;
                                const size_t szIdx = (callee.irName == "malloc") ? 0U : 1U;
                                if (avs.size() > szIdx && avs[szIdx].interval.known &&
                                    avs[szIdx].interval.lo >= 0 && avs[szIdx].interval.hi >= 0) {
                                    out.maxByteCap = avs[szIdx].interval.hi;
                                }
                                return out;
                            }
                            if (callee.irName == "calloc" && avs.size() >= 2) {
                                SzAbsVal out;
                                out.heapState = SzHeapState::HeapLive;
                                out.nullState = SzNullState::Unknown;
                                if (avs[0].interval.known && avs[1].interval.known &&
                                    avs[0].interval.lo >= 0 && avs[1].interval.lo >= 0) {
                                    int64_t cap = 0;
                                    if (szCheckedMul(avs[0].interval.hi, avs[1].interval.hi, cap)) {
                                        out.maxByteCap = cap;
                                    }
                                }
                                return out;
                            }
                            if (isReallocCall && avs.size() >= 2) {
                                SzAbsVal out;
                                out.heapState = SzHeapState::HeapLive;
                                out.nullState = SzNullState::Unknown;
                                if (avs[1].interval.known && avs[1].interval.lo >= 0 &&
                                    avs[1].interval.hi >= 0) {
                                    out.maxByteCap = avs[1].interval.hi;
                                }
                                return out;
                            }
                            if (callee.irName == "strdup" || callee.irName == "strndup") {
                                SzAbsVal out;
                                out.heapState = SzHeapState::HeapLive;
                                out.nullState = SzNullState::Unknown;
                                return out;
                            }
                        }

                        SzAbsVal out;
                        out.interval = szIntervalForType(tr, e.type);
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        SzAbsVal cv = n.callee ? self(*n.callee, st, self) : SzAbsVal{};
                        if (cv.nullState == SzNullState::Null) {
                            emitOnce("E4007", "definite call through null function pointer", e.span);
                        }
                        for (const auto &a : n.args) {
                            if (a) {
                                SzAbsVal av = self(*a, st, self);
                                if (av.heapState == SzHeapState::HeapFreed) {
                                    checkPtrUsable(av, "indirect function call", a->span, false);
                                }
                            }
                        }
                        SzAbsVal out;
                        out.interval = szIntervalForType(tr, e.type);
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        if (n.isTrusted) ++trustedDepth;
                        SzAbsVal tailVal;
                        for (const auto &stmt : n.stmts) {
                            if (!st.reachable) break;
                            if (const auto *b = std::get_if<hir::BindingStmt>(&stmt.node)) {
                                SzAbsVal iv = b->init ? self(*b->init, st, self) : SzAbsVal{};
                                if (b->local < st.locals.size()) {
                                    st.locals[b->local] = iv;
                                    if (iv.aliasRoot == hir::kInvalidLocalId) {
                                        st.locals[b->local].aliasRoot = b->local;
                                    }
                                }
                            } else if (const auto *es = std::get_if<hir::ExprStmt>(&stmt.node)) {
                                if (es->expr) (void)self(*es->expr, st, self);
                            } else if (const auto *df = std::get_if<hir::DeferStmt>(&stmt.node)) {
                                if (df->action) {
                                    SzAbsState dfSt = st;
                                    (void)self(*df->action, dfSt, self);
                                }
                            }
                        }
                        if (st.reachable && n.tail) {
                            tailVal = self(*n.tail, st, self);
                        }
                        if (n.isTrusted) {
                            --trustedDepth;
                            // Inside `@trusted`, code may mutate/free raw pointers invisibly;
                            // reset heap/null assumptions conservatively on exit.
                            for (auto &lv : st.locals) {
                                lv.nullState = SzNullState::Unknown;
                                lv.heapState = SzHeapState::Unknown;
                                lv.aliasRoot = hir::kInvalidLocalId;
                            }
                        }
                        return tailVal;
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        SzAbsVal cv = n.condition ? self(*n.condition, st, self) : SzAbsVal{};
                        SzAbsState thenSt = st;
                        SzAbsState elseSt = st;
                        if (cv.boolState == SzBoolState::True) {
                            elseSt.reachable = false;
                        } else if (cv.boolState == SzBoolState::False) {
                            thenSt.reachable = false;
                        } else if (n.condition) {
                            refineCondition(*n.condition, true, thenSt, refineCondition);
                            refineCondition(*n.condition, false, elseSt, refineCondition);
                        }
                        SzAbsVal tv = (n.thenBranch && thenSt.reachable)
                                          ? self(*n.thenBranch, thenSt, self)
                                          : SzAbsVal{};
                        SzAbsVal ev = (n.elseBranch && elseSt.reachable)
                                          ? self(*n.elseBranch, elseSt, self)
                                          : SzAbsVal{};
                        st = szJoinState(thenSt, elseSt);
                        if (!thenSt.reachable) return ev;
                        if (!elseSt.reachable) return tv;
                        return szJoinVal(tv, ev);
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        SzAbsState remSt = st;
                        SzAbsState mergedOut;
                        mergedOut.reachable = false;
                        SzAbsVal mergedVal;
                        bool hasVal = false;
                        for (const auto &arm : n.arms) {
                            if (!remSt.reachable) break;
                            SzAbsState armSt = remSt;
                            if (!arm.isElse && arm.condition) {
                                SzAbsVal cv = self(*arm.condition, remSt, self);
                                armSt = remSt;
                                if (cv.boolState == SzBoolState::False) {
                                    armSt.reachable = false;
                                } else if (cv.boolState == SzBoolState::True) {
                                    remSt.reachable = false;
                                } else {
                                    refineCondition(*arm.condition, true, armSt, refineCondition);
                                    refineCondition(*arm.condition, false, remSt, refineCondition);
                                }
                            } else if (arm.isElse) {
                                remSt.reachable = false;
                            }
                            if (arm.body && armSt.reachable) {
                                SzAbsVal av = self(*arm.body, armSt, self);
                                if (armSt.reachable) {
                                    mergedVal = hasVal ? szJoinVal(mergedVal, av) : av;
                                    hasVal = true;
                                }
                                mergedOut = szJoinState(mergedOut, armSt);
                            }
                        }
                        st = szJoinState(mergedOut, remSt);
                        return mergedVal;
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject) (void)self(*n.subject, st, self);
                        SzAbsState mergedOut;
                        mergedOut.reachable = false;
                        SzAbsVal mergedVal;
                        bool hasVal = false;
                        for (const auto &arm : n.arms) {
                            SzAbsState armSt = st;
                            if (arm.body) {
                                SzAbsVal av = self(*arm.body, armSt, self);
                                if (armSt.reachable) {
                                    mergedVal = hasVal ? szJoinVal(mergedVal, av) : av;
                                    hasVal = true;
                                }
                                mergedOut = szJoinState(mergedOut, armSt);
                            }
                        }
                        if (mergedOut.reachable) st = std::move(mergedOut);
                        return mergedVal;
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        // Linear O(N) loop widening: widen ONLY locals modified in loop body
                        // so unmodified pointers/bounds stay exact across the loop!
                        std::unordered_set<hir::LocalId> modLocals;
                        bool mayFreeAny = false;
                        collectLoopModifiedLocalsSz(n.condition.get(), modLocals, mayFreeAny);
                        collectLoopModifiedLocalsSz(n.body.get(), modLocals, mayFreeAny);
                        for (hir::LocalId lid : modLocals) {
                            if (lid < st.locals.size()) {
                                st.locals[lid].nullState = SzNullState::Unknown;
                                st.locals[lid].heapState = SzHeapState::Unknown;
                                st.locals[lid].boolState = SzBoolState::Unknown;
                                st.locals[lid].interval =
                                    szIntervalForType(tr, fn.locals[lid].type);
                                st.locals[lid].maxByteCap = std::nullopt;
                                st.locals[lid].exactElemLen = std::nullopt;
                                st.locals[lid].aliasRoot = hir::kInvalidLocalId;
                            }
                        }
                        if (mayFreeAny) {
                            for (auto &lv : st.locals) {
                                if (lv.heapState == SzHeapState::HeapLive) {
                                    lv.heapState = SzHeapState::Unknown;
                                }
                            }
                        }
                        SzAbsState bodySt = st;
                        if (n.condition) {
                            SzAbsVal cv = self(*n.condition, bodySt, self);
                            if (cv.boolState == SzBoolState::False) {
                                bodySt.reachable = false;
                            } else {
                                refineCondition(*n.condition, true, bodySt, refineCondition);
                            }
                        }
                        if (n.body && bodySt.reachable) {
                            (void)self(*n.body, bodySt, self);
                        }
                        // Post-loop state: widened state (may exit via condition false or break)
                        if (n.condition) {
                            // Keep post-loop reachable even if body broke/returned
                            st.reachable = true;
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                                         std::is_same_v<T, hir::BreakExpr>) {
                        if (n.value) (void)self(*n.value, st, self);
                        st.reachable = false;
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::ContinueExpr>) {
                        st.reachable = false;
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                        if (n.indexExpr) (void)self(*n.indexExpr, st, self);
                        SzAbsState merged;
                        merged.reachable = false;
                        for (const auto &arm : n.arms) {
                            if (arm.body) {
                                SzAbsState armSt = st;
                                (void)self(*arm.body, armSt, self);
                                merged = szJoinState(merged, armSt);
                            }
                        }
                        if (merged.reachable) st = std::move(merged);
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        if (n.target) (void)self(*n.target, st, self);
                        st.reachable = false;
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &in : n.inputs) {
                            if (in) (void)self(*in, st, self);
                        }
                        return SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        return n.body ? self(*n.body, st, self) : SzAbsVal{};
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        SzAbsVal a0 = n.arg0 ? self(*n.arg0, st, self) : SzAbsVal{};
                        if (n.arg1) (void)self(*n.arg1, st, self);
                        SzAbsVal out;
                        if (n.kind == hir::ZoneOpKind::Used) {
                            out.interval = SzIntInterval::range(0, INT64_MAX);
                            return out;
                        }
                        out.nullState = SzNullState::NonNull;
                        out.heapState = SzHeapState::ZoneAlloc;
                        if (n.kind == hir::ZoneOpKind::New) {
                            out.maxByteCap = szEstimateTypeBytes(tr, n.elemType);
                        } else if (n.kind == hir::ZoneOpKind::AllocZeroed ||
                                   n.kind == hir::ZoneOpKind::Fill) {
                            if (a0.interval.known && a0.interval.hi < 0) {
                                emitOnce("E4009", "negative element count passed to 'zone.alloc'",
                                         n.arg0 ? n.arg0->span : e.span);
                            } else if (a0.interval.known && a0.interval.lo >= 0) {
                                int64_t exactN = 0;
                                if (a0.interval.isExact(exactN)) out.exactElemLen = exactN;
                                if (auto esz = szEstimateTypeBytes(tr, n.elemType)) {
                                    int64_t cap = 0;
                                    if (szCheckedMul(a0.interval.hi, *esz, cap)) {
                                        out.maxByteCap = cap;
                                    }
                                }
                            }
                        } else if (n.kind == hir::ZoneOpKind::CopySlice) {
                            out.exactElemLen = a0.exactElemLen;
                            out.maxByteCap = a0.maxByteCap;
                        }
                        return out;
                    } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr>) {
                        if (n.condition) {
                            SzAbsVal cv = self(*n.condition, st, self);
                            if (cv.boolState == SzBoolState::False) {
                                emitOnce("E4010",
                                         "'@assert' condition is provably false on this path",
                                         e.span);
                            } else {
                                refineCondition(*n.condition, true, st, refineCondition);
                            }
                        }
                        return SzAbsVal{};
                    } else {
                        return SzAbsVal{};
                    }
                },
                e.node);
        };

        (void)evalExpr(*fn.body, initState, evalExpr);
    }
}

// ============================================================================
// Pass 4: Static Drop-Flag Elision (`hir::DropElision`)
// ============================================================================

void runStaticDropFlagElision(hir::Program &program) {
    for (auto &fn : program.functions) {
        if (fn.isExtern || !fn.hasBody || !fn.body) continue;

        const size_t nLocs = fn.locals.size();
        std::vector<bool> isDropLoc(nLocs, false);
        std::vector<uint32_t> moveCount(nLocs, 0);
        std::vector<uint32_t> reassignCount(nLocs, 0);
        bool anyDrop = false;
        for (size_t i = 0; i < nLocs; ++i) {
            if (program.needsDrop(fn.locals[i].type)) {
                isDropLoc[i] = true;
                anyDrop = true;
            }
        }
        if (!anyDrop) continue;

        auto scan = [&](const hir::Expr &e, auto &&self) -> void {
            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        if (n.isMove && n.local < nLocs) ++moveCount[n.local];
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (n.value) self(*n.value, self);
                        if (n.target) {
                            if (const auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
                                if (lr->local < nLocs) ++reassignCount[lr->local];
                            } else {
                                self(*n.target, self);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.index) self(*n.index, self);
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.start) self(*n.start, self);
                        if (n.end) self(*n.end, self);
                    } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                        if (n.tuplePayload) self(*n.tuplePayload, self);
                        for (const auto &[_, v] : n.fieldInits) {
                            if (v) self(*v, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                        for (const auto &el : n.elements) {
                            if (el) self(*el, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        if (n.lhs) self(*n.lhs, self);
                        if (n.rhs) self(*n.rhs, self);
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        if (n.expr) self(*n.expr, self);
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        if (n.callee) self(*n.callee, self);
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : n.stmts) {
                            if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->init) self(*b->init, self);
                            } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) self(*es->expr, self);
                            } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action) self(*df->action, self);
                            }
                        }
                        if (n.tail) self(*n.tail, self);
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.condition) self(*n.condition, self);
                        if (n.thenBranch) self(*n.thenBranch, self);
                        if (n.elseBranch) self(*n.elseBranch, self);
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : n.arms) {
                            if (arm.condition) self(*arm.condition, self);
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject) self(*n.subject, self);
                        for (const auto &arm : n.arms) {
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        if (n.condition) self(*n.condition, self);
                        if (n.body) self(*n.body, self);
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                        if (n.indexExpr) self(*n.indexExpr, self);
                        for (const auto &arm : n.arms) {
                            if (arm.body) self(*arm.body, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        if (n.target) self(*n.target, self);
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &in : n.inputs) {
                            if (in) self(*in, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.offset) self(*n.offset, self);
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        if (n.body) self(*n.body, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        if (n.arg0) self(*n.arg0, self);
                        if (n.arg1) self(*n.arg1, self);
                    }
                },
                e.node);
        };

        scan(*fn.body, scan);

        for (size_t i = 0; i < nLocs; ++i) {
            if (!isDropLoc[i]) continue;
            // If never moved anywhere in the function, the local is statically AlwaysLive at exit!
            if (moveCount[i] == 0) {
                fn.locals[i].dropElision = hir::DropElision::AlwaysLive;
            } else {
                fn.locals[i].dropElision = hir::DropElision::Dynamic;
            }
        }
    }
}

// ============================================================================
// Pass 5: Bernstein Loop Parallelism, Symbolic Affine / Multi-Dim / GCD Prover,
//         Strict Monoids, 2D Loop Collapse, Cost Model & Autotune (v0.1.0)
// ============================================================================

std::optional<hir::ReductionOpKind> assignOpToReductionKind(ast::AssignOp op,
                                                            bool isSignedInt) noexcept {
    switch (op) {
    case ast::AssignOp::AddAssign: return hir::ReductionOpKind::Add;
    case ast::AssignOp::SubAssign:
        // Signed two's-complement subtraction forms an exact Abelian group with addition
        // (worker starts at 0 and subtracts; caller adds). Unsigned 0 - x traps on checked
        // arithmetic, so unsigned -= is conservatively kept sequential.
        return isSignedInt ? std::optional<hir::ReductionOpKind>(hir::ReductionOpKind::Add)
                           : std::nullopt;
    case ast::AssignOp::MulAssign: return hir::ReductionOpKind::Mul;
    case ast::AssignOp::BitAndAssign: return hir::ReductionOpKind::BitAnd;
    case ast::AssignOp::BitOrAssign: return hir::ReductionOpKind::BitOr;
    case ast::AssignOp::BitXorAssign: return hir::ReductionOpKind::BitXor;
    default: return std::nullopt;
    }
}

const char *reductionOpName(hir::ReductionOpKind op) noexcept {
    switch (op) {
    case hir::ReductionOpKind::Add: return "+=";
    case hir::ReductionOpKind::Mul: return "*=";
    case hir::ReductionOpKind::BitAnd: return "&=";
    case hir::ReductionOpKind::BitOr: return "|=";
    case hir::ReductionOpKind::BitXor: return "^=";
    case hir::ReductionOpKind::Min: return "min";
    case hir::ReductionOpKind::Max: return "max";
    case hir::ReductionOpKind::BoolAnd: return "&&";
    case hir::ReductionOpKind::BoolOr: return "||";
    }
    return "+=";
}

bool exprsStructurallyEqual(const hir::Expr &a, const hir::Expr &b) noexcept {
    if (a.node.index() != b.node.index() || a.type != b.type) return false;
    return std::visit(
        [&](const auto &na) -> bool {
            using T = std::decay_t<decltype(na)>;
            const auto &nb = std::get<T>(b.node);
            if constexpr (std::is_same_v<T, hir::LocalRef>) {
                return na.local == nb.local;
            } else if constexpr (std::is_same_v<T, hir::IntConst>) {
                return na.bits == nb.bits;
            } else if constexpr (std::is_same_v<T, hir::BoolConst>) {
                return na.value == nb.value;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                return na.op == nb.op && na.operand && nb.operand &&
                       exprsStructurallyEqual(*na.operand, *nb.operand);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                return na.op == nb.op && na.lhs && nb.lhs && na.rhs && nb.rhs &&
                       exprsStructurallyEqual(*na.lhs, *nb.lhs) &&
                       exprsStructurallyEqual(*na.rhs, *nb.rhs);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                return na.recordId == nb.recordId && na.fieldIndex == nb.fieldIndex &&
                       na.autoDeref == nb.autoDeref && na.base && nb.base &&
                       exprsStructurallyEqual(*na.base, *nb.base);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                return na.index == nb.index && na.autoDeref == nb.autoDeref && na.base &&
                       nb.base && exprsStructurallyEqual(*na.base, *nb.base);
            } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                return na.isPtr == nb.isPtr && na.autoDeref == nb.autoDeref && na.base &&
                       nb.base && exprsStructurallyEqual(*na.base, *nb.base);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                return na.autoDeref == nb.autoDeref && na.base && nb.base && na.index &&
                       nb.index && exprsStructurallyEqual(*na.base, *nb.base) &&
                       exprsStructurallyEqual(*na.index, *nb.index);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return na.targetType == nb.targetType && na.expr && nb.expr &&
                       exprsStructurallyEqual(*na.expr, *nb.expr);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                return na.operand && nb.operand &&
                       exprsStructurallyEqual(*na.operand, *nb.operand);
            } else {
                // Reject calls, blocks, assignments, etc. from structural pure equality
                return false;
            }
        },
        a.node);
}

// Conservative trap-freedom check for RHS of short-circuit `acc = acc && cond` / `acc || cond`
bool exprGuaranteedNoTrap(const hir::Expr &e, const hir::Program &program,
                          uint32_t depth = 0) noexcept {
    if (depth > 24) return false;
    return std::visit(
        [&](const auto &n) -> bool {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::IntConst> || std::is_same_v<T, hir::FloatConst> ||
                          std::is_same_v<T, hir::BoolConst> || std::is_same_v<T, hir::UnitConst> ||
                          std::is_same_v<T, hir::NullConst> || std::is_same_v<T, hir::LocalRef>) {
                return true;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                if (n.op == ast::UnaryOp::Neg) return false; // INT_MIN negation can trap
                return n.operand && exprGuaranteedNoTrap(*n.operand, program, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                if (n.op == ast::BinaryOp::Div || n.op == ast::BinaryOp::Rem ||
                    n.op == ast::BinaryOp::Add || n.op == ast::BinaryOp::Sub ||
                    n.op == ast::BinaryOp::Mul || n.op == ast::BinaryOp::Shl ||
                    n.op == ast::BinaryOp::Shr) {
                    return false;
                }
                return n.lhs && n.rhs && exprGuaranteedNoTrap(*n.lhs, program, depth + 1) &&
                       exprGuaranteedNoTrap(*n.rhs, program, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                 std::is_same_v<T, hir::TupleIndexExpr> ||
                                 std::is_same_v<T, hir::SlicePropExpr>) {
                return !n.autoDeref && n.base && exprGuaranteedNoTrap(*n.base, program, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return n.expr && exprGuaranteedNoTrap(*n.expr, program, depth + 1);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                if (n.callee >= program.fnMemorySummaries.size()) return false;
                if (program.fnMemorySummaries[n.callee].canTrap) return false;
                for (const auto &a : n.args) {
                    if (a && !exprGuaranteedNoTrap(*a, program, depth + 1)) return false;
                }
                return true;
            } else {
                return false;
            }
        },
        e.node);
}

// ============================================================================
// Exact Symbolic Linear & Mixed-Radix Block-Strided Affine Engine
// ============================================================================

struct StrideProd {
    int64_t constFactor = 1; // strictly >= 1
    std::vector<hir::LocalId> symFactors; // sorted invariant outer locals (> 0 when body runs)

    bool operator==(const StrideProd &o) const noexcept {
        return constFactor == o.constFactor && symFactors == o.symFactors;
    }

    [[nodiscard]] bool isValid() const noexcept {
        return constFactor > 0 && (constFactor > 1 || !symFactors.empty());
    }
};

std::optional<StrideProd> mulStrideProd(const StrideProd &a, const StrideProd &b) {
    if (a.constFactor <= 0 || b.constFactor <= 0) return std::nullopt;
    int64_t cf = 0;
    if (__builtin_mul_overflow(a.constFactor, b.constFactor, &cf) || cf <= 0) {
        return std::nullopt;
    }
    StrideProd res;
    res.constFactor = cf;
    res.symFactors = a.symFactors;
    res.symFactors.insert(res.symFactors.end(), b.symFactors.begin(), b.symFactors.end());
    std::sort(res.symFactors.begin(), res.symFactors.end());
    return res;
}

using SymBaseVec = std::vector<std::pair<hir::LocalId, int64_t>>;

void addSymBaseTerm(SymBaseVec &vec, hir::LocalId loc, int64_t coeff) {
    if (coeff == 0) return;
    for (auto &[l, c] : vec) {
        if (l == loc) {
            int64_t sum = 0;
            if (__builtin_add_overflow(c, coeff, &sum)) return;
            c = sum;
            vec.erase(std::remove_if(vec.begin(), vec.end(),
                                     [](const auto &p) { return p.second == 0; }),
                      vec.end());
            return;
        }
    }
    vec.emplace_back(loc, coeff);
    std::sort(vec.begin(), vec.end(),
              [](const auto &a, const auto &b) { return a.first < b.first; });
}

bool mergeSymBase(SymBaseVec &dst, const SymBaseVec &src, int64_t sign) {
    for (const auto &[l, c] : src) {
        int64_t sc = 0;
        if (__builtin_mul_overflow(c, sign, &sc)) return false;
        addSymBaseTerm(dst, l, sc);
    }
    return true;
}

bool scaleSymBase(SymBaseVec &dst, int64_t factor) {
    if (factor == 0) {
        dst.clear();
        return true;
    }
    for (auto &[_, c] : dst) {
        int64_t sc = 0;
        if (__builtin_mul_overflow(c, factor, &sc)) return false;
        c = sc;
    }
    return true;
}

struct InvRowTerm {
    bool valid = false;
    hir::LocalId rowVar = hir::kInvalidLocalId;
    int64_t rowShift = 0; // `(rowVar + rowShift) * stride` (loop-invariant in inner loop!)
    StrideProd stride;

    bool operator==(const InvRowTerm &o) const noexcept {
        return valid == o.valid &&
               (!valid || (rowVar == o.rowVar && rowShift == o.rowShift && stride == o.stride));
    }
};

struct LoopRowBound {
    bool hasLower = false;
    int64_t lowerConst = 0; // proved `iv >= lowerConst`
    bool hasUpper = false;
    StrideProd upperStride; // proved `iv < upperStride + upperOff` (exclusive)
    int64_t upperOff = 0;
};

struct AffineIndex {
    enum class Kind : uint8_t { Unknown = 0, Linear, BlockStrided };
    Kind kind = Kind::Unknown;
    SymBaseVec symBase;
    int64_t scale = 0;  // nonzero signed multiplier for Linear: invRow + symBase + scale * iv + offset
    int64_t offset = 0;
    StrideProd blockStride; // for BlockStrided: symBase + (iv + blockIvShift) * blockStride + inner
    int64_t blockIvShift = 0;
    InvRowTerm invRow;

    static AffineIndex makeBlockStrided(SymBaseVec sb, StrideProd stride,
                                        int64_t ivShift = 0) noexcept {
        AffineIndex out;
        out.kind = Kind::BlockStrided;
        out.symBase = std::move(sb);
        out.blockStride = std::move(stride);
        out.blockIvShift = ivShift;
        return out;
    }

    [[nodiscard]] bool isAffine() const noexcept {
        if (kind == Kind::Linear) return scale != 0;
        if (kind == Kind::BlockStrided) return blockStride.isValid();
        return false;
    }
};

struct InnerBoundInfo {
    hir::LocalId boundLocal = hir::kInvalidLocalId;
    int64_t boundConst = 0;
    int64_t lowerConst = 0; // proved lower bound (e.g. `1` for `for j in 1..500:`)

    [[nodiscard]] StrideProd asStrideProd() const {
        StrideProd sp;
        if (boundLocal != hir::kInvalidLocalId) {
            sp.constFactor = 1;
            sp.symFactors.push_back(boundLocal);
        } else if (boundConst > 0) {
            sp.constFactor = boundConst;
        }
        return sp;
    }
};

struct FieldStep {
    RecordId recordId = kInvalidRecordId;
    uint32_t fieldIndex = 0;
    bool isUnion = false;
    bool isTuple = false;

    bool operator==(const FieldStep &o) const noexcept {
        return recordId == o.recordId && fieldIndex == o.fieldIndex &&
               isUnion == o.isUnion && isTuple == o.isTuple;
    }
};

struct SubscriptAccess {
    hir::LocalId baseLocal = hir::kInvalidLocalId;
    std::vector<FieldStep> baseFields; // fields traversed BEFORE IndexExpr (e.g. `s.arr[i]` -> `.arr`)
    bool baseFieldIsArray = false;     // true iff baseFields resolves to a direct fixed-size [N]T field
    std::vector<AffineIndex> dims;     // outer-to-inner dimensions: a[d0][d1]...
    std::vector<FieldStep> fieldPath;  // empty = whole element; non-empty = specific struct/tuple field
};

// True iff casting `from` -> `to` is strictly injective / lossless (never truncates or wraps).
bool isLosslessIntWidening(TypeId from, TypeId to) noexcept {
    if (from == to) return true;
    auto intInfo = [](TypeId t, uint32_t &bits, bool &isSigned) -> bool {
        switch (t) {
        case TypeRegistry::kI8: bits = 8; isSigned = true; return true;
        case TypeRegistry::kI16: bits = 16; isSigned = true; return true;
        case TypeRegistry::kI32: bits = 32; isSigned = true; return true;
        case TypeRegistry::kI64: bits = 64; isSigned = true; return true;
        case TypeRegistry::kU8: bits = 8; isSigned = false; return true;
        case TypeRegistry::kU16: bits = 16; isSigned = false; return true;
        case TypeRegistry::kU32: bits = 32; isSigned = false; return true;
        case TypeRegistry::kU64: bits = 64; isSigned = false; return true;
        default: return false;
        }
    };
    uint32_t fb = 0, tb = 0;
    bool fs = false, ts = false;
    if (!intInfo(from, fb, fs) || !intInfo(to, tb, ts)) return false;
    if (fs == ts) return tb >= fb;
    if (!fs && ts) return tb > fb;
    return false;
}

// Expand immutable loop-local bindings (`row_base := i * cols`, `idx := row_base + j`) safely
const hir::Expr *resolveImmLocalExpr(
    const hir::Expr *e, const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_set<hir::LocalId> &stopLocals, uint32_t depth = 0) noexcept {
    while (e && depth < 12) {
        if (const auto *ce = std::get_if<hir::CastExpr>(&e->node)) {
            if (ce->expr && isLosslessIntWidening(ce->expr->type, e->type)) {
                e = ce->expr.get();
                ++depth;
                continue;
            }
            break;
        }
        if (const auto *lr = std::get_if<hir::LocalRef>(&e->node)) {
            if (stopLocals.count(lr->local) > 0) return e;
            auto it = immDefs.find(lr->local);
            if (it != immDefs.end() && it->second != nullptr) {
                e = it->second;
                ++depth;
                continue;
            }
        }
        break;
    }
    return e;
}

// Forward declaration for invariant row product `(outerVar + shift) * S`
std::optional<StrideProd> extractStrideProduct(
    const hir::Expr *rawExpr, const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts, uint32_t depth = 0);

// Linear form: `invRow + symBase + ivCoeff * iv + constOff` (with no inner IVs or symbolic-multiplied IVs)
struct LinearForm {
    bool valid = false;
    SymBaseVec symBase;
    int64_t ivCoeff = 0;
    int64_t constOff = 0;
    InvRowTerm invRow;
};

LinearForm extractLinearForm(
    const hir::Expr *rawExpr, const std::unordered_set<hir::LocalId> &ivVars,
    const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts, uint32_t depth = 0) {
    if (!rawExpr || depth > 14) return {};
    const hir::Expr *e = resolveImmLocalExpr(rawExpr, immDefs, ivVars, depth);
    if (!e) return {};

    if (const auto *ic = std::get_if<hir::IntConst>(&e->node)) {
        if (ic->bits <= static_cast<uint64_t>(INT64_MAX)) {
            return LinearForm{true, {}, 0, static_cast<int64_t>(ic->bits), {}};
        }
        return {};
    }
    if (const auto *lr = std::get_if<hir::LocalRef>(&e->node)) {
        if (ivVars.count(lr->local) > 0) {
            return LinearForm{true, {}, 1, 0, {}};
        }
        if (auto cIt = knownConsts.find(lr->local); cIt != knownConsts.end()) {
            return LinearForm{true, {}, 0, cIt->second, {}};
        }
        if (invariantOuter.count(lr->local) > 0) {
            LinearForm lf{true, {}, 0, 0, {}};
            addSymBaseTerm(lf.symBase, lr->local, 1);
            return lf;
        }
        return {};
    }
    if (const auto *un = std::get_if<hir::UnaryExpr>(&e->node)) {
        if (un->op == ast::UnaryOp::Neg && un->operand) {
            LinearForm sub = extractLinearForm(un->operand.get(), ivVars, invariantOuter, immDefs,
                                               knownConsts, depth + 1);
            if (!sub.valid || sub.invRow.valid) return {};
            int64_t negIv = 0, negOff = 0;
            if (__builtin_mul_overflow(sub.ivCoeff, int64_t{-1}, &negIv) ||
                __builtin_mul_overflow(sub.constOff, int64_t{-1}, &negOff) ||
                !scaleSymBase(sub.symBase, -1)) {
                return {};
            }
            sub.ivCoeff = negIv;
            sub.constOff = negOff;
            return sub;
        }
        return {};
    }
    if (const auto *bin = std::get_if<hir::BinaryExpr>(&e->node)) {
        if (!bin->lhs || !bin->rhs) return {};
        if (bin->op == ast::BinaryOp::Add || bin->op == ast::BinaryOp::Sub) {
            LinearForm l = extractLinearForm(bin->lhs.get(), ivVars, invariantOuter, immDefs,
                                             knownConsts, depth + 1);
            LinearForm r = extractLinearForm(bin->rhs.get(), ivVars, invariantOuter, immDefs,
                                             knownConsts, depth + 1);
            if (!l.valid || !r.valid) return {};
            const int64_t sign = (bin->op == ast::BinaryOp::Add) ? 1 : -1;
            InvRowTerm mergedRow;
            if (l.invRow.valid && !r.invRow.valid) {
                mergedRow = l.invRow;
            } else if (!l.invRow.valid && r.invRow.valid) {
                if (sign != 1) return {};
                mergedRow = r.invRow;
            } else if (l.invRow.valid && r.invRow.valid) {
                if (sign == -1 && l.invRow == r.invRow) {
                    mergedRow = InvRowTerm{};
                } else {
                    return {};
                }
            }
            int64_t rIv = 0, rOff = 0, newIv = 0, newOff = 0;
            if (__builtin_mul_overflow(r.ivCoeff, sign, &rIv) ||
                __builtin_mul_overflow(r.constOff, sign, &rOff) ||
                __builtin_add_overflow(l.ivCoeff, rIv, &newIv) ||
                __builtin_add_overflow(l.constOff, rOff, &newOff) ||
                !mergeSymBase(l.symBase, r.symBase, sign)) {
                return {};
            }
            l.ivCoeff = newIv;
            l.constOff = newOff;
            l.invRow = std::move(mergedRow);
            return l;
        }
        if (bin->op == ast::BinaryOp::Mul) {
            LinearForm l = extractLinearForm(bin->lhs.get(), ivVars, invariantOuter, immDefs,
                                             knownConsts, depth + 1);
            LinearForm r = extractLinearForm(bin->rhs.get(), ivVars, invariantOuter, immDefs,
                                             knownConsts, depth + 1);
            auto scaleForm = [](LinearForm f, int64_t k) -> LinearForm {
                if (f.invRow.valid) return {};
                int64_t newIv = 0, newOff = 0;
                if (__builtin_mul_overflow(f.ivCoeff, k, &newIv) ||
                    __builtin_mul_overflow(f.constOff, k, &newOff) ||
                    !scaleSymBase(f.symBase, k)) {
                    return {};
                }
                f.ivCoeff = newIv;
                f.constOff = newOff;
                return f;
            };
            if (l.valid && r.valid) {
                if (l.ivCoeff == 0 && l.symBase.empty() && !l.invRow.valid)
                    return scaleForm(std::move(r), l.constOff);
                if (r.ivCoeff == 0 && r.symBase.empty() && !r.invRow.valid)
                    return scaleForm(std::move(l), r.constOff);
            }
            // Invariant row product: `(outerRowVar + rowShift) * stride` (e.g. `i * w`, `(i - 1) * w`)
            auto tryInvRowMul = [&](const LinearForm &rowLf,
                                    const hir::Expr *strideSide) -> LinearForm {
                if (!rowLf.valid || rowLf.ivCoeff != 0 || rowLf.invRow.valid ||
                    rowLf.symBase.size() != 1 || rowLf.symBase[0].second != 1) {
                    return {};
                }
                auto sp = extractStrideProduct(strideSide, invariantOuter, immDefs, knownConsts,
                                               depth + 1);
                if (!sp.has_value() || !sp->isValid()) return {};
                LinearForm out;
                out.valid = true;
                out.invRow = InvRowTerm{true, rowLf.symBase[0].first, rowLf.constOff, *sp};
                return out;
            };
            if (LinearForm res = tryInvRowMul(l, bin->rhs.get()); res.valid) return res;
            if (LinearForm res = tryInvRowMul(r, bin->lhs.get()); res.valid) return res;
            return {};
        }
        if (bin->op == ast::BinaryOp::Shl) {
            LinearForm l = extractLinearForm(bin->lhs.get(), ivVars, invariantOuter, immDefs,
                                             knownConsts, depth + 1);
            LinearForm r = extractLinearForm(bin->rhs.get(), ivVars, invariantOuter, immDefs,
                                             knownConsts, depth + 1);
            if (l.valid && r.valid && !l.invRow.valid && !r.invRow.valid && r.ivCoeff == 0 &&
                r.symBase.empty() && r.constOff >= 0 && r.constOff <= 60) {
                const int64_t k = int64_t{1} << r.constOff;
                int64_t newIv = 0, newOff = 0;
                if (!__builtin_mul_overflow(l.ivCoeff, k, &newIv) &&
                    !__builtin_mul_overflow(l.constOff, k, &newOff) &&
                    scaleSymBase(l.symBase, k)) {
                    l.ivCoeff = newIv;
                    l.constOff = newOff;
                    return l;
                }
            }
        }
    }
    return {};
}

// Extract positive symbolic product `S = constFactor * sym_1 * sym_2 * ...`
std::optional<StrideProd> extractStrideProduct(
    const hir::Expr *rawExpr, const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts, uint32_t depth) {
    if (!rawExpr || depth > 10) return std::nullopt;
    static const std::unordered_set<hir::LocalId> kEmptyStop;
    const hir::Expr *e = resolveImmLocalExpr(rawExpr, immDefs, kEmptyStop, depth);
    if (!e) return std::nullopt;

    if (const auto *ic = std::get_if<hir::IntConst>(&e->node)) {
        if (ic->bits > 0 && ic->bits <= static_cast<uint64_t>(INT64_MAX)) {
            return StrideProd{static_cast<int64_t>(ic->bits), {}};
        }
        return std::nullopt;
    }
    if (const auto *lr = std::get_if<hir::LocalRef>(&e->node)) {
        if (auto cIt = knownConsts.find(lr->local); cIt != knownConsts.end() && cIt->second > 0) {
            return StrideProd{cIt->second, {}};
        }
        if (invariantOuter.count(lr->local) > 0) {
            return StrideProd{1, {lr->local}};
        }
        return std::nullopt;
    }
    if (const auto *bin = std::get_if<hir::BinaryExpr>(&e->node)) {
        if (bin->op == ast::BinaryOp::Mul && bin->lhs && bin->rhs) {
            auto l = extractStrideProduct(bin->lhs.get(), invariantOuter, immDefs, knownConsts,
                                          depth + 1);
            auto r = extractStrideProduct(bin->rhs.get(), invariantOuter, immDefs, knownConsts,
                                          depth + 1);
            if (l.has_value() && r.has_value()) {
                return mulStrideProd(*l, *r);
            }
        }
    }
    return std::nullopt;
}

// Extract `(iv + ivOff) * S` where `S` is a positive StrideProd!
bool extractIVTimesStrideProd(
    const hir::Expr *rawExpr, const std::unordered_set<hir::LocalId> &ivVars,
    const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts, StrideProd &outStride,
    int64_t &outIvShift, uint32_t depth = 0) {
    if (!rawExpr || depth > 10) return false;
    const hir::Expr *e = resolveImmLocalExpr(rawExpr, immDefs, ivVars, depth);
    if (!e) return false;
    const auto *bin = std::get_if<hir::BinaryExpr>(&e->node);
    if (!bin || !bin->lhs || !bin->rhs) return false;

    // Power-of-2 bit-shift stride: `(iv + c) << k` == `(iv + c) * (1 << k)`
    if (bin->op == ast::BinaryOp::Shl) {
        LinearForm shLf = extractLinearForm(bin->rhs.get(), ivVars, invariantOuter, immDefs,
                                            knownConsts, depth + 1);
        if (shLf.valid && shLf.ivCoeff == 0 && shLf.symBase.empty() && shLf.constOff >= 1 &&
            shLf.constOff <= 60) {
            LinearForm ivLf = extractLinearForm(bin->lhs.get(), ivVars, invariantOuter, immDefs,
                                                knownConsts, depth + 1);
            if (ivLf.valid && ivLf.ivCoeff == 1 && ivLf.symBase.empty()) {
                outStride = StrideProd{int64_t{1} << shLf.constOff, {}};
                outIvShift = ivLf.constOff;
                return true;
            }
        }
        return false;
    }

    if (bin->op != ast::BinaryOp::Mul) return false;

    auto checkPair = [&](const hir::Expr *ivSide, const hir::Expr *sSide) -> bool {
        auto sp = extractStrideProduct(sSide, invariantOuter, immDefs, knownConsts, depth + 1);
        if (!sp.has_value()) return false;
        // Direct `(iv + c) * S`
        LinearForm lf = extractLinearForm(ivSide, ivVars, invariantOuter, immDefs, knownConsts,
                                          depth + 1);
        if (lf.valid && lf.ivCoeff == 1 && lf.symBase.empty()) {
            outStride = *sp;
            outIvShift = lf.constOff;
            return true;
        }
        // Associative `(iv * S1) * S2` -> `iv * (S1 * S2)`
        StrideProd innerSp;
        int64_t innerShift = 0;
        if (extractIVTimesStrideProd(ivSide, ivVars, invariantOuter, immDefs, knownConsts, innerSp,
                                     innerShift, depth + 1)) {
            auto prod = mulStrideProd(innerSp, *sp);
            if (prod.has_value()) {
                outStride = *prod;
                outIvShift = innerShift;
                return true;
            }
        }
        return false;
    };
    return checkPair(bin->lhs.get(), bin->rhs.get()) || checkPair(bin->rhs.get(), bin->lhs.get());
}

// Prove that `expr` is mathematically bounded `0 <= expr < boundStride`!
// Supports:
//  - Constant `0 <= c < boundStride.constFactor` (when `boundStride.symFactors.empty()`)
//  - Inner bounded IV `j` where `0 <= j < B` and `B == boundStride`
//  - Mixed-radix 2D inner offset `j * S2 + k` where `0 <= j < S1`, `0 <= k < S2`, `S1 * S2 == boundStride`
//  - Scaled inner offset `inner * K + c` where `0 <= inner < S`, `0 <= c < K`, `S * K == boundStride`
bool proveInnerBoundedBy(
    const hir::Expr *rawExpr, const StrideProd &boundStride,
    const std::unordered_map<hir::LocalId, InnerBoundInfo> &innerBoundedIVs,
    const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts, uint32_t depth = 0) {
    if (!rawExpr || depth > 10 || !boundStride.isValid()) return false;
    std::unordered_set<hir::LocalId> innerStop;
    for (const auto &[lid, _] : innerBoundedIVs) innerStop.insert(lid);
    const hir::Expr *e = resolveImmLocalExpr(rawExpr, immDefs, innerStop, depth);
    if (!e) return false;

    // 1. Constant `0 <= c < C`
    if (const auto *ic = std::get_if<hir::IntConst>(&e->node)) {
        if (boundStride.symFactors.empty() && ic->bits < static_cast<uint64_t>(boundStride.constFactor)) {
            return true;
        }
        return false;
    }

    // 2. Direct inner bounded IV `0 <= j < B` with `B == boundStride`
    if (const auto *lr = std::get_if<hir::LocalRef>(&e->node)) {
        auto it = innerBoundedIVs.find(lr->local);
        if (it != innerBoundedIVs.end()) {
            const StrideProd bsp = it->second.asStrideProd();
            if (bsp == boundStride) return true;
            if (bsp.symFactors.empty() && boundStride.symFactors.empty() &&
                bsp.constFactor <= boundStride.constFactor) {
                return true;
            }
        }
        return false;
    }

    // 3. Bitmask bounded offset: `(expr & M)` for constant M >= 0 => `0 <= (expr & M) < M + 1`!
    if (const auto *bin = std::get_if<hir::BinaryExpr>(&e->node)) {
        if (bin->op == ast::BinaryOp::BitAnd && bin->lhs && bin->rhs &&
            boundStride.symFactors.empty()) {
            auto checkMask = [&](const hir::Expr *maskSide) -> bool {
                const SymbolicBound mb = extractSymbolicBound(maskSide);
                return mb.kind == SymbolicBound::Kind::Const && mb.constant >= 0 &&
                       mb.constant < boundStride.constFactor;
            };
            if (checkMask(bin->lhs.get()) || checkMask(bin->rhs.get())) {
                return true;
            }
        }
        if (bin->op == ast::BinaryOp::Add && bin->lhs && bin->rhs) {
            auto tryDecompose = [&](const hir::Expr *mulPart, const hir::Expr *remPart) -> bool {
                const hir::Expr *mp = resolveImmLocalExpr(mulPart, immDefs, innerStop, depth + 1);
                const auto *mbin = mp ? std::get_if<hir::BinaryExpr>(&mp->node) : nullptr;
                if (!mbin || mbin->op != ast::BinaryOp::Mul || !mbin->lhs || !mbin->rhs) {
                    return false;
                }
                auto tryMulOrder = [&](const hir::Expr *hiExpr, const hir::Expr *lowStrideExpr) -> bool {
                    auto lowSp = extractStrideProduct(lowStrideExpr, invariantOuter, immDefs,
                                                      knownConsts, depth + 1);
                    if (!lowSp.has_value() || !lowSp->isValid()) return false;
                    // Divide `boundStride` by `lowSp` to get `highSp`!
                    if (boundStride.constFactor % lowSp->constFactor != 0) return false;
                    StrideProd highSp;
                    highSp.constFactor = boundStride.constFactor / lowSp->constFactor;
                    // Multiset subtraction: boundStride.symFactors - lowSp->symFactors
                    highSp.symFactors = boundStride.symFactors;
                    for (hir::LocalId sf : lowSp->symFactors) {
                        auto fit = std::find(highSp.symFactors.begin(), highSp.symFactors.end(), sf);
                        if (fit == highSp.symFactors.end()) return false;
                        highSp.symFactors.erase(fit);
                    }
                    if (!highSp.isValid()) return false;
                    return proveInnerBoundedBy(hiExpr, highSp, innerBoundedIVs, invariantOuter,
                                               immDefs, knownConsts, depth + 1) &&
                           proveInnerBoundedBy(remPart, *lowSp, innerBoundedIVs, invariantOuter,
                                               immDefs, knownConsts, depth + 1);
                };
                return tryMulOrder(mbin->lhs.get(), mbin->rhs.get()) ||
                       tryMulOrder(mbin->rhs.get(), mbin->lhs.get());
            };
            if (tryDecompose(bin->lhs.get(), bin->rhs.get()) ||
                tryDecompose(bin->rhs.get(), bin->lhs.get())) {
                return true;
            }
        }
    }
    return false;
}

AffineIndex classifyAffineIndex(
    const hir::Expr *rawExpr, const std::unordered_set<hir::LocalId> &ivVars,
    const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, InnerBoundInfo> &innerBoundedIVs,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts, uint32_t depth = 0) {
    if (!rawExpr || depth > 12) return {};

    // 1. General linear form: `invRow + symBase + scale * iv + offset`
    {
        LinearForm lf = extractLinearForm(rawExpr, ivVars, invariantOuter, immDefs, knownConsts,
                                          depth);
        if (lf.valid && lf.ivCoeff != 0) {
            return AffineIndex{AffineIndex::Kind::Linear, std::move(lf.symBase), lf.ivCoeff,
                               lf.constOff, StrideProd{}, 0, std::move(lf.invRow)};
        }
    }

    // 2. Generalized 2D / 3D / RGBA Mixed-Radix BlockStrided forms!
    const hir::Expr *e = resolveImmLocalExpr(rawExpr, immDefs, ivVars, depth);
    if (!e) return {};

    if (const auto *bin = std::get_if<hir::BinaryExpr>(&e->node)) {
        // 2-pre: `BlockStrided(S) * K` (zero channel offset, e.g. `rgba[(i * cols + j) * 4]`)
        if (bin->op == ast::BinaryOp::Mul && bin->lhs && bin->rhs) {
            auto tryMulScale = [&](const hir::Expr *baseSide,
                                   const hir::Expr *kSide) -> std::optional<AffineIndex> {
                auto kSp = extractStrideProduct(kSide, invariantOuter, immDefs, knownConsts,
                                                depth + 1);
                if (!kSp.has_value() || !kSp->isValid()) return std::nullopt;
                const AffineIndex baseAf = classifyAffineIndex(
                    baseSide, ivVars, invariantOuter, innerBoundedIVs, immDefs, knownConsts,
                    depth + 1);
                if (baseAf.kind == AffineIndex::Kind::BlockStrided && baseAf.symBase.empty()) {
                    auto combined = mulStrideProd(baseAf.blockStride, *kSp);
                    if (combined.has_value()) {
                        return AffineIndex::makeBlockStrided({}, *combined);
                    }
                }
                return std::nullopt;
            };
            if (auto r = tryMulScale(bin->lhs.get(), bin->rhs.get()); r.has_value()) return *r;
            if (auto r = tryMulScale(bin->rhs.get(), bin->lhs.get()); r.has_value()) return *r;
        }
        // 2-sub: `(iv * S + j) - c` where `j` has `lowerConst >= c >= 0` (e.g. `grid[i * 500 + j - 1]` for `j in 1..500`)
        if (bin->op == ast::BinaryOp::Sub && bin->lhs && bin->rhs) {
            const SymbolicBound rb = extractSymbolicBound(bin->rhs.get());
            if (rb.kind == SymbolicBound::Kind::Const && rb.constant >= 0) {
                const hir::Expr *ls = resolveImmLocalExpr(bin->lhs.get(), immDefs, ivVars, depth + 1);
                if (const auto *lbin = ls ? std::get_if<hir::BinaryExpr>(&ls->node) : nullptr) {
                    if (lbin->op == ast::BinaryOp::Add && lbin->lhs && lbin->rhs) {
                        auto trySubShift = [&](const hir::Expr *ivMulSide,
                                               const hir::Expr *jSide) -> std::optional<AffineIndex> {
                            StrideProd sp;
                            int64_t ivShift = 0;
                            if (!extractIVTimesStrideProd(ivMulSide, ivVars, invariantOuter, immDefs,
                                                          knownConsts, sp, ivShift, depth + 1) ||
                                ivShift != 0 || !sp.isValid()) {
                                return std::nullopt;
                            }
                            if (const auto *jLr = std::get_if<hir::LocalRef>(&jSide->node)) {
                                auto it = innerBoundedIVs.find(jLr->local);
                                if (it != innerBoundedIVs.end() && it->second.lowerConst >= rb.constant) {
                                    const StrideProd bsp = it->second.asStrideProd();
                                    if (bsp == sp ||
                                        (bsp.symFactors.empty() && sp.symFactors.empty() &&
                                         bsp.constFactor <= sp.constFactor)) {
                                        return AffineIndex::makeBlockStrided({}, sp);
                                    }
                                }
                            }
                            return std::nullopt;
                        };
                        if (auto r = trySubShift(lbin->lhs.get(), lbin->rhs.get()); r.has_value())
                            return *r;
                        if (auto r = trySubShift(lbin->rhs.get(), lbin->lhs.get()); r.has_value())
                            return *r;
                    }
                }
            }
        }
        if (bin->op == ast::BinaryOp::Add || bin->op == ast::BinaryOp::BitOr) {
            // 2a. `(iv + shift) * S + inner` (or `(iv << k) | inner`) where `0 <= inner < S`!
            auto checkDirectBlock = [&](const hir::Expr *ivMulSide,
                                        const hir::Expr *innerSide) -> std::optional<AffineIndex> {
                StrideProd sp;
                int64_t ivShift = 0;
                if (extractIVTimesStrideProd(ivMulSide, ivVars, invariantOuter, immDefs,
                                             knownConsts, sp, ivShift, depth + 1) &&
                    sp.isValid()) {
                    // For BitOr, require power-of-2 constant stride (non-overlapping bit ranges).
                    if (bin->op == ast::BinaryOp::BitOr) {
                        if (!sp.symFactors.empty() || sp.constFactor <= 0 ||
                            (sp.constFactor & (sp.constFactor - 1)) != 0) {
                            return std::nullopt;
                        }
                    }
                    if (proveInnerBoundedBy(innerSide, sp, innerBoundedIVs, invariantOuter, immDefs,
                                            knownConsts, depth + 1)) {
                        return AffineIndex::makeBlockStrided({}, sp, ivShift);
                    }
                }
                return std::nullopt;
            };
            if (auto r = checkDirectBlock(bin->lhs.get(), bin->rhs.get()); r.has_value()) return *r;
            if (auto r = checkDirectBlock(bin->rhs.get(), bin->lhs.get()); r.has_value()) return *r;
        }
        if (bin->op == ast::BinaryOp::Add && bin->lhs && bin->rhs) {

            // 2b. Reassociate `((iv * S1 * S2) + j * S2) + k` -> `(iv * S1 * S2) + (j * S2 + k)`!
            auto checkReassoc3D = [&](const hir::Expr *leftSum,
                                      const hir::Expr *kSide) -> std::optional<AffineIndex> {
                const hir::Expr *ls = resolveImmLocalExpr(leftSum, immDefs, ivVars, depth + 1);
                const auto *lbin = ls ? std::get_if<hir::BinaryExpr>(&ls->node) : nullptr;
                if (!lbin || lbin->op != ast::BinaryOp::Add || !lbin->lhs || !lbin->rhs) {
                    return std::nullopt;
                }
                auto tryInnerPair = [&](const hir::Expr *planeSide,
                                        const hir::Expr *rowSide) -> std::optional<AffineIndex> {
                    StrideProd planeSp;
                    int64_t ivShift = 0;
                    if (!extractIVTimesStrideProd(planeSide, ivVars, invariantOuter, immDefs,
                                                  knownConsts, planeSp, ivShift, depth + 1) ||
                        ivShift != 0 || !planeSp.isValid()) {
                        return std::nullopt;
                    }
                    // Synthesize temporary `rowSide + kSide` proof without allocating!
                    const hir::Expr *rs = resolveImmLocalExpr(rowSide, immDefs, ivVars, depth + 1);
                    const auto *rbin = rs ? std::get_if<hir::BinaryExpr>(&rs->node) : nullptr;
                    if (!rbin || rbin->op != ast::BinaryOp::Mul || !rbin->lhs || !rbin->rhs) {
                        return std::nullopt;
                    }
                    auto checkRowMul = [&](const hir::Expr *jExpr,
                                           const hir::Expr *s2Expr) -> bool {
                        auto s2 = extractStrideProduct(s2Expr, invariantOuter, immDefs, knownConsts,
                                                       depth + 1);
                        if (!s2.has_value() || !s2->isValid()) return false;
                        if (planeSp.constFactor % s2->constFactor != 0) return false;
                        StrideProd s1;
                        s1.constFactor = planeSp.constFactor / s2->constFactor;
                        s1.symFactors = planeSp.symFactors;
                        for (hir::LocalId sf : s2->symFactors) {
                            auto fit = std::find(s1.symFactors.begin(), s1.symFactors.end(), sf);
                            if (fit == s1.symFactors.end()) return false;
                            s1.symFactors.erase(fit);
                        }
                        if (!s1.isValid()) return false;
                        return proveInnerBoundedBy(jExpr, s1, innerBoundedIVs, invariantOuter,
                                                   immDefs, knownConsts, depth + 1) &&
                               proveInnerBoundedBy(kSide, *s2, innerBoundedIVs, invariantOuter,
                                                   immDefs, knownConsts, depth + 1);
                    };
                    if (checkRowMul(rbin->lhs.get(), rbin->rhs.get()) ||
                        checkRowMul(rbin->rhs.get(), rbin->lhs.get())) {
                        return AffineIndex::makeBlockStrided({}, planeSp);
                    }
                    return std::nullopt;
                };
                if (auto r = tryInnerPair(lbin->lhs.get(), lbin->rhs.get()); r.has_value()) return r;
                return tryInnerPair(lbin->rhs.get(), lbin->lhs.get());
            };
            if (auto r = checkReassoc3D(bin->lhs.get(), bin->rhs.get()); r.has_value()) return *r;
            if (auto r = checkReassoc3D(bin->rhs.get(), bin->lhs.get()); r.has_value()) return *r;

            // 2c. Compositional scaling: `BlockStrided(S) * K + r` (0 <= r < K) -> `BlockStrided(S * K)`
            //     Covers `(i * rows + j) * cols + k` and `(i * cols + j) * 4 + c`!
            auto checkComposed = [&](const hir::Expr *mulSide,
                                     const hir::Expr *remSide) -> std::optional<AffineIndex> {
                const hir::Expr *ms = resolveImmLocalExpr(mulSide, immDefs, ivVars, depth + 1);
                const auto *mbin = ms ? std::get_if<hir::BinaryExpr>(&ms->node) : nullptr;
                if (!mbin || mbin->op != ast::BinaryOp::Mul || !mbin->lhs || !mbin->rhs) {
                    return std::nullopt;
                }
                auto tryOrder = [&](const hir::Expr *baseSide,
                                    const hir::Expr *kSide) -> std::optional<AffineIndex> {
                    auto kSp = extractStrideProduct(kSide, invariantOuter, immDefs, knownConsts,
                                                    depth + 1);
                    if (!kSp.has_value() || !kSp->isValid()) return std::nullopt;
                    if (!proveInnerBoundedBy(remSide, *kSp, innerBoundedIVs, invariantOuter,
                                             immDefs, knownConsts, depth + 1)) {
                        return std::nullopt;
                    }
                    const AffineIndex baseAf = classifyAffineIndex(
                        baseSide, ivVars, invariantOuter, innerBoundedIVs, immDefs, knownConsts,
                        depth + 1);
                    if (baseAf.kind == AffineIndex::Kind::BlockStrided && baseAf.symBase.empty()) {
                        auto combined = mulStrideProd(baseAf.blockStride, *kSp);
                        if (combined.has_value()) {
                            return AffineIndex::makeBlockStrided({}, *combined);
                        }
                    }
                    return std::nullopt;
                };
                if (auto r = tryOrder(mbin->lhs.get(), mbin->rhs.get()); r.has_value()) return r;
                return tryOrder(mbin->rhs.get(), mbin->lhs.get());
            };
            if (auto r = checkComposed(bin->lhs.get(), bin->rhs.get()); r.has_value()) return *r;
            if (auto r = checkComposed(bin->rhs.get(), bin->lhs.get()); r.has_value()) return *r;

            // 2d. Loop-invariant base shift: `invariantBase + BlockStrided(S)` -> `BlockStrided(inv, S)`
            auto checkShifted = [&](const hir::Expr *invSide,
                                    const hir::Expr *blkSide) -> std::optional<AffineIndex> {
                LinearForm lf = extractLinearForm(invSide, ivVars, invariantOuter, immDefs,
                                                  knownConsts, depth + 1);
                if (!lf.valid || lf.ivCoeff != 0 || lf.constOff != 0) return std::nullopt;
                AffineIndex b = classifyAffineIndex(blkSide, ivVars, invariantOuter,
                                                    innerBoundedIVs, immDefs, knownConsts,
                                                    depth + 1);
                if (b.kind == AffineIndex::Kind::BlockStrided) {
                    if (mergeSymBase(b.symBase, lf.symBase, 1)) return b;
                }
                return std::nullopt;
            };
            if (auto r = checkShifted(bin->lhs.get(), bin->rhs.get()); r.has_value()) return *r;
            if (auto r = checkShifted(bin->rhs.get(), bin->lhs.get()); r.has_value()) return *r;
        }
    }
    return {};
}

// Classify a disjoint sub-slice `buf[lo..hi]` inside a parallel loop!
// Proves that for distinct outer iterations i1 != i2, `[lo(i1), hi(i1)) ∩ [lo(i2), hi(i2)) = ∅`.
std::optional<AffineIndex> classifyDisjointSubSlice(
    const hir::Expr *loExpr, const hir::Expr *hiExpr, int64_t loopStep,
    const std::unordered_set<hir::LocalId> &ivVars,
    const std::unordered_set<hir::LocalId> &invariantOuter,
    const std::unordered_map<hir::LocalId, const hir::Expr *> &immDefs,
    const std::unordered_map<hir::LocalId, int64_t> &knownConsts) {
    if (!loExpr || !hiExpr) return std::nullopt;

    // Pattern A: `buf[iv * S .. (iv + 1) * S]` or `buf[iv * S .. iv * S + W]` (0 < W <= S)
    StrideProd loSp;
    int64_t loShift = 0;
    if (extractIVTimesStrideProd(loExpr, ivVars, invariantOuter, immDefs, knownConsts, loSp,
                                 loShift) &&
        loShift == 0 && loSp.isValid()) {
        // Case A1: `hi == (iv + 1) * S`
        StrideProd hiSp;
        int64_t hiShift = 0;
        if (extractIVTimesStrideProd(hiExpr, ivVars, invariantOuter, immDefs, knownConsts, hiSp,
                                     hiShift) &&
            hiSp == loSp && hiShift == 1) {
            return AffineIndex::makeBlockStrided({}, loSp);
        }
        // Case A2: `hi == iv * S + W` where `W == S` (or const `0 < W <= S.constFactor`)
        const hir::Expr *he = resolveImmLocalExpr(hiExpr, immDefs, ivVars);
        if (const auto *hbin = he ? std::get_if<hir::BinaryExpr>(&he->node) : nullptr) {
            if (hbin->op == ast::BinaryOp::Add && hbin->lhs && hbin->rhs) {
                auto checkHiAdd = [&](const hir::Expr *mulPart, const hir::Expr *wPart) -> bool {
                    StrideProd hSp;
                    int64_t hSh = 0;
                    if (!extractIVTimesStrideProd(mulPart, ivVars, invariantOuter, immDefs,
                                                  knownConsts, hSp, hSh) ||
                        hSh != 0 || !(hSp == loSp)) {
                        return false;
                    }
                    auto wSp = extractStrideProduct(wPart, invariantOuter, immDefs, knownConsts);
                    if (!wSp.has_value()) return false;
                    if (*wSp == loSp) return true;
                    if (wSp->symFactors.empty() && loSp.symFactors.empty() &&
                        wSp->constFactor > 0 && wSp->constFactor <= loSp.constFactor) {
                        return true;
                    }
                    return false;
                };
                if (checkHiAdd(hbin->lhs.get(), hbin->rhs.get()) ||
                    checkHiAdd(hbin->rhs.get(), hbin->lhs.get())) {
                    return AffineIndex::makeBlockStrided({}, loSp);
                }
            }
        }
    }

    // Pattern B: Linear constant-stride sub-slices:
    //   `buf[scale * iv + off .. scale * iv + off + W]` where `0 < W <= |scale * loopStep|`!
    LinearForm loLf = extractLinearForm(loExpr, ivVars, invariantOuter, immDefs, knownConsts);
    LinearForm hiLf = extractLinearForm(hiExpr, ivVars, invariantOuter, immDefs, knownConsts);
    if (loLf.valid && hiLf.valid && loLf.ivCoeff != 0 && loLf.ivCoeff == hiLf.ivCoeff &&
        loLf.symBase == hiLf.symBase) {
        int64_t width = 0;
        int64_t effStep = 0;
        if (!__builtin_sub_overflow(hiLf.constOff, loLf.constOff, &width) &&
            !__builtin_mul_overflow(loLf.ivCoeff, loopStep, &effStep)) {
            const uint64_t absStep = (effStep < 0)
                                         ? (0ULL - static_cast<uint64_t>(effStep))
                                         : static_cast<uint64_t>(effStep);
            if (width > 0 && static_cast<uint64_t>(width) <= absStep && loLf.constOff == 0) {
                return AffineIndex::makeBlockStrided(loLf.symBase,
                                                     StrideProd{static_cast<int64_t>(absStep), {}});
            }
        }
    }
    return std::nullopt;
}

uint64_t absI64ToU64(int64_t v) noexcept {
    return (v < 0) ? (0ULL - static_cast<uint64_t>(v)) : static_cast<uint64_t>(v);
}

// Mathematical injectivity & cross-iteration disjointness check (Stride-Aware Window + GCD/Bézout + Mixed-Radix + Distinct-Row):
// Returns true iff for ALL distinct trips k1 != k2, access `a(k1)` NEVER equals `b(k2)`!
bool affineAccessesDisjointAcrossIters(const AffineIndex &a, const AffineIndex &b,
                                       int64_t dirStep,
                                       const LoopRowBound *rowBound = nullptr) noexcept {
    if (!a.isAffine() || !b.isAffine() || a.kind != b.kind || dirStep == 0) return false;
    if (a.symBase != b.symBase) return false;

    if (a.kind == AffineIndex::Kind::Linear) {
        if (!(a.invRow == b.invRow)) {
            // Theorem 3 (Distinct Invariant Row Disjointness for Inner Loops):
            //   `(rowVar + shiftA) * S + (iv + offA)` vs `(rowVar + shiftB) * S + (iv + offB)`
            //   When shiftA != shiftB and BOTH `0 <= iv + offA < S` and `0 <= iv + offB < S`
            //   hold over the loop's domain [lo, hi), the two accesses touch strictly disjoint
            //   rows for ALL (k1, k2)! (Unlocks DP wavefront / Gauss-Seidel inner-loop par!)
            if (rowBound && rowBound->hasLower && rowBound->hasUpper && a.invRow.valid &&
                b.invRow.valid && a.invRow.rowVar == b.invRow.rowVar &&
                a.invRow.stride == b.invRow.stride && a.invRow.rowShift != b.invRow.rowShift &&
                a.scale == 1 && b.scale == 1 && a.symBase.empty() && b.symBase.empty()) {
                const bool strideMatches =
                    (rowBound->upperStride == a.invRow.stride) ||
                    (rowBound->upperStride.symFactors.empty() &&
                     a.invRow.stride.symFactors.empty() &&
                     rowBound->upperStride.constFactor <= a.invRow.stride.constFactor);
                if (strideMatches) {
                    int64_t loA = 0, loB = 0, hiA = 0, hiB = 0;
                    if (!__builtin_add_overflow(rowBound->lowerConst, a.offset, &loA) &&
                        !__builtin_add_overflow(rowBound->lowerConst, b.offset, &loB) &&
                        !__builtin_add_overflow(rowBound->upperOff, a.offset, &hiA) &&
                        !__builtin_add_overflow(rowBound->upperOff, b.offset, &hiB) &&
                        loA >= 0 && loB >= 0 && hiA <= 0 && hiB <= 0) {
                        return true;
                    }
                }
            }
            return false;
        }
        int64_t effA = 0, effB = 0;
        if (__builtin_mul_overflow(a.scale, dirStep, &effA) ||
            __builtin_mul_overflow(b.scale, dirStep, &effB) || effA == 0 || effB == 0) {
            return false;
        }
        const uint64_t absDiff =
            (a.offset >= b.offset)
                ? (static_cast<uint64_t>(a.offset) - static_cast<uint64_t>(b.offset))
                : (static_cast<uint64_t>(b.offset) - static_cast<uint64_t>(a.offset));
        const uint64_t absA = absI64ToU64(effA);
        const uint64_t absB = absI64ToU64(effB);

        // Theorem 1 (Same-Slope Offset Window):
        //   A * k1 + B1 == A * k2 + B2 with k1 != k2 => |A| * |k1 - k2| == |B2 - B1| >= |A|.
        //   Thus |B2 - B1| < |A| proves NO cross-iteration collision exists!
        if (effA == effB && absDiff < absA) {
            return true;
        }

        // Theorem 2 (GCD / Bézout Non-Divisibility Test):
        //   A1 * k1 - A2 * k2 == B2 - B1 has NO integer solution if gcd(|A1|, |A2|) ∤ |B2 - B1|!
        //   Covers e.g. `a[2*i]` (even) vs `a[2*i + 3]` (odd), or `a[4*i]` vs `a[2*i + 1]`!
        const uint64_t g = std::gcd(absA, absB);
        if (g > 1ULL && (absDiff % g) != 0ULL) {
            return true;
        }
        return false;
    }

    if (a.kind == AffineIndex::Kind::BlockStrided) {
        if (!(a.blockStride == b.blockStride) || !a.blockStride.isValid()) {
            return false;
        }
        if (a.blockIvShift == b.blockIvShift) {
            return true;
        }
        // `(k1 * dirStep + shiftA) != (k2 * dirStep + shiftB)` for all k1 != k2:
        // holds whenever |shiftA - shiftB| < |dirStep| or |dirStep| ∤ |shiftA - shiftB|!
        const uint64_t absStep = absI64ToU64(dirStep);
        const uint64_t absDiff =
            (a.blockIvShift >= b.blockIvShift)
                ? (static_cast<uint64_t>(a.blockIvShift) - static_cast<uint64_t>(b.blockIvShift))
                : (static_cast<uint64_t>(b.blockIvShift) - static_cast<uint64_t>(a.blockIvShift));
        return absDiff < absStep || (absStep > 1ULL && (absDiff % absStep) != 0ULL);
    }
    return false;
}

// Field-sensitive AoS / tuple separation: returns true iff two field paths on the SAME element
// provably address non-overlapping bytes (never aliasing through a union or prefix!).
bool fieldPathsDisjoint(const std::vector<FieldStep> &a, const std::vector<FieldStep> &b) noexcept {
    const size_t n = std::min(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        if (a[i].isUnion || b[i].isUnion) return false;
        if (!(a[i] == b[i])) {
            // Distinct non-union fields of the same record/tuple at depth i -> strictly disjoint!
            return a[i].isTuple == b[i].isTuple && a[i].recordId == b[i].recordId;
        }
    }
    return false;
}

// Multi-dimensional + field-sensitive Bernstein disjointness theorem:
// Two accesses on potentially aliasing containers are disjoint across k1 != k2 iff EITHER:
//   (1) their element field paths are strictly non-overlapping (e.g. `p[i].vx` vs `p[j].mass`), OR
//   (2) there exists a SAME subscript dimension d where dims_a[d] ⊥ dims_b[d] across k1 != k2!
bool subscriptsDisjointAcrossIters(const SubscriptAccess &a, const SubscriptAccess &b,
                                   int64_t dirStep,
                                   const LoopRowBound *rowBound = nullptr) noexcept {
    if (a.baseFieldIsArray && b.baseFieldIsArray &&
        fieldPathsDisjoint(a.baseFields, b.baseFields)) {
        return true;
    }
    if (fieldPathsDisjoint(a.fieldPath, b.fieldPath)) {
        return true;
    }
    const size_t minDims = std::min(a.dims.size(), b.dims.size());
    for (size_t d = 0; d < minDims; ++d) {
        if (affineAccessesDisjointAcrossIters(a.dims[d], b.dims[d], dirStep, rowBound)) {
            return true;
        }
    }
    return false;
}

bool subscriptIsSelfInjective(const SubscriptAccess &w) noexcept {
    for (const auto &d : w.dims) {
        if (d.isAffine()) return true;
    }
    return false;
}

// Check whether an expression references any local in `targets`
bool exprReferencesAnyLocal(const hir::Expr &e,
                            const std::unordered_set<hir::LocalId> &targets) noexcept {
    return std::visit(
        [&](const auto &n) -> bool {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::LocalRef>) {
                return targets.count(n.local) > 0;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                 std::is_same_v<T, hir::AddrOfExpr> ||
                                 std::is_same_v<T, hir::DerefExpr>) {
                return n.operand && exprReferencesAnyLocal(*n.operand, targets);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                return (n.lhs && exprReferencesAnyLocal(*n.lhs, targets)) ||
                       (n.rhs && exprReferencesAnyLocal(*n.rhs, targets));
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return n.expr && exprReferencesAnyLocal(*n.expr, targets);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                 std::is_same_v<T, hir::TupleIndexExpr> ||
                                 std::is_same_v<T, hir::SlicePropExpr>) {
                return n.base && exprReferencesAnyLocal(*n.base, targets);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                return (n.base && exprReferencesAnyLocal(*n.base, targets)) ||
                       (n.index && exprReferencesAnyLocal(*n.index, targets));
            } else {
                return false;
            }
        },
        e.node);
}

// Check whether an expression reads from any heap/slice/array element (indicates data-dependent loop bound)
bool exprHasMemoryIndexRead(const hir::Expr &e) noexcept {
    return std::visit(
        [&](const auto &n) -> bool {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::IndexExpr> || std::is_same_v<T, hir::DerefExpr>) {
                return true;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                 std::is_same_v<T, hir::AddrOfExpr>) {
                return n.operand && exprHasMemoryIndexRead(*n.operand);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                return (n.lhs && exprHasMemoryIndexRead(*n.lhs)) ||
                       (n.rhs && exprHasMemoryIndexRead(*n.rhs));
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return n.expr && exprHasMemoryIndexRead(*n.expr);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                 std::is_same_v<T, hir::TupleIndexExpr> ||
                                 std::is_same_v<T, hir::SlicePropExpr>) {
                return n.base && exprHasMemoryIndexRead(*n.base);
            } else {
                return false;
            }
        },
        e.node);
}

// Match canonical `min` / `max` reduction from a single `if cond: acc = val` (no else branch)
bool matchConditionalMinMax(const hir::IfExpr &ifExpr,
                            const std::unordered_set<hir::LocalId> &outerBeforeLoop,
                            const std::vector<hir::LocalDecl> &locals, const TypeRegistry &tr,
                            hir::LocalId &outAcc, hir::ReductionOpKind &outOp,
                            const hir::Expr *&outVal) noexcept {
    if (!ifExpr.condition || !ifExpr.thenBranch || ifExpr.elseBranch) return false;
    const auto *condBin = std::get_if<hir::BinaryExpr>(&ifExpr.condition->node);
    if (!condBin || !condBin->lhs || !condBin->rhs) return false;
    if (condBin->op != ast::BinaryOp::Lt && condBin->op != ast::BinaryOp::Le &&
        condBin->op != ast::BinaryOp::Gt && condBin->op != ast::BinaryOp::Ge) {
        return false;
    }

    // Extract single `acc = val` assignment from `thenBranch`
    const hir::AssignExpr *asg = nullptr;
    if (const auto *directAsg = std::get_if<hir::AssignExpr>(&ifExpr.thenBranch->node)) {
        asg = directAsg;
    } else if (const auto *blk = std::get_if<hir::BlockExpr>(&ifExpr.thenBranch->node)) {
        if (blk->stmts.size() == 1 && !blk->tail) {
            if (const auto *es = std::get_if<hir::ExprStmt>(&blk->stmts[0].node)) {
                if (es->expr) asg = std::get_if<hir::AssignExpr>(&es->expr->node);
            }
        } else if (blk->stmts.empty() && blk->tail) {
            asg = std::get_if<hir::AssignExpr>(&blk->tail->node);
        }
    }
    if (!asg || asg->op != ast::AssignOp::Assign || !asg->target || !asg->value) return false;
    const auto *accLr = std::get_if<hir::LocalRef>(&asg->target->node);
    if (!accLr || outerBeforeLoop.count(accLr->local) == 0) return false;
    if (accLr->local >= locals.size() || !tr.isConcreteInt(locals[accLr->local].type)) return false;

    const hir::LocalId acc = accLr->local;
    const auto *lhsLr = std::get_if<hir::LocalRef>(&condBin->lhs->node);
    const auto *rhsLr = std::get_if<hir::LocalRef>(&condBin->rhs->node);

    // Pattern 1: `if val < acc: acc = val` -> Min; `if val > acc: acc = val` -> Max
    if (rhsLr && rhsLr->local == acc && exprsStructurallyEqual(*condBin->lhs, *asg->value)) {
        outAcc = acc;
        outVal = asg->value.get();
        outOp = (condBin->op == ast::BinaryOp::Lt || condBin->op == ast::BinaryOp::Le)
                    ? hir::ReductionOpKind::Min
                    : hir::ReductionOpKind::Max;
        return true;
    }
    // Pattern 2: `if acc > val: acc = val` -> Min; `if acc < val: acc = val` -> Max
    if (lhsLr && lhsLr->local == acc && exprsStructurallyEqual(*condBin->rhs, *asg->value)) {
        outAcc = acc;
        outVal = asg->value.get();
        outOp = (condBin->op == ast::BinaryOp::Gt || condBin->op == ast::BinaryOp::Ge)
                    ? hir::ReductionOpKind::Min
                    : hir::ReductionOpKind::Max;
        return true;
    }
    return false;
}

// Match sticky boolean monoid: `if cond: found = true` (BoolOr) or `if cond: all_ok = false` (BoolAnd)
bool matchStickyBoolReduction(const hir::IfExpr &ifExpr,
                              const std::unordered_set<hir::LocalId> &outerBeforeLoop,
                              const std::vector<hir::LocalDecl> &locals, const TypeRegistry &tr,
                              hir::LocalId &outAcc, hir::ReductionOpKind &outOp) noexcept {
    if (!ifExpr.condition || !ifExpr.thenBranch || ifExpr.elseBranch) return false;
    const hir::AssignExpr *asg = nullptr;
    if (const auto *directAsg = std::get_if<hir::AssignExpr>(&ifExpr.thenBranch->node)) {
        asg = directAsg;
    } else if (const auto *blk = std::get_if<hir::BlockExpr>(&ifExpr.thenBranch->node)) {
        if (blk->stmts.size() == 1 && !blk->tail) {
            if (const auto *es = std::get_if<hir::ExprStmt>(&blk->stmts[0].node)) {
                if (es->expr) asg = std::get_if<hir::AssignExpr>(&es->expr->node);
            }
        } else if (blk->stmts.empty() && blk->tail) {
            asg = std::get_if<hir::AssignExpr>(&blk->tail->node);
        }
    }
    if (!asg || asg->op != ast::AssignOp::Assign || !asg->target || !asg->value) return false;
    const auto *accLr = std::get_if<hir::LocalRef>(&asg->target->node);
    if (!accLr || outerBeforeLoop.count(accLr->local) == 0) return false;
    if (accLr->local >= locals.size() || !tr.isBool(locals[accLr->local].type)) return false;
    const auto *bc = std::get_if<hir::BoolConst>(&asg->value->node);
    if (!bc) return false;
    outAcc = accLr->local;
    outOp = bc->value ? hir::ReductionOpKind::BoolOr : hir::ReductionOpKind::BoolAnd;
    return true;
}

// Match expanded reduction: `acc = acc + x`, `acc = x + acc`, `acc = acc - x` (signed),
// `acc = acc * x`, `acc = acc &/|/^ x`, `acc = acc && c`, `acc = acc || c`
bool matchExpandedReductionAssign(const hir::AssignExpr &asg,
                                  const std::unordered_set<hir::LocalId> &outerBeforeLoop,
                                  const std::vector<hir::LocalDecl> &locals, const TypeRegistry &tr,
                                  const hir::Program &program, hir::LocalId &outAcc,
                                  hir::ReductionOpKind &outOp, const hir::Expr *&outRhs) noexcept {
    if (asg.op != ast::AssignOp::Assign || !asg.target || !asg.value) return false;
    const auto *accLr = std::get_if<hir::LocalRef>(&asg.target->node);
    if (!accLr || outerBeforeLoop.count(accLr->local) == 0 || accLr->local >= locals.size()) {
        return false;
    }

    const hir::LocalId acc = accLr->local;
    const TypeId accTy = locals[acc].type;

    // Recognize `acc = min_i64(acc, val)` / `acc = max_i64(val, acc)` (pure integer min/max calls)
    if (tr.isConcreteInt(accTy)) {
        if (const auto *call = std::get_if<hir::CallExpr>(&asg.value->node)) {
            if (call->args.size() == 2 && call->args[0] && call->args[1] &&
                call->callee < program.functions.size()) {
                const std::string &fnName = program.functions[call->callee].name;
                std::optional<hir::ReductionOpKind> minMaxKind;
                if (fnName == "min_i64" || fnName == "min_i32" || fnName == "min_u64" ||
                    fnName == "min_u32" || fnName.ends_with(".min_i64") ||
                    fnName.ends_with("::min_i64")) {
                    minMaxKind = hir::ReductionOpKind::Min;
                } else if (fnName == "max_i64" || fnName == "max_i32" || fnName == "max_u64" ||
                           fnName == "max_u32" || fnName.ends_with(".max_i64") ||
                           fnName.ends_with("::max_i64")) {
                    minMaxKind = hir::ReductionOpKind::Max;
                }
                if (minMaxKind.has_value() &&
                    call->callee < program.fnMemorySummaries.size() &&
                    program.fnMemorySummaries[call->callee].effect == hir::MemoryEffectKind::Pure) {
                    const auto *a0Lr = std::get_if<hir::LocalRef>(&call->args[0]->node);
                    const auto *a1Lr = std::get_if<hir::LocalRef>(&call->args[1]->node);
                    const bool a0IsAcc = (a0Lr && a0Lr->local == acc);
                    const bool a1IsAcc = (a1Lr && a1Lr->local == acc);
                    if (a0IsAcc != a1IsAcc) {
                        outAcc = acc;
                        outOp = *minMaxKind;
                        outRhs = a0IsAcc ? call->args[1].get() : call->args[0].get();
                        return true;
                    }
                }
            }
        }
    }

    const auto *bin = std::get_if<hir::BinaryExpr>(&asg.value->node);
    if (!bin || !bin->lhs || !bin->rhs) return false;

    const auto *lLr = std::get_if<hir::LocalRef>(&bin->lhs->node);
    const auto *rLr = std::get_if<hir::LocalRef>(&bin->rhs->node);
    const bool lhsIsAcc = (lLr && lLr->local == acc);
    const bool rhsIsAcc = (rLr && rLr->local == acc);
    if (!lhsIsAcc && !rhsIsAcc) return false;
    if (lhsIsAcc && rhsIsAcc) return false; // `acc = acc + acc` is NOT a reduction!

    if (tr.isConcreteInt(accTy)) {
        switch (bin->op) {
        case ast::BinaryOp::Add:
            outAcc = acc;
            outOp = hir::ReductionOpKind::Add;
            outRhs = lhsIsAcc ? bin->rhs.get() : bin->lhs.get();
            return true;
        case ast::BinaryOp::Sub:
            // Only `acc = acc - x` (signed int) is an additive reduction; `x - acc` is NOT!
            if (lhsIsAcc && tr.isSignedInt(accTy)) {
                outAcc = acc;
                outOp = hir::ReductionOpKind::Add;
                outRhs = bin->rhs.get();
                return true;
            }
            return false;
        case ast::BinaryOp::Mul:
            outAcc = acc;
            outOp = hir::ReductionOpKind::Mul;
            outRhs = lhsIsAcc ? bin->rhs.get() : bin->lhs.get();
            return true;
        case ast::BinaryOp::BitAnd:
            outAcc = acc;
            outOp = hir::ReductionOpKind::BitAnd;
            outRhs = lhsIsAcc ? bin->rhs.get() : bin->lhs.get();
            return true;
        case ast::BinaryOp::BitOr:
            outAcc = acc;
            outOp = hir::ReductionOpKind::BitOr;
            outRhs = lhsIsAcc ? bin->rhs.get() : bin->lhs.get();
            return true;
        case ast::BinaryOp::BitXor:
            outAcc = acc;
            outOp = hir::ReductionOpKind::BitXor;
            outRhs = lhsIsAcc ? bin->rhs.get() : bin->lhs.get();
            return true;
        default:
            return false;
        }
    }

    if (tr.isBool(accTy) &&
        (bin->op == ast::BinaryOp::LogAnd || bin->op == ast::BinaryOp::LogOr)) {
        const hir::Expr *other = lhsIsAcc ? bin->rhs.get() : bin->lhs.get();
        // When `acc` is on the LHS of short-circuit `&&`/`||`, verify RHS cannot trap
        // so parallel evaluation never introduces a trap that sequential short-circuit skipped.
        if (lhsIsAcc && !exprGuaranteedNoTrap(*other, program)) {
            return false;
        }
        outAcc = acc;
        outOp = (bin->op == ast::BinaryOp::LogAnd) ? hir::ReductionOpKind::BoolAnd
                                                   : hir::ReductionOpKind::BoolOr;
        outRhs = other;
        return true;
    }
    return false;
}

// Match inline `acc = if val < acc then val else acc` (or symmetric forms)
bool matchInlineMinMaxAssign(const hir::AssignExpr &asg,
                             const std::unordered_set<hir::LocalId> &outerBeforeLoop,
                             const std::vector<hir::LocalDecl> &locals, const TypeRegistry &tr,
                             hir::LocalId &outAcc, hir::ReductionOpKind &outOp,
                             const hir::Expr *&outVal) noexcept {
    if (asg.op != ast::AssignOp::Assign || !asg.target || !asg.value) return false;
    const auto *accLr = std::get_if<hir::LocalRef>(&asg.target->node);
    if (!accLr || outerBeforeLoop.count(accLr->local) == 0) return false;
    if (accLr->local >= locals.size() || !tr.isConcreteInt(locals[accLr->local].type)) return false;
    const auto *ifExpr = std::get_if<hir::IfExpr>(&asg.value->node);
    if (!ifExpr || !ifExpr->condition || !ifExpr->thenBranch || !ifExpr->elseBranch) return false;
    const auto *condBin = std::get_if<hir::BinaryExpr>(&ifExpr->condition->node);
    if (!condBin || !condBin->lhs || !condBin->rhs) return false;
    if (condBin->op != ast::BinaryOp::Lt && condBin->op != ast::BinaryOp::Le &&
        condBin->op != ast::BinaryOp::Gt && condBin->op != ast::BinaryOp::Ge) {
        return false;
    }

    auto unwrapSingleExpr = [](const hir::Expr *e) -> const hir::Expr * {
        if (!e) return nullptr;
        if (const auto *blk = std::get_if<hir::BlockExpr>(&e->node)) {
            if (blk->stmts.empty() && blk->tail) return blk->tail.get();
        }
        return e;
    };
    const hir::Expr *thenE = unwrapSingleExpr(ifExpr->thenBranch.get());
    const hir::Expr *elseE = unwrapSingleExpr(ifExpr->elseBranch.get());
    if (!thenE || !elseE) return false;

    const hir::LocalId acc = accLr->local;
    const auto *thenLr = std::get_if<hir::LocalRef>(&thenE->node);
    const auto *elseLr = std::get_if<hir::LocalRef>(&elseE->node);
    const auto *cLhsLr = std::get_if<hir::LocalRef>(&condBin->lhs->node);
    const auto *cRhsLr = std::get_if<hir::LocalRef>(&condBin->rhs->node);

    // Case A: `then` is `val`, `else` is `acc`
    if (elseLr && elseLr->local == acc) {
        if (cRhsLr && cRhsLr->local == acc && exprsStructurallyEqual(*condBin->lhs, *thenE)) {
            outAcc = acc;
            outVal = thenE;
            outOp = (condBin->op == ast::BinaryOp::Lt || condBin->op == ast::BinaryOp::Le)
                        ? hir::ReductionOpKind::Min
                        : hir::ReductionOpKind::Max;
            return true;
        }
        if (cLhsLr && cLhsLr->local == acc && exprsStructurallyEqual(*condBin->rhs, *thenE)) {
            outAcc = acc;
            outVal = thenE;
            outOp = (condBin->op == ast::BinaryOp::Gt || condBin->op == ast::BinaryOp::Ge)
                        ? hir::ReductionOpKind::Min
                        : hir::ReductionOpKind::Max;
            return true;
        }
    }
    // Case B: `then` is `acc`, `else` is `val`
    if (thenLr && thenLr->local == acc) {
        if (cLhsLr && cLhsLr->local == acc && exprsStructurallyEqual(*condBin->rhs, *elseE)) {
            outAcc = acc;
            outVal = elseE;
            outOp = (condBin->op == ast::BinaryOp::Lt || condBin->op == ast::BinaryOp::Le)
                        ? hir::ReductionOpKind::Min
                        : hir::ReductionOpKind::Max;
            return true;
        }
        if (cRhsLr && cRhsLr->local == acc && exprsStructurallyEqual(*condBin->lhs, *elseE)) {
            outAcc = acc;
            outVal = elseE;
            outOp = (condBin->op == ast::BinaryOp::Gt || condBin->op == ast::BinaryOp::Ge)
                        ? hir::ReductionOpKind::Min
                        : hir::ReductionOpKind::Max;
            return true;
        }
    }
    return false;
}

const char *parModeName(hir::ParMode m) noexcept {
    switch (m) {
    case hir::ParMode::Off: return "off";
    case hir::ParMode::Auto: return "auto";
    case hir::ParMode::Force: return "force";
    case hir::ParMode::Autotune: return "autotune";
    }
    return "off";
}

// Empirical compile-time host calibration for `--par=autotune`:
// Measures actual thread-wakeup + barrier-join latency on this exact CPU (cached once per process).
uint64_t calibrateHostDispatchNs() {
    static std::atomic<uint64_t> cachedNs{0};
    const uint64_t prev = cachedNs.load(std::memory_order_relaxed);
    if (prev != 0) return prev;

    const unsigned hw = std::max(1U, std::thread::hardware_concurrency());
    if (hw <= 1) {
        cachedNs.store(50000ULL, std::memory_order_relaxed);
        return 50000ULL;
    }

    const unsigned workers = std::min(hw, 4U) - 1U;
    std::mutex mtx;
    std::condition_variable cvStart, cvDone;
    uint32_t gen = 0;
    unsigned doneCount = 0;
    bool stop = false;

    std::vector<std::thread> threads;
    threads.reserve(workers);
    for (unsigned w = 0; w < workers; ++w) {
        threads.emplace_back([&]() {
            uint32_t myGen = 0;
            while (true) {
                std::unique_lock<std::mutex> lk(mtx);
                cvStart.wait(lk, [&]() { return stop || gen != myGen; });
                if (stop) return;
                myGen = gen;
                lk.unlock();
                // Tiny synthetic barrier touch
                std::atomic_signal_fence(std::memory_order_seq_cst);
                lk.lock();
                ++doneCount;
                if (doneCount == workers) cvDone.notify_one();
            }
        });
    }

    constexpr int kWarmup = 8;
    constexpr int kTrials = 48;
    for (int i = 0; i < kWarmup; ++i) {
        std::unique_lock<std::mutex> lk(mtx);
        doneCount = 0;
        ++gen;
        cvStart.notify_all();
        cvDone.wait(lk, [&]() { return doneCount == workers; });
    }

    const auto t0 = std::chrono::steady_clock::now();
    for (int i = 0; i < kTrials; ++i) {
        std::unique_lock<std::mutex> lk(mtx);
        doneCount = 0;
        ++gen;
        cvStart.notify_all();
        cvDone.wait(lk, [&]() { return doneCount == workers; });
    }
    const auto t1 = std::chrono::steady_clock::now();

    {
        std::lock_guard<std::mutex> lk(mtx);
        stop = true;
        cvStart.notify_all();
    }
    for (auto &t : threads) t.join();

    const uint64_t totalNs = static_cast<uint64_t>(
        std::max<int64_t>(1, std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count()));
    const uint64_t avgNs = std::clamp<uint64_t>(totalNs / kTrials, 2000ULL, 500000ULL);
    cachedNs.store(avgNs, std::memory_order_relaxed);
    return avgNs;
}

uint64_t estimateExprCost(const hir::Expr &e, const hir::Program &program, uint32_t callDepth) {
    return std::visit(
        [&](const auto &n) -> uint64_t {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, hir::IntConst> || std::is_same_v<T, hir::FloatConst> ||
                          std::is_same_v<T, hir::BoolConst> || std::is_same_v<T, hir::UnitConst> ||
                          std::is_same_v<T, hir::NullConst> || std::is_same_v<T, hir::StrConst> ||
                          std::is_same_v<T, hir::LocalRef> || std::is_same_v<T, hir::GlobalRef> ||
                          std::is_same_v<T, hir::FnRef> || std::is_same_v<T, hir::ContinueExpr>) {
                return 1ULL;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                return 1ULL + (n.operand ? estimateExprCost(*n.operand, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr> ||
                                 std::is_same_v<T, hir::CastExpr>) {
                const hir::Expr *sub = nullptr;
                if constexpr (std::is_same_v<T, hir::AddrOfExpr>) sub = n.operand.get();
                else sub = n.expr.get();
                return 1ULL + (sub ? estimateExprCost(*sub, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                return 3ULL + (n.operand ? estimateExprCost(*n.operand, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                 std::is_same_v<T, hir::TupleIndexExpr> ||
                                 std::is_same_v<T, hir::SlicePropExpr>) {
                return (n.autoDeref ? 3ULL : 1ULL) +
                       (n.base ? estimateExprCost(*n.base, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                return 4ULL + (n.base ? estimateExprCost(*n.base, program, callDepth) : 0ULL) +
                       (n.index ? estimateExprCost(*n.index, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                return 3ULL + (n.base ? estimateExprCost(*n.base, program, callDepth) : 0ULL) +
                       (n.start ? estimateExprCost(*n.start, program, callDepth) : 0ULL) +
                       (n.end ? estimateExprCost(*n.end, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                uint64_t opCost = 1ULL;
                if (n.op == ast::BinaryOp::Div || n.op == ast::BinaryOp::Rem) opCost = 12ULL;
                else if (n.op == ast::BinaryOp::Mul) opCost = 3ULL;
                return opCost + (n.lhs ? estimateExprCost(*n.lhs, program, callDepth) : 0ULL) +
                       (n.rhs ? estimateExprCost(*n.rhs, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                return 3ULL + (n.target ? estimateExprCost(*n.target, program, callDepth) : 0ULL) +
                       (n.value ? estimateExprCost(*n.value, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                uint64_t c = 8ULL;
                for (const auto &a : n.args) {
                    if (a) c += estimateExprCost(*a, program, callDepth);
                }
                if (callDepth < 3 && n.callee < program.functions.size() &&
                    program.functions[n.callee].hasBody && program.functions[n.callee].body) {
                    c += estimateExprCost(*program.functions[n.callee].body, program,
                                          callDepth + 1);
                } else {
                    c += 20ULL;
                }
                return c;
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                uint64_t c = 0ULL;
                for (const auto &st : n.stmts) {
                    if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                        if (b->init) c += estimateExprCost(*b->init, program, callDepth);
                    } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        if (es->expr) c += estimateExprCost(*es->expr, program, callDepth);
                    } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                        if (df->action) c += estimateExprCost(*df->action, program, callDepth);
                    }
                }
                if (n.tail) c += estimateExprCost(*n.tail, program, callDepth);
                return c;
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                uint64_t condC = n.condition ? estimateExprCost(*n.condition, program, callDepth) : 1ULL;
                uint64_t thenC = n.thenBranch ? estimateExprCost(*n.thenBranch, program, callDepth) : 0ULL;
                uint64_t elseC = n.elseBranch ? estimateExprCost(*n.elseBranch, program, callDepth) : 0ULL;
                return 2ULL + condC + std::max(thenC, elseC);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                uint64_t mx = 0ULL;
                for (const auto &arm : n.arms) {
                    uint64_t ac = (arm.condition ? estimateExprCost(*arm.condition, program, callDepth) : 0ULL) +
                                  (arm.body ? estimateExprCost(*arm.body, program, callDepth) : 0ULL);
                    mx = std::max(mx, ac);
                }
                return 2ULL + mx;
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                uint64_t c = 2ULL + (n.subject ? estimateExprCost(*n.subject, program, callDepth) : 0ULL);
                uint64_t mx = 0ULL;
                for (const auto &arm : n.arms) {
                    if (arm.body) mx = std::max(mx, estimateExprCost(*arm.body, program, callDepth));
                }
                return c + mx;
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                const uint64_t bodyC =
                    (n.condition ? estimateExprCost(*n.condition, program, callDepth) : 1ULL) +
                    (n.body ? estimateExprCost(*n.body, program, callDepth) : 1ULL);
                const uint64_t estTrips =
                    (n.parCert && n.parCert->constTripCount.has_value() &&
                     *n.parCert->constTripCount > 0)
                        ? static_cast<uint64_t>(*n.parCert->constTripCount)
                        : 64ULL;
                return std::min<uint64_t>(bodyC * estTrips, 10000000ULL);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                return 16ULL + (n.body ? estimateExprCost(*n.body, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                return 12ULL + (n.arg0 ? estimateExprCost(*n.arg0, program, callDepth) : 0ULL) +
                       (n.arg1 ? estimateExprCost(*n.arg1, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                uint64_t c = 2ULL;
                for (const auto &[_, v] : n.fieldInits) {
                    if (v) c += estimateExprCost(*v, program, callDepth);
                }
                return c;
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                uint64_t c = 2ULL;
                for (const auto &el : n.elements) {
                    if (el) c += estimateExprCost(*el, program, callDepth);
                }
                return c;
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                uint64_t c = 2ULL;
                if (n.tuplePayload) c += estimateExprCost(*n.tuplePayload, program, callDepth);
                for (const auto &[_, v] : n.fieldInits) {
                    if (v) c += estimateExprCost(*v, program, callDepth);
                }
                return c;
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                uint64_t c = 2ULL;
                for (const auto &el : n.elements) {
                    if (el) c += estimateExprCost(*el, program, callDepth);
                }
                return c;
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                return 2ULL + n.count + (n.value ? estimateExprCost(*n.value, program, callDepth) : 0ULL);
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                uint64_t baseCost = 4ULL;
                switch (n.kind) {
                case hir::IntrinsicKind::MathSqrt: baseCost = 12ULL; break;
                case hir::IntrinsicKind::MathFma: baseCost = 4ULL; break;
                case hir::IntrinsicKind::MathSin:
                case hir::IntrinsicKind::MathCos:
                case hir::IntrinsicKind::MathExp:
                case hir::IntrinsicKind::MathLog:
                case hir::IntrinsicKind::MathLog10:
                case hir::IntrinsicKind::MathPow: baseCost = 28ULL; break;
                case hir::IntrinsicKind::MathAbs:
                case hir::IntrinsicKind::MathFloor:
                case hir::IntrinsicKind::MathCeil:
                case hir::IntrinsicKind::MathRound:
                case hir::IntrinsicKind::MathTrunc:
                case hir::IntrinsicKind::MathMin:
                case hir::IntrinsicKind::MathMax: baseCost = 3ULL; break;
                default: baseCost = 4ULL; break;
                }
                for (const auto &a : n.args) {
                    if (a) baseCost += estimateExprCost(*a, program, callDepth);
                }
                return baseCost;
            } else {
                return 4ULL;
            }
        },
        e.node);
}

void runLoopParallelismProver(hir::Program &program, hir::ParMode parMode) {
    const auto &tr = program.types;
    program.activeParMode = parMode;

    uint64_t dispatchCycles = 45000ULL; // ~15 us default for persistent spin-park pool
    if (parMode == hir::ParMode::Autotune) {
        const uint64_t wakeNs = calibrateHostDispatchNs();
        program.calibratedDispatchNs = wakeNs;
        dispatchCycles = std::max<uint64_t>(6000ULL, wakeNs * 3ULL);
    }

    uint32_t nextParSiteId = 0;

    for (size_t fi = 0; fi < program.functions.size(); ++fi) {
        auto &fn = program.functions[fi];
        if (fn.isExtern || !fn.hasBody || !fn.body) continue;
        auto &fnSum = program.fnMemorySummaries[fi];

        struct PreLoopSlice {
            hir::LocalId baseLocal = hir::kInvalidLocalId;
            SymbolicBound lo;
            SymbolicBound hi;
        };

        // Track locals declared in enclosing scopes outside each loop + constant int initializers
        // + uniquely owned fresh zone allocations + symbolically bounded pre-loop split slices.
        std::unordered_set<hir::LocalId> outerLocals;
        std::unordered_map<hir::LocalId, int64_t> constLocalVal;
        std::unordered_map<hir::LocalId, const hir::Expr *> outerImmDefs;
        std::unordered_set<hir::LocalId> freshAllocLocals;
        std::unordered_map<hir::LocalId, PreLoopSlice> preLoopSlices;
        std::unordered_map<hir::LocalId, hir::LocalId> rawSliceOrigin;
        std::unordered_map<hir::LocalId, hir::LocalId> preLoopAliasOrigin;
        std::unordered_set<hir::LoopId> collapsedInnerLoops;
        for (const auto &loc : fn.locals) {
            if (loc.isParam) outerLocals.insert(loc.id);
        }

        // Helper: collect all locals that are directly written by any AssignExpr inside `root`
        auto collectMutatedLocals = [](const hir::Expr &root,
                                       std::unordered_set<hir::LocalId> &out) {
            auto walk = [&](const hir::Expr &e, auto &&self) -> void {
                std::visit(
                    [&](const auto &n) {
                        using T = std::decay_t<decltype(n)>;
                        if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                            if (n.target) {
                                if (const auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
                                    out.insert(lr->local);
                                }
                                self(*n.target, self);
                            }
                            if (n.value) self(*n.value, self);
                        } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                            for (const auto &st : n.stmts) {
                                if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                    if (b->init) self(*b->init, self);
                                } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                    if (es->expr) self(*es->expr, self);
                                } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                    if (df->action) self(*df->action, self);
                                }
                            }
                            if (n.tail) self(*n.tail, self);
                        } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                            if (n.condition) self(*n.condition, self);
                            if (n.thenBranch) self(*n.thenBranch, self);
                            if (n.elseBranch) self(*n.elseBranch, self);
                        } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                            for (const auto &arm : n.arms) {
                                if (arm.condition) self(*arm.condition, self);
                                if (arm.body) self(*arm.body, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                            if (n.subject) self(*n.subject, self);
                            for (const auto &arm : n.arms) {
                                if (arm.body) self(*arm.body, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                            if (n.condition) self(*n.condition, self);
                            if (n.body) self(*n.body, self);
                        } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                            if (n.body) self(*n.body, self);
                        } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                            if (n.lhs) self(*n.lhs, self);
                            if (n.rhs) self(*n.rhs, self);
                        } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                             std::is_same_v<T, hir::AddrOfExpr> ||
                                             std::is_same_v<T, hir::DerefExpr>) {
                            if (n.operand) self(*n.operand, self);
                        } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                            for (const auto &a : n.args) {
                                if (a) self(*a, self);
                            }
                        }
                    },
                    e.node);
            };
            walk(root, walk);
        };

        // Parse canonical loop condition into (counterVar, boundExpr, isInclusive, isDescending, counterOnRhs)
        auto parseLoopCondition = [&](const hir::Expr *cond,
                                      const std::unordered_set<hir::LocalId> &mutatedInBody,
                                      hir::LocalId &outCounter, const hir::Expr *&outBound,
                                      bool &outInclusive, bool &outDescending,
                                      bool &outCounterOnRhs) -> bool {
            outCounter = hir::kInvalidLocalId;
            outBound = nullptr;
            outInclusive = false;
            outDescending = false;
            outCounterOnRhs = false;
            if (!cond) return false;
            const auto *bin = std::get_if<hir::BinaryExpr>(&cond->node);
            if (!bin || !bin->lhs || !bin->rhs) return false;
            if (bin->op != ast::BinaryOp::Lt && bin->op != ast::BinaryOp::Le &&
                bin->op != ast::BinaryOp::Gt && bin->op != ast::BinaryOp::Ge) {
                return false;
            }
            const auto *lhsLr = std::get_if<hir::LocalRef>(&bin->lhs->node);
            const auto *rhsLr = std::get_if<hir::LocalRef>(&bin->rhs->node);
            const bool lhsCanBeCounter =
                lhsLr && lhsLr->local < fn.locals.size() &&
                tr.isConcreteInt(fn.locals[lhsLr->local].type) &&
                mutatedInBody.count(lhsLr->local) > 0;
            const bool rhsCanBeCounter =
                rhsLr && rhsLr->local < fn.locals.size() &&
                tr.isConcreteInt(fn.locals[rhsLr->local].type) &&
                mutatedInBody.count(rhsLr->local) > 0;

            if (lhsCanBeCounter && !rhsCanBeCounter) {
                outCounter = lhsLr->local;
                outBound = bin->rhs.get();
                outCounterOnRhs = false;
                outInclusive = (bin->op == ast::BinaryOp::Le || bin->op == ast::BinaryOp::Ge);
                outDescending = (bin->op == ast::BinaryOp::Gt || bin->op == ast::BinaryOp::Ge);
                return true;
            }
            if (rhsCanBeCounter && !lhsCanBeCounter) {
                outCounter = rhsLr->local;
                outBound = bin->lhs.get();
                outCounterOnRhs = true;
                // `bound > iv` == `iv < bound` (ascending), `bound < iv` == `iv > bound` (descending)
                outInclusive = (bin->op == ast::BinaryOp::Le || bin->op == ast::BinaryOp::Ge);
                outDescending = (bin->op == ast::BinaryOp::Lt || bin->op == ast::BinaryOp::Le);
                return true;
            }
            return false;
        };

        // Analyze one LoopExpr and fill its LoopParallelCert.
        // When `dryRunOnly` is true (used to verify an inner loop's own independence for 2D collapse),
        // returns true iff the loop is Bernstein-safe WITHOUT mutating `loop.parCert` or `fnSum.loops`.
        auto analyzeLoop = [&](hir::LoopExpr &loop,
                               const std::unordered_set<hir::LocalId> &outerBeforeLoop,
                               bool alreadyInsideParallel, bool dryRunOnly,
                               const std::unordered_set<hir::LocalId> *extraOuterInvariants,
                               auto &&selfAnalyze) -> bool {
            hir::LoopParallelCert cert;
            cert.loopId = loop.id;

            auto finalizeSeq = [&](const std::string &reason) -> bool {
                if (dryRunOnly) return false;
                cert.kind = hir::ParallelKind::Sequential;
                cert.witnessReason = reason;
                loop.parallelKind = cert.kind;
                loop.parCert = cert;
                fnSum.loops.push_back(std::move(cert));
                return false;
            };

            if (loop.hints.parHint == hir::ParHintKind::NoParallel) {
                return finalizeSeq("forced sequential by '@noparallel' hint");
            }
            if (fn.hints.trustedHint) {
                return finalizeSeq("enclosing function is '@trusted' (auto-parallelization disabled)");
            }

            std::unordered_set<hir::LocalId> mutatedInBody;
            if (loop.body) collectMutatedLocals(*loop.body, mutatedInBody);

            // 1. Identify canonical induction variable (ascending OR descending, lhs OR rhs, any int width,
            //    PLUS Sema's overflow-safe inclusive `for i in lo..=hi:` `!_for_done` lowering!)
            hir::LocalId counterVar = hir::kInvalidLocalId;
            const hir::Expr *boundExpr = nullptr;
            bool isInclusive = false;
            bool isDescending = false;
            bool condCounterOnRhs = false;
            hir::LocalId inclusiveDoneVar = hir::kInvalidLocalId;
            const hir::Expr *syntheticInclusiveStepIf = nullptr;
            if (!parseLoopCondition(loop.condition.get(), mutatedInBody, counterVar, boundExpr,
                                    isInclusive, isDescending, condCounterOnRhs)) {
                // Try matching Sema's inclusive `lo..=hi` pattern:
                //   cond: `!doneLoc`
                //   body.stmts[1]: `if curLoc == endLoc: doneLoc = true else: curLoc = curLoc + 1`
                bool matchedInclusiveFor = false;
                if (loop.condition && loop.body) {
                    if (const auto *un = std::get_if<hir::UnaryExpr>(&loop.condition->node)) {
                        if (un->op == ast::UnaryOp::Not && un->operand) {
                            if (const auto *dLr = std::get_if<hir::LocalRef>(&un->operand->node)) {
                                const hir::LocalId dLoc = dLr->local;
                                if (const auto *blk =
                                        std::get_if<hir::BlockExpr>(&loop.body->node)) {
                                    for (size_t si = 0; si < blk->stmts.size() && si <= 2; ++si) {
                                        const auto *es =
                                            std::get_if<hir::ExprStmt>(&blk->stmts[si].node);
                                        const auto *ifE =
                                            (es && es->expr)
                                                ? std::get_if<hir::IfExpr>(&es->expr->node)
                                                : nullptr;
                                        if (!ifE || !ifE->condition || !ifE->thenBranch ||
                                            !ifE->elseBranch) {
                                            continue;
                                        }
                                        const auto *eqBin =
                                            std::get_if<hir::BinaryExpr>(&ifE->condition->node);
                                        const auto *thenAsg =
                                            std::get_if<hir::AssignExpr>(&ifE->thenBranch->node);
                                        const auto *elseAsg =
                                            std::get_if<hir::AssignExpr>(&ifE->elseBranch->node);
                                        if (!eqBin || eqBin->op != ast::BinaryOp::Eq ||
                                            !eqBin->lhs || !eqBin->rhs || !thenAsg || !elseAsg) {
                                            continue;
                                        }
                                        const auto *curLr =
                                            std::get_if<hir::LocalRef>(&eqBin->lhs->node);
                                        const auto *tTarget =
                                            thenAsg->target
                                                ? std::get_if<hir::LocalRef>(&thenAsg->target->node)
                                                : nullptr;
                                        const auto *tVal =
                                            thenAsg->value
                                                ? std::get_if<hir::BoolConst>(&thenAsg->value->node)
                                                : nullptr;
                                        const auto *eTarget =
                                            elseAsg->target
                                                ? std::get_if<hir::LocalRef>(&elseAsg->target->node)
                                                : nullptr;
                                        if (!curLr || !tTarget || !tVal || !eTarget ||
                                            tTarget->local != dLoc || !tVal->value ||
                                            eTarget->local != curLr->local ||
                                            elseAsg->op != ast::AssignOp::Assign ||
                                            !elseAsg->value) {
                                            continue;
                                        }
                                        const SymbolicBound sb =
                                            extractSymbolicBound(elseAsg->value.get());
                                        if (sb.kind == SymbolicBound::Kind::LocalPlus &&
                                            sb.local == curLr->local && sb.offset == 1 &&
                                            curLr->local < fn.locals.size() &&
                                            tr.isConcreteInt(fn.locals[curLr->local].type)) {
                                            counterVar = curLr->local;
                                            boundExpr = eqBin->rhs.get();
                                            isInclusive = true;
                                            isDescending = false;
                                            condCounterOnRhs = false;
                                            inclusiveDoneVar = dLoc;
                                            syntheticInclusiveStepIf = es->expr.get();
                                            matchedInclusiveFor = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if (!matchedInclusiveFor) {
                    return finalizeSeq("non-counted loop (no canonical induction variable)");
                }
            }

            const TypeId counterTy = fn.locals[counterVar].type;
            cert.counterVar = counterVar;
            cert.counterType = counterTy;
            cert.isInclusive = isInclusive;
            cert.isDescending = isDescending;
            cert.condCounterOnRhs = condCounterOnRhs;
            cert.inclusiveDoneVar = inclusiveDoneVar;
            cert.explicitBoundExpr = (inclusiveDoneVar != hir::kInvalidLocalId) ? boundExpr : nullptr;

            // Loop-invariant outer locals (not mutated anywhere inside the loop body)
            std::unordered_set<hir::LocalId> invariantOuter;
            for (hir::LocalId lid : outerBeforeLoop) {
                if (lid != counterVar && mutatedInBody.count(lid) == 0) {
                    invariantOuter.insert(lid);
                }
            }
            if (extraOuterInvariants != nullptr) {
                for (hir::LocalId lid : *extraOuterInvariants) {
                    if (lid != counterVar && mutatedInBody.count(lid) == 0) {
                        invariantOuter.insert(lid);
                    }
                }
            }

            // Infer raw span [start, end) (or (end, start] for descending) if both endpoints are constants
            std::optional<uint64_t> constRawSpan;
            if (!dryRunOnly) {
                if (auto itStart = constLocalVal.find(counterVar);
                    itStart != constLocalVal.end()) {
                    cert.constStart = itStart->second;
                }
                if (auto itStart = constLocalVal.find(counterVar);
                    itStart != constLocalVal.end() && boundExpr != nullptr) {
                    const SymbolicBound sb = extractSymbolicBound(boundExpr);
                    std::optional<int64_t> endVal;
                    if (sb.kind == SymbolicBound::Kind::Const) {
                        endVal = sb.constant;
                    } else if (sb.kind == SymbolicBound::Kind::LocalPlus && sb.offset == 0) {
                        if (auto itEnd = constLocalVal.find(sb.local);
                            itEnd != constLocalVal.end()) {
                            endVal = itEnd->second;
                        }
                    }
                    if (endVal.has_value()) {
                        const int64_t s0 = itStart->second;
                        const int64_t e0 = *endVal;
                        const bool isUnsigned = tr.isUnsignedInt(counterTy);
                        bool empty = false;
                        uint64_t udiff = 0ULL;
                        if (isUnsigned) {
                            const uint64_t us = static_cast<uint64_t>(s0);
                            const uint64_t ue = static_cast<uint64_t>(e0);
                            if (isDescending) {
                                empty = (us < ue) || (!isInclusive && us == ue);
                                if (!empty) udiff = us - ue;
                            } else {
                                empty = (ue < us) || (!isInclusive && ue == us);
                                if (!empty) udiff = ue - us;
                            }
                        } else {
                            if (isDescending) {
                                empty = (s0 < e0) || (!isInclusive && s0 == e0);
                                if (!empty) {
                                    udiff = static_cast<uint64_t>(s0) - static_cast<uint64_t>(e0);
                                }
                            } else {
                                empty = (e0 < s0) || (!isInclusive && e0 == s0);
                                if (!empty) {
                                    udiff = static_cast<uint64_t>(e0) - static_cast<uint64_t>(s0);
                                }
                            }
                        }
                        if (empty) {
                            constRawSpan = 0ULL;
                        } else {
                            constRawSpan =
                                isInclusive
                                    ? (udiff < static_cast<uint64_t>(INT64_MAX)
                                           ? udiff + 1ULL
                                           : static_cast<uint64_t>(INT64_MAX))
                                    : std::min<uint64_t>(udiff, static_cast<uint64_t>(INT64_MAX));
                        }
                    }
                }
            }

            // Detect user induction variable alias (`i := _for_cur` in Sema `for` lowering!)
            std::unordered_set<hir::LocalId> ivVars;
            ivVars.insert(counterVar);
            hir::LocalId primaryIV = counterVar;

            // Collect loop-private locals declared inside the loop body + detect stepBeforeBody
            std::unordered_set<hir::LocalId> loopLocals;
            bool stepBeforeBody = (syntheticInclusiveStepIf != nullptr);
            if (loop.body) {
                if (const auto *blk = std::get_if<hir::BlockExpr>(&loop.body->node)) {
                    for (size_t si = 0; si < blk->stmts.size(); ++si) {
                        const auto &st = blk->stmts[si];
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            loopLocals.insert(b->local);
                            if (b->init) {
                                if (const auto *lr = std::get_if<hir::LocalRef>(&b->init->node)) {
                                    if (lr->local == counterVar &&
                                        mutatedInBody.count(b->local) == 0) {
                                        ivVars.insert(b->local);
                                        primaryIV = b->local;
                                    }
                                }
                            }
                        } else if (si <= 1) {
                            if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) {
                                    if (const auto *asg =
                                            std::get_if<hir::AssignExpr>(&es->expr->node)) {
                                        if (asg->target) {
                                            if (const auto *lr = std::get_if<hir::LocalRef>(
                                                    &asg->target->node)) {
                                                if (lr->local == counterVar) {
                                                    stepBeforeBody = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            cert.inductionVar = primaryIV;
            cert.stepBeforeBody = stepBeforeBody;
            if (primaryIV < fn.locals.size()) {
                cert.inductionVarName = fn.locals[primaryIV].name;
            }

            // 2. Walk loop body collecting reads, writes, reductions, captured locals, hazards
            struct LocalContainerOrigin {
                enum class Kind : uint8_t {
                    PrivateZone = 0,
                    ElemPtr,
                    DisjointSubSlice,
                    UnknownOuter,
                };
                Kind kind = Kind::UnknownOuter;
                hir::LocalId outerBase = hir::kInvalidLocalId;
                SubscriptAccess elemAccess;
                AffineIndex subSliceAffine;
                std::vector<hir::LocalId> unknownBases;
            };

            std::vector<SubscriptAccess> reads;
            std::vector<SubscriptAccess> writes;
            std::unordered_map<hir::LocalId, std::pair<bool, hir::ReductionOpKind>> outerWrites;
            std::unordered_set<hir::LocalId> outerReadsOutsideReduction;
            std::unordered_set<hir::LocalId> referencedOuterLocals;
            std::unordered_set<hir::LocalId> boundReferencedLocals;
            std::unordered_set<hir::LoopId> innerLoops;
            std::unordered_map<hir::LocalId, InnerBoundInfo> innerBoundedIVs;
            std::unordered_map<hir::LocalId, LocalContainerOrigin> localOrigins;
            std::unordered_map<hir::LocalId, const hir::Expr *> immLocalDefs;
            std::unordered_map<hir::LocalId, int64_t> innerInitConsts;
            std::unordered_map<hir::LocalId, hir::LocalId> innerLocalAlias;
            std::unordered_set<hir::LocalId> dataDependentLocals;
            std::unordered_set<hir::LocalId> loopPrivateZones;
            std::string seqReason;
            int64_t detectedStep = 0;
            uint32_t counterStepCount = 0;
            bool isIrregular = false;

            // Collect locals referenced in boundExpr & verify bound is pure and loop-invariant!
            bool boundIsPure = (boundExpr != nullptr);
            auto scanBoundLocals = [&](const hir::Expr &be, auto &&self) -> void {
                std::visit(
                    [&](const auto &n) {
                        using T = std::decay_t<decltype(n)>;
                        if constexpr (std::is_same_v<T, hir::LocalRef>) {
                            boundReferencedLocals.insert(n.local);
                        } else if constexpr (std::is_same_v<T, hir::IntConst>) {
                            // pure constant
                        } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                            if (n.operand) self(*n.operand, self);
                        } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                            if (n.lhs) self(*n.lhs, self);
                            if (n.rhs) self(*n.rhs, self);
                        } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                             std::is_same_v<T, hir::TupleIndexExpr> ||
                                             std::is_same_v<T, hir::SlicePropExpr>) {
                            if (n.base) self(*n.base, self);
                        } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                            if (n.expr) self(*n.expr, self);
                        } else {
                            boundIsPure = false;
                        }
                    },
                    be.node);
            };
            if (boundExpr) scanBoundLocals(*boundExpr, scanBoundLocals);
            if (!boundIsPure) {
                return finalizeSeq("loop bound expression is not statically loop-invariant/pure");
            }

            // Collect all outer containers referenced inside an expression (for conservative UnknownOuter origins)
            auto collectOuterContainers = [&](const hir::Expr &expr,
                                              std::vector<hir::LocalId> &outBases,
                                              auto &&self) -> void {
                std::visit(
                    [&](const auto &n) {
                        using T = std::decay_t<decltype(n)>;
                        if constexpr (std::is_same_v<T, hir::LocalRef>) {
                            if (outerBeforeLoop.count(n.local) > 0 &&
                                (isPointerOrSliceType(tr, fn.locals[n.local].type) ||
                                 tr.isArray(fn.locals[n.local].type))) {
                                outBases.push_back(n.local);
                            } else if (auto oIt = localOrigins.find(n.local);
                                       oIt != localOrigins.end()) {
                                if (oIt->second.kind == LocalContainerOrigin::Kind::ElemPtr) {
                                    outBases.push_back(oIt->second.elemAccess.baseLocal);
                                } else if (oIt->second.kind ==
                                           LocalContainerOrigin::Kind::DisjointSubSlice) {
                                    outBases.push_back(oIt->second.outerBase);
                                } else if (oIt->second.kind ==
                                           LocalContainerOrigin::Kind::UnknownOuter) {
                                    for (hir::LocalId b : oIt->second.unknownBases) {
                                        outBases.push_back(b);
                                    }
                                }
                            }
                        } else if constexpr (std::is_same_v<T, hir::SliceExpr> ||
                                             std::is_same_v<T, hir::IndexExpr> ||
                                             std::is_same_v<T, hir::FieldAccessExpr> ||
                                             std::is_same_v<T, hir::TupleIndexExpr>) {
                            if (n.base) self(*n.base, outBases, self);
                        } else if constexpr (std::is_same_v<T, hir::AddrOfExpr> ||
                                             std::is_same_v<T, hir::DerefExpr>) {
                            if (n.operand) self(*n.operand, outBases, self);
                        } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                            if (n.expr) self(*n.expr, outBases, self);
                        } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                            if (n.thenBranch) self(*n.thenBranch, outBases, self);
                            if (n.elseBranch) self(*n.elseBranch, outBases, self);
                        } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                            if (n.tail) self(*n.tail, outBases, self);
                        } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                            if (n.callee < program.fnMemorySummaries.size()) {
                                const auto &cs = program.fnMemorySummaries[n.callee];
                                for (size_t k = 0; k < n.args.size(); ++k) {
                                    if (n.args[k] && (k >= cs.params.size() || cs.params[k].returned)) {
                                        self(*n.args[k], outBases, self);
                                    }
                                }
                            }
                        }
                    },
                    expr.node);
            };

            // Extract full multi-dimensional subscript + trailing field path from an IndexExpr (and optional field suffix)!
            // Also soundly resolves loop-local containers (PrivateZone, DisjointSubSlice, ElemPtr, UnknownOuter).
            auto extractSubscriptAccess = [&](const hir::IndexExpr &ix,
                                              std::vector<FieldStep> trailingFields,
                                              std::vector<SubscriptAccess> &outAccesses) -> bool {
                // Collect index chain from innermost to outermost, then reverse to outer-to-inner!
                std::vector<const hir::IndexExpr *> chain;
                chain.push_back(&ix);
                std::vector<FieldStep> baseFields;
                bool baseFieldIsArray = false;
                const hir::Expr *cur = ix.base.get();
                while (cur) {
                    if (const auto *innerIx = std::get_if<hir::IndexExpr>(&cur->node)) {
                        chain.push_back(innerIx);
                        cur = innerIx->base.get();
                    } else if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                        if (baseFields.empty() && tr.isArray(cur->type)) {
                            baseFieldIsArray = true;
                        }
                        const bool isU = tr.getRecord(fa->recordId).isUnion;
                        baseFields.push_back(FieldStep{fa->recordId, fa->fieldIndex, isU, false});
                        cur = fa->base.get();
                    } else if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                        if (baseFields.empty() && tr.isArray(cur->type)) {
                            baseFieldIsArray = true;
                        }
                        baseFields.push_back(FieldStep{kInvalidRecordId, ti->index, false, true});
                        cur = ti->base.get();
                    } else if (const auto *ao = std::get_if<hir::AddrOfExpr>(&cur->node)) {
                        cur = ao->operand.get();
                    } else {
                        break;
                    }
                }
                std::reverse(baseFields.begin(), baseFields.end());
                if (!cur) return false;

                // Resolve root container!
                if (const auto *lr = std::get_if<hir::LocalRef>(&cur->node)) {
                    if (outerBeforeLoop.count(lr->local) > 0) {
                        SubscriptAccess acc;
                        acc.baseLocal = lr->local;
                        acc.baseFields = std::move(baseFields);
                        acc.baseFieldIsArray = baseFieldIsArray;
                        acc.fieldPath = std::move(trailingFields);
                        acc.dims.reserve(chain.size());
                        for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
                            acc.dims.push_back(classifyAffineIndex(
                                (*it)->index.get(), ivVars, invariantOuter, innerBoundedIVs,
                                immLocalDefs, constLocalVal));
                        }
                        outAccesses.push_back(std::move(acc));
                        return true;
                    }
                    // Check loop-local container origin!
                    if (auto oIt = localOrigins.find(lr->local); oIt != localOrigins.end()) {
                        const auto &orig = oIt->second;
                        if (orig.kind == LocalContainerOrigin::Kind::PrivateZone) {
                            return true; // Thread-private zone allocation: zero outer accesses!
                        }
                        if (orig.kind == LocalContainerOrigin::Kind::DisjointSubSlice) {
                            SubscriptAccess acc;
                            acc.baseLocal = orig.outerBase;
                            acc.dims.push_back(orig.subSliceAffine);
                            acc.fieldPath = std::move(trailingFields);
                            outAccesses.push_back(std::move(acc));
                            return true;
                        }
                        if (orig.kind == LocalContainerOrigin::Kind::ElemPtr) {
                            SubscriptAccess acc = orig.elemAccess;
                            acc.fieldPath.insert(acc.fieldPath.end(), trailingFields.begin(),
                                                 trailingFields.end());
                            outAccesses.push_back(std::move(acc));
                            return true;
                        }
                        if (orig.kind == LocalContainerOrigin::Kind::UnknownOuter) {
                            for (hir::LocalId b : orig.unknownBases) {
                                SubscriptAccess acc;
                                acc.baseLocal = b;
                                acc.dims.push_back(AffineIndex{}); // Unknown -> soundly forces sequential on write!
                                acc.fieldPath = trailingFields;
                                outAccesses.push_back(std::move(acc));
                            }
                            return !orig.unknownBases.empty();
                        }
                    }
                    // Loop-local stack array (e.g. `var tmp: [4]i64 = [0; 4]`): thread-private!
                    if (loopLocals.count(lr->local) > 0 && tr.isArray(fn.locals[lr->local].type)) {
                        return true;
                    }
                    return false;
                }
                // Inline slice expression `grid[i*cols..(i+1)*cols][j]`
                if (const auto *sl = std::get_if<hir::SliceExpr>(&cur->node)) {
                    if (const auto *slBase =
                            sl->base ? std::get_if<hir::LocalRef>(&sl->base->node) : nullptr) {
                        if (outerBeforeLoop.count(slBase->local) > 0) {
                            const int64_t stepGuess =
                                (detectedStep > 0) ? detectedStep : int64_t{1};
                            auto dis = classifyDisjointSubSlice(
                                sl->start.get(), sl->end.get(), stepGuess, ivVars, invariantOuter,
                                immLocalDefs, constLocalVal);
                            SubscriptAccess acc;
                            acc.baseLocal = slBase->local;
                            acc.dims.push_back(dis.has_value() ? *dis : AffineIndex{});
                            acc.fieldPath = std::move(trailingFields);
                            outAccesses.push_back(std::move(acc));
                            return true;
                        }
                    }
                }
                return false;
            };

            // Extract affine subscript from raw pointer offset (`base + affine_idx`, `slice.ptr + idx`)
            auto extractPtrSubscriptAccess = [&](const hir::Expr &ptrExpr,
                                                 std::vector<FieldStep> trailingFields,
                                                 std::vector<SubscriptAccess> &outAccesses) -> bool {
                const hir::Expr *cur = &ptrExpr;
                while (cur) {
                    if (const auto *ce = std::get_if<hir::CastExpr>(&cur->node)) {
                        cur = ce->expr.get();
                        continue;
                    }
                    break;
                }
                if (!cur) return false;
                if (const auto *po = std::get_if<hir::PtrOffsetExpr>(&cur->node)) {
                    const hir::Expr *baseE = po->base.get();
                    if (const auto *sp = baseE ? std::get_if<hir::SlicePropExpr>(&baseE->node)
                                               : nullptr) {
                        if (sp->isPtr) baseE = sp->base.get();
                    }
                    if (const auto *lr = baseE ? std::get_if<hir::LocalRef>(&baseE->node)
                                               : nullptr) {
                        if (outerBeforeLoop.count(lr->local) > 0) {
                            SubscriptAccess acc;
                            acc.baseLocal = lr->local;
                            acc.fieldPath = std::move(trailingFields);
                            acc.dims.push_back(classifyAffineIndex(
                                po->offset.get(), ivVars, invariantOuter, innerBoundedIVs,
                                immLocalDefs, constLocalVal));
                            outAccesses.push_back(std::move(acc));
                            return true;
                        }
                        if (auto oIt = localOrigins.find(lr->local);
                            oIt != localOrigins.end() &&
                            oIt->second.kind == LocalContainerOrigin::Kind::PrivateZone) {
                            return true;
                        }
                    }
                }
                return false;
            };

            auto checkStepOfCounter = [&](const hir::AssignExpr &asg, int64_t &outStep) -> bool {
                if (!asg.target || !asg.value) return false;
                const auto *lr = std::get_if<hir::LocalRef>(&asg.target->node);
                if (!lr || lr->local != counterVar) return false;
                auto resolveConstStep = [&](const hir::Expr *ex) -> std::optional<int64_t> {
                    const SymbolicBound sb = extractSymbolicBound(ex);
                    if (sb.kind == SymbolicBound::Kind::Const) return sb.constant;
                    if (sb.kind == SymbolicBound::Kind::LocalPlus && sb.offset == 0) {
                        if (auto cIt = constLocalVal.find(sb.local); cIt != constLocalVal.end()) {
                            return cIt->second;
                        }
                    }
                    return std::nullopt;
                };
                if (!isDescending) {
                    if (asg.op == ast::AssignOp::AddAssign) {
                        if (auto c = resolveConstStep(asg.value.get()); c.has_value() && *c > 0) {
                            outStep = *c;
                            return true;
                        }
                    }
                    if (asg.op == ast::AssignOp::Assign) {
                        const SymbolicBound rhs = extractSymbolicBound(asg.value.get());
                        if (rhs.kind == SymbolicBound::Kind::LocalPlus && rhs.local == counterVar &&
                            rhs.offset > 0) {
                            outStep = rhs.offset;
                            return true;
                        }
                    }
                } else {
                    if (asg.op == ast::AssignOp::SubAssign) {
                        if (auto c = resolveConstStep(asg.value.get()); c.has_value() && *c > 0) {
                            outStep = *c;
                            return true;
                        }
                    }
                    if (asg.op == ast::AssignOp::Assign) {
                        const SymbolicBound rhs = extractSymbolicBound(asg.value.get());
                        if (rhs.kind == SymbolicBound::Kind::LocalPlus && rhs.local == counterVar &&
                            rhs.offset < 0 && rhs.offset > INT64_MIN) {
                            outStep = -rhs.offset;
                            return true;
                        }
                    }
                }
                return false;
            };

            auto recordOuterReduction = [&](hir::LocalId acc, hir::ReductionOpKind rop) {
                auto it = outerWrites.find(acc);
                if (it == outerWrites.end()) {
                    outerWrites.emplace(acc, std::make_pair(true, rop));
                } else if (!it->second.first || it->second.second != rop) {
                    it->second.first = false;
                }
            };

            // Pre-extract step when stepBeforeBody or top-level while step so `classifyDisjointSubSlice` knows exact step
            int64_t preKnownStep = 1;
            if (loop.body) {
                if (const auto *blk = std::get_if<hir::BlockExpr>(&loop.body->node)) {
                    for (const auto &st : blk->stmts) {
                        if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (es->expr) {
                                if (const auto *asg =
                                        std::get_if<hir::AssignExpr>(&es->expr->node)) {
                                    int64_t s = 0;
                                    if (checkStepOfCounter(*asg, s)) {
                                        preKnownStep = s;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Build LocalContainerOrigin for a loop-local pointer/slice BindingStmt
            auto classifyLocalOrigin = [&](const hir::Expr &initExpr) -> LocalContainerOrigin {
                // 1. Loop-private zone allocation (`z.alloc(...)`, `z.new(...)`, `z.fill(...)`)
                if (const auto *zo = std::get_if<hir::ZoneOpExpr>(&initExpr.node)) {
                    if (loopPrivateZones.count(zo->handleLocal) > 0) {
                        LocalContainerOrigin o;
                        o.kind = LocalContainerOrigin::Kind::PrivateZone;
                        return o;
                    }
                }
                // 2. Element pointer (`&mut xs[i]`, `&xs[i]`, `&mut xs[i].field`)
                if (const auto *ao = std::get_if<hir::AddrOfExpr>(&initExpr.node)) {
                    if (ao->operand) {
                        std::vector<FieldStep> fSteps;
                        const hir::Expr *cur = ao->operand.get();
                        while (cur) {
                            if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                                const bool isU = tr.getRecord(fa->recordId).isUnion;
                                fSteps.push_back(FieldStep{fa->recordId, fa->fieldIndex, isU, false});
                                cur = fa->base.get();
                            } else if (const auto *ti =
                                           std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                                fSteps.push_back(FieldStep{kInvalidRecordId, ti->index, false, true});
                                cur = ti->base.get();
                            } else {
                                break;
                            }
                        }
                        std::reverse(fSteps.begin(), fSteps.end());
                        if (cur) {
                            if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                                std::vector<SubscriptAccess> accs;
                                if (extractSubscriptAccess(*ix, std::move(fSteps), accs) &&
                                    accs.size() == 1 && subscriptIsSelfInjective(accs[0])) {
                                    LocalContainerOrigin o;
                                    o.kind = LocalContainerOrigin::Kind::ElemPtr;
                                    o.outerBase = accs[0].baseLocal;
                                    o.elemAccess = std::move(accs[0]);
                                    return o;
                                }
                            }
                        }
                    }
                }
                // 2b. Raw pointer offset (`p := dst + i`, `p := slice.ptr + i`)
                if (std::holds_alternative<hir::PtrOffsetExpr>(initExpr.node)) {
                    std::vector<SubscriptAccess> accs;
                    if (extractPtrSubscriptAccess(initExpr, {}, accs)) {
                        if (accs.empty()) {
                            LocalContainerOrigin o;
                            o.kind = LocalContainerOrigin::Kind::PrivateZone;
                            return o;
                        }
                        if (accs.size() == 1 && subscriptIsSelfInjective(accs[0])) {
                            LocalContainerOrigin o;
                            o.kind = LocalContainerOrigin::Kind::ElemPtr;
                            o.outerBase = accs[0].baseLocal;
                            o.elemAccess = std::move(accs[0]);
                            return o;
                        }
                    }
                }
                // 3. Disjoint sub-slice (`grid[i * cols .. (i + 1) * cols]`, `buf[i .. i + step]`)
                if (const auto *sl = std::get_if<hir::SliceExpr>(&initExpr.node)) {
                    if (sl->base) {
                        if (const auto *bLr = std::get_if<hir::LocalRef>(&sl->base->node)) {
                            if (loopLocals.count(bLr->local) > 0 &&
                                outerBeforeLoop.count(bLr->local) == 0 &&
                                tr.isArray(fn.locals[bLr->local].type)) {
                                LocalContainerOrigin o;
                                o.kind = LocalContainerOrigin::Kind::PrivateZone;
                                return o;
                            }
                            if (auto pIt = localOrigins.find(bLr->local);
                                pIt != localOrigins.end() &&
                                pIt->second.kind == LocalContainerOrigin::Kind::PrivateZone) {
                                LocalContainerOrigin o;
                                o.kind = LocalContainerOrigin::Kind::PrivateZone;
                                return o;
                            }
                            if (outerBeforeLoop.count(bLr->local) > 0) {
                                auto dis = classifyDisjointSubSlice(
                                    sl->start.get(), sl->end.get(), preKnownStep, ivVars,
                                    invariantOuter, immLocalDefs, constLocalVal);
                                if (dis.has_value()) {
                                    LocalContainerOrigin o;
                                    o.kind = LocalContainerOrigin::Kind::DisjointSubSlice;
                                    o.outerBase = bLr->local;
                                    o.subSliceAffine = *dis;
                                    return o;
                                }
                            }
                        }
                    }
                }
                // 4. Direct copy of another local origin (`s2 := s1`)
                if (const auto *lr = std::get_if<hir::LocalRef>(&initExpr.node)) {
                    if (auto oIt = localOrigins.find(lr->local); oIt != localOrigins.end()) {
                        return oIt->second;
                    }
                }
                // 5. Conservative fallback: collect all outer containers reachable in initExpr
                LocalContainerOrigin o;
                o.kind = LocalContainerOrigin::Kind::UnknownOuter;
                collectOuterContainers(initExpr, o.unknownBases, collectOuterContainers);
                return o;
            };

            auto scanBody = [&](const hir::Expr &e, bool isTopCtrl, auto &&self) -> void {
                if (!seqReason.empty()) return;
                std::visit(
                    [&](const auto &n) {
                        using T = std::decay_t<decltype(n)>;
                        if constexpr (std::is_same_v<T, hir::LocalRef>) {
                            if (outerBeforeLoop.count(n.local) > 0) {
                                referencedOuterLocals.insert(n.local);
                                if (n.local != counterVar &&
                                    !isPointerOrSliceType(tr, fn.locals[n.local].type) &&
                                    !tr.isArray(fn.locals[n.local].type)) {
                                    outerReadsOutsideReduction.insert(n.local);
                                }
                            }
                        } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                            if (n.index) self(*n.index, false, self);
                            if (n.base) self(*n.base, false, self);
                            std::vector<SubscriptAccess> accs;
                            if (extractSubscriptAccess(n, {}, accs)) {
                                for (auto &ia : accs) {
                                    if (ia.baseLocal != hir::kInvalidLocalId &&
                                        outerBeforeLoop.count(ia.baseLocal) > 0) {
                                        referencedOuterLocals.insert(ia.baseLocal);
                                        reads.push_back(std::move(ia));
                                    }
                                }
                            }
                        } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                             std::is_same_v<T, hir::TupleIndexExpr>) {
                            // Unwrap field chain down to an IndexExpr (`particles[j].mass`) or ElemPtr (`p.mass`)!
                            std::vector<FieldStep> fSteps;
                            const hir::Expr *cur = &e;
                            bool sawAutoDeref = false;
                            while (cur) {
                                if (const auto *fa =
                                        std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                                    const bool isU = tr.getRecord(fa->recordId).isUnion;
                                    fSteps.push_back(
                                        FieldStep{fa->recordId, fa->fieldIndex, isU, false});
                                    if (fa->autoDeref) sawAutoDeref = true;
                                    cur = fa->base.get();
                                } else if (const auto *ti =
                                               std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                                    fSteps.push_back(
                                        FieldStep{kInvalidRecordId, ti->index, false, true});
                                    if (ti->autoDeref) sawAutoDeref = true;
                                    cur = ti->base.get();
                                } else {
                                    break;
                                }
                            }
                            std::reverse(fSteps.begin(), fSteps.end());
                            if (cur) {
                                if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                                    // Scan indices and inner bases (skipping duplicate whole-element read!)
                                    const hir::Expr *ic = cur;
                                    while (const auto *ixWalk =
                                               std::get_if<hir::IndexExpr>(&ic->node)) {
                                        if (ixWalk->index) self(*ixWalk->index, false, self);
                                        ic = ixWalk->base.get();
                                        if (!ic) break;
                                    }
                                    if (ic) self(*ic, false, self);
                                    std::vector<SubscriptAccess> accs;
                                    if (extractSubscriptAccess(*ix, std::move(fSteps), accs)) {
                                        for (auto &ia : accs) {
                                            if (ia.baseLocal != hir::kInvalidLocalId &&
                                                outerBeforeLoop.count(ia.baseLocal) > 0) {
                                                referencedOuterLocals.insert(ia.baseLocal);
                                                reads.push_back(std::move(ia));
                                            }
                                        }
                                    }
                                    return;
                                }
                                if (sawAutoDeref) {
                                    if (const auto *pLr = std::get_if<hir::LocalRef>(&cur->node)) {
                                        auto oIt = localOrigins.find(pLr->local);
                                        if (oIt != localOrigins.end()) {
                                            if (oIt->second.kind ==
                                                LocalContainerOrigin::Kind::PrivateZone) {
                                                return;
                                            }
                                            if (oIt->second.kind ==
                                                LocalContainerOrigin::Kind::ElemPtr) {
                                                SubscriptAccess acc = oIt->second.elemAccess;
                                                acc.fieldPath.insert(acc.fieldPath.end(),
                                                                     fSteps.begin(), fSteps.end());
                                                if (outerBeforeLoop.count(acc.baseLocal) > 0) {
                                                    referencedOuterLocals.insert(acc.baseLocal);
                                                    reads.push_back(std::move(acc));
                                                }
                                                return;
                                            }
                                        }
                                    }
                                }
                            }
                            if (n.base) self(*n.base, false, self);
                        } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                            int64_t s = 0;
                            if (isTopCtrl && checkStepOfCounter(n, s)) {
                                ++counterStepCount;
                                detectedStep = s;
                                return;
                            }
                            // Match inline `acc = if val < acc then val else acc`
                            {
                                hir::LocalId redAcc = hir::kInvalidLocalId;
                                hir::ReductionOpKind redOp = hir::ReductionOpKind::Min;
                                const hir::Expr *redVal = nullptr;
                                if (matchInlineMinMaxAssign(n, outerBeforeLoop, fn.locals, tr,
                                                            redAcc, redOp, redVal)) {
                                    if (redVal) self(*redVal, false, self);
                                    recordOuterReduction(redAcc, redOp);
                                    return;
                                }
                            }
                            // Match expanded reduction `acc = acc + x`, `acc = acc - x`, `acc = acc && c`, etc.
                            {
                                hir::LocalId redAcc = hir::kInvalidLocalId;
                                hir::ReductionOpKind redOp = hir::ReductionOpKind::Add;
                                const hir::Expr *redRhs = nullptr;
                                if (matchExpandedReductionAssign(n, outerBeforeLoop, fn.locals, tr,
                                                                 program, redAcc, redOp, redRhs)) {
                                    if (redRhs) self(*redRhs, false, self);
                                    recordOuterReduction(redAcc, redOp);
                                    return;
                                }
                            }
                            if (n.target) {
                                std::vector<FieldStep> fSteps;
                                const hir::Expr *rootTarget = n.target.get();
                                bool targetAutoDeref = false;
                                bool hadFieldAccess = false;
                                while (rootTarget) {
                                    if (const auto *fa =
                                            std::get_if<hir::FieldAccessExpr>(&rootTarget->node)) {
                                        hadFieldAccess = true;
                                        if (fa->autoDeref) targetAutoDeref = true;
                                        const bool isU = tr.getRecord(fa->recordId).isUnion;
                                        fSteps.push_back(
                                            FieldStep{fa->recordId, fa->fieldIndex, isU, false});
                                        rootTarget = fa->base.get();
                                    } else if (const auto *ti = std::get_if<hir::TupleIndexExpr>(
                                                   &rootTarget->node)) {
                                        hadFieldAccess = true;
                                        if (ti->autoDeref) targetAutoDeref = true;
                                        fSteps.push_back(
                                            FieldStep{kInvalidRecordId, ti->index, false, true});
                                        rootTarget = ti->base.get();
                                    } else {
                                        break;
                                    }
                                }
                                std::reverse(fSteps.begin(), fSteps.end());
                                if (!rootTarget) {
                                    seqReason = "write through unknown field target";
                                    return;
                                }

                                if (const auto *lr = std::get_if<hir::LocalRef>(&rootTarget->node)) {
                                    if (lr->local == counterVar) {
                                        seqReason =
                                            "non-monotonic or conditional mutation of induction variable";
                                        return;
                                    }
                                    if (hadFieldAccess && targetAutoDeref) {
                                        if (n.value) self(*n.value, false, self);
                                        auto oIt = localOrigins.find(lr->local);
                                        if (oIt != localOrigins.end()) {
                                            if (oIt->second.kind ==
                                                LocalContainerOrigin::Kind::PrivateZone) {
                                                return;
                                            }
                                            if (oIt->second.kind ==
                                                LocalContainerOrigin::Kind::ElemPtr) {
                                                SubscriptAccess acc = oIt->second.elemAccess;
                                                acc.fieldPath.insert(acc.fieldPath.end(),
                                                                     fSteps.begin(), fSteps.end());
                                                if (outerBeforeLoop.count(acc.baseLocal) > 0) {
                                                    referencedOuterLocals.insert(acc.baseLocal);
                                                    writes.push_back(acc);
                                                    if (n.op != ast::AssignOp::Assign) {
                                                        reads.push_back(acc);
                                                    }
                                                }
                                                return;
                                            }
                                        }
                                        seqReason = "writes through non-local pointer field '" +
                                                    fn.locals[lr->local].name + "'";
                                        return;
                                    }
                                    if (hadFieldAccess) {
                                        if (outerBeforeLoop.count(lr->local) > 0) {
                                            seqReason =
                                                "non-reductive write to field of outer variable '" +
                                                fn.locals[lr->local].name + "'";
                                            return;
                                        }
                                        if (n.value) self(*n.value, false, self);
                                        return;
                                    }
                                    if (outerBeforeLoop.count(lr->local) > 0) {
                                        if (n.value) self(*n.value, false, self);
                                        const TypeId lTy = fn.locals[lr->local].type;
                                        if (n.op == ast::AssignOp::SubAssign &&
                                            tr.isUnsignedInt(lTy)) {
                                            seqReason =
                                                "unsigned subtraction reduction on '" +
                                                fn.locals[lr->local].name +
                                                "' may trap on checked 0 - x underflow";
                                            return;
                                        }
                                        const auto redOpOpt =
                                            assignOpToReductionKind(n.op, tr.isSignedInt(lTy));
                                        if (redOpOpt.has_value() && tr.isConcreteFloat(lTy)) {
                                            seqReason =
                                                "IEEE-754 floating-point reduction on '" +
                                                fn.locals[lr->local].name +
                                                "' is non-associative (strict bit-exactness preserved)";
                                            return;
                                        }
                                        if (redOpOpt.has_value() && tr.isConcreteInt(lTy)) {
                                            recordOuterReduction(lr->local, *redOpOpt);
                                        } else {
                                            outerWrites[lr->local] =
                                                std::make_pair(false, hir::ReductionOpKind::Add);
                                        }
                                        return;
                                    }
                                    // Reassignment to a loop-local variable invalidates its cached alias/const!
                                    localOrigins.erase(lr->local);
                                    immLocalDefs.erase(lr->local);
                                    innerInitConsts.erase(lr->local);
                                    innerLocalAlias.erase(lr->local);
                                    if (n.value) {
                                        self(*n.value, false, self);
                                        if (isPointerOrSliceType(tr, fn.locals[lr->local].type)) {
                                            localOrigins[lr->local] = classifyLocalOrigin(*n.value);
                                        }
                                    }
                                    return;
                                }
                                if (const auto *ix = std::get_if<hir::IndexExpr>(&rootTarget->node)) {
                                    if (n.value) self(*n.value, false, self);
                                    // Walk index sub-expressions without emitting duplicate whole-element read
                                    const hir::Expr *ic = rootTarget;
                                    while (const auto *ixWalk =
                                               std::get_if<hir::IndexExpr>(&ic->node)) {
                                        if (ixWalk->index) self(*ixWalk->index, false, self);
                                        ic = ixWalk->base.get();
                                        if (!ic) break;
                                    }
                                    if (ic) self(*ic, false, self);
                                    std::vector<SubscriptAccess> accs;
                                    if (!extractSubscriptAccess(*ix, std::move(fSteps), accs)) {
                                        seqReason = "write through indirect/unknown base pointer";
                                        return;
                                    }
                                    for (auto &ia : accs) {
                                        if (ia.baseLocal != hir::kInvalidLocalId &&
                                            outerBeforeLoop.count(ia.baseLocal) > 0) {
                                            referencedOuterLocals.insert(ia.baseLocal);
                                            writes.push_back(ia);
                                            if (n.op != ast::AssignOp::Assign) {
                                                reads.push_back(ia);
                                            }
                                        }
                                    }
                                    return;
                                }
                                if (const auto *dr = std::get_if<hir::DerefExpr>(&rootTarget->node)) {
                                    if (n.value) self(*n.value, false, self);
                                    if (dr->operand) {
                                        if (const auto *pLr =
                                                std::get_if<hir::LocalRef>(&dr->operand->node)) {
                                            auto oIt = localOrigins.find(pLr->local);
                                            if (oIt != localOrigins.end()) {
                                                if (oIt->second.kind ==
                                                    LocalContainerOrigin::Kind::PrivateZone) {
                                                    return;
                                                }
                                                if (oIt->second.kind ==
                                                    LocalContainerOrigin::Kind::ElemPtr) {
                                                    SubscriptAccess acc = oIt->second.elemAccess;
                                                    acc.fieldPath.insert(acc.fieldPath.end(),
                                                                         fSteps.begin(),
                                                                         fSteps.end());
                                                    if (outerBeforeLoop.count(acc.baseLocal) > 0) {
                                                        referencedOuterLocals.insert(acc.baseLocal);
                                                        writes.push_back(acc);
                                                        if (n.op != ast::AssignOp::Assign) {
                                                            reads.push_back(acc);
                                                        }
                                                    }
                                                    return;
                                                }
                                            }
                                        }
                                        std::vector<SubscriptAccess> ptrAccs;
                                        if (extractPtrSubscriptAccess(*dr->operand, fSteps,
                                                                      ptrAccs)) {
                                            if (const auto *po = std::get_if<hir::PtrOffsetExpr>(
                                                    &dr->operand->node)) {
                                                if (po->offset) self(*po->offset, false, self);
                                                if (po->base) self(*po->base, false, self);
                                            }
                                            for (auto &ia : ptrAccs) {
                                                if (ia.baseLocal != hir::kInvalidLocalId &&
                                                    outerBeforeLoop.count(ia.baseLocal) > 0) {
                                                    referencedOuterLocals.insert(ia.baseLocal);
                                                    writes.push_back(ia);
                                                    if (n.op != ast::AssignOp::Assign) {
                                                        reads.push_back(ia);
                                                    }
                                                }
                                            }
                                            return;
                                        }
                                    }
                                    seqReason = "writes through raw pointer dereference";
                                    return;
                                }
                                if (std::holds_alternative<hir::GlobalRef>(rootTarget->node)) {
                                    seqReason = "writes mutable static global";
                                    return;
                                }
                                seqReason = "writes through unsupported assignment target";
                                return;
                            }
                            if (n.value) self(*n.value, false, self);
                        } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                            if (n.callee >= program.fnMemorySummaries.size() ||
                                n.callee >= program.functions.size()) {
                                seqReason = "calls unknown function";
                                return;
                            }
                            const auto &calleeFn = program.functions[n.callee];
                            if (calleeFn.hints.trustedHint) {
                                seqReason = "calls '@trusted' function '" + calleeFn.name +
                                            "' (not auto-parallelized)";
                                return;
                            }
                            // Strict FFI / CImport boundary guard: never auto-parallelize loops
                            // calling extern or C-imported functions (including `__attribute__((pure))`,
                            // C stdlib `strlen`/`memcmp`/`memcpy`, or `static inline` C bitcode),
                            // EXCEPT pure scalar-only `libm` math functions or `cAttrConst` taking
                            // zero pointer/slice/aggregate arguments.
                            if (calleeFn.isExtern || calleeFn.isCImport) {
                                static const std::unordered_set<std::string_view> kPureScalarLibm = {
                                    "sqrt", "sqrtf", "fabs", "fabsf", "sin", "sinf", "cos", "cosf",
                                    "tan", "tanf", "asin", "asinf", "acos", "acosf", "atan", "atanf",
                                    "atan2", "atan2f", "exp", "expf", "exp2", "exp2f", "log", "logf",
                                    "log2", "log2f", "log10", "log10f", "pow", "powf", "fma", "fmaf",
                                    "floor", "floorf", "ceil", "ceilf", "round", "roundf", "trunc",
                                    "truncf", "cbrt", "cbrtf", "hypot", "hypotf", "copysign",
                                    "copysignf", "fmin", "fminf", "fmax", "fmaxf",
                                };
                                auto isPureScalarTy = [&](TypeId tid) noexcept -> bool {
                                    return tr.isConcreteInt(tid) || tr.isConcreteFloat(tid) ||
                                           tr.isBool(tid);
                                };
                                bool allScalarArgs = isPureScalarTy(calleeFn.returnType);
                                if (allScalarArgs) {
                                    for (TypeId pt : calleeFn.paramTypes) {
                                        if (!isPureScalarTy(pt)) {
                                            allScalarArgs = false;
                                            break;
                                        }
                                    }
                                }
                                const bool isSafeScalarC =
                                    allScalarArgs &&
                                    (calleeFn.cAttrConst ||
                                     kPureScalarLibm.count(calleeFn.irName) > 0);
                                if (!isSafeScalarC) {
                                    seqReason = calleeFn.isCImport
                                                    ? ("calls C-imported function '" + calleeFn.name +
                                                       "' (unsafe to auto-parallelize across C boundary)")
                                                    : ("calls extern function '" + calleeFn.name +
                                                       "' (not a pure scalar math function)");
                                    return;
                                }
                            }
                            const auto &cs = program.fnMemorySummaries[n.callee];
                            if (cs.effect == hir::MemoryEffectKind::GlobalEffect) {
                                seqReason = "calls impure function '" + calleeFn.name + "'";
                                return;
                            }
                            if (cs.hasLoop) {
                                isIrregular = true;
                            }
                            for (size_t k = 0; k < n.args.size(); ++k) {
                                const hir::Expr *arg = n.args[k].get();
                                if (!arg) continue;
                                const bool paramWrites =
                                    (k < cs.params.size() && cs.params[k].writes);
                                const bool paramReads =
                                    (k < cs.params.size() && cs.params[k].reads);
                                if (paramWrites &&
                                    cs.effect == hir::MemoryEffectKind::ArgMemReadWrite) {
                                    bool provedDisjointArg = false;
                                    if (!cs.params[k].captured && !cs.params[k].usesPtrOffset) {
                                        // Case 1: `&mut xs[i]` or `&mut xs[i].field` (element/field pointer)
                                        if (const auto *ao =
                                                std::get_if<hir::AddrOfExpr>(&arg->node)) {
                                            if (ao->operand) {
                                                std::vector<FieldStep> argFields;
                                                const hir::Expr *ac = ao->operand.get();
                                                while (ac) {
                                                    if (const auto *fa =
                                                            std::get_if<hir::FieldAccessExpr>(
                                                                &ac->node)) {
                                                        const bool isU =
                                                            tr.getRecord(fa->recordId).isUnion;
                                                        argFields.push_back(FieldStep{
                                                            fa->recordId, fa->fieldIndex, isU,
                                                            false});
                                                        ac = fa->base.get();
                                                    } else if (const auto *ti =
                                                                   std::get_if<hir::TupleIndexExpr>(
                                                                       &ac->node)) {
                                                        argFields.push_back(FieldStep{
                                                            kInvalidRecordId, ti->index, false,
                                                            true});
                                                        ac = ti->base.get();
                                                    } else {
                                                        break;
                                                    }
                                                }
                                                std::reverse(argFields.begin(), argFields.end());
                                                if (const auto *ix =
                                                        ac ? std::get_if<hir::IndexExpr>(&ac->node)
                                                           : nullptr) {
                                                    std::vector<SubscriptAccess> accs;
                                                    if (extractSubscriptAccess(
                                                            *ix, std::move(argFields), accs) &&
                                                        accs.size() == 1 &&
                                                        subscriptIsSelfInjective(accs[0])) {
                                                        const hir::Expr *ic = ac;
                                                        while (const auto *ixWalk =
                                                                   std::get_if<hir::IndexExpr>(
                                                                       &ic->node)) {
                                                            if (ixWalk->index)
                                                                self(*ixWalk->index, false, self);
                                                            ic = ixWalk->base.get();
                                                            if (!ic) break;
                                                        }
                                                        if (outerBeforeLoop.count(
                                                                accs[0].baseLocal) > 0) {
                                                            referencedOuterLocals.insert(
                                                                accs[0].baseLocal);
                                                            writes.push_back(accs[0]);
                                                            if (paramReads) {
                                                                reads.push_back(accs[0]);
                                                            }
                                                        }
                                                        provedDisjointArg = true;
                                                    }
                                                }
                                            }
                                        }
                                        // Case 2: inline disjoint sub-slice `process_row(grid[i*cols..(i+1)*cols])`
                                        //         OR inline slice of loop-private stack array/zone `helper(tmp[..])`!
                                        else if (const auto *sl =
                                                     std::get_if<hir::SliceExpr>(&arg->node)) {
                                            if (sl->base) {
                                                if (const auto *bLr = std::get_if<hir::LocalRef>(
                                                        &sl->base->node)) {
                                                    if ((loopLocals.count(bLr->local) > 0 &&
                                                         outerBeforeLoop.count(bLr->local) == 0 &&
                                                         tr.isArray(fn.locals[bLr->local].type)) ||
                                                        (localOrigins.count(bLr->local) > 0 &&
                                                         localOrigins[bLr->local].kind ==
                                                             LocalContainerOrigin::Kind::PrivateZone)) {
                                                        if (sl->start) self(*sl->start, false, self);
                                                        if (sl->end) self(*sl->end, false, self);
                                                        provedDisjointArg = true;
                                                    } else if (outerBeforeLoop.count(bLr->local) > 0) {
                                                        auto dis = classifyDisjointSubSlice(
                                                            sl->start.get(), sl->end.get(),
                                                            preKnownStep, ivVars, invariantOuter,
                                                            immLocalDefs, constLocalVal);
                                                        if (dis.has_value()) {
                                                            if (sl->start)
                                                                self(*sl->start, false, self);
                                                            if (sl->end)
                                                                self(*sl->end, false, self);
                                                            referencedOuterLocals.insert(bLr->local);
                                                            SubscriptAccess acc;
                                                            acc.baseLocal = bLr->local;
                                                            acc.dims.push_back(*dis);
                                                            writes.push_back(acc);
                                                            if (paramReads) reads.push_back(acc);
                                                            provedDisjointArg = true;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        // Case 3: loop-local ElemPtr / DisjointSubSlice / PrivateZone!
                                        else if (const auto *pLr =
                                                     std::get_if<hir::LocalRef>(&arg->node)) {
                                            auto oIt = localOrigins.find(pLr->local);
                                            if (oIt != localOrigins.end()) {
                                                if (oIt->second.kind ==
                                                    LocalContainerOrigin::Kind::PrivateZone) {
                                                    provedDisjointArg = true;
                                                } else if (oIt->second.kind ==
                                                               LocalContainerOrigin::Kind::ElemPtr &&
                                                           subscriptIsSelfInjective(
                                                               oIt->second.elemAccess)) {
                                                    if (outerBeforeLoop.count(
                                                            oIt->second.elemAccess.baseLocal) > 0) {
                                                        referencedOuterLocals.insert(
                                                            oIt->second.elemAccess.baseLocal);
                                                        writes.push_back(oIt->second.elemAccess);
                                                        if (paramReads) {
                                                            reads.push_back(oIt->second.elemAccess);
                                                        }
                                                    }
                                                    provedDisjointArg = true;
                                                } else if (oIt->second.kind ==
                                                           LocalContainerOrigin::Kind::DisjointSubSlice) {
                                                    if (outerBeforeLoop.count(
                                                            oIt->second.outerBase) > 0) {
                                                        referencedOuterLocals.insert(
                                                            oIt->second.outerBase);
                                                        SubscriptAccess acc;
                                                        acc.baseLocal = oIt->second.outerBase;
                                                        acc.dims.push_back(
                                                            oIt->second.subSliceAffine);
                                                        writes.push_back(acc);
                                                        if (paramReads) reads.push_back(acc);
                                                    }
                                                    provedDisjointArg = true;
                                                }
                                            } else if (loopLocals.count(pLr->local) > 0 &&
                                                       tr.isArray(fn.locals[pLr->local].type)) {
                                                provedDisjointArg = true;
                                            }
                                        }
                                    }
                                    if (provedDisjointArg) continue;
                                    // Also allow passing `&mut localVar` where `localVar` is loop-private non-ptr!
                                    if (const auto *ao = std::get_if<hir::AddrOfExpr>(&arg->node)) {
                                        if (ao->operand) {
                                            if (const auto *lLr = std::get_if<hir::LocalRef>(
                                                    &ao->operand->node)) {
                                                if (loopLocals.count(lLr->local) > 0 &&
                                                    outerBeforeLoop.count(lLr->local) == 0 &&
                                                    !isPointerOrSliceType(
                                                        tr, fn.locals[lLr->local].type)) {
                                                    continue;
                                                }
                                            }
                                        }
                                    }
                                    seqReason = "mutates outer memory via call to '" +
                                                program.functions[n.callee].name + "'";
                                    return;
                                } else {
                                    // Read-only pointer/slice argument: preserve precise element/sub-slice
                                    // read when callee does not offset pointer, else record whole-container read.
                                    bool recordedPreciseRead = false;
                                    if (paramReads && !cs.params[k].captured &&
                                        !cs.params[k].usesPtrOffset) {
                                        // 1. `&arr[i]` or `&arr[i].field`
                                        if (const auto *ao =
                                                std::get_if<hir::AddrOfExpr>(&arg->node)) {
                                            if (ao->operand) {
                                                std::vector<FieldStep> argFields;
                                                const hir::Expr *ac = ao->operand.get();
                                                while (ac) {
                                                    if (const auto *fa =
                                                            std::get_if<hir::FieldAccessExpr>(
                                                                &ac->node)) {
                                                        const bool isU =
                                                            tr.getRecord(fa->recordId).isUnion;
                                                        argFields.push_back(FieldStep{
                                                            fa->recordId, fa->fieldIndex, isU,
                                                            false});
                                                        ac = fa->base.get();
                                                    } else if (const auto *ti =
                                                                   std::get_if<hir::TupleIndexExpr>(
                                                                       &ac->node)) {
                                                        argFields.push_back(FieldStep{
                                                            kInvalidRecordId, ti->index, false,
                                                            true});
                                                        ac = ti->base.get();
                                                    } else {
                                                        break;
                                                    }
                                                }
                                                std::reverse(argFields.begin(), argFields.end());
                                                if (const auto *ix =
                                                        ac ? std::get_if<hir::IndexExpr>(&ac->node)
                                                           : nullptr) {
                                                    std::vector<SubscriptAccess> accs;
                                                    if (extractSubscriptAccess(
                                                            *ix, std::move(argFields), accs) &&
                                                        accs.size() == 1 &&
                                                        subscriptIsSelfInjective(accs[0])) {
                                                        const hir::Expr *ic = ac;
                                                        while (const auto *ixWalk =
                                                                   std::get_if<hir::IndexExpr>(
                                                                       &ic->node)) {
                                                            if (ixWalk->index)
                                                                self(*ixWalk->index, false, self);
                                                            ic = ixWalk->base.get();
                                                            if (!ic) break;
                                                        }
                                                        if (outerBeforeLoop.count(
                                                                accs[0].baseLocal) > 0) {
                                                            referencedOuterLocals.insert(
                                                                accs[0].baseLocal);
                                                            reads.push_back(std::move(accs[0]));
                                                        }
                                                        recordedPreciseRead = true;
                                                    }
                                                }
                                            }
                                        }
                                        // 2. Loop-local ElemPtr / DisjointSubSlice / PrivateZone
                                        else if (const auto *pLr =
                                                     std::get_if<hir::LocalRef>(&arg->node)) {
                                            auto oIt = localOrigins.find(pLr->local);
                                            if (oIt != localOrigins.end()) {
                                                if (oIt->second.kind ==
                                                    LocalContainerOrigin::Kind::PrivateZone) {
                                                    recordedPreciseRead = true;
                                                } else if (oIt->second.kind ==
                                                               LocalContainerOrigin::Kind::ElemPtr &&
                                                           subscriptIsSelfInjective(
                                                               oIt->second.elemAccess)) {
                                                    if (outerBeforeLoop.count(
                                                            oIt->second.elemAccess.baseLocal) > 0) {
                                                        referencedOuterLocals.insert(
                                                            oIt->second.elemAccess.baseLocal);
                                                        reads.push_back(oIt->second.elemAccess);
                                                    }
                                                    recordedPreciseRead = true;
                                                } else if (oIt->second.kind ==
                                                           LocalContainerOrigin::Kind::DisjointSubSlice) {
                                                    if (outerBeforeLoop.count(
                                                            oIt->second.outerBase) > 0) {
                                                        referencedOuterLocals.insert(
                                                            oIt->second.outerBase);
                                                        SubscriptAccess acc;
                                                        acc.baseLocal = oIt->second.outerBase;
                                                        acc.dims.push_back(
                                                            oIt->second.subSliceAffine);
                                                        reads.push_back(std::move(acc));
                                                    }
                                                    recordedPreciseRead = true;
                                                }
                                            } else if (loopLocals.count(pLr->local) > 0 &&
                                                       outerBeforeLoop.count(pLr->local) == 0 &&
                                                       tr.isArray(fn.locals[pLr->local].type)) {
                                                recordedPreciseRead = true;
                                            }
                                        }
                                    }
                                    if (recordedPreciseRead) continue;
                                    if (paramReads) {
                                        std::vector<hir::LocalId> readBases;
                                        collectOuterContainers(*arg, readBases,
                                                               collectOuterContainers);
                                        for (hir::LocalId rb : readBases) {
                                            referencedOuterLocals.insert(rb);
                                            SubscriptAccess ra;
                                            ra.baseLocal = rb;
                                            ra.dims.push_back(AffineIndex{});
                                            reads.push_back(std::move(ra));
                                        }
                                    }
                                    self(*arg, false, self);
                                }
                            }
                        } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                            seqReason = "contains indirect function-pointer call";
                        } else if constexpr (std::is_same_v<T, hir::DispatchExpr> ||
                                             std::is_same_v<T, hir::JumpExpr> ||
                                             std::is_same_v<T, hir::DispatchAddrExpr>) {
                            seqReason = "contains computed-goto dispatch";
                        } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                            seqReason = "contains inline assembly";
                        } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                            seqReason = "contains early 'return' inside loop";
                        } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                            if (innerLoops.count(n.target) > 0) {
                                isIrregular = true;
                                if (n.value) self(*n.value, false, self);
                            } else {
                                seqReason = "contains 'break' inside loop (dynamic trip count)";
                            }
                        } else if constexpr (std::is_same_v<T, hir::ContinueExpr>) {
                            if (innerLoops.count(n.target) > 0) {
                                // Inner-loop continue is always safe
                            } else if (n.target == loop.id) {
                                if (!stepBeforeBody) {
                                    seqReason = "contains 'continue' that may skip induction step";
                                } else {
                                    isIrregular = true;
                                }
                            } else {
                                seqReason = "contains labeled 'continue' targeting outer loop";
                            }
                        } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                            if (n.isTrusted) {
                                seqReason = "contains '@trusted' block (auto-parallelization disabled)";
                                return;
                            }
                            for (const auto &st : n.stmts) {
                                if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                    loopLocals.insert(b->local);
                                    if (b->init) {
                                        const SymbolicBound initSb =
                                            extractSymbolicBound(b->init.get());
                                        if (initSb.kind == SymbolicBound::Kind::Const) {
                                            innerInitConsts[b->local] = initSb.constant;
                                        }
                                        if (const auto *ilr =
                                                std::get_if<hir::LocalRef>(&b->init->node)) {
                                            if (outerBeforeLoop.count(ilr->local) > 0) {
                                                innerLocalAlias[b->local] = ilr->local;
                                            }
                                        }
                                        // Record immutable integer local defs for symbolic affine propagation!
                                        if (tr.isConcreteInt(fn.locals[b->local].type) &&
                                            mutatedInBody.count(b->local) == 0 &&
                                            !exprHasMemoryIndexRead(*b->init)) {
                                            immLocalDefs[b->local] = b->init.get();
                                        }
                                        // Track data-dependent / IV-dependent loop bounds (e.g. CSR `_for_end := row_ptr[i+1]`)
                                        if (exprHasMemoryIndexRead(*b->init) ||
                                            exprReferencesAnyLocal(*b->init, ivVars) ||
                                            exprReferencesAnyLocal(*b->init, dataDependentLocals)) {
                                            dataDependentLocals.insert(b->local);
                                        }
                                        // Track pointer/slice container origin soundly!
                                        if (isPointerOrSliceType(tr, fn.locals[b->local].type)) {
                                            LocalContainerOrigin orig =
                                                classifyLocalOrigin(*b->init);
                                            if (orig.kind == LocalContainerOrigin::Kind::ElemPtr) {
                                                localOrigins[b->local] = orig;
                                                if (const auto *ao = std::get_if<hir::AddrOfExpr>(
                                                        &b->init->node)) {
                                                    if (ao->operand) {
                                                        const hir::Expr *cur = ao->operand.get();
                                                        while (cur) {
                                                            if (const auto *fa =
                                                                    std::get_if<hir::FieldAccessExpr>(
                                                                        &cur->node)) {
                                                                cur = fa->base.get();
                                                            } else if (const auto *ti =
                                                                           std::get_if<
                                                                               hir::TupleIndexExpr>(
                                                                               &cur->node)) {
                                                                cur = ti->base.get();
                                                            } else {
                                                                break;
                                                            }
                                                        }
                                                        if (const auto *ix =
                                                                cur ? std::get_if<hir::IndexExpr>(
                                                                          &cur->node)
                                                                    : nullptr) {
                                                            if (ix->index)
                                                                self(*ix->index, false, self);
                                                        }
                                                    }
                                                }
                                                if (outerBeforeLoop.count(orig.outerBase) > 0) {
                                                    referencedOuterLocals.insert(orig.outerBase);
                                                }
                                                continue;
                                            }
                                            if (orig.kind ==
                                                LocalContainerOrigin::Kind::DisjointSubSlice) {
                                                localOrigins[b->local] = orig;
                                                if (const auto *sl = std::get_if<hir::SliceExpr>(
                                                        &b->init->node)) {
                                                    if (sl->start) self(*sl->start, false, self);
                                                    if (sl->end) self(*sl->end, false, self);
                                                }
                                                if (outerBeforeLoop.count(orig.outerBase) > 0) {
                                                    referencedOuterLocals.insert(orig.outerBase);
                                                }
                                                continue;
                                            }
                                            localOrigins[b->local] = std::move(orig);
                                        }
                                        self(*b->init, false, self);
                                    }
                                } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                    if (es->expr) self(*es->expr, isTopCtrl, self);
                                } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                    if (df->action) self(*df->action, false, self);
                                }
                            }
                            if (n.tail) self(*n.tail, isTopCtrl, self);
                        } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                            // 0. Sema's synthetic inclusive-range step `if cur == end: done = true else: cur = cur + 1`
                            if (syntheticInclusiveStepIf != nullptr &&
                                &e == syntheticInclusiveStepIf) {
                                ++counterStepCount;
                                detectedStep = 1;
                                for (hir::LocalId bl : boundReferencedLocals) {
                                    if (outerBeforeLoop.count(bl) > 0) {
                                        referencedOuterLocals.insert(bl);
                                    }
                                }
                                return;
                            }
                            // 1. Conditional min/max reduction
                            {
                                hir::LocalId redAcc = hir::kInvalidLocalId;
                                hir::ReductionOpKind redOp = hir::ReductionOpKind::Min;
                                const hir::Expr *redVal = nullptr;
                                if (matchConditionalMinMax(n, outerBeforeLoop, fn.locals, tr,
                                                           redAcc, redOp, redVal)) {
                                    if (redVal) self(*redVal, false, self);
                                    recordOuterReduction(redAcc, redOp);
                                    return;
                                }
                            }
                            // 2. Sticky boolean monoid: `if cond: found = true` / `if cond: ok = false`
                            {
                                hir::LocalId redAcc = hir::kInvalidLocalId;
                                hir::ReductionOpKind redOp = hir::ReductionOpKind::BoolOr;
                                if (matchStickyBoolReduction(n, outerBeforeLoop, fn.locals, tr,
                                                             redAcc, redOp)) {
                                    if (n.condition) self(*n.condition, false, self);
                                    recordOuterReduction(redAcc, redOp);
                                    return;
                                }
                            }
                            // 3. Asymmetric branch-skew detection -> guided dynamic scheduling
                            if (!isIrregular) {
                                const uint64_t tc =
                                    n.thenBranch ? estimateExprCost(*n.thenBranch, program, 0) : 0;
                                const uint64_t ec =
                                    n.elseBranch ? estimateExprCost(*n.elseBranch, program, 0) : 0;
                                const uint64_t hiC = std::max(tc, ec);
                                const uint64_t loC = std::max<uint64_t>(1ULL, std::min(tc, ec));
                                if (hiC >= 40ULL && hiC >= loC * 4ULL) {
                                    isIrregular = true;
                                }
                            }
                            if (n.condition) self(*n.condition, false, self);
                            if (n.thenBranch) self(*n.thenBranch, false, self);
                            if (n.elseBranch) self(*n.elseBranch, false, self);
                        } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                            for (const auto &arm : n.arms) {
                                if (arm.condition) self(*arm.condition, false, self);
                                if (arm.body) self(*arm.body, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                            if (n.subject) self(*n.subject, false, self);
                            for (const auto &arm : n.arms) {
                                if (arm.tupleBindLocal.has_value()) {
                                    loopLocals.insert(*arm.tupleBindLocal);
                                }
                                for (const auto &[_, lid] : arm.recordFieldBinds) {
                                    loopLocals.insert(lid);
                                }
                                if (arm.body) self(*arm.body, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                            innerLoops.insert(n.id);
                            // Data-dependent or triangular inner loop -> guided dynamic work-stealing!
                            if (n.condition &&
                                (exprReferencesAnyLocal(*n.condition, ivVars) ||
                                 exprReferencesAnyLocal(*n.condition, dataDependentLocals) ||
                                 exprHasMemoryIndexRead(*n.condition))) {
                                isIrregular = true;
                            }
                            std::vector<hir::LocalId> addedInnerIVs;
                            if (n.condition) {
                                if (const auto *inBin =
                                        std::get_if<hir::BinaryExpr>(&n.condition->node)) {
                                    if ((inBin->op == ast::BinaryOp::Lt ||
                                         inBin->op == ast::BinaryOp::Le) &&
                                        inBin->lhs && inBin->rhs) {
                                        const bool isInLe = (inBin->op == ast::BinaryOp::Le);
                                        if (const auto *inCnt =
                                                std::get_if<hir::LocalRef>(&inBin->lhs->node)) {
                                            auto initIt = innerInitConsts.find(inCnt->local);
                                            if (initIt != innerInitConsts.end() &&
                                                initIt->second >= 0) {
                                                InnerBoundInfo bi;
                                                bi.lowerConst = initIt->second;
                                                // Unwrap `rhs` through `immLocalDefs` (e.g. `_for_end := cols - 1`)
                                                const hir::Expr *rhsE = inBin->rhs.get();
                                                if (const auto *rLr =
                                                        std::get_if<hir::LocalRef>(&rhsE->node)) {
                                                    if (auto defIt = immLocalDefs.find(rLr->local);
                                                        defIt != immLocalDefs.end() &&
                                                        defIt->second != nullptr) {
                                                        rhsE = defIt->second;
                                                    }
                                                }
                                                const SymbolicBound rsb = extractSymbolicBound(rhsE);
                                                if (rsb.kind == SymbolicBound::Kind::Const) {
                                                    const int64_t excl =
                                                        rsb.constant + (isInLe ? 1 : 0);
                                                    if (excl > 0) bi.boundConst = excl;
                                                } else if (rsb.kind ==
                                                           SymbolicBound::Kind::LocalPlus) {
                                                    const int64_t effOff =
                                                        rsb.offset + (isInLe ? 1 : 0);
                                                    // `j < B + c` with `c <= 0` proves `j < B`!
                                                    if (effOff <= 0) {
                                                        hir::LocalId baseL = rsb.local;
                                                        if (auto itA = innerLocalAlias.find(baseL);
                                                            itA != innerLocalAlias.end()) {
                                                            baseL = itA->second;
                                                        }
                                                        if (outerBeforeLoop.count(baseL) > 0 &&
                                                            mutatedInBody.count(baseL) == 0) {
                                                            bi.boundLocal = baseL;
                                                        } else if (auto itC = innerInitConsts.find(
                                                                       baseL);
                                                                   itC != innerInitConsts.end() &&
                                                                   itC->second + effOff > 0) {
                                                            bi.boundConst = itC->second + effOff;
                                                        }
                                                    }
                                                }
                                                if (bi.boundLocal != hir::kInvalidLocalId) {
                                                    if (auto cIt = constLocalVal.find(bi.boundLocal);
                                                        cIt != constLocalVal.end() && cIt->second > 0) {
                                                        bi.boundConst = cIt->second;
                                                        bi.boundLocal = hir::kInvalidLocalId;
                                                    }
                                                }
                                                if (bi.boundLocal != hir::kInvalidLocalId ||
                                                    bi.boundConst > 0) {
                                                    innerBoundedIVs[inCnt->local] = bi;
                                                    addedInnerIVs.push_back(inCnt->local);
                                                    if (n.body) {
                                                        if (const auto *ib =
                                                                std::get_if<hir::BlockExpr>(
                                                                    &n.body->node)) {
                                                            for (const auto &ist : ib->stmts) {
                                                                if (const auto *b =
                                                                        std::get_if<hir::BindingStmt>(
                                                                            &ist.node)) {
                                                                    if (b->init) {
                                                                        if (const auto *alr =
                                                                                std::get_if<
                                                                                    hir::LocalRef>(
                                                                                    &b->init->node)) {
                                                                            if (alr->local ==
                                                                                inCnt->local) {
                                                                                innerBoundedIVs
                                                                                    [b->local] = bi;
                                                                                addedInnerIVs
                                                                                    .push_back(
                                                                                        b->local);
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if (n.condition) self(*n.condition, false, self);
                            if (n.body) self(*n.body, false, self);
                            for (hir::LocalId il : addedInnerIVs) innerBoundedIVs.erase(il);
                            innerLoops.erase(n.id);
                        } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                            loopPrivateZones.insert(n.handleLocal);
                            if (n.body) self(*n.body, false, self);
                            loopPrivateZones.erase(n.handleLocal);
                        } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                            if (outerBeforeLoop.count(n.handleLocal) > 0) {
                                seqReason = "allocates from outer zone '" +
                                            fn.locals[n.handleLocal].name +
                                            "' (not thread-private)";
                                return;
                            }
                            if (n.arg0) self(*n.arg0, false, self);
                            if (n.arg1) self(*n.arg1, false, self);
                        } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                            if (n.operand) self(*n.operand, false, self);
                        } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                            if (n.operand) self(*n.operand, false, self);
                        } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                            if (n.operand) {
                                if (const auto *pLr =
                                        std::get_if<hir::LocalRef>(&n.operand->node)) {
                                    auto oIt = localOrigins.find(pLr->local);
                                    if (oIt != localOrigins.end()) {
                                        if (oIt->second.kind ==
                                            LocalContainerOrigin::Kind::PrivateZone) {
                                            return;
                                        }
                                        if (oIt->second.kind ==
                                            LocalContainerOrigin::Kind::ElemPtr) {
                                            if (outerBeforeLoop.count(
                                                    oIt->second.elemAccess.baseLocal) > 0) {
                                                referencedOuterLocals.insert(
                                                    oIt->second.elemAccess.baseLocal);
                                                reads.push_back(oIt->second.elemAccess);
                                            }
                                            return;
                                        }
                                    }
                                }
                                std::vector<SubscriptAccess> ptrAccs;
                                if (extractPtrSubscriptAccess(*n.operand, {}, ptrAccs)) {
                                    if (const auto *po =
                                            std::get_if<hir::PtrOffsetExpr>(&n.operand->node)) {
                                        if (po->offset) self(*po->offset, false, self);
                                        if (po->base) self(*po->base, false, self);
                                    }
                                    for (auto &ia : ptrAccs) {
                                        if (ia.baseLocal != hir::kInvalidLocalId &&
                                            outerBeforeLoop.count(ia.baseLocal) > 0) {
                                            referencedOuterLocals.insert(ia.baseLocal);
                                            reads.push_back(std::move(ia));
                                        }
                                    }
                                    return;
                                }
                                self(*n.operand, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                            for (const auto &el : n.elements) {
                                if (el) self(*el, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                            if (n.base) self(*n.base, false, self);
                        } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                            if (n.base) self(*n.base, false, self);
                            if (n.start) self(*n.start, false, self);
                            if (n.end) self(*n.end, false, self);
                        } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                            if (n.lhs) self(*n.lhs, false, self);
                            if (n.rhs) self(*n.rhs, false, self);
                        } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                            if (n.expr) self(*n.expr, false, self);
                        } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                            for (const auto &[_, v] : n.fieldInits) {
                                if (v) self(*v, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                            if (n.tuplePayload) self(*n.tuplePayload, false, self);
                            for (const auto &[_, v] : n.fieldInits) {
                                if (v) self(*v, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                            for (const auto &el : n.elements) {
                                if (el) self(*el, false, self);
                            }
                        } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                            if (n.value) self(*n.value, false, self);
                        } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                            if (n.kind == hir::IntrinsicKind::PtrWrite && n.args.size() >= 2 &&
                                n.args[0] && n.args[1]) {
                                self(*n.args[1], false, self);
                                std::vector<SubscriptAccess> ptrAccs;
                                if (extractPtrSubscriptAccess(*n.args[0], {}, ptrAccs)) {
                                    if (const auto *po =
                                            std::get_if<hir::PtrOffsetExpr>(&n.args[0]->node)) {
                                        if (po->offset) self(*po->offset, false, self);
                                        if (po->base) self(*po->base, false, self);
                                    }
                                    for (auto &ia : ptrAccs) {
                                        if (ia.baseLocal != hir::kInvalidLocalId &&
                                            outerBeforeLoop.count(ia.baseLocal) > 0) {
                                            referencedOuterLocals.insert(ia.baseLocal);
                                            writes.push_back(std::move(ia));
                                        }
                                    }
                                    return;
                                }
                                seqReason = "contains raw memory write/drop/trap intrinsic";
                                return;
                            }
                            if (n.kind == hir::IntrinsicKind::PtrRead && !n.args.empty() &&
                                n.args[0]) {
                                std::vector<SubscriptAccess> ptrAccs;
                                if (extractPtrSubscriptAccess(*n.args[0], {}, ptrAccs)) {
                                    if (const auto *po =
                                            std::get_if<hir::PtrOffsetExpr>(&n.args[0]->node)) {
                                        if (po->offset) self(*po->offset, false, self);
                                        if (po->base) self(*po->base, false, self);
                                    }
                                    for (auto &ia : ptrAccs) {
                                        if (ia.baseLocal != hir::kInvalidLocalId &&
                                            outerBeforeLoop.count(ia.baseLocal) > 0) {
                                            referencedOuterLocals.insert(ia.baseLocal);
                                            reads.push_back(std::move(ia));
                                        }
                                    }
                                    return;
                                }
                            }
                            if (n.kind == hir::IntrinsicKind::Trap ||
                                n.kind == hir::IntrinsicKind::PtrWrite ||
                                n.kind == hir::IntrinsicKind::PtrWriteUnaligned ||
                                n.kind == hir::IntrinsicKind::PtrWriteVolatile ||
                                n.kind == hir::IntrinsicKind::PtrWriteNonTemporal ||
                                n.kind == hir::IntrinsicKind::PtrReadUnaligned ||
                                n.kind == hir::IntrinsicKind::PtrReadVolatile ||
                                n.kind == hir::IntrinsicKind::PtrReadNonTemporal ||
                                n.kind == hir::IntrinsicKind::MemZeroSecure ||
                                n.kind == hir::IntrinsicKind::SimdLoad ||
                                n.kind == hir::IntrinsicKind::SimdLoadUnaligned ||
                                n.kind == hir::IntrinsicKind::SimdStore ||
                                n.kind == hir::IntrinsicKind::SimdStoreUnaligned ||
                                n.kind == hir::IntrinsicKind::SimdStoreNonTemporal ||
                                n.kind == hir::IntrinsicKind::SimdGather ||
                                n.kind == hir::IntrinsicKind::SimdScatter ||
                                n.kind == hir::IntrinsicKind::PrefetchRead ||
                                n.kind == hir::IntrinsicKind::PrefetchWrite ||
                                n.kind == hir::IntrinsicKind::Forget ||
                                n.kind == hir::IntrinsicKind::UnreachableUnchecked ||
                                n.kind == hir::IntrinsicKind::CpuPause ||
                                n.kind == hir::IntrinsicKind::CompilerFence ||
                                n.kind == hir::IntrinsicKind::MemoryFence ||
                                n.kind == hir::IntrinsicKind::BlackBox ||
                                n.kind == hir::IntrinsicKind::AtomicLoadSeqCst ||
                                n.kind == hir::IntrinsicKind::AtomicLoadAcquire ||
                                n.kind == hir::IntrinsicKind::AtomicLoadRelaxed ||
                                n.kind == hir::IntrinsicKind::AtomicStoreSeqCst ||
                                n.kind == hir::IntrinsicKind::AtomicStoreRelease ||
                                n.kind == hir::IntrinsicKind::AtomicStoreRelaxed ||
                                n.kind == hir::IntrinsicKind::AtomicCasSeqCst ||
                                n.kind == hir::IntrinsicKind::AtomicXchgSeqCst ||
                                n.kind == hir::IntrinsicKind::AtomicFetchAdd ||
                                n.kind == hir::IntrinsicKind::AtomicFetchSub ||
                                n.kind == hir::IntrinsicKind::AtomicFetchAnd ||
                                n.kind == hir::IntrinsicKind::AtomicFetchOr ||
                                n.kind == hir::IntrinsicKind::AtomicFetchXor ||
                                n.kind == hir::IntrinsicKind::ErrorTracePush ||
                                n.kind == hir::IntrinsicKind::ErrorTraceDepth ||
                                n.kind == hir::IntrinsicKind::ErrorTraceClear ||
                                n.kind == hir::IntrinsicKind::ErrorTraceFile ||
                                n.kind == hir::IntrinsicKind::ErrorTraceLine ||
                                n.kind == hir::IntrinsicKind::ErrorTraceFunc ||
                                n.kind == hir::IntrinsicKind::DropInPlace ||
                                n.kind == hir::IntrinsicKind::MemCopy ||
                                n.kind == hir::IntrinsicKind::MemMove ||
                                n.kind == hir::IntrinsicKind::MemSet) {
                                seqReason = "contains raw memory/SIMD-mem/atomic/unsafe intrinsic";
                                return;
                            }
                            if (n.kind == hir::IntrinsicKind::BitCast &&
                                (tr.isPointer(e.type) ||
                                 (!n.args.empty() && n.args[0] && tr.isPointer(n.args[0]->type)))) {
                                seqReason = "contains pointer bit_cast (breaks separation provenance)";
                                return;
                            }
                            for (const auto &a : n.args) {
                                if (a) self(*a, false, self);
                            }
                        }
                    },
                    e.node);
            };

            if (loop.body) scanBody(*loop.body, true, scanBody);

            if (!seqReason.empty()) {
                return finalizeSeq(seqReason);
            }
            if (counterStepCount != 1 || detectedStep <= 0) {
                return finalizeSeq(isDescending
                                       ? "countdown induction variable step not statically monotonic (-k)"
                                       : "induction variable step not statically monotonic (+k)");
            }
            if (isDescending && tr.isUnsignedInt(counterTy) && (isInclusive || detectedStep > 1)) {
                return finalizeSeq("unsigned descending loop with '>=' or step > 1 may underflow");
            }
            for (hir::LocalId bl : boundReferencedLocals) {
                if (outerWrites.count(bl) > 0 || mutatedInBody.count(bl) > 0) {
                    return finalizeSeq("loop bound is modified inside loop body");
                }
            }
            cert.step = detectedStep;
            cert.isIrregular = isIrregular;

            if (constRawSpan.has_value()) {
                const uint64_t ustep = static_cast<uint64_t>(cert.step);
                const uint64_t trips =
                    (*constRawSpan == 0ULL) ? 0ULL : ((*constRawSpan - 1ULL) / ustep + 1ULL);
                cert.constTripCount = static_cast<int64_t>(
                    std::min<uint64_t>(trips, static_cast<uint64_t>(INT64_MAX)));
            }

            // 3. Check Bernstein's Conditions (Multi-Dim + Field-Sensitive AoS + GCD + Symbolic
            //    Split Slices + Sound O(1) Runtime Alias-Disjointness Multiversioning)
            enum class ContainerAlias : uint8_t { Disjoint = 0, MayAlias, MustOverlap };

            auto resolvePreLoopAlias = [&](hir::LocalId lid) -> hir::LocalId {
                for (uint32_t d = 0; d < 8; ++d) {
                    auto it = preLoopAliasOrigin.find(lid);
                    if (it == preLoopAliasOrigin.end()) break;
                    lid = it->second;
                }
                return lid;
            };

            auto classifyContainerAlias = [&](hir::LocalId aRaw,
                                              hir::LocalId bRaw) -> ContainerAlias {
                const hir::LocalId a = resolvePreLoopAlias(aRaw);
                const hir::LocalId b = resolvePreLoopAlias(bRaw);
                if (a == b) return ContainerAlias::MustOverlap;
                const TypeId ta = fn.locals[a].type;
                const TypeId tb = fn.locals[b].type;
                if (tr.isArray(ta) && tr.isArray(tb)) return ContainerAlias::Disjoint;
                if (tr.isArray(ta) && fn.locals[b].isParam) return ContainerAlias::Disjoint;
                if (tr.isArray(tb) && fn.locals[a].isParam) return ContainerAlias::Disjoint;
                if (freshAllocLocals.count(a) > 0 || freshAllocLocals.count(b) > 0) {
                    return ContainerAlias::Disjoint;
                }
                // Two slices created from the exact same raw pointer local definitely overlap!
                if (auto oa = rawSliceOrigin.find(a), ob = rawSliceOrigin.find(b);
                    oa != rawSliceOrigin.end() && ob != rawSliceOrigin.end() &&
                    oa->second == ob->second) {
                    return ContainerAlias::MustOverlap;
                }
                // Check pre-loop symbolic split slices (`left := buf[0..mid]`, `right := buf[mid..n]`)!
                auto saIt = preLoopSlices.find(a);
                auto sbIt = preLoopSlices.find(b);
                if (saIt != preLoopSlices.end() && sbIt != preLoopSlices.end()) {
                    if (saIt->second.baseLocal == sbIt->second.baseLocal) {
                        PlaceProj pa;
                        pa.kind = PlaceProj::Kind::SliceRange;
                        pa.sliceLo = saIt->second.lo;
                        pa.sliceHi = saIt->second.hi;
                        PlaceProj pb;
                        pb.kind = PlaceProj::Kind::SliceRange;
                        pb.sliceLo = sbIt->second.lo;
                        pb.sliceHi = sbIt->second.hi;
                        const SepResult sr = compareSliceRanges(pa, pb);
                        if (sr == SepResult::Disjoint) return ContainerAlias::Disjoint;
                        if (sr == SepResult::MustOverlap) return ContainerAlias::MustOverlap;
                    } else if (tr.isArray(fn.locals[saIt->second.baseLocal].type) &&
                               tr.isArray(fn.locals[sbIt->second.baseLocal].type)) {
                        return ContainerAlias::Disjoint;
                    }
                }
                if (fn.locals[a].isParam && fn.locals[b].isParam) {
                    const uint32_t pa = fn.locals[a].paramIndex;
                    const uint32_t pb = fn.locals[b].paramIndex;
                    if (pa < fnSum.params.size() &&
                        (fnSum.params[pa].noAliasProven || fnSum.params[pa].disjointProven)) {
                        return ContainerAlias::Disjoint;
                    }
                    if (pb < fnSum.params.size() &&
                        (fnSum.params[pb].noAliasProven || fnSum.params[pb].disjointProven)) {
                        return ContainerAlias::Disjoint;
                    }
                }
                return ContainerAlias::MayAlias;
            };

            auto isRuntimeCheckableContainer = [&](hir::LocalId lid) -> bool {
                if (lid >= fn.locals.size()) return false;
                const TypeId t = fn.locals[lid].type;
                if (tr.isSlice(t)) {
                    return !tr.isZeroSized(tr.get(t).sliceInfo.element);
                }
                if (tr.isStr(t)) return true;
                if (tr.isArray(t)) {
                    return !tr.isZeroSized(t);
                }
                if (tr.isPointer(t)) {
                    const TypeId pt = tr.get(t).ptrInfo.pointee;
                    if (tr.isSlice(pt)) return !tr.isZeroSized(tr.get(pt).sliceInfo.element);
                    if (tr.isStr(pt)) return true;
                    if (tr.isArray(pt)) return !tr.isZeroSized(pt);
                }
                return false;
            };

            auto tryAddRuntimeAliasCheck = [&](hir::LocalId a, hir::LocalId b) -> bool {
                if (a == b || !isRuntimeCheckableContainer(a) || !isRuntimeCheckableContainer(b)) {
                    return false;
                }
                const hir::LocalId lo = std::min(a, b);
                const hir::LocalId hi = std::max(a, b);
                for (const auto &p : cert.runtimeAliasChecks) {
                    if (p.lhs == lo && p.rhs == hi) return true;
                }
                if (cert.runtimeAliasChecks.size() >= 8) return false;
                cert.runtimeAliasChecks.push_back(hir::RuntimeAliasPair{lo, hi});
                return true;
            };

            const int64_t dirStep = isDescending ? -cert.step : cert.step;

            // Compute LoopRowBound for Theorem 3 (distinct invariant row disjointness in inner loops)
            LoopRowBound curRowBound;
            if (!isDescending && boundExpr != nullptr) {
                if (auto itStart = constLocalVal.find(counterVar);
                    itStart != constLocalVal.end() && itStart->second >= 0) {
                    curRowBound.hasLower = true;
                    curRowBound.lowerConst = itStart->second;
                }
                const hir::Expr *resolvedBound = boundExpr;
                for (uint32_t d = 0; d < 6 && resolvedBound; ++d) {
                    if (const auto *bLr = std::get_if<hir::LocalRef>(&resolvedBound->node)) {
                        if (auto oIt = outerImmDefs.find(bLr->local);
                            oIt != outerImmDefs.end() && oIt->second != nullptr) {
                            resolvedBound = oIt->second;
                            continue;
                        }
                    }
                    break;
                }
                const SymbolicBound bsb = extractSymbolicBound(resolvedBound);
                const int64_t incAdj = isInclusive ? 1 : 0;
                if (bsb.kind == SymbolicBound::Kind::Const && bsb.constant + incAdj > 0) {
                    curRowBound.hasUpper = true;
                    curRowBound.upperStride = StrideProd{bsb.constant + incAdj, {}};
                    curRowBound.upperOff = 0;
                } else if (bsb.kind == SymbolicBound::Kind::LocalPlus) {
                    if (invariantOuter.count(bsb.local) > 0) {
                        curRowBound.hasUpper = true;
                        curRowBound.upperStride = StrideProd{1, {bsb.local}};
                        curRowBound.upperOff = bsb.offset + incAdj;
                    }
                }
            }

            for (size_t wi = 0; wi < writes.size(); ++wi) {
                const auto &w = writes[wi];
                if (!subscriptIsSelfInjective(w)) {
                    return finalizeSeq("non-injective write index into '" +
                                       fn.locals[w.baseLocal].name + "'");
                }
                for (size_t wj = wi + 1; wj < writes.size(); ++wj) {
                    const ContainerAlias al =
                        classifyContainerAlias(w.baseLocal, writes[wj].baseLocal);
                    const bool sameBase = (w.baseLocal == writes[wj].baseLocal);
                    if (al != ContainerAlias::Disjoint &&
                        (!sameBase ||
                         !subscriptsDisjointAcrossIters(w, writes[wj], dirStep, &curRowBound))) {
                        if (al == ContainerAlias::MayAlias &&
                            tryAddRuntimeAliasCheck(w.baseLocal, writes[wj].baseLocal)) {
                            continue;
                        }
                        return finalizeSeq("output dependence on '" + fn.locals[w.baseLocal].name +
                                           "'");
                    }
                }
                for (const auto &r : reads) {
                    const ContainerAlias al = classifyContainerAlias(w.baseLocal, r.baseLocal);
                    const bool sameBase = (w.baseLocal == r.baseLocal);
                    if (al != ContainerAlias::Disjoint) {
                        if (!sameBase ||
                            !subscriptsDisjointAcrossIters(w, r, dirStep, &curRowBound)) {
                            if (al == ContainerAlias::MayAlias &&
                                tryAddRuntimeAliasCheck(w.baseLocal, r.baseLocal)) {
                                continue;
                            }
                            const std::string wOff =
                                (!w.dims.empty() && w.dims[0].kind == AffineIndex::Kind::Linear)
                                    ? std::to_string(w.dims[0].offset)
                                    : std::string("?");
                            const std::string rOff =
                                (!r.dims.empty() && r.dims[0].kind == AffineIndex::Kind::Linear)
                                    ? std::to_string(r.dims[0].offset)
                                    : std::string("?");
                            return finalizeSeq("loop-carried dependence on '" +
                                               fn.locals[w.baseLocal].name + "' (write offset " +
                                               wOff + " vs read offset " + rOff + ")");
                        }
                    }
                }
            }

            // 4. Classify outer scalar writes (non-reductive vs exact monoid reductions)
            std::unordered_set<hir::LocalId> redSet;
            for (const auto &[lid, info] : outerWrites) {
                if (!info.first || outerReadsOutsideReduction.count(lid) > 0) {
                    return finalizeSeq("non-reductive loop-carried write to outer variable '" +
                                       fn.locals[lid].name + "'");
                }
                redSet.insert(lid);
                cert.reductions.push_back(
                    hir::ReductionInfo{lid, fn.locals[lid].name, fn.locals[lid].type, info.second});
            }
            std::sort(cert.reductions.begin(), cert.reductions.end(),
                      [](const hir::ReductionInfo &a, const hir::ReductionInfo &b) {
                          return a.local < b.local;
                      });

            if (cert.reductions.size() > 16) {
                return finalizeSeq("more than 16 simultaneous reduction variables");
            }

            if (dryRunOnly) {
                return true;
            }

            // Collect captured outer locals (excluding counterVar, inclusiveDoneVar, and reductions)
            for (hir::LocalId lid : referencedOuterLocals) {
                if (lid == counterVar || lid == inclusiveDoneVar || redSet.count(lid) > 0) continue;
                cert.capturedOuterLocals.push_back(lid);
            }
            std::sort(cert.capturedOuterLocals.begin(), cert.capturedOuterLocals.end());

            // 5. Try Automatic 2D Rectangular Loop Collapse (`for i in 0..R: for j in 0..C:` -> `[0, R*C)`)
            //    Only collapse when outer trip count is statically known small (1..32) so small outer
            //    loops saturate all cores without breaking contiguous inner-loop SIMD vectorization
            //    on large or dynamic 2D stencils (e.g. 1024x1024 Jacobi).
            if (!alreadyInsideParallel && parMode != hir::ParMode::Off && !cert.isIrregular &&
                !cert.isDescending && cert.step == 1 && counterTy == TypeRegistry::kI64 &&
                cert.constTripCount.has_value() && *cert.constTripCount >= 1 &&
                *cert.constTripCount <= 32) {
                auto tryExtractTightInner2D = [&]() -> bool {
                    const auto *outerBlk =
                        loop.body ? std::get_if<hir::BlockExpr>(&loop.body->node) : nullptr;
                    if (!outerBlk || outerBlk->tail != nullptr) return false;

                    // Locate the single payload expression inside `outerBlk` (skipping `i := _for_cur` & `_for_cur += 1`)
                    const hir::Expr *payloadExpr = nullptr;
                    for (const auto &st : outerBlk->stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            if (b->local == primaryIV && primaryIV != counterVar) continue;
                            return false; // extra statement before/after inner loop
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (!es->expr) continue;
                            if (const auto *asg = std::get_if<hir::AssignExpr>(&es->expr->node)) {
                                int64_t dummyStep = 0;
                                if (checkStepOfCounter(*asg, dummyStep)) continue;
                            }
                            if (payloadExpr != nullptr) return false;
                            payloadExpr = es->expr.get();
                        } else {
                            return false;
                        }
                    }
                    if (!payloadExpr) return false;

                    // Unwrap outer `for` userBody wrapper `{ ExprStmt(innerForBlock) }` OR `{ tail: innerForBlock }`
                    auto unwrapSingleStmtBlock = [](const hir::Expr *e) -> const hir::Expr * {
                        while (const auto *b =
                                   e ? std::get_if<hir::BlockExpr>(&e->node) : nullptr) {
                            if (b->stmts.empty() && b->tail) {
                                e = b->tail.get();
                                continue;
                            }
                            if (b->stmts.size() == 1 && !b->tail) {
                                if (const auto *es = std::get_if<hir::ExprStmt>(&b->stmts[0].node)) {
                                    e = es->expr.get();
                                    continue;
                                }
                            }
                            break;
                        }
                        return e;
                    };
                    const hir::Expr *cand = unwrapSingleStmtBlock(payloadExpr);
                    const auto *inWrap =
                        cand ? std::get_if<hir::BlockExpr>(&cand->node) : nullptr;
                    if (!inWrap) return false;

                    // Match inner `for j in start..end:` `{ Binding _cur = start; Binding _end = end; Loop L_in }`
                    // (Loop L_in may be either the final ExprStmt or `inWrap->tail`!)
                    std::unordered_map<hir::LocalId, const hir::Expr *> wrapInits;
                    hir::LoopExpr *innerLoop = nullptr;
                    for (const auto &st : inWrap->stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            if (innerLoop != nullptr || !b->init) return false;
                            wrapInits[b->local] = b->init.get();
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (!es->expr || innerLoop != nullptr) return false;
                            auto *lp = std::get_if<hir::LoopExpr>(
                                &const_cast<hir::Expr *>(es->expr.get())->node);
                            if (!lp) return false;
                            innerLoop = lp;
                        } else {
                            return false;
                        }
                    }
                    if (inWrap->tail) {
                        if (innerLoop != nullptr) return false;
                        auto *lp = std::get_if<hir::LoopExpr>(
                            &const_cast<hir::Expr *>(inWrap->tail.get())->node);
                        if (!lp) return false;
                        innerLoop = lp;
                    }
                    if (!innerLoop || !innerLoop->condition || !innerLoop->body) return false;

                    std::unordered_set<hir::LocalId> inMutated;
                    collectMutatedLocals(*innerLoop->body, inMutated);
                    hir::LocalId inCnt = hir::kInvalidLocalId;
                    const hir::Expr *inRawBound = nullptr;
                    bool inIncl = false, inDesc = false, inOnRhs = false;
                    if (!parseLoopCondition(innerLoop->condition.get(), inMutated, inCnt, inRawBound,
                                            inIncl, inDesc, inOnRhs)) {
                        return false;
                    }
                    if (inDesc || fn.locals[inCnt].type != TypeRegistry::kI64) return false;
                    auto initIt = wrapInits.find(inCnt);
                    if (initIt == wrapInits.end() || !initIt->second) return false;
                    const hir::Expr *inInitExpr = initIt->second;

                    // Resolve `_for_end` alias if `inRawBound` is a local bound in `inWrap`
                    const hir::Expr *inBoundExpr = inRawBound;
                    if (const auto *bLr = std::get_if<hir::LocalRef>(&inRawBound->node)) {
                        if (auto biIt = wrapInits.find(bLr->local); biIt != wrapInits.end()) {
                            inBoundExpr = biIt->second;
                        }
                    }
                    // Verify `inInitExpr` and `inBoundExpr` are pure and strictly invariant wrt outer IV!
                    auto isRectInvariant = [&](const hir::Expr *ex) -> bool {
                        if (!ex || exprReferencesAnyLocal(*ex, ivVars) ||
                            exprHasMemoryIndexRead(*ex)) {
                            return false;
                        }
                        bool ok = true;
                        auto chk = [&](const hir::Expr &x, auto &&self) -> void {
                            std::visit(
                                [&](const auto &nd) {
                                    using U = std::decay_t<decltype(nd)>;
                                    if constexpr (std::is_same_v<U, hir::LocalRef>) {
                                        if (outerBeforeLoop.count(nd.local) == 0 ||
                                            mutatedInBody.count(nd.local) > 0) {
                                            ok = false;
                                        }
                                    } else if constexpr (std::is_same_v<U, hir::IntConst>) {
                                    } else if constexpr (std::is_same_v<U, hir::UnaryExpr>) {
                                        if (nd.operand) self(*nd.operand, self);
                                    } else if constexpr (std::is_same_v<U, hir::BinaryExpr>) {
                                        if (nd.lhs) self(*nd.lhs, self);
                                        if (nd.rhs) self(*nd.rhs, self);
                                    } else if constexpr (std::is_same_v<U, hir::SlicePropExpr> ||
                                                         std::is_same_v<U, hir::FieldAccessExpr>) {
                                        if (nd.base) self(*nd.base, self);
                                    } else {
                                        ok = false;
                                    }
                                },
                                x.node);
                        };
                        chk(*ex, chk);
                        return ok;
                    };
                    if (!isRectInvariant(inInitExpr) || !isRectInvariant(inBoundExpr)) return false;

                    // Check inner step == 1 and stepBeforeBody
                    int64_t inStep = 0;
                    bool inStepBefore = false;
                    hir::LocalId inPrimIV = inCnt;
                    if (const auto *ib = std::get_if<hir::BlockExpr>(&innerLoop->body->node)) {
                        for (size_t si = 0; si < ib->stmts.size(); ++si) {
                            if (const auto *b = std::get_if<hir::BindingStmt>(&ib->stmts[si].node)) {
                                if (b->init) {
                                    if (const auto *lr =
                                            std::get_if<hir::LocalRef>(&b->init->node)) {
                                        if (lr->local == inCnt) inPrimIV = b->local;
                                    }
                                }
                            } else if (const auto *es =
                                           std::get_if<hir::ExprStmt>(&ib->stmts[si].node)) {
                                if (es->expr) {
                                    if (const auto *asg =
                                            std::get_if<hir::AssignExpr>(&es->expr->node)) {
                                        if (asg->target) {
                                            if (const auto *lr = std::get_if<hir::LocalRef>(
                                                    &asg->target->node)) {
                                                if (lr->local == inCnt) {
                                                    if (si <= 1) inStepBefore = true;
                                                    if (asg->op == ast::AssignOp::AddAssign &&
                                                        asg->value) {
                                                        const SymbolicBound sb =
                                                            extractSymbolicBound(asg->value.get());
                                                        if (sb.kind == SymbolicBound::Kind::Const &&
                                                            sb.constant == 1) {
                                                            inStep = 1;
                                                        }
                                                    } else if (asg->op == ast::AssignOp::Assign &&
                                                               asg->value) {
                                                        const SymbolicBound sb =
                                                            extractSymbolicBound(asg->value.get());
                                                        if (sb.kind ==
                                                                SymbolicBound::Kind::LocalPlus &&
                                                            sb.local == inCnt && sb.offset == 1) {
                                                            inStep = 1;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (inStep != 1) return false;

                    // SOUNDNESS GATE: Verify `innerLoop` ITSELF is independently parallel-safe wrt `j`!
                    std::unordered_set<hir::LocalId> innerOuter = outerBeforeLoop;
                    innerOuter.insert(counterVar);
                    if (primaryIV != counterVar) innerOuter.insert(primaryIV);
                    std::unordered_set<hir::LocalId> extraInv = ivVars;
                    if (!selfAnalyze(*innerLoop, innerOuter, true, true, &extraInv, selfAnalyze)) {
                        return false;
                    }

                    // Ensure `inInitExpr` and `inBoundExpr` outer locals are also captured in `cert`!
                    auto addCapturedFrom = [&](const hir::Expr *ex) {
                        std::unordered_set<hir::LocalId> bLocs;
                        auto walkC = [&](const hir::Expr &x, auto &&self) -> void {
                            std::visit(
                                [&](const auto &nd) {
                                    using U = std::decay_t<decltype(nd)>;
                                    if constexpr (std::is_same_v<U, hir::LocalRef>) {
                                        if (outerBeforeLoop.count(nd.local) > 0 &&
                                            nd.local != counterVar && redSet.count(nd.local) == 0) {
                                            bLocs.insert(nd.local);
                                        }
                                    } else if constexpr (std::is_same_v<U, hir::UnaryExpr>) {
                                        if (nd.operand) self(*nd.operand, self);
                                    } else if constexpr (std::is_same_v<U, hir::BinaryExpr>) {
                                        if (nd.lhs) self(*nd.lhs, self);
                                        if (nd.rhs) self(*nd.rhs, self);
                                    } else if constexpr (std::is_same_v<U, hir::SlicePropExpr> ||
                                                         std::is_same_v<U, hir::FieldAccessExpr>) {
                                        if (nd.base) self(*nd.base, self);
                                    }
                                },
                                x.node);
                        };
                        if (ex) walkC(*ex, walkC);
                        for (hir::LocalId lid : bLocs) {
                            if (std::find(cert.capturedOuterLocals.begin(),
                                          cert.capturedOuterLocals.end(),
                                          lid) == cert.capturedOuterLocals.end()) {
                                cert.capturedOuterLocals.push_back(lid);
                            }
                        }
                    };
                    addCapturedFrom(inInitExpr);
                    addCapturedFrom(inBoundExpr);
                    std::sort(cert.capturedOuterLocals.begin(), cert.capturedOuterLocals.end());

                    cert.isCollapsed2D = true;
                    cert.collapsedInnerLoopId = innerLoop->id;
                    cert.innerCounterVar = inCnt;
                    cert.innerInductionVar = inPrimIV;
                    cert.innerCounterType = fn.locals[inCnt].type;
                    cert.innerIsInclusive = inIncl;
                    cert.innerIsDescending = false;
                    cert.innerCondCounterOnRhs = inOnRhs;
                    cert.innerStepBeforeBody = inStepBefore;
                    cert.innerStep = 1;
                    cert.innerInitExpr = inInitExpr;
                    cert.innerBoundExpr = inBoundExpr;
                    cert.innerLoopPtr = innerLoop;

                    // Update constTripCount to R * C if both are known constants!
                    const SymbolicBound isb = extractSymbolicBound(inInitExpr);
                    const SymbolicBound bsb = extractSymbolicBound(inBoundExpr);
                    if (cert.constTripCount.has_value() && isb.kind == SymbolicBound::Kind::Const &&
                        bsb.kind == SymbolicBound::Kind::Const) {
                        const int64_t rTrips = *cert.constTripCount;
                        int64_t cTrips = 0;
                        if (bsb.constant > isb.constant ||
                            (inIncl && bsb.constant == isb.constant)) {
                            cTrips = (bsb.constant - isb.constant) + (inIncl ? 1 : 0);
                        }
                        int64_t prod = 0;
                        if (!__builtin_mul_overflow(rTrips, cTrips, &prod)) {
                            cert.constTripCount = prod;
                        }
                    } else {
                        cert.constTripCount = std::nullopt;
                    }
                    return true;
                };
                (void)tryExtractTightInner2D();
            }

            // 6. Static cost estimation & SIMD-aware break-even threshold
            const hir::Expr *costRoot =
                (cert.isCollapsed2D && cert.innerLoopPtr && cert.innerLoopPtr->body)
                    ? cert.innerLoopPtr->body.get()
                    : loop.body.get();
            uint64_t iterCost =
                std::max<uint64_t>(1ULL, costRoot ? estimateExprCost(*costRoot, program, 0) : 1ULL);
            // Flat SIMD-friendly leaf loops (no nested loops, calls, zones, div/rem, or heavy math)
            // execute ~4 elements per vector cycle on native AVX2/NEON; scale down effective
            // cycles/iter so small memory-bound arrays (e.g. N=10,000) stay fast & sequential.
            if (costRoot && !cert.isIrregular && !cert.isCollapsed2D) {
                bool isFlatSimdLeaf = true;
                auto checkSimdLeaf = [&](const hir::Expr &e, auto &&self) -> void {
                    if (!isFlatSimdLeaf) return;
                    std::visit(
                        [&](const auto &n) {
                            using T = std::decay_t<decltype(n)>;
                            if constexpr (std::is_same_v<T, hir::LoopExpr> ||
                                          std::is_same_v<T, hir::CallExpr> ||
                                          std::is_same_v<T, hir::IndirectCallExpr> ||
                                          std::is_same_v<T, hir::ZoneExpr> ||
                                          std::is_same_v<T, hir::ZoneOpExpr>) {
                                isFlatSimdLeaf = false;
                            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                                if (n.op == ast::BinaryOp::Div || n.op == ast::BinaryOp::Rem) {
                                    isFlatSimdLeaf = false;
                                }
                                if (n.lhs) self(*n.lhs, self);
                                if (n.rhs) self(*n.rhs, self);
                            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                                if (n.kind == hir::IntrinsicKind::MathSqrt ||
                                    n.kind == hir::IntrinsicKind::MathSin ||
                                    n.kind == hir::IntrinsicKind::MathCos ||
                                    n.kind == hir::IntrinsicKind::MathExp ||
                                    n.kind == hir::IntrinsicKind::MathLog ||
                                    n.kind == hir::IntrinsicKind::MathLog10 ||
                                    n.kind == hir::IntrinsicKind::MathPow) {
                                    isFlatSimdLeaf = false;
                                }
                                for (const auto &a : n.args) {
                                    if (a) self(*a, self);
                                }
                            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                                for (const auto &st : n.stmts) {
                                    if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                        if (b->init) self(*b->init, self);
                                    } else if (const auto *es =
                                                   std::get_if<hir::ExprStmt>(&st.node)) {
                                        if (es->expr) self(*es->expr, self);
                                    }
                                }
                                if (n.tail) self(*n.tail, self);
                            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                                if (n.condition) self(*n.condition, self);
                                if (n.thenBranch) self(*n.thenBranch, self);
                                if (n.elseBranch) self(*n.elseBranch, self);
                            } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                                if (n.target) self(*n.target, self);
                                if (n.value) self(*n.value, self);
                            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                                if (n.base) self(*n.base, self);
                                if (n.index) self(*n.index, self);
                            } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                                 std::is_same_v<T, hir::DerefExpr>) {
                                if (n.operand) self(*n.operand, self);
                            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                                if (n.expr) self(*n.expr, self);
                            }
                        },
                        e.node);
                };
                checkSimdLeaf(*costRoot, checkSimdLeaf);
                if (isFlatSimdLeaf && iterCost <= 80ULL) {
                    iterCost = std::max<uint64_t>(4ULL, (iterCost + 3ULL) / 4ULL);
                }
            }
            cert.estimatedIterCost = iterCost;
            const bool userForcedPar = (loop.hints.parHint == hir::ParHintKind::Parallel);
            if (parMode == hir::ParMode::Force || userForcedPar) {
                cert.minTripsThreshold = 2ULL;
            } else {
                const uint64_t numerator = dispatchCycles * 5ULL / 2ULL;
                cert.minTripsThreshold =
                    std::max<uint64_t>(2ULL, (numerator + iterCost - 1ULL) / iterCost);
            }

            if (!cert.reductions.empty()) {
                cert.kind = hir::ParallelKind::Reduction;
                cert.witnessReason =
                    "Bernstein-proved map-reduce with exact associative monoid(s)";
            } else {
                cert.kind = hir::ParallelKind::Independent;
                cert.witnessReason =
                    "Bernstein-proved: W(i) ∩ W(j) = ∅ and W(i) ∩ R(j) = ∅ for all i != j";
            }
            if (cert.isDescending) {
                cert.witnessReason += " [descending]";
            }
            if (cert.step > 1) {
                cert.witnessReason += " [stride=" + std::to_string(cert.step) + "]";
            }
            if (cert.isCollapsed2D) {
                cert.witnessReason += " [collapsed 2D]";
            }
            if (cert.isIrregular) {
                cert.witnessReason += " [guided dynamic work-stealing]";
            }
            if (!cert.runtimeAliasChecks.empty()) {
                cert.witnessReason += " [runtime alias guard: " +
                                      std::to_string(cert.runtimeAliasChecks.size()) + " pair(s)]";
            }
            if (userForcedPar) {
                cert.witnessReason += " [hint: @parallel]";
            }

            if (fn.hints.criticalHint) {
                cert.kind = hir::ParallelKind::Sequential;
                cert.willParallelize = false;
                cert.witnessReason = "inside @critical function (forced exact sequential)";
                loop.parallelKind = cert.kind;
                loop.parCert = cert;
                fnSum.loops.push_back(cert);
                return false;
            }
            cert.isOutermostParallel = !alreadyInsideParallel;
            const bool canOutline = cert.isOutermostParallel && parMode != hir::ParMode::Off &&
                                    cert.step >= 1 && counterVar < fn.locals.size() &&
                                    tr.isConcreteInt(counterTy);

            if (canOutline) {
                if (parMode == hir::ParMode::Auto && !userForcedPar &&
                    cert.constTripCount.has_value() &&
                    *cert.constTripCount < static_cast<int64_t>(cert.minTripsThreshold)) {
                    cert.willParallelize = false;
                    cert.witnessReason += " [cost model: const trips " +
                                          std::to_string(*cert.constTripCount) +
                                          " < break-even " +
                                          std::to_string(cert.minTripsThreshold) +
                                          " -> kept sequential]";
                } else {
                    cert.willParallelize = true;
                    cert.parSiteId = nextParSiteId++;
                    if (cert.isCollapsed2D) {
                        collapsedInnerLoops.insert(cert.collapsedInnerLoopId);
                    }
                }
            }

            loop.parallelKind = cert.kind;
            loop.parCert = cert;
            fnSum.loops.push_back(cert);
            // Propagate `insidePar = true` ONLY when this loop actually outlines -> lets inner
            // heavy loops parallelize automatically when an outer loop is tiny/kept sequential!
            return cert.willParallelize;
        };

        auto invalidateCopiedFresh = [&](const hir::Expr &initExpr, auto &&self) -> void {
            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        freshAllocLocals.erase(n.local);
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        if (n.base) self(*n.base, self);
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (n.operand) self(*n.operand, self);
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.thenBranch) self(*n.thenBranch, self);
                        if (n.elseBranch) self(*n.elseBranch, self);
                    }
                },
                initExpr.node);
        };

        // Traverse function HIR to discover all LoopExprs with enclosing outer locals & const bounds
        auto walkLoops = [&](hir::Expr &e, bool insidePar, auto &&self) -> void {
            std::visit(
                [&](auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        if (n.isCritical) {
                            // Loops inside `@critical:` blocks must never be auto-parallelized.
                            return;
                        }
                        std::vector<hir::LocalId> added;
                        for (auto &st : n.stmts) {
                            if (auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                                if (b->init) {
                                    self(*b->init, insidePar, self);
                                    if (b->local < fn.locals.size() && !fn.locals[b->local].isMutable) {
                                        outerImmDefs[b->local] = b->init.get();
                                    }
                                    const SymbolicBound sb = extractSymbolicBound(b->init.get());
                                    if (sb.kind == SymbolicBound::Kind::Const) {
                                        constLocalVal[b->local] = sb.constant;
                                    } else {
                                        constLocalVal.erase(b->local);
                                    }
                                    const hir::Expr *initCore = b->init.get();
                                    while (const auto *ce =
                                               initCore ? std::get_if<hir::CastExpr>(&initCore->node)
                                                        : nullptr) {
                                        initCore = ce->expr.get();
                                    }
                                    if (const auto *zo =
                                            initCore ? std::get_if<hir::ZoneOpExpr>(&initCore->node)
                                                     : nullptr) {
                                        if (zo->kind == hir::ZoneOpKind::AllocZeroed ||
                                            zo->kind == hir::ZoneOpKind::Fill ||
                                            zo->kind == hir::ZoneOpKind::CopySlice ||
                                            zo->kind == hir::ZoneOpKind::New) {
                                            freshAllocLocals.insert(b->local);
                                        }
                                    } else if (const auto *cl =
                                                   initCore ? std::get_if<hir::CallExpr>(
                                                                  &initCore->node)
                                                            : nullptr) {
                                        if (cl->callee < program.functions.size()) {
                                            const std::string &cn = program.functions[cl->callee].name;
                                            if (cn == "malloc" || cn == "calloc" ||
                                                cn == "aligned_alloc" || cn == "alloc_zeroed" ||
                                                cn == "alloc_array" || cn == "alloc_bytes" ||
                                                cn.ends_with(".alloc_zeroed") ||
                                                cn.ends_with(".alloc_array")) {
                                                freshAllocLocals.insert(b->local);
                                            }
                                        }
                                    } else if (const auto *intr =
                                                   initCore ? std::get_if<hir::IntrinsicExpr>(
                                                                  &initCore->node)
                                                            : nullptr) {
                                        if ((intr->kind == hir::IntrinsicKind::SliceFromRaw ||
                                             intr->kind == hir::IntrinsicKind::StrFromRaw) &&
                                            !intr->args.empty() && intr->args[0]) {
                                            const hir::Expr *arg0 = intr->args[0].get();
                                            while (const auto *ace =
                                                       arg0 ? std::get_if<hir::CastExpr>(&arg0->node)
                                                            : nullptr) {
                                                arg0 = ace->expr.get();
                                            }
                                            if (const auto *plr =
                                                    arg0 ? std::get_if<hir::LocalRef>(&arg0->node)
                                                         : nullptr) {
                                                rawSliceOrigin[b->local] = plr->local;
                                                if (freshAllocLocals.count(plr->local) > 0) {
                                                    freshAllocLocals.insert(b->local);
                                                }
                                            }
                                        }
                                    } else if (const auto *sl =
                                                   initCore ? std::get_if<hir::SliceExpr>(
                                                                  &initCore->node)
                                                            : nullptr) {
                                        invalidateCopiedFresh(*b->init, invalidateCopiedFresh);
                                        if (sl->base) {
                                            if (const auto *bLr =
                                                    std::get_if<hir::LocalRef>(&sl->base->node)) {
                                                PreLoopSlice pls;
                                                pls.baseLocal = bLr->local;
                                                pls.lo = sl->start
                                                             ? extractSymbolicBound(sl->start.get())
                                                             : SymbolicBound::makeConst(0);
                                                bool endIsBaseLen = false;
                                                if (sl->end) {
                                                    if (const auto *sp =
                                                            std::get_if<hir::SlicePropExpr>(
                                                                &sl->end->node)) {
                                                        if (!sp->isPtr && sp->base) {
                                                            if (const auto *spLr =
                                                                    std::get_if<hir::LocalRef>(
                                                                        &sp->base->node)) {
                                                                if (spLr->local == bLr->local) {
                                                                    endIsBaseLen = true;
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                pls.hi = (!sl->end || endIsBaseLen)
                                                             ? SymbolicBound::makeEnd()
                                                             : extractSymbolicBound(sl->end.get());
                                                if (sl->inclusive &&
                                                    pls.hi.kind == SymbolicBound::Kind::Const) {
                                                    pls.hi.constant += 1;
                                                } else if (sl->inclusive &&
                                                           pls.hi.kind ==
                                                               SymbolicBound::Kind::LocalPlus) {
                                                    pls.hi.offset += 1;
                                                }
                                                preLoopSlices[b->local] = pls;
                                            }
                                        }
                                    } else if (isPointerOrSliceType(tr, fn.locals[b->local].type)) {
                                        // Track direct pre-loop container aliases (`_for_src := xs`,
                                        // `_for_src := &mut xs`, `_for_src := &mut arr`) for `for` loops!
                                        if (const auto *srcLr =
                                                initCore ? std::get_if<hir::LocalRef>(&initCore->node)
                                                         : nullptr) {
                                            preLoopAliasOrigin[b->local] = srcLr->local;
                                        } else if (const auto *srcAo =
                                                       initCore ? std::get_if<hir::AddrOfExpr>(
                                                                      &initCore->node)
                                                                : nullptr) {
                                            if (srcAo->operand) {
                                                if (const auto *aoLr = std::get_if<hir::LocalRef>(
                                                        &srcAo->operand->node)) {
                                                    preLoopAliasOrigin[b->local] = aoLr->local;
                                                }
                                            }
                                        }
                                        invalidateCopiedFresh(*b->init, invalidateCopiedFresh);
                                    }
                                }
                                if (outerLocals.insert(b->local).second) {
                                    added.push_back(b->local);
                                }
                            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                if (es->expr) self(*es->expr, insidePar, self);
                            } else if (auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                                if (df->action) self(*df->action, insidePar, self);
                            }
                        }
                        if (n.tail) self(*n.tail, insidePar, self);
                        for (hir::LocalId lid : added) {
                            outerLocals.erase(lid);
                            constLocalVal.erase(lid);
                            outerImmDefs.erase(lid);
                            freshAllocLocals.erase(lid);
                            preLoopSlices.erase(lid);
                            rawSliceOrigin.erase(lid);
                            preLoopAliasOrigin.erase(lid);
                        }
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (n.target) {
                            if (const auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
                                constLocalVal.erase(lr->local);
                                freshAllocLocals.erase(lr->local);
                                preLoopSlices.erase(lr->local);
                                rawSliceOrigin.erase(lr->local);
                                preLoopAliasOrigin.erase(lr->local);
                            }
                        }
                        if (n.value) {
                            invalidateCopiedFresh(*n.value, invalidateCopiedFresh);
                            self(*n.value, insidePar, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        if (collapsedInnerLoops.count(n.id) > 0) {
                            // Already fused into enclosing 2D collapsed parallel loop!
                            return;
                        }
                        const bool willPar =
                            analyzeLoop(n, outerLocals, insidePar, false, nullptr, analyzeLoop);
                        if (n.parCert.has_value()) {
                            constLocalVal.erase(n.parCert->counterVar);
                            for (const auto &r : n.parCert->reductions) {
                                constLocalVal.erase(r.local);
                            }
                        }
                        if (n.body) self(*n.body, insidePar || willPar, self);
                        constLocalVal.clear();
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        if (n.condition) self(*n.condition, insidePar, self);
                        const auto savedConst = constLocalVal;
                        if (n.thenBranch) self(*n.thenBranch, insidePar, self);
                        constLocalVal = savedConst;
                        if (n.elseBranch) self(*n.elseBranch, insidePar, self);
                        constLocalVal.clear();
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (auto &arm : n.arms) {
                            if (arm.condition) self(*arm.condition, insidePar, self);
                            if (arm.body) self(*arm.body, insidePar, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        if (n.subject) self(*n.subject, insidePar, self);
                        for (auto &arm : n.arms) {
                            std::vector<hir::LocalId> armAdded;
                            if (arm.tupleBindLocal.has_value() &&
                                outerLocals.insert(*arm.tupleBindLocal).second) {
                                armAdded.push_back(*arm.tupleBindLocal);
                            }
                            for (const auto &[_, lid] : arm.recordFieldBinds) {
                                if (outerLocals.insert(lid).second) {
                                    armAdded.push_back(lid);
                                }
                            }
                            if (arm.body) self(*arm.body, insidePar, self);
                            for (hir::LocalId lid : armAdded) {
                                outerLocals.erase(lid);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        const bool insertedZone = outerLocals.insert(n.handleLocal).second;
                        if (n.body) self(*n.body, insidePar, self);
                        if (insertedZone) outerLocals.erase(n.handleLocal);
                    }
                },
                e.node);
        };

        walkLoops(*fn.body, false, walkLoops);
    }
}

} // namespace

void MemoryAnalyzer::analyze(hir::Program &program, hir::ParMode parMode,
                             const MemoryAnalysisOptions &options, const SourceManager *sources) {
    if (options.mode == MemoryVerifyMode::Z3) {
        Z3MemoryVerifier z3Verifier(diags_);
        const bool ok = z3Verifier.verify(program, sources, parMode, options.z3);
        if (!program.z3Report.szsmFallbackFnIds.empty()) {
            // Surgical per-function fallback to SZSM static memory analysis ONLY for functions
            // flagged by `--z3-fallback-szsm`, preserving Z3 summaries and drop-elisions for all
            // Z3-verified functions!
            std::unordered_set<hir::FnId> fbSet(program.z3Report.szsmFallbackFnIds.begin(),
                                                program.z3Report.szsmFallbackFnIds.end());
            const auto savedSummaries = program.fnMemorySummaries;
            std::vector<std::vector<hir::DropElision>> savedDrops(program.functions.size());
            for (size_t i = 0; i < program.functions.size(); ++i) {
                savedDrops[i].reserve(program.functions[i].locals.size());
                for (const auto &ld : program.functions[i].locals) {
                    savedDrops[i].push_back(ld.dropElision);
                }
            }

            DiagnosticEngine szsmDiags;
            runEffectAndCaptureInference(program);
            runEscapeProver(program, szsmDiags);
            runSeparationAndBorrowProver(program, szsmDiags);
            runPathSensitiveSafetyProver(program, szsmDiags);
            runStaticDropFlagElision(program);

            auto spanInFallbackFn = [&](Span sp) -> bool {
                if (!sp.isValid()) return false;
                for (hir::FnId fid : fbSet) {
                    if (fid >= program.functions.size()) continue;
                    const auto &fn = program.functions[fid];
                    const Span fs = fn.span;
                    const Span bs = fn.body ? fn.body->span : Span{};
                    if (fs.isValid() && sp.fileId == fs.fileId && sp.begin >= fs.begin &&
                        sp.end <= fs.end) {
                        return true;
                    }
                    if (bs.isValid() && sp.fileId == bs.fileId && sp.begin >= bs.begin &&
                        sp.end <= bs.end) {
                        return true;
                    }
                }
                return false;
            };
            for (const auto &d : szsmDiags.diagnostics()) {
                if (spanInFallbackFn(d.span)) {
                    diags_.report(d.severity, d.code, d.message, d.span, d.notes, d.helps);
                }
            }
            // Restore Z3 summaries and drop-elisions for all non-fallback functions.
            for (size_t i = 0; i < program.functions.size(); ++i) {
                if (fbSet.count(static_cast<hir::FnId>(i)) != 0) continue;
                if (i < savedSummaries.size() && i < program.fnMemorySummaries.size()) {
                    program.fnMemorySummaries[i] = savedSummaries[i];
                }
                for (size_t j = 0; j < program.functions[i].locals.size() &&
                                   j < savedDrops[i].size();
                     ++j) {
                    program.functions[i].locals[j].dropElision = savedDrops[i][j];
                }
            }
        }
        if (ok && !diags_.hasErrors() && parMode != hir::ParMode::Off) {
            runLoopParallelismProver(program, parMode);
        }
        return;
    }

    // 1. Interprocedural fixed-point memory effect, capture, and return-origin inference.
    runEffectAndCaptureInference(program);

    // 2. Lexical Region (zone) & Stack-Escape Prover (E4001).
    runEscapeProver(program, diags_);

    // 3. Three-Valued Place Separation & Non-Lexical Live-Borrow Prover (E4004).
    runSeparationAndBorrowProver(program, diags_);

    // 3.5. Path-Sensitive Nullability, Heap-Lifetime, CImport & Bounds Prover (E4007-E4010).
    runPathSensitiveSafetyProver(program, diags_);

    // 4. Static Drop-Flag Elision (AlwaysLive / AlwaysMoved / Dynamic).
    runStaticDropFlagElision(program);

    // 5. Bernstein Loop Parallelism, Strict Monoid Reductions, Cost Model & Autotune.
    runLoopParallelismProver(program, parMode);
}

void dumpMemoryReport(const hir::Program &program, std::ostream &os) {
    if (program.z3Report.active) {
        dumpZ3MemoryReport(program, os);
        return;
    }
    os << "=== Stag Memory & Parallelism Proof Certificates (SZSM v" << STAG_VERSION_STRING
       << ") ===\n";
    for (size_t i = 0; i < program.functions.size(); ++i) {
        const auto &fn = program.functions[i];
        if (fn.isExtern || !fn.hasBody) continue;
        if (i >= program.fnMemorySummaries.size()) continue;
        const auto &sum = program.fnMemorySummaries[i];

        os << "func " << fn.name << ":\n";
        os << "  effect: " << effectKindName(sum.effect);
        if (!sum.canTrap) os << " [nothrow/no-trap]";
        if (sum.zoneCount > 0) {
            os << " [zones=" << sum.zoneCount
               << (sum.usesZoneOnly ? ", zone-local]" : "]");
        }
        os << "\n";

        for (size_t p = 0; p < sum.params.size(); ++p) {
            const auto &pm = sum.params[p];
            if (!pm.isPointerOrSlice) continue;
            std::string pName = "arg" + std::to_string(p);
            for (const auto &loc : fn.locals) {
                if (loc.isParam && loc.paramIndex == p) {
                    pName = loc.name;
                    break;
                }
            }
            os << "  param " << pName << " (" << program.types.format(fn.paramTypes[p]) << "):";
            if (pm.noAliasProven) os << " noalias";
            if (pm.reads && !pm.writes) os << " readonly";
            else if (!pm.reads && pm.writes) os << " writeonly";
            else if (pm.reads && pm.writes) os << " readwrite";
            else os << " unused";
            if (!pm.captured && !pm.returned) os << " nocapture";
            if (pm.returned) os << " returned";
            os << "\n";
        }

        for (const auto &loc : fn.locals) {
            if (!program.needsDrop(loc.type)) continue;
            os << "  drop " << loc.name << ": " << dropElisionName(loc.dropElision) << "\n";
        }

        for (const auto &lc : sum.loops) {
            os << "  loop #" << lc.loopId;
            if (!lc.inductionVarName.empty()) {
                os << " (iv=" << lc.inductionVarName << ")";
            }
            os << ": [" << parallelKindName(lc.kind);
            if (!lc.reductions.empty()) {
                os << ": ";
                for (size_t r = 0; r < lc.reductions.size(); ++r) {
                    if (r > 0) os << ", ";
                    os << lc.reductions[r].localName << " "
                       << reductionOpName(lc.reductions[r].op);
                }
            }
            os << "]";
            if (!lc.witnessReason.empty()) {
                os << " — " << lc.witnessReason;
            }
            os << "\n";
        }
    }
}

void dumpParallelReport(const hir::Program &program, std::ostream &os) {
    os << "=== Stag Auto-Parallelization Report (v" << STAG_VERSION_STRING << ", mode="
       << parModeName(program.activeParMode);
    if (program.calibratedDispatchNs > 0) {
        os << ", host_wake=" << program.calibratedDispatchNs << "ns";
    }
    os << ") ===\n";

    uint32_t totalLoops = 0;
    uint32_t provedSafe = 0;
    uint32_t parallelized = 0;

    for (size_t i = 0; i < program.functions.size(); ++i) {
        const auto &fn = program.functions[i];
        if (fn.isExtern || !fn.hasBody || i >= program.fnMemorySummaries.size()) continue;
        const auto &sum = program.fnMemorySummaries[i];
        if (sum.loops.empty()) continue;

        os << "func " << fn.name << ":\n";
        for (const auto &lc : sum.loops) {
            ++totalLoops;
            const bool isSafe = (lc.kind == hir::ParallelKind::Independent ||
                                 lc.kind == hir::ParallelKind::Reduction);
            if (isSafe) ++provedSafe;
            if (lc.willParallelize) ++parallelized;

            os << "  loop #" << lc.loopId;
            if (!lc.inductionVarName.empty()) os << " (iv=" << lc.inductionVarName << ")";
            os << ": ";
            if (lc.willParallelize) {
                os << "[PARALLELIZED site #" << lc.parSiteId << " | "
                   << parallelKindName(lc.kind);
            } else {
                os << "[SEQUENTIAL | " << parallelKindName(lc.kind);
            }
            if (!lc.reductions.empty()) {
                os << " (";
                for (size_t r = 0; r < lc.reductions.size(); ++r) {
                    if (r > 0) os << ", ";
                    os << lc.reductions[r].localName << " "
                       << reductionOpName(lc.reductions[r].op);
                }
                os << ")";
            }
            os << "]";
            if (isSafe) {
                os << " cost~" << lc.estimatedIterCost << "cyc/iter, min_trips="
                   << lc.minTripsThreshold;
                if (lc.isDescending) {
                    os << ", dir=desc";
                }
                if (lc.step > 1) {
                    os << ", step=" << lc.step;
                }
                if (lc.isCollapsed2D) {
                    os << ", collapsed=2D";
                }
                if (lc.isIrregular) {
                    os << ", sched=guided";
                }
                if (!lc.runtimeAliasChecks.empty()) {
                    os << ", alias_guard=" << lc.runtimeAliasChecks.size();
                }
                if (lc.constTripCount.has_value()) {
                    os << ", const_trips=" << *lc.constTripCount;
                }
            }
            if (!lc.witnessReason.empty()) {
                os << "\n    proof: " << lc.witnessReason;
            }
            os << "\n";
        }
    }
    os << "Summary: " << totalLoops << " loop(s) analyzed, " << provedSafe
       << " mathematically proved parallel-safe, " << parallelized
       << " scheduled for parallel execution.\n";
}

} // namespace stag
