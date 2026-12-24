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

#include "stag/Sema.hpp"

#include "stag/Backend.hpp"
#include "stag/CAbi.hpp"
#include "stag/ConstEval.hpp"

#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/InlineAsm.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/Support/Error.h>

#include <algorithm>
#include <cmath>
#include <limits>
#include <unordered_set>
#include <utility>

namespace stag {

namespace {

const std::vector<std::string> &allKnownHintNames() {
    static const std::vector<std::string> kHints = {
        "inline", "noinline", "hot", "cold", "pure",
        "likely", "unlikely",
        "vectorize", "novectorize", "unroll", "nounroll", "parallel", "noparallel",
        "trusted", "critical", "requires", "ensures", "invariant", "decreases",
    };
    return kHints;
}

void reportUnknownHint(DiagnosticEngine &diags, const ast::HintAttr &h) {
    std::vector<std::string> helps;
    if (auto closest = findClosestMatch(h.name, allKnownHintNames())) {
        helps.push_back("did you mean '@" + *closest + "'?");
    }
    diags.error("E6001", "unknown optimization hint '@" + h.name + "'", h.span, {},
                std::move(helps));
}

hir::FnHints lowerFnHints(const std::vector<ast::HintAttr> &attrs, DiagnosticEngine &diags) {
    hir::FnHints out;
    for (const auto &h : attrs) {
        if (h.name == "inline" || h.name == "noinline") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "hint '@" + h.name + "' does not take an integer argument",
                            h.span);
                continue;
            }
            const hir::InlineHintKind k =
                (h.name == "inline") ? hir::InlineHintKind::Inline : hir::InlineHintKind::NoInline;
            if (out.inlineHint != hir::InlineHintKind::None && out.inlineHint != k) {
                diags.warning("W6008",
                              "conflicting optimization hints '@inline' and '@noinline' on the "
                              "same function (applying '@" +
                                  h.name + "')",
                              h.span);
            }
            out.inlineHint = k;
            out.inlineSource = hir::HintSource::Manual;
            out.inlineSpan = h.span;
        } else if (h.name == "hot" || h.name == "cold") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "hint '@" + h.name + "' does not take an integer argument",
                            h.span);
                continue;
            }
            const hir::TempHintKind k =
                (h.name == "hot") ? hir::TempHintKind::Hot : hir::TempHintKind::Cold;
            if (out.tempHint != hir::TempHintKind::None && out.tempHint != k) {
                diags.warning("W6008",
                              "conflicting optimization hints '@hot' and '@cold' on the same "
                              "function (applying '@" +
                                  h.name + "')",
                              h.span);
            }
            out.tempHint = k;
            out.tempSource = hir::HintSource::Manual;
            out.tempSpan = h.span;
        } else if (h.name == "pure") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "hint '@pure' does not take an integer argument", h.span);
                continue;
            }
            out.pureHint = true;
            out.pureSource = hir::HintSource::Manual;
            out.pureSpan = h.span;
        } else if (h.name == "trusted") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "attribute '@trusted' does not take an integer argument", h.span);
                continue;
            }
            out.trustedHint = true;
            out.trustedSpan = h.span;
        } else if (h.name == "critical") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "attribute '@critical' does not take an integer argument", h.span);
                continue;
            }
            out.criticalHint = true;
            out.criticalSpan = h.span;
        } else if (h.name == "requires" || h.name == "ensures") {
            // Lowered in checkFnContracts once parameter locals and function symbols are in scope.
        } else if (h.name == "likely" || h.name == "unlikely" || h.name == "vectorize" ||
                   h.name == "novectorize" || h.name == "unroll" || h.name == "nounroll" ||
                   h.name == "parallel" || h.name == "noparallel" || h.name == "invariant" ||
                   h.name == "decreases") {
            diags.error("E6002",
                        "attribute '@" + h.name + "' is not valid on a function",
                        h.span);
        } else {
            reportUnknownHint(diags, h);
        }
    }
    if (out.criticalHint) {
        if (out.inlineSource == hir::HintSource::Manual ||
            out.tempSource == hir::HintSource::Manual ||
            out.pureSource == hir::HintSource::Manual) {
            diags.warning("W6008",
                          "'@critical' disables optimization hints on this function",
                          out.criticalSpan);
        }
        out.inlineHint = hir::InlineHintKind::NoInline;
        out.inlineSource = hir::HintSource::Manual;
        out.tempHint = hir::TempHintKind::None;
        out.tempSource = hir::HintSource::None;
        out.pureHint = false;
        out.pureSource = hir::HintSource::None;
    }
    return out;
}

hir::BranchHints lowerBranchHints(const std::vector<ast::HintAttr> &attrs,
                                  DiagnosticEngine &diags) {
    hir::BranchHints out;
    for (const auto &h : attrs) {
        if (h.name == "likely" || h.name == "unlikely") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "hint '@" + h.name + "' does not take an integer argument",
                            h.span);
                continue;
            }
            const hir::BranchHintKind k = (h.name == "likely") ? hir::BranchHintKind::Likely
                                                               : hir::BranchHintKind::Unlikely;
            if (out.kind != hir::BranchHintKind::None && out.kind != k) {
                diags.warning("W6008",
                              "conflicting optimization hints '@likely' and '@unlikely' on the "
                              "same branch (applying '@" +
                                  h.name + "')",
                              h.span);
            }
            out.kind = k;
            out.source = hir::HintSource::Manual;
            out.span = h.span;
        } else if (h.name == "inline" || h.name == "noinline" || h.name == "hot" ||
                   h.name == "cold" || h.name == "pure" || h.name == "vectorize" ||
                   h.name == "novectorize" || h.name == "unroll" || h.name == "nounroll" ||
                   h.name == "parallel" || h.name == "noparallel") {
            diags.error("E6002",
                        "optimization hint '@" + h.name + "' is not valid on an 'if' branch",
                        h.span);
        } else {
            reportUnknownHint(diags, h);
        }
    }
    return out;
}

hir::LoopHints lowerLoopHints(const std::vector<ast::HintAttr> &attrs, DiagnosticEngine &diags) {
    hir::LoopHints out;
    for (const auto &h : attrs) {
        if (h.name == "vectorize" || h.name == "novectorize") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "hint '@" + h.name + "' does not take an integer argument",
                            h.span);
                continue;
            }
            const hir::VecHintKind k = (h.name == "vectorize") ? hir::VecHintKind::Vectorize
                                                               : hir::VecHintKind::NoVectorize;
            if (out.vecHint != hir::VecHintKind::None && out.vecHint != k) {
                diags.warning("W6008",
                              "conflicting optimization hints '@vectorize' and '@novectorize' on "
                              "the same loop (applying '@" +
                                  h.name + "')",
                              h.span);
            }
            out.vecHint = k;
            out.vecSource = hir::HintSource::Manual;
            out.vecSpan = h.span;
        } else if (h.name == "unroll" || h.name == "nounroll") {
            if (h.name == "nounroll" && h.intArg.has_value()) {
                diags.error("E6003", "hint '@nounroll' does not take an integer argument", h.span);
                continue;
            }
            const hir::UnrollHintKind k =
                (h.name == "nounroll")
                    ? hir::UnrollHintKind::Disable
                    : (h.intArg.has_value() ? hir::UnrollHintKind::Count
                                            : hir::UnrollHintKind::Full);
            if (out.unrollHint != hir::UnrollHintKind::None &&
                ((out.unrollHint == hir::UnrollHintKind::Disable) !=
                 (k == hir::UnrollHintKind::Disable))) {
                diags.warning("W6008",
                              "conflicting optimization hints '@unroll' and '@nounroll' on the "
                              "same loop (applying '@" +
                                  h.name + "')",
                              h.span);
            }
            out.unrollHint = k;
            out.unrollCount = h.intArg.value_or(0);
            out.unrollSource = hir::HintSource::Manual;
            out.unrollSpan = h.span;
        } else if (h.name == "parallel" || h.name == "noparallel") {
            if (h.intArg.has_value()) {
                diags.error("E6003", "hint '@" + h.name + "' does not take an integer argument",
                            h.span);
                continue;
            }
            const hir::ParHintKind k = (h.name == "parallel") ? hir::ParHintKind::Parallel
                                                              : hir::ParHintKind::NoParallel;
            if (out.parHint != hir::ParHintKind::None && out.parHint != k) {
                diags.warning("W6008",
                              "conflicting optimization hints '@parallel' and '@noparallel' on "
                              "the same loop (applying '@" +
                                  h.name + "')",
                              h.span);
            }
            out.parHint = k;
            out.parSource = hir::HintSource::Manual;
            out.parSpan = h.span;
        } else if (h.name == "invariant" || h.name == "decreases") {
            // Lowered in checkLoopContracts with active local scope.
        } else if (h.name == "inline" || h.name == "noinline" || h.name == "hot" ||
                   h.name == "cold" || h.name == "pure" || h.name == "likely" ||
                   h.name == "unlikely" || h.name == "requires" || h.name == "ensures" ||
                   h.name == "trusted" || h.name == "critical") {
            diags.error("E6002", "attribute '@" + h.name + "' is not valid on a loop",
                        h.span);
        } else {
            reportUnknownHint(diags, h);
        }
    }
    return out;
}

// Converts a double to IEEE-754 single precision without triggering C++ float-cast-overflow UB.
double doubleToF32NoUb(double v) noexcept {
    if (std::isnan(v) || std::isinf(v)) {
        return v;
    }
    const double fmax = static_cast<double>(std::numeric_limits<float>::max());
    if (v > fmax) {
        return std::numeric_limits<double>::infinity();
    }
    if (v < -fmax) {
        return -std::numeric_limits<double>::infinity();
    }
    return static_cast<double>(static_cast<float>(v));
}

bool fitsF32FiniteRange(double v) noexcept {
    if (!std::isfinite(v)) return true;
    return std::fabs(v) <= static_cast<double>(std::numeric_limits<float>::max());
}

std::optional<TypeId> suffixToType(LiteralSuffix suffix) noexcept {
    switch (suffix) {
    case LiteralSuffix::None: return std::nullopt;
    case LiteralSuffix::I8: return TypeRegistry::kI8;
    case LiteralSuffix::I16: return TypeRegistry::kI16;
    case LiteralSuffix::I32: return TypeRegistry::kI32;
    case LiteralSuffix::I64: return TypeRegistry::kI64;
    case LiteralSuffix::U8: return TypeRegistry::kU8;
    case LiteralSuffix::U16: return TypeRegistry::kU16;
    case LiteralSuffix::U32: return TypeRegistry::kU32;
    case LiteralSuffix::U64: return TypeRegistry::kU64;
    case LiteralSuffix::F32: return TypeRegistry::kF32;
    case LiteralSuffix::F64: return TypeRegistry::kF64;
    }
    return std::nullopt;
}

std::optional<TypeId> lookupPrimitiveType(std::string_view name) noexcept {
    if (name == "i8") return TypeRegistry::kI8;
    if (name == "i16") return TypeRegistry::kI16;
    if (name == "i32") return TypeRegistry::kI32;
    if (name == "i64") return TypeRegistry::kI64;
    if (name == "u8") return TypeRegistry::kU8;
    if (name == "u16") return TypeRegistry::kU16;
    if (name == "u32") return TypeRegistry::kU32;
    if (name == "u64") return TypeRegistry::kU64;
    if (name == "f32") return TypeRegistry::kF32;
    if (name == "f64") return TypeRegistry::kF64;
    if (name == "bool") return TypeRegistry::kBool;
    if (name == "unit") return TypeRegistry::kUnit;
    if (name == "never") return TypeRegistry::kNever;
    if (name == "str") return TypeRegistry::kStr;
    if (name == "zone") return TypeRegistry::kZone;
    return std::nullopt;
}

std::optional<ast::BinaryOp> compoundAssignToBinaryOp(ast::AssignOp op) noexcept {
    switch (op) {
    case ast::AssignOp::Assign: return std::nullopt;
    case ast::AssignOp::AddAssign: return ast::BinaryOp::Add;
    case ast::AssignOp::SubAssign: return ast::BinaryOp::Sub;
    case ast::AssignOp::MulAssign: return ast::BinaryOp::Mul;
    case ast::AssignOp::DivAssign: return ast::BinaryOp::Div;
    case ast::AssignOp::RemAssign: return ast::BinaryOp::Rem;
    case ast::AssignOp::BitAndAssign: return ast::BinaryOp::BitAnd;
    case ast::AssignOp::BitOrAssign: return ast::BinaryOp::BitOr;
    case ast::AssignOp::BitXorAssign: return ast::BinaryOp::BitXor;
    case ast::AssignOp::ShlAssign: return ast::BinaryOp::Shl;
    case ast::AssignOp::ShrAssign: return ast::BinaryOp::Shr;
    }
    return std::nullopt;
}

uint64_t encodeSignedMagnitude(uint64_t magnitude, bool isNegative) noexcept {
    if (!isNegative) {
        return magnitude;
    }
    return ~magnitude + 1ULL;
}

uint64_t normalizeIntBits(uint64_t bits, uint32_t width, bool isSigned) noexcept {
    const uint64_t mask = (width >= 64) ? ~0ULL : ((1ULL << width) - 1ULL);
    bits &= mask;
    if (isSigned && width < 64 && (bits & (1ULL << (width - 1)))) {
        bits |= ~mask;
    }
    return bits;
}

hir::ExprPtr makeErrorExpr(Span span) {
    return std::make_unique<hir::Expr>(hir::Expr{hir::UnitConst{}, TypeRegistry::kError, span});
}

bool isValidAsmScalarType(const TypeRegistry &tr, TypeId ty, bool allowVectors) noexcept {
    if (tr.isConcreteInt(ty) || tr.isConcreteFloat(ty) || tr.isPointer(ty) || tr.isFnPtr(ty)) {
        return true;
    }
    return allowVectors && tr.isVector(ty);
}

llvm::Type *semaTypeToLlvmType(const TypeRegistry &tr, TypeId ty, llvm::LLVMContext &ctx) {
    switch (tr.kindOf(ty)) {
    case TypeKind::Bool: return llvm::Type::getInt1Ty(ctx);
    case TypeKind::I8:
    case TypeKind::U8: return llvm::Type::getInt8Ty(ctx);
    case TypeKind::I16:
    case TypeKind::U16: return llvm::Type::getInt16Ty(ctx);
    case TypeKind::I32:
    case TypeKind::U32: return llvm::Type::getInt32Ty(ctx);
    case TypeKind::I64:
    case TypeKind::U64: return llvm::Type::getInt64Ty(ctx);
    case TypeKind::F32: return llvm::Type::getFloatTy(ctx);
    case TypeKind::F64: return llvm::Type::getDoubleTy(ctx);
    case TypeKind::Pointer:
    case TypeKind::FnPtr: return llvm::PointerType::getUnqual(ctx);
    case TypeKind::Vector: {
        const auto &vi = tr.get(ty).vecInfo;
        return llvm::FixedVectorType::get(semaTypeToLlvmType(tr, vi.element, ctx), vi.lanes);
    }
    default: return llvm::Type::getVoidTy(ctx);
    }
}

bool hasForbiddenConstraintChars(std::string_view s) noexcept {
    for (char c : s) {
        if (c == '\0' || c == ',' || c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            return true;
        }
    }
    return false;
}

bool isValidClobberName(std::string_view s) noexcept {
    if (s.empty()) return false;
    for (char c : s) {
        const bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                        (c >= '0' && c <= '9') || c == '_' || c == '.' || c == '-';
        if (!ok) return false;
    }
    return true;
}

} // namespace

void SemanticAnalyzer::initTargetDataLayout(const std::string &targetTriple) {
    llvm::Triple triple;
    std::string dlStr;
    DiagnosticEngine ignoreDiags;
    if (resolveTargetLayout(targetTriple, triple, dlStr, ignoreDiags)) {
        targetTriple_ = triple;
        dataLayout_ = std::make_unique<llvm::DataLayout>(dlStr);
    } else {
        targetTriple_ = llvm::Triple(targetTriple);
        dataLayout_ = std::make_unique<llvm::DataLayout>("");
    }
}

bool SemanticAnalyzer::requireLowLevel(Span span, const char *featureName) {
    if (allowUnsafeLowLevel_) return true;
    diags_.error("E7001",
                 std::string("low-level feature '") + featureName +
                     "' requires explicit opt-in flag '--unsafe'",
                 span, {},
                 {"pass '--unsafe' to acknowledge responsibility for low-level "
                  "memory and execution invariants"});
    return false;
}

SemanticAnalyzer::SavedSemaState SemanticAnalyzer::saveSemaState() {
    SavedSemaState s;
    s.modId = currentModId_;
    s.currentFnId = currentFnId_;
    s.syntheticFn = syntheticFn_;
    s.localUsage = std::move(localUsage_);
    s.localInCritical = std::move(localInCritical_);
    s.localMovedAt = std::move(localMovedAt_);
    s.scopes = std::move(scopes_);
    s.loopStack = std::move(loopStack_);
    s.dispatchStack = std::move(dispatchStack_);
    s.deferDepth = deferDepth_;
    s.activeCleanupDepth = activeCleanupDepth_;
    s.inCriticalDepth = inCriticalDepth_;
    s.currentTaskInstDepth = currentTaskInstDepth_;
    s.typeParamBindings = std::move(typeParamBindings_);
    s.reflectBindings = std::move(reflectBindings_);
    s.inPlaceContext = inPlaceContext_;
    s.activeClosureCaptures = std::move(activeClosureCaptures_);
    currentFnId_ = hir::kInvalidFnId;
    syntheticFn_ = nullptr;
    localUsage_.clear();
    localInCritical_.clear();
    localMovedAt_.clear();
    scopes_.clear();
    loopStack_.clear();
    dispatchStack_.clear();
    deferDepth_ = 0;
    activeCleanupDepth_ = 0;
    inCriticalDepth_ = 0;
    typeParamBindings_.clear();
    reflectBindings_.clear();
    inPlaceContext_ = false;
    activeClosureCaptures_.clear();
    return s;
}

void SemanticAnalyzer::restoreSemaState(SavedSemaState &&saved) {
    currentModId_ = saved.modId;
    currentFnId_ = saved.currentFnId;
    syntheticFn_ = saved.syntheticFn;
    localUsage_ = std::move(saved.localUsage);
    localInCritical_ = std::move(saved.localInCritical);
    localMovedAt_ = std::move(saved.localMovedAt);
    scopes_ = std::move(saved.scopes);
    loopStack_ = std::move(saved.loopStack);
    dispatchStack_ = std::move(saved.dispatchStack);
    deferDepth_ = saved.deferDepth;
    activeCleanupDepth_ = saved.activeCleanupDepth;
    inCriticalDepth_ = saved.inCriticalDepth;
    currentTaskInstDepth_ = saved.currentTaskInstDepth;
    typeParamBindings_ = std::move(saved.typeParamBindings);
    reflectBindings_ = std::move(saved.reflectBindings);
    inPlaceContext_ = saved.inPlaceContext;
    activeClosureCaptures_ = std::move(saved.activeClosureCaptures);
}

void SemanticAnalyzer::registerBuiltinTraits() {
    auto makeNamedTy = [](const std::string &n, std::optional<std::string> mod = std::nullopt) {
        return std::make_unique<ast::TypeExpr>(
            ast::TypeExpr{ast::NamedTypeExpr{std::move(mod), n, {}}, Span{}});
    };
    auto makePtrTy = [](ast::TypeExprPtr pt, bool mut) {
        return std::make_unique<ast::TypeExpr>(
            ast::TypeExpr{ast::PtrTypeExpr{mut, std::move(pt)}, Span{}});
    };

    auto decl = std::make_unique<ast::TraitDecl>();
    decl->isPub = true;
    decl->name = "Drop";
    ast::FnDecl dropMethod;
    dropMethod.isPub = true;
    dropMethod.selfKind = ast::SelfKind::MutRef;
    dropMethod.name = "drop";
    decl->methods.push_back(std::move(dropMethod));
    builtinDropTraitDecl_ = std::move(decl);

    dropTraitId_ = static_cast<TraitId>(traits_.size());
    traits_.push_back(
        TraitInfo{dropTraitId_, kRootModuleId, true, "Drop", builtinDropTraitDecl_.get(), {}});

    auto addOpTrait = [&](const std::string &name, std::unique_ptr<ast::TraitDecl> td,
                          std::vector<TraitId> supers = {}) -> TraitId {
        const TraitId tid = static_cast<TraitId>(traits_.size());
        const ast::TraitDecl *raw = td.get();
        builtinOpTraitDecls_.push_back(std::move(td));
        traits_.push_back(TraitInfo{tid, kRootModuleId, true, name, raw, std::move(supers)});
        builtinOpTraits_[name] = tid;
        return tid;
    };

    // Binary arithmetic operator traits: `type Output; fn op(&self, rhs: Self) -> Self::Output;`
    const std::pair<const char *, const char *> binOpSpecs[] = {
        {"Add", "add"}, {"Sub", "sub"}, {"Mul", "mul"}, {"Div", "div"}, {"Rem", "rem"},
    };
    for (const auto &[tName, mName] : binOpSpecs) {
        auto td = std::make_unique<ast::TraitDecl>();
        td->isPub = true;
        td->name = tName;
        td->assocTypes.push_back(ast::AssocTypeDecl{"Output", Span{}, nullptr, Span{}});
        ast::FnDecl m;
        m.isPub = true;
        m.selfKind = ast::SelfKind::Ref;
        m.name = mName;
        m.params.push_back(
            ast::Param{false, "rhs", Span{}, makeNamedTy("Self"), nullptr, Span{}, false, Span{}});
        m.returnType = makeNamedTy("Output", std::string("Self"));
        td->methods.push_back(std::move(m));
        (void)addOpTrait(tName, std::move(td));
    }

    // Unary negation: `trait Neg { type Output; fn neg(&self) -> Self::Output; }`
    {
        auto td = std::make_unique<ast::TraitDecl>();
        td->isPub = true;
        td->name = "Neg";
        td->assocTypes.push_back(ast::AssocTypeDecl{"Output", Span{}, nullptr, Span{}});
        ast::FnDecl m;
        m.isPub = true;
        m.selfKind = ast::SelfKind::Ref;
        m.name = "neg";
        m.returnType = makeNamedTy("Output", std::string("Self"));
        td->methods.push_back(std::move(m));
        (void)addOpTrait("Neg", std::move(td));
    }

    // Equality: `trait Eq { fn eq(&self, other: ^Self) -> bool; }`
    TraitId eqTid = kInvalidTraitId;
    {
        auto td = std::make_unique<ast::TraitDecl>();
        td->isPub = true;
        td->name = "Eq";
        ast::FnDecl m;
        m.isPub = true;
        m.selfKind = ast::SelfKind::Ref;
        m.name = "eq";
        m.params.push_back(
            ast::Param{false, "other", Span{}, makePtrTy(makeNamedTy("Self"), false), nullptr,
                       Span{}, false, Span{}});
        m.returnType = makeNamedTy("bool");
        td->methods.push_back(std::move(m));
        eqTid = addOpTrait("Eq", std::move(td));
    }

    // Ordering: `trait Ord: Eq { fn cmp(&self, other: ^Self) -> i32; }`
    {
        auto td = std::make_unique<ast::TraitDecl>();
        td->isPub = true;
        td->name = "Ord";
        td->supertraits.push_back(ast::TraitRef{std::nullopt, "Eq", Span{}});
        ast::FnDecl m;
        m.isPub = true;
        m.selfKind = ast::SelfKind::Ref;
        m.name = "cmp";
        m.params.push_back(
            ast::Param{false, "other", Span{}, makePtrTy(makeNamedTy("Self"), false), nullptr,
                       Span{}, false, Span{}});
        m.returnType = makeNamedTy("i32");
        td->methods.push_back(std::move(m));
        (void)addOpTrait("Ord", std::move(td), {eqTid});
    }

    // Indexing: `trait Index { type Output; fn index(&self, idx: i64) -> ^Self::Output; }`
    TraitId idxTid = kInvalidTraitId;
    {
        auto td = std::make_unique<ast::TraitDecl>();
        td->isPub = true;
        td->name = "Index";
        td->assocTypes.push_back(ast::AssocTypeDecl{"Output", Span{}, nullptr, Span{}});
        ast::FnDecl m;
        m.isPub = true;
        m.selfKind = ast::SelfKind::Ref;
        m.name = "index";
        m.params.push_back(
            ast::Param{false, "idx", Span{}, makeNamedTy("i64"), nullptr, Span{}, false, Span{}});
        m.returnType = makePtrTy(makeNamedTy("Output", std::string("Self")), false);
        td->methods.push_back(std::move(m));
        idxTid = addOpTrait("Index", std::move(td));
    }

    // Mutable indexing: `trait IndexMut: Index { fn index_mut(&mut self, idx: i64) -> *mut Self::Output; }`
    {
        auto td = std::make_unique<ast::TraitDecl>();
        td->isPub = true;
        td->name = "IndexMut";
        td->supertraits.push_back(ast::TraitRef{std::nullopt, "Index", Span{}});
        ast::FnDecl m;
        m.isPub = true;
        m.selfKind = ast::SelfKind::MutRef;
        m.name = "index_mut";
        m.params.push_back(
            ast::Param{false, "idx", Span{}, makeNamedTy("i64"), nullptr, Span{}, false, Span{}});
        m.returnType = makePtrTy(makeNamedTy("Output", std::string("Self")), true);
        td->methods.push_back(std::move(m));
        (void)addOpTrait("IndexMut", std::move(td), {idxTid});
    }
}

std::optional<SemanticAnalyzer::TraitId>
SemanticAnalyzer::lookupBuiltinOpTrait(const std::string &name) const noexcept {
    if (auto it = builtinOpTraits_.find(name); it != builtinOpTraits_.end()) {
        return it->second;
    }
    return std::nullopt;
}

void SemanticAnalyzer::flushDeferredBoundChecks() {
    auto pending = std::move(deferredBoundChecks_);
    deferredBoundChecks_.clear();
    for (const auto &chk : pending) {
        if (chk.params != nullptr) {
            (void)checkGenericBounds(chk.defMod, *chk.params, chk.concreteArgs, chk.useSpan, true);
        }
    }
}

void SemanticAnalyzer::validateDropTypes() {
    // Attach generic trait impls (especially `Drop`) to all records and choices that were
    // instantiated before `registerAllTraitImpls()` ran (e.g., `List[Json]` / `Table[Text, Json]`
    // inside aggregate fields).
    for (size_t i = 0; i < program_.types.records().size(); ++i) {
        const TypeId tid = program_.types.records()[i].typeId;
        ensureAllGenericTraitImplsFor(tid);
    }
    for (size_t i = 0; i < program_.types.choices().size(); ++i) {
        const TypeId tid = program_.types.choices()[i].typeId;
        ensureAllGenericTraitImplsFor(tid);
    }

    // Reject Drop-needing fields inside `extern union` (untagged union cannot run destructors).
    for (const auto &rec : program_.types.records()) {
        if (!rec.isUnion) continue;
        for (const auto &f : rec.fields) {
            if (typeNeedsDrop(f.type)) {
                diags_.error("E2131",
                             "field '" + f.name + "' of extern union '" + rec.name +
                                 "' cannot have type '" + program_.types.format(f.type) +
                                 "' which implements 'Drop'",
                             f.span, {},
                             {"untagged unions cannot automatically run destructors"});
            }
        }
    }
}

bool SemanticAnalyzer::typeNeedsDrop(TypeId tid) {
    if (program_.types.isError(tid)) return false;
    ensureAllGenericTraitImplsFor(tid);
    return program_.needsDrop(tid);
}

hir::Program SemanticAnalyzer::analyze(const ast::Program &astProgram,
                                       const std::string &targetTriple) {
    initTargetDataLayout(targetTriple);
    ModuleGraph singleGraph;
    LoadedModule root;
    root.id = kRootModuleId;
    root.name = "root";
    root.manglePrefix = "";
    program_ = hir::Program{};
    modules_.clear();
    typeMethods_.clear();
    typeGenericMethods_.clear();
    traits_.clear();
    dropTraitId_ = kInvalidTraitId;
    builtinDropTraitDecl_.reset();
    builtinOpTraitDecls_.clear();
    builtinOpTraits_.clear();
    traitImpls_.clear();
    typeImplementedTraits_.clear();
    genericTraitImpls_.clear();
    deferGenericBoundChecks_ = false;
    deferredBoundChecks_.clear();
    activeTraitChecks_.clear();
    rangeRecordCache_.clear();
    closureRecords_.clear();
    nextClosureId_ = 0;
    localMovedAt_.clear();
    inPlaceContext_ = false;
    activeClosureCaptures_.clear();
    externFnSymbols_.clear();
    externGlobalSymbols_.clear();
    canonicalCRecords_.clear();
    cStaticInlineSpecs_.clear();
    instantiationDepth_ = 0;
    currentTaskInstDepth_ = 0;
    totalInstantiations_ = 0;
    nextInstMangleId_ = 0;
    typeParamBindings_.clear();
    reflectBindings_.clear();
    recordInstCache_.clear();
    choiceInstCache_.clear();
    fnInstCache_.clear();
    bodyTasks_.clear();
    fnIdToTaskIdx_.clear();
    fnBodyState_.clear();
    currentModId_ = kRootModuleId;

    ModuleScope rootScope;
    rootScope.id = kRootModuleId;
    rootScope.name = "root";
    rootScope.manglePrefix = "";
    rootScope.ast = &astProgram;
    modules_.push_back(std::move(rootScope));

    singleGraph.modules.push_back(std::move(root));
    registerBuiltinTraits();
    registerModuleDeclarations(singleGraph);
    resolveSelectiveImports(singleGraph);
    resolveAllTraitSupertraits();
    registerAllFunctionAndMethodSignatures(/*onlyConstFns=*/true);
    deferGenericBoundChecks_ = true;
    resolveAllRecordAndChoiceBodies();
    deferGenericBoundChecks_ = false;
    checkAggregateCycles();
    program_.types.computeAggregateLayoutFlags();
    registerAllTraitImpls();
    flushDeferredBoundChecks();
    validateDropTypes();
    evaluateAllConstants();
    registerAllExternGlobals();
    registerAllStatics();
    registerAllFunctionAndMethodSignatures(/*onlyConstFns=*/false);
    evaluateAllStatics();
    drainBodyWorklist();
    evaluateAllStaticAsserts();
    collectReferencedCInlineUnits();
    collectRootExports();

    return std::move(program_);
}

hir::Program SemanticAnalyzer::analyze(const ModuleGraph &graph, const std::string &targetTriple) {
    initTargetDataLayout(targetTriple);
    program_ = hir::Program{};
    modules_.clear();
    typeMethods_.clear();
    typeGenericMethods_.clear();
    traits_.clear();
    dropTraitId_ = kInvalidTraitId;
    builtinDropTraitDecl_.reset();
    builtinOpTraitDecls_.clear();
    builtinOpTraits_.clear();
    traitImpls_.clear();
    typeImplementedTraits_.clear();
    genericTraitImpls_.clear();
    deferGenericBoundChecks_ = false;
    deferredBoundChecks_.clear();
    activeTraitChecks_.clear();
    rangeRecordCache_.clear();
    closureRecords_.clear();
    nextClosureId_ = 0;
    localMovedAt_.clear();
    inPlaceContext_ = false;
    activeClosureCaptures_.clear();
    externFnSymbols_.clear();
    externGlobalSymbols_.clear();
    canonicalCRecords_.clear();
    cStaticInlineSpecs_.clear();
    instantiationDepth_ = 0;
    currentTaskInstDepth_ = 0;
    totalInstantiations_ = 0;
    nextInstMangleId_ = 0;
    typeParamBindings_.clear();
    reflectBindings_.clear();
    recordInstCache_.clear();
    choiceInstCache_.clear();
    fnInstCache_.clear();
    bodyTasks_.clear();
    fnIdToTaskIdx_.clear();
    fnBodyState_.clear();
    currentModId_ = kRootModuleId;

    modules_.reserve(graph.modules.size());
    for (const auto &m : graph.modules) {
        ModuleScope sc;
        sc.id = m.id;
        sc.name = m.name;
        sc.manglePrefix = m.manglePrefix;
        sc.ast = &m.ast;
        sc.cModule = m.cModule;
        modules_.push_back(std::move(sc));
    }

    if (modules_.empty()) {
        return std::move(program_);
    }

    registerBuiltinTraits();
    registerModuleDeclarations(graph);
    resolveSelectiveImports(graph);
    resolveAllTraitSupertraits();
    registerAllFunctionAndMethodSignatures(/*onlyConstFns=*/true);
    deferGenericBoundChecks_ = true;
    resolveAllRecordAndChoiceBodies();
    deferGenericBoundChecks_ = false;
    checkAggregateCycles();
    program_.types.computeAggregateLayoutFlags();
    registerAllTraitImpls();
    flushDeferredBoundChecks();
    validateDropTypes();
    evaluateAllConstants();
    registerAllExternGlobals();
    registerAllStatics();
    registerAllFunctionAndMethodSignatures(/*onlyConstFns=*/false);
    evaluateAllStatics();
    drainBodyWorklist();
    evaluateAllStaticAsserts();
    collectReferencedCInlineUnits();
    collectRootExports();

    return std::move(program_);
}

void SemanticAnalyzer::registerCModuleDeclarations(ModuleId mid, const CImportedModule &cMod) {
    ModuleScope &mod = modules_[mid];
    const Span emptySpan{};

    // Pass 1: register or deduplicate all C records across headers so shared types (e.g. `FILE`,
    // `struct stat`, common header structs) share identical RecordIds across `use c` modules.
    std::vector<RecordId> cRecToStagRec(cMod.records.size(), kInvalidRecordId);
    std::vector<bool> needsFieldPopulate(cMod.records.size(), false);
    for (size_t i = 0; i < cMod.records.size(); ++i) {
        const CRecordDecl &crec = cMod.records[i];
        RecordId rid = kInvalidRecordId;
        if (!crec.canonicalKey.empty()) {
            if (auto it = canonicalCRecords_.find(crec.canonicalKey);
                it != canonicalCRecords_.end()) {
                rid = it->second;
                RecordDef &existing = program_.types.getRecordMut(rid);
                // Upgrade previously opaque forward declaration when a complete definition arrives.
                if (existing.isOpaque && !crec.isOpaque) {
                    existing.isOpaque = false;
                    existing.isUnion = crec.isUnion;
                    existing.isPacked = crec.isPacked;
                    existing.hasExplicitCLayout = crec.hasExplicitLayout;
                    existing.cSizeBytes = crec.sizeBytes;
                    existing.cAlignBytes = std::max<uint64_t>(1ULL, crec.alignBytes);
                    needsFieldPopulate[i] = true;
                }
            }
        }
        if (rid == kInvalidRecordId) {
            const std::string irName = mod.manglePrefix + "$" + crec.name;
            rid = program_.types.registerRecord(crec.name, emptySpan, irName,
                                                /*isExtern=*/true, crec.isOpaque, crec.isUnion,
                                                crec.isPacked);
            RecordDef &rdef = program_.types.getRecordMut(rid);
            rdef.hasExplicitCLayout = crec.hasExplicitLayout;
            rdef.cSizeBytes = crec.sizeBytes;
            rdef.cAlignBytes = std::max<uint64_t>(1ULL, crec.alignBytes);
            rdef.bodyResolved = true;
            needsFieldPopulate[i] = !crec.isOpaque;
            if (!crec.canonicalKey.empty()) {
                canonicalCRecords_.emplace(crec.canonicalKey, rid);
            }
        }
        cRecToStagRec[i] = rid;
        if (!crec.name.empty() && crec.name.rfind("__c_anon_", 0) != 0 &&
            mod.records.find(crec.name) == mod.records.end()) {
            mod.records.emplace(crec.name, rid);
            mod.recordIsPub.emplace(crec.name, true);
        }
    }

    auto lowerCType = [&](const CTypeRef &ct, auto &&self) -> TypeId {
        switch (ct.kind) {
        case CTypeRef::Kind::Void: return TypeRegistry::kUnit;
        case CTypeRef::Kind::Bool: return TypeRegistry::kBool;
        case CTypeRef::Kind::I8: return TypeRegistry::kI8;
        case CTypeRef::Kind::I16: return TypeRegistry::kI16;
        case CTypeRef::Kind::I32: return TypeRegistry::kI32;
        case CTypeRef::Kind::I64: return TypeRegistry::kI64;
        case CTypeRef::Kind::U8: return TypeRegistry::kU8;
        case CTypeRef::Kind::U16: return TypeRegistry::kU16;
        case CTypeRef::Kind::U32: return TypeRegistry::kU32;
        case CTypeRef::Kind::U64: return TypeRegistry::kU64;
        case CTypeRef::Kind::F32: return TypeRegistry::kF32;
        case CTypeRef::Kind::F64: return TypeRegistry::kF64;
        case CTypeRef::Kind::Pointer: {
            const TypeId inner =
                ct.inner ? self(*ct.inner, self) : TypeRegistry::kU8;
            return program_.types.getPointer(
                program_.types.isUnit(inner) ? TypeRegistry::kU8 : inner, ct.isMutable);
        }
        case CTypeRef::Kind::Array: {
            const TypeId elem = ct.inner ? self(*ct.inner, self) : TypeRegistry::kU8;
            return program_.types.getArray(elem, ct.arrayLength);
        }
        case CTypeRef::Kind::Vector: {
            const TypeId elem = ct.inner ? self(*ct.inner, self) : TypeRegistry::kI32;
            return program_.types.getVector(elem, static_cast<uint32_t>(ct.arrayLength));
        }
        case CTypeRef::Kind::Record: {
            if (ct.recordIndex < cRecToStagRec.size() &&
                cRecToStagRec[ct.recordIndex] != kInvalidRecordId) {
                return program_.types.getRecord(cRecToStagRec[ct.recordIndex]).typeId;
            }
            return TypeRegistry::kError;
        }
        case CTypeRef::Kind::FnPtr: {
            std::vector<TypeId> pts;
            pts.reserve(ct.params.size());
            for (const auto &p : ct.params) {
                pts.push_back(self(p, self));
            }
            const TypeId rt = ct.inner ? self(*ct.inner, self) : TypeRegistry::kUnit;
            return program_.types.getFnPtr(std::move(pts), rt, /*isExtern=*/true, ct.isVariadic,
                                           ct.callingConv);
        }
        }
        return TypeRegistry::kError;
    };

    // Pass 2: populate C record fields with exact Clang byte/bit offsets & bitfield widths.
    for (size_t i = 0; i < cMod.records.size(); ++i) {
        const CRecordDecl &crec = cMod.records[i];
        if (!needsFieldPopulate[i] || crec.isOpaque) {
            continue;
        }
        std::vector<RecordFieldInfo> fields;
        fields.reserve(crec.fields.size());
        for (const auto &cf : crec.fields) {
            RecordFieldInfo fi;
            fi.name = cf.name;
            fi.type = lowerCType(cf.type, lowerCType);
            fi.span = emptySpan;
            fi.cByteOffset = cf.byteOffset;
            fi.cTotalBitOffset = cf.totalBitOffset;
            fi.bitWidth = cf.bitWidth;
            fi.isBitfield = cf.isBitfield;
            fi.isConst = cf.isConst;
            fields.push_back(std::move(fi));
        }
        program_.types.setRecordFields(cRecToStagRec[i], std::move(fields));
    }

    // Register C typedef aliases.
    for (const auto &ta : cMod.typeAliases) {
        const TypeId tid = lowerCType(ta.target, lowerCType);
        if (!program_.types.isError(tid) && mod.records.find(ta.name) == mod.records.end() &&
            mod.cTypeAliases.find(ta.name) == mod.cTypeAliases.end()) {
            mod.cTypeAliases.emplace(ta.name, tid);
        }
    }

    // Register C enum constants as pre-evaluated public constants.
    for (const auto &ec : cMod.enumConsts) {
        if (mod.consts.find(ec.name) != mod.consts.end()) {
            continue;
        }
        const TypeId ty = lowerCType(ec.underlyingType, lowerCType);
        const TypeId finalTy =
            program_.types.isConcreteInt(ty) ? ty : (ec.isUnsigned ? TypeRegistry::kU32 : TypeRegistry::kI32);
        const uint64_t bits =
            ec.isUnsigned ? ec.unsignedValue : static_cast<uint64_t>(ec.signedValue);
        ConstValue cv = ConstValue::makeInt(finalTy, bits);
        mod.consts.emplace(ec.name, ConstEntry{nullptr, 2, true, std::move(cv)});
    }

    // Register evaluated C #define macro constants as pre-evaluated public constants.
    for (const auto &mc : cMod.macroConsts) {
        if (mod.consts.find(mc.name) != mod.consts.end()) {
            continue;
        }
        ConstValue cv;
        switch (mc.kind) {
        case CMacroConstDecl::ValueKind::SignedInt: {
            const TypeId ty =
                (mc.signedVal >= INT32_MIN && mc.signedVal <= INT32_MAX) ? TypeRegistry::kI32
                                                                         : TypeRegistry::kI64;
            cv = ConstValue::makeInt(ty, static_cast<uint64_t>(mc.signedVal));
            break;
        }
        case CMacroConstDecl::ValueKind::UnsignedInt: {
            const TypeId ty =
                (mc.unsignedVal <= UINT32_MAX) ? TypeRegistry::kU32 : TypeRegistry::kU64;
            cv = ConstValue::makeInt(ty, mc.unsignedVal);
            break;
        }
        case CMacroConstDecl::ValueKind::Float64:
            cv = ConstValue::makeFloat(TypeRegistry::kF64, mc.floatVal);
            break;
        case CMacroConstDecl::ValueKind::String:
            cv = ConstValue::makeStr(mc.strVal);
            break;
        }
        mod.consts.emplace(mc.name, ConstEntry{nullptr, 2, true, std::move(cv)});
    }

    // Register C extern global variables.
    for (const auto &g : cMod.globals) {
        if (mod.globals.find(g.name) != mod.globals.end()) {
            continue;
        }
        const TypeId gTy = lowerCType(g.type, lowerCType);
        if (program_.types.isError(gTy) || program_.types.isUnit(gTy)) {
            continue;
        }
        const hir::GlobalId gid = static_cast<hir::GlobalId>(program_.externGlobals.size());
        program_.externGlobals.push_back(hir::ExternGlobal{
            gid, /*isExtern=*/true, /*isInternal=*/false, g.name, g.name, gTy, g.isMutable,
            std::nullopt, emptySpan});
        mod.globals.emplace(g.name, gid);
        mod.globalIsPub.emplace(g.name, true);
    }

    // Register C functions (extern and static inline) with full GNU attribute metadata.
    for (size_t fi = 0; fi < cMod.functions.size(); ++fi) {
        const CFunctionDecl &cfn = cMod.functions[fi];
        if (mod.functions.find(cfn.name) != mod.functions.end()) {
            continue;
        }
        std::vector<TypeId> pTypes;
        pTypes.reserve(cfn.paramTypes.size());
        bool ok = true;
        for (const auto &pt : cfn.paramTypes) {
            const TypeId tid = lowerCType(pt, lowerCType);
            if (program_.types.isError(tid)) {
                ok = false;
                break;
            }
            pTypes.push_back(tid);
        }
        const TypeId rTy = lowerCType(cfn.returnType, lowerCType);
        if (!ok || program_.types.isError(rTy)) {
            continue;
        }

        const hir::FnId id = static_cast<hir::FnId>(program_.functions.size());
        hir::Function hfn;
        hfn.id = id;
        hfn.name = cfn.name;
        hfn.irName = cfn.linkSymbol;
        hfn.isExtern = true;
        hfn.isCImport = true;
        hfn.isCStaticInline = cfn.isStaticInline;
        hfn.cAttrConst = cfn.attrConst;
        hfn.cAttrPure = cfn.attrPure;
        hfn.cAttrNoReturn = cfn.attrNoReturn;
        hfn.cParamNonNull = cfn.paramNonNull;
        hfn.cParamIsVoidPtr = cfn.paramIsVoidPtr;
        hfn.cParamNames = cfn.paramNames;
        hfn.cHeaderPath = cMod.headerPath;
        hfn.isVariadic = cfn.isVariadic;
        hfn.callingConv = cfn.callingConv;
        hfn.hasBody = false;
        hfn.paramTypes = std::move(pTypes);
        hfn.paramNoAlias = cfn.paramNoAlias;
        hfn.returnType = cfn.attrNoReturn ? TypeRegistry::kNever : rTy;
        hfn.span = emptySpan;

        program_.functions.push_back(std::move(hfn));
        if (fnBodyState_.size() <= id) {
            fnBodyState_.resize(id + 1, 2);
        }
        mod.functions.emplace(cfn.name, id);
        mod.fnIsPub.emplace(cfn.name, true);
        if (cfn.isStaticInline) {
            cStaticInlineSpecs_.emplace(id, std::make_pair(mid, fi));
        }
    }
}

void SemanticAnalyzer::collectRootExports() {
    if (modules_.empty()) return;
    const ModuleScope &root = modules_[kRootModuleId];
    if (!root.ast) return;

    // 1. Exported root-module C-ABI functions with bodies (`extern "C" func ... { ... }`).
    for (const auto &astFn : root.ast->functions) {
        if (!astFn.isExtern || astFn.body == nullptr || !astFn.typeParams.empty()) {
            continue;
        }
        if (auto it = root.functions.find(astFn.name); it != root.functions.end()) {
            program_.rootExportedFns.push_back(it->second);
        }
    }

    // 2. Exported root-module `pub static` / `pub static var` globals.
    for (const std::string &sName : root.staticOrder) {
        auto it = root.statics.find(sName);
        if (it == root.statics.end() || !it->second.decl || !it->second.decl->isPub) {
            continue;
        }
        if (it->second.globalId != hir::kInvalidGlobalId) {
            program_.rootExportedStatics.push_back(it->second.globalId);
        }
    }

    // 3. Exported root-module `pub const` compile-time constants.
    for (const std::string &cName : root.constOrder) {
        auto it = root.consts.find(cName);
        if (it == root.consts.end() || !it->second.decl || !it->second.decl->isPub ||
            it->second.state != 2 || !it->second.valid) {
            continue;
        }
        const ConstValue &cv = it->second.value;
        if (cv.kind == ConstKind::Int || cv.kind == ConstKind::Float ||
            cv.kind == ConstKind::Bool || cv.kind == ConstKind::Str) {
            program_.exportedConsts.push_back(
                hir::ExportedConst{cName, cv.type, cv, it->second.decl->span});
        }
    }

    // 4. Exported root-module `pub record` / `pub extern record` / `pub packed record` / `pub union`.
    for (const auto &astRec : root.ast->records) {
        if (!astRec.isPub || !astRec.typeParams.empty()) continue;
        if (auto it = root.records.find(astRec.name); it != root.records.end()) {
            program_.rootExportedRecords.push_back(it->second);
        }
    }

    // 5. Exported root-module `pub choice`.
    for (const auto &astCh : root.ast->choices) {
        if (!astCh.isPub || !astCh.typeParams.empty()) continue;
        if (auto it = root.choices.find(astCh.name); it != root.choices.end()) {
            program_.rootExportedChoices.push_back(it->second);
        }
    }
}

void SemanticAnalyzer::collectReferencedCInlineUnits() {
    if (cStaticInlineSpecs_.empty()) {
        return;
    }

    std::unordered_set<hir::FnId> referenced;
    auto scanExpr = [&](const hir::Expr &e, auto &&self) -> void {
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    if (cStaticInlineSpecs_.count(n.callee) > 0) {
                        referenced.insert(n.callee);
                    }
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::FnRef>) {
                    if (cStaticInlineSpecs_.count(n.fn) > 0) {
                        referenced.insert(n.fn);
                    }
                } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                    if (n.callee) self(*n.callee, self);
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                     std::is_same_v<T, hir::AddrOfExpr> ||
                                     std::is_same_v<T, hir::DerefExpr>) {
                    if (n.operand) self(*n.operand, self);
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                     std::is_same_v<T, hir::TupleIndexExpr> ||
                                     std::is_same_v<T, hir::SlicePropExpr>) {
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
                } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr> ||
                                     std::is_same_v<T, hir::TupleLitExpr>) {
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
                } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                    if (n.indexExpr) self(*n.indexExpr, self);
                    for (const auto &arm : n.arms) {
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                                     std::is_same_v<T, hir::BreakExpr>) {
                    if (n.value) self(*n.value, self);
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.offset) self(*n.offset, self);
                } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                    if (n.arg0) self(*n.arg0, self);
                    if (n.arg1) self(*n.arg1, self);
                } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                    for (const auto &inOp : n.inputs) {
                        if (inOp) self(*inOp, self);
                    }
                }
            },
            e.node);
    };

    for (const auto &fn : program_.functions) {
        if (fn.hasBody && fn.body) {
            scanExpr(*fn.body, scanExpr);
        }
    }
    if (referenced.empty()) {
        return;
    }

    std::unordered_map<ModuleId, size_t> modToUnitIdx;
    std::vector<hir::FnId> sortedRefs(referenced.begin(), referenced.end());
    std::sort(sortedRefs.begin(), sortedRefs.end());

    for (hir::FnId fid : sortedRefs) {
        const auto &[mid, fnIdx] = cStaticInlineSpecs_.at(fid);
        const auto &cMod = modules_[mid].cModule;
        if (!cMod || fnIdx >= cMod->functions.size()) {
            continue;
        }
        auto it = modToUnitIdx.find(mid);
        if (it == modToUnitIdx.end()) {
            hir::CInlineUnit unit;
            unit.headerPath = cMod->headerPath;
            unit.isSystemHeader = cMod->isSystemHeader;
            unit.resolvedDiskPath = cMod->resolvedDiskPath;
            unit.headerContent = cMod->virtualContent;
            unit.virtualSiblings = cMod->virtualSiblings;
            unit.clangArgs = cMod->clangArgs;
            unit.unitHash = cMod->unitHash;
            const size_t idx = program_.cInlineUnits.size();
            program_.cInlineUnits.push_back(std::move(unit));
            it = modToUnitIdx.emplace(mid, idx).first;
        }
        const CFunctionDecl &cfn = cMod->functions[fnIdx];
        hir::CInlineFnSpec spec;
        spec.cName = cfn.name;
        spec.linkSymbol = cfn.linkSymbol;
        spec.cReturnSpelling = cfn.cReturnSpelling;
        spec.cParamSpellings = cfn.cParamSpellings;
        spec.customBody = cfn.customInlineBody;
        spec.cReturnIsVoid = cfn.cReturnIsVoid;
        spec.attrAlwaysInline = cfn.attrAlwaysInline;
        program_.cInlineUnits[it->second].functions.push_back(std::move(spec));
    }
}

void SemanticAnalyzer::registerModuleDeclarations(const ModuleGraph &graph) {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        ModuleScope &mod = modules_[mid];
        if (mod.cModule != nullptr) {
            registerCModuleDeclarations(mid, *mod.cModule);
            continue;
        }
        const ast::Program &astProg = *mod.ast;

        // Register namespace import aliases (`use a.b [as alias]`) AND full dotted paths (`a.b`).
        if (mid < graph.modules.size()) {
            auto toDotPath = [](const std::string &modName) -> std::string {
                std::string out;
                out.reserve(modName.size());
                for (size_t i = 0; i < modName.size(); ++i) {
                    if (i + 1 < modName.size() && modName[i] == ':' && modName[i + 1] == ':') {
                        out.push_back('.');
                        ++i;
                    } else {
                        out.push_back(modName[i]);
                    }
                }
                return out;
            };
            for (const auto &imp : graph.modules[mid].imports) {
                if (imp.targetModule < graph.modules.size()) {
                    const std::string dotPath = toDotPath(graph.modules[imp.targetModule].name);
                    if (!dotPath.empty()) {
                        mod.fullPathToModule.emplace(dotPath, imp.targetModule);
                    }
                }
                if (imp.selectiveItems.empty() && !imp.alias.empty()) {
                    if (mod.aliasToModule.find(imp.alias) != mod.aliasToModule.end()) {
                        diags_.error("E2092",
                                     "duplicate module import alias '" + imp.alias + "'",
                                     imp.aliasSpan);
                        continue;
                    }
                    mod.aliasToModule.emplace(imp.alias, imp.targetModule);
                }
            }
        }

        // Register constants.
        for (const auto &c : astProg.constants) {
            if (lookupPrimitiveType(c.name).has_value()) {
                diags_.error("E2074", "constant name '" + c.name + "' conflicts with built-in type",
                             c.nameSpan);
                continue;
            }
            if (auto it = mod.consts.find(c.name); it != mod.consts.end()) {
                diags_.error("E2074", "duplicate constant declaration '" + c.name + "'", c.nameSpan,
                             {DiagnosticNote{"previous declaration here", it->second.decl->span}});
                continue;
            }
            mod.consts.emplace(c.name, ConstEntry{&c, 0, false, ConstValue{}});
            mod.constOrder.push_back(c.name);
        }

        // Register records (concrete and generic templates).
        for (const auto &rec : astProg.records) {
            if (lookupPrimitiveType(rec.name).has_value()) {
                diags_.error("E2061", "record name '" + rec.name + "' conflicts with built-in type",
                             rec.nameSpan);
                continue;
            }
            if (rec.isExtern && !rec.typeParams.empty()) {
                diags_.error("E2100",
                             std::string("extern ") + (rec.isUnion ? "union '" : "record '") +
                                 rec.name + "' cannot have generic type parameters",
                             rec.nameSpan, {},
                             {"C ABI types must have concrete monomorphic layouts"});
                continue;
            }
            if (auto existing = mod.records.find(rec.name); existing != mod.records.end()) {
                const Span prevSpan = program_.types.getRecord(existing->second).span;
                diags_.error("E2061", "duplicate record declaration '" + rec.name + "'",
                             rec.nameSpan, {DiagnosticNote{"previous declaration here", prevSpan}});
                continue;
            }
            if (auto existingG = mod.genericRecords.find(rec.name);
                existingG != mod.genericRecords.end()) {
                diags_.error("E2061", "duplicate generic record declaration '" + rec.name + "'",
                             rec.nameSpan,
                             {DiagnosticNote{"previous declaration here",
                                             existingG->second.decl->span}});
                continue;
            }
            if (!rec.typeParams.empty()) {
                mod.genericRecords.emplace(rec.name, GenericRecordTemplate{mid, &rec, rec.isPub});
                mod.recordIsPub.emplace(rec.name, rec.isPub);
                continue;
            }
            const std::string irName =
                (mod.manglePrefix.empty() || rec.isExtern) ? rec.name
                                                           : (mod.manglePrefix + "$" + rec.name);
            const RecordId rid = program_.types.registerRecord(
                rec.name, rec.span, irName, rec.isExtern, rec.isOpaque, rec.isUnion, rec.isPacked);
            mod.records.emplace(rec.name, rid);
            mod.recordIsPub.emplace(rec.name, rec.isPub);
        }

        // Register choices (concrete and generic templates).
        for (const auto &ch : astProg.choices) {
            if (lookupPrimitiveType(ch.name).has_value()) {
                diags_.error("E2061", "choice name '" + ch.name + "' conflicts with built-in type",
                             ch.nameSpan);
                continue;
            }
            if (auto rIt = mod.records.find(ch.name); rIt != mod.records.end()) {
                const Span prevSpan = program_.types.getRecord(rIt->second).span;
                diags_.error("E2061", "choice name '" + ch.name + "' conflicts with existing record",
                             ch.nameSpan, {DiagnosticNote{"record declared here", prevSpan}});
                continue;
            }
            if (auto grIt = mod.genericRecords.find(ch.name); grIt != mod.genericRecords.end()) {
                diags_.error("E2061", "choice name '" + ch.name + "' conflicts with existing record",
                             ch.nameSpan,
                             {DiagnosticNote{"record declared here", grIt->second.decl->span}});
                continue;
            }
            if (auto cIt = mod.choices.find(ch.name); cIt != mod.choices.end()) {
                const Span prevSpan = program_.types.getChoice(cIt->second).span;
                diags_.error("E2061", "duplicate choice declaration '" + ch.name + "'", ch.nameSpan,
                             {DiagnosticNote{"previous declaration here", prevSpan}});
                continue;
            }
            if (auto gcIt = mod.genericChoices.find(ch.name); gcIt != mod.genericChoices.end()) {
                diags_.error("E2061", "duplicate generic choice declaration '" + ch.name + "'",
                             ch.nameSpan,
                             {DiagnosticNote{"previous declaration here", gcIt->second.decl->span}});
                continue;
            }
            if (!ch.typeParams.empty()) {
                mod.genericChoices.emplace(ch.name, GenericChoiceTemplate{mid, &ch, ch.isPub});
                mod.choiceIsPub.emplace(ch.name, ch.isPub);
                continue;
            }
            const std::string irName =
                mod.manglePrefix.empty() ? ch.name : (mod.manglePrefix + "$" + ch.name);
            const ChoiceId cid = program_.types.registerChoice(ch.name, ch.span, irName);
            mod.choices.emplace(ch.name, cid);
            mod.choiceIsPub.emplace(ch.name, ch.isPub);
        }

        // Register traits.
        for (const auto &tr : astProg.traits) {
            if (tr.name == "Drop") {
                diags_.error("E2131", "cannot redeclare built-in trait 'Drop'", tr.nameSpan, {},
                             {"implement 'Drop' directly with 'attach MyType : Drop: func drop(mut self): ...'"});
                continue;
            }
            if (lookupPrimitiveType(tr.name).has_value()) {
                diags_.error("E2001", "trait name '" + tr.name + "' conflicts with built-in type",
                             tr.nameSpan);
                continue;
            }
            if (auto existing = mod.traits.find(tr.name); existing != mod.traits.end()) {
                diags_.error("E2001", "duplicate trait declaration '" + tr.name + "'", tr.nameSpan,
                             {DiagnosticNote{"previous declaration here",
                                             traits_[existing->second].decl->span}});
                continue;
            }
            const TraitId tid = static_cast<TraitId>(traits_.size());
            traits_.push_back(TraitInfo{tid, mid, tr.isPub, tr.name, &tr, {}});
            mod.traits.emplace(tr.name, tid);
            mod.traitIsPub.emplace(tr.name, tr.isPub);
        }

        // Register generic inherent `on Type<T, ...> { ... }` templates (trait impls handled in registerAllTraitImpls).
        for (const auto &onBlk : astProg.onBlocks) {
            if (onBlk.forTrait.has_value()) {
                continue;
            }
            if (!onBlk.typeParams.empty()) {
                const bool matchesRec =
                    mod.genericRecords.find(onBlk.targetType) != mod.genericRecords.end();
                const bool matchesCh =
                    mod.genericChoices.find(onBlk.targetType) != mod.genericChoices.end();
                if (!matchesRec && !matchesCh) {
                    diags_.error("E2085",
                                 "cannot define generic 'on " + onBlk.targetType +
                                     "<...>': no generic record or choice with that name in this "
                                     "module",
                                 onBlk.targetTypeSpan);
                    continue;
                }
                const size_t expectedArity =
                    matchesRec ? mod.genericRecords.at(onBlk.targetType).decl->typeParams.size()
                               : mod.genericChoices.at(onBlk.targetType).decl->typeParams.size();
                if (onBlk.typeParams.size() != expectedArity) {
                    diags_.error("E2101",
                                 "wrong number of generic type parameters on 'on " +
                                     onBlk.targetType + "': expected " +
                                     std::to_string(expectedArity) + ", found " +
                                     std::to_string(onBlk.typeParams.size()),
                                 onBlk.targetTypeSpan);
                    continue;
                }
                mod.genericOnBlocks[onBlk.targetType].push_back(GenericOnTemplate{mid, &onBlk});
            }
        }

        // Record generic functions, function visibility, statics, and extern globals.
        for (const auto &fn : astProg.functions) {
            if (fn.isExtern && !fn.typeParams.empty()) {
                diags_.error("E2100",
                             "extern function '" + fn.name +
                                 "' cannot have generic type parameters",
                             fn.nameSpan, {}, {"C ABI functions must be monomorphic"});
                continue;
            }
            if (fn.isExtern && fn.isConst) {
                diags_.error("E2110", "extern function '" + fn.name + "' cannot be 'const fn'",
                             fn.nameSpan);
                continue;
            }
            if (!fn.typeParams.empty()) {
                if (auto prev = mod.genericFns.find(fn.name); prev != mod.genericFns.end()) {
                    diags_.error("E2001", "duplicate generic function declaration '" + fn.name + "'",
                                 fn.nameSpan,
                                 {DiagnosticNote{"previous declaration here",
                                                 prev->second.decl->span}});
                    continue;
                }
                if (mid == kRootModuleId && fn.name == "main") {
                    diags_.error("E2007", "'main' cannot have generic type parameters", fn.nameSpan);
                    continue;
                }
                mod.genericFns.emplace(fn.name, GenericFnTemplate{mid, &fn, fn.isPub});
            }
            if (mod.fnIsPub.find(fn.name) == mod.fnIsPub.end()) {
                mod.fnIsPub.emplace(fn.name, fn.isPub);
            }
        }
        for (const auto &st : astProg.statics) {
            if (lookupPrimitiveType(st.name).has_value()) {
                diags_.error("E2074",
                             "static variable name '" + st.name + "' conflicts with built-in type",
                             st.nameSpan);
                continue;
            }
            if (mod.consts.find(st.name) != mod.consts.end() ||
                mod.statics.find(st.name) != mod.statics.end()) {
                diags_.error("E2074", "duplicate static/constant declaration '" + st.name + "'",
                             st.nameSpan);
                continue;
            }
            mod.statics.emplace(st.name, StaticEntry{&st, hir::kInvalidGlobalId, 0});
            mod.staticOrder.push_back(st.name);
            if (mod.globalIsPub.find(st.name) == mod.globalIsPub.end()) {
                mod.globalIsPub.emplace(st.name, st.isPub);
            }
        }
        for (const auto &g : astProg.externGlobals) {
            if (mod.globalIsPub.find(g.name) == mod.globalIsPub.end()) {
                mod.globalIsPub.emplace(g.name, g.isPub);
            }
        }
    }
}

void SemanticAnalyzer::resolveSelectiveImports(const ModuleGraph &graph) {
    for (ModuleId mid = 0; mid < modules_.size() && mid < graph.modules.size(); ++mid) {
        ModuleScope &mod = modules_[mid];
        for (const auto &imp : graph.modules[mid].imports) {
            if (imp.selectiveItems.empty() || imp.targetModule >= modules_.size()) {
                continue;
            }
            const ModuleScope &target = modules_[imp.targetModule];
            for (const auto &item : imp.selectiveItems) {
                bool exists = false;
                bool isPub = false;
                Span declSpan;
                if (auto cit = target.consts.find(item.name); cit != target.consts.end()) {
                    exists = true;
                    isPub = cit->second.decl ? cit->second.decl->isPub : true;
                    declSpan = cit->second.decl ? cit->second.decl->span : Span{};
                } else if (auto rit = target.records.find(item.name); rit != target.records.end()) {
                    exists = true;
                    isPub = target.recordIsPub.at(item.name);
                    declSpan = program_.types.getRecord(rit->second).span;
                } else if (auto tait = target.cTypeAliases.find(item.name);
                           tait != target.cTypeAliases.end()) {
                    exists = true;
                    isPub = true;
                } else if (auto grit = target.genericRecords.find(item.name);
                           grit != target.genericRecords.end()) {
                    exists = true;
                    isPub = grit->second.isPub;
                    declSpan = grit->second.decl->span;
                } else if (auto chit = target.choices.find(item.name); chit != target.choices.end()) {
                    exists = true;
                    isPub = target.choiceIsPub.at(item.name);
                    declSpan = program_.types.getChoice(chit->second).span;
                } else if (auto gchit = target.genericChoices.find(item.name);
                           gchit != target.genericChoices.end()) {
                    exists = true;
                    isPub = gchit->second.isPub;
                    declSpan = gchit->second.decl->span;
                } else if (auto trit = target.traits.find(item.name); trit != target.traits.end()) {
                    exists = true;
                    isPub = target.traitIsPub.at(item.name);
                    declSpan = traits_[trit->second].decl->span;
                } else if (auto fit = target.fnIsPub.find(item.name); fit != target.fnIsPub.end()) {
                    exists = true;
                    isPub = fit->second;
                    for (const auto &af : target.ast->functions) {
                        if (af.name == item.name) {
                            declSpan = af.span;
                            break;
                        }
                    }
                } else if (auto git = target.globalIsPub.find(item.name);
                           git != target.globalIsPub.end()) {
                    exists = true;
                    isPub = git->second;
                    for (const auto &ag : target.ast->externGlobals) {
                        if (ag.name == item.name) {
                            declSpan = ag.span;
                            break;
                        }
                    }
                    for (const auto &as : target.ast->statics) {
                        if (as.name == item.name) {
                            declSpan = as.span;
                            break;
                        }
                    }
                }

                if (!exists) {
                    diags_.error("E2094",
                                 "module '" + target.name + "' has no item named '" + item.name +
                                     "'",
                                 item.span);
                    continue;
                }
                if (!isPub && imp.targetModule != mid) {
                    diags_.error("E2093",
                                 "item '" + item.name + "' in module '" + target.name +
                                     "' is private",
                                 item.span, {DiagnosticNote{"declared here", declSpan}},
                                 {"mark '" + item.name + "' with 'pub' to export it"});
                    continue;
                }
                if (mod.selectiveImports.find(item.name) != mod.selectiveImports.end()) {
                    diags_.error("E2092", "duplicate selective import '" + item.name + "'",
                                 item.span);
                    continue;
                }
                mod.selectiveImports.emplace(item.name,
                                             std::make_pair(imp.targetModule, item.name));
            }
        }
    }
}

void SemanticAnalyzer::evaluateAllConstants() {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        for (const std::string &name : modules_[mid].constOrder) {
            auto it = modules_[mid].consts.find(name);
            if (it != modules_[mid].consts.end() && it->second.state == 0) {
                (void)evaluateConstInModule(mid, name, it->second.decl->nameSpan, false);
            }
        }
    }
}

std::optional<ConstValue> SemanticAnalyzer::evaluateConstInModule(ModuleId modId,
                                                                  const std::string &name,
                                                                  Span useSpan,
                                                                  bool checkVisibility) {
    if (modId >= modules_.size()) {
        return std::nullopt;
    }
    auto it = modules_[modId].consts.find(name);
    if (it == modules_[modId].consts.end()) {
        return std::nullopt;
    }
    ConstEntry &entry = it->second;
    if (checkVisibility && modId != currentModId_ && entry.decl != nullptr && !entry.decl->isPub) {
        diags_.error("E2093",
                     "constant '" + name + "' in module '" + modules_[modId].name + "' is private",
                     useSpan, {DiagnosticNote{"constant declared here", entry.decl->span}},
                     {"mark '" + name + "' with 'pub const' to export it"});
        return std::nullopt;
    }
    if (entry.state == 2) {
        return entry.valid ? std::optional<ConstValue>(entry.value) : std::nullopt;
    }
    if (entry.state == 1) {
        diags_.error("E2075", "cyclic constant definition involving '" + name + "'", useSpan,
                     {DiagnosticNote{"constant declared here", entry.decl->span}});
        entry.state = 2;
        entry.valid = false;
        return std::nullopt;
    }

    entry.state = 1;
    const ModuleId savedMod = currentModId_;
    currentModId_ = modId;

    const ast::ConstDecl &decl = *entry.decl;
    const TypeId declaredTy = decl.type ? resolveType(*decl.type) : TypeRegistry::kError;
    const auto &tr = program_.types;

    if (!tr.isError(declaredTy) && (tr.isNever(declaredTy) || tr.isSlice(declaredTy) ||
                                    tr.isOpaqueRecord(declaredTy))) {
        diags_.error("E2077",
                     "unsupported constant type '" + tr.format(declaredTy) + "'",
                     decl.type ? decl.type->span : decl.span, {},
                     {"constants support primitives, str, fn pointers, arrays, records, and choices"});
        entry.state = 2;
        entry.valid = false;
        currentModId_ = savedMod;
        return std::nullopt;
    }

    auto valOpt = decl.value ? evalConstExpr(*decl.value, declaredTy) : std::nullopt;
    currentModId_ = savedMod;

    if (!valOpt.has_value() || tr.isError(declaredTy)) {
        entry.state = 2;
        entry.valid = false;
        return std::nullopt;
    }
    if (valOpt->type != declaredTy) {
        diags_.error("E2020",
                     "mismatched type in constant '" + decl.name + "': expected '" +
                         tr.format(declaredTy) + "', found '" + tr.format(valOpt->type) + "'",
                     decl.value->span, {}, mismatchHelp(declaredTy, valOpt->type));
        entry.state = 2;
        entry.valid = false;
        return std::nullopt;
    }

    entry.state = 2;
    entry.valid = true;
    entry.value = *valOpt;
    return entry.value;
}

bool SemanticAnalyzer::ensureFnBodyChecked(hir::FnId fnId) {
    if (fnId >= program_.functions.size()) {
        return false;
    }
    if (fnId >= fnBodyState_.size()) {
        fnBodyState_.resize(program_.functions.size(), 0);
    }
    if (fnBodyState_[fnId] == 2) {
        return true;
    }
    if (fnBodyState_[fnId] == 1) {
        return true;
    }
    auto taskIt = fnIdToTaskIdx_.find(fnId);
    if (taskIt == fnIdToTaskIdx_.end()) {
        return program_.functions[fnId].hasBody;
    }
    const BodyCheckTask task = bodyTasks_[taskIt->second];
    fnBodyState_[fnId] = 1;
    auto saved = saveSemaState();
    currentModId_ = task.moduleId;
    currentTaskInstDepth_ = task.instDepth;
    typeParamBindings_ = task.typeParamBindings;
    checkFunctionBody(*task.astFn, fnId, task.selfOwnerType);
    fnBodyState_[fnId] = 2;
    restoreSemaState(std::move(saved));
    return !diags_.hasErrors();
}

void SemanticAnalyzer::drainBodyWorklist() {
    for (size_t idx = 0; idx < bodyTasks_.size(); ++idx) {
        const BodyCheckTask task = bodyTasks_[idx];
        if (task.hirFnId >= fnBodyState_.size()) {
            fnBodyState_.resize(program_.functions.size(), 0);
        }
        if (fnBodyState_[task.hirFnId] == 2) {
            continue;
        }
        fnBodyState_[task.hirFnId] = 1;
        currentModId_ = task.moduleId;
        currentTaskInstDepth_ = task.instDepth;
        typeParamBindings_ = task.typeParamBindings;
        if (task.astTest != nullptr) {
            checkTestBody(*task.astTest, task.hirFnId);
        } else {
            checkFunctionBody(*task.astFn, task.hirFnId, task.selfOwnerType);
        }
        fnBodyState_[task.hirFnId] = 2;
    }
    currentTaskInstDepth_ = 0;
    typeParamBindings_.clear();
}

std::optional<ConstValue> SemanticAnalyzer::evalConstExpr(const ast::Expr &expr,
                                                          std::optional<TypeId> expected) {
    const auto activeTypeBindings = typeParamBindings_;
    const auto activeReflectBindings = reflectBindings_;
    const ModuleId activeMod = currentModId_;
    auto saved = saveSemaState();
    currentModId_ = activeMod;
    typeParamBindings_ = activeTypeBindings;
    reflectBindings_ = activeReflectBindings;

    hir::Function synthFn;
    synthFn.name = "<const>";
    synthFn.isConst = true;
    synthFn.returnType = expected.value_or(TypeRegistry::kUnit);
    syntheticFn_ = &synthFn;
    pushScope();

    const size_t errsBefore = diags_.errorCount();
    hir::ExprPtr hirExpr = checkExpr(expr, expected);
    popScope();

    if (!hirExpr || program_.types.isError(hirExpr->type) || diags_.errorCount() > errsBefore) {
        restoreSemaState(std::move(saved));
        return std::nullopt;
    }

    ConstEvaluator evaluator(
        program_, diags_,
        [this](hir::FnId fnId) { return this->ensureFnBodyChecked(fnId); });
    auto result = evaluator.evaluateExpr(*hirExpr, expr.span);
    restoreSemaState(std::move(saved));
    return result;
}

std::optional<uint64_t> SemanticAnalyzer::resolveArrayLengthExpr(const ast::Expr &lenExpr,
                                                                 Span lenSpan) {
    auto cv = evalConstExpr(lenExpr, TypeRegistry::kI64);
    if (!cv.has_value()) {
        return std::nullopt;
    }
    if (!program_.types.isConcreteInt(cv->type)) {
        diags_.error("E2064",
                     "array length expression must have integer type, found '" +
                         program_.types.format(cv->type) + "'",
                     lenSpan);
        return std::nullopt;
    }
    if (program_.types.isSignedInt(cv->type) && static_cast<int64_t>(cv->intBits) <= 0) {
        diags_.error("E2064", "array length must be positive", lenSpan);
        return std::nullopt;
    }
    const uint64_t len = cv->intBits;
    if (len == 0 || len > kMaxArrayLength) {
        diags_.error("E2064",
                     "array length " + std::to_string(len) + " must be between 1 and " +
                         std::to_string(kMaxArrayLength),
                     lenSpan);
        return std::nullopt;
    }
    return len;
}

void SemanticAnalyzer::resolveAllRecordAndChoiceBodies() {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        const ModuleScope &mod = modules_[mid];
        const ast::Program &astProgram = *mod.ast;

        for (const auto &astRec : astProgram.records) {
            auto it = mod.records.find(astRec.name);
            if (it == mod.records.end()) continue;
            const RecordDef &def = program_.types.getRecord(it->second);
            if (def.span.begin != astRec.span.begin || def.span.end != astRec.span.end ||
                def.span.fileId != astRec.span.fileId) {
                continue;
            }
            if (astRec.isOpaque) {
                continue;
            }
            if (astRec.isExtern && astRec.fields.empty()) {
                diags_.error("E2096",
                             std::string("extern ") + (astRec.isUnion ? "union '" : "record '") +
                                 astRec.name +
                                 (astRec.isUnion
                                      ? "' must declare at least one field"
                                      : "' must declare at least one field; end with ';' for an "
                                        "opaque extern record"),
                             astRec.span);
                continue;
            }

            std::vector<RecordFieldInfo> fields;
            std::unordered_map<std::string, Span> seenFields;
            for (const auto &f : astRec.fields) {
                if (auto fit = seenFields.find(f.name); fit != seenFields.end()) {
                    diags_.error("E2062",
                                 "duplicate field '" + f.name + "' in record '" + astRec.name + "'",
                                 f.nameSpan, {DiagnosticNote{"previous field here", fit->second}});
                    continue;
                }
                seenFields.emplace(f.name, f.nameSpan);

                const TypeId fTy = f.type ? resolveType(*f.type) : TypeRegistry::kError;
                if (program_.types.isNever(fTy)) {
                    diags_.error("E2063", "record field cannot have type 'never'",
                                 f.type ? f.type->span : f.span);
                } else if (program_.types.isZone(fTy)) {
                    diags_.error("E4006", "record field cannot have type 'zone'",
                                 f.type ? f.type->span : f.span);
                } else {
                    (void)checkNotOpaqueByValue(fTy, f.type ? f.type->span : f.span,
                                                "record field");
                }
                if (astRec.isExtern && !program_.types.isError(fTy)) {
                    std::string reason;
                    std::string help;
                    if (!isValidCAbiType(fTy, /*allowArray=*/true, /*allowUnit=*/false, reason,
                                         help)) {
                        std::vector<std::string> helps;
                        if (!help.empty()) helps.push_back(std::move(help));
                        diags_.error("E2095",
                                     "field '" + f.name + "' of extern record '" + astRec.name +
                                         "' is not C ABI compatible: " + reason,
                                     f.type ? f.type->span : f.span, {}, std::move(helps));
                    }
                }
                fields.push_back(RecordFieldInfo{f.name, fTy, f.span});
            }
            program_.types.setRecordFields(it->second, std::move(fields));
        }

        for (const auto &astCh : astProgram.choices) {
            auto it = mod.choices.find(astCh.name);
            if (it == mod.choices.end()) continue;
            const ChoiceDef &def = program_.types.getChoice(it->second);
            if (def.span.begin != astCh.span.begin || def.span.end != astCh.span.end ||
                def.span.fileId != astCh.span.fileId) {
                continue;
            }

            if (astCh.variants.empty()) {
                diags_.error("E2079", "choice '" + astCh.name + "' must declare at least one variant",
                             astCh.span);
            }

            std::vector<ChoiceVariantInfo> variants;
            std::unordered_map<std::string, Span> seenVars;
            for (const auto &v : astCh.variants) {
                if (auto vit = seenVars.find(v.name); vit != seenVars.end()) {
                    diags_.error("E2062",
                                 "duplicate variant '" + v.name + "' in choice '" + astCh.name + "'",
                                 v.nameSpan, {DiagnosticNote{"previous variant here", vit->second}});
                    continue;
                }
                seenVars.emplace(v.name, v.nameSpan);

                ChoiceVariantInfo info;
                info.name = v.name;
                info.kind = v.kind;
                info.span = v.span;

                if (v.kind == VariantKind::Tuple) {
                    info.tuplePayloadType =
                        v.tuplePayloadType ? resolveType(*v.tuplePayloadType) : TypeRegistry::kError;
                    if (program_.types.isNever(info.tuplePayloadType)) {
                        diags_.error("E2063", "choice variant payload cannot have type 'never'",
                                     v.tuplePayloadType ? v.tuplePayloadType->span : v.span);
                    } else {
                        (void)checkNotOpaqueByValue(
                            info.tuplePayloadType,
                            v.tuplePayloadType ? v.tuplePayloadType->span : v.span,
                            "choice variant payload");
                    }
                } else if (v.kind == VariantKind::Record) {
                    std::unordered_map<std::string, Span> seenFields;
                    for (const auto &f : v.fields) {
                        if (auto fit = seenFields.find(f.name); fit != seenFields.end()) {
                            diags_.error("E2062",
                                         "duplicate field '" + f.name + "' in variant '" + astCh.name +
                                             "::" + v.name + "'",
                                         f.nameSpan,
                                         {DiagnosticNote{"previous field here", fit->second}});
                            continue;
                        }
                        seenFields.emplace(f.name, f.nameSpan);
                        const TypeId fTy = f.type ? resolveType(*f.type) : TypeRegistry::kError;
                        if (program_.types.isNever(fTy)) {
                            diags_.error("E2063", "variant field cannot have type 'never'",
                                         f.type ? f.type->span : f.span);
                        } else {
                            (void)checkNotOpaqueByValue(fTy, f.type ? f.type->span : f.span,
                                                        "choice variant field");
                        }
                        info.fields.push_back(RecordFieldInfo{f.name, fTy, f.span});
                    }
                }
                variants.push_back(std::move(info));
            }
            program_.types.setChoiceVariants(it->second, std::move(variants));
        }
    }
}

void SemanticAnalyzer::checkAggregateCycles() {
    // Unified graph nodes: [0 .. numRecords-1] are records, [numRecords .. numRecords+numChoices-1] are choices.
    const size_t numRec = program_.types.records().size();
    const size_t numCh = program_.types.choices().size();
    const size_t total = numRec + numCh;
    std::vector<uint8_t> state(total, 0);

    auto collectDirectValueAggs = [&](TypeId ty, auto &self, std::vector<size_t> &out) -> void {
        const TypeEntry &e = program_.types.get(ty);
        if (e.kind == TypeKind::Record) {
            out.push_back(e.recordId);
        } else if (e.kind == TypeKind::Choice) {
            out.push_back(numRec + e.choiceId);
        } else if (e.kind == TypeKind::Array) {
            self(e.arrayInfo.element, self, out);
        }
        // Pointers and slices carry indirection and break value-containment cycles.
    };

    auto reportCycle = [&](size_t depNode, Span edgeSpan) {
        if (depNode < numRec) {
            RecordDef &rec = program_.types.getRecordMut(static_cast<RecordId>(depNode));
            rec.hasCycle = true;
            const char *kw = rec.isUnion ? "union" : "record";
            diags_.error("E2065", std::string("recursive ") + kw + " '" + rec.name + "' has infinite size",
                         edgeSpan,
                         {DiagnosticNote{std::string(kw) + " '" + rec.name + "' declared here",
                                         rec.span}},
                         {"break the value cycle using a pointer '*" + rec.name + "'"});
        } else {
            ChoiceDef &ch =
                program_.types.getChoiceMut(static_cast<ChoiceId>(depNode - numRec));
            ch.hasCycle = true;
            diags_.error("E2065", "recursive choice '" + ch.name + "' has infinite size", edgeSpan,
                         {DiagnosticNote{"choice '" + ch.name + "' declared here", ch.span}},
                         {"break the value cycle using a pointer '*" + ch.name + "'"});
        }
    };

    auto dfs = [&](size_t node, auto &self) -> bool {
        state[node] = 1;
        std::vector<std::pair<TypeId, Span>> edges;
        if (node < numRec) {
            const RecordDef &rec = program_.types.getRecord(static_cast<RecordId>(node));
            for (const auto &f : rec.fields) {
                edges.emplace_back(f.type, f.span);
            }
        } else {
            const ChoiceDef &ch = program_.types.getChoice(static_cast<ChoiceId>(node - numRec));
            for (const auto &v : ch.variants) {
                if (v.kind == VariantKind::Tuple) {
                    edges.emplace_back(v.tuplePayloadType, v.span);
                } else if (v.kind == VariantKind::Record) {
                    for (const auto &f : v.fields) {
                        edges.emplace_back(f.type, f.span);
                    }
                }
            }
        }

        for (const auto &[ty, sp] : edges) {
            std::vector<size_t> deps;
            collectDirectValueAggs(ty, collectDirectValueAggs, deps);
            for (size_t dep : deps) {
                if (state[dep] == 1) {
                    if (node < numRec) {
                        program_.types.getRecordMut(static_cast<RecordId>(node)).hasCycle = true;
                    } else {
                        program_.types.getChoiceMut(static_cast<ChoiceId>(node - numRec)).hasCycle =
                            true;
                    }
                    reportCycle(dep, sp);
                    return true;
                }
                if (state[dep] == 0 && self(dep, self)) {
                    if (node < numRec) {
                        program_.types.getRecordMut(static_cast<RecordId>(node)).hasCycle = true;
                    } else {
                        program_.types.getChoiceMut(static_cast<ChoiceId>(node - numRec)).hasCycle =
                            true;
                    }
                    return true;
                }
            }
        }
        state[node] = 2;
        return false;
    };

    for (size_t i = 0; i < total; ++i) {
        if (state[i] == 0) {
            (void)dfs(i, dfs);
        }
    }
}

void SemanticAnalyzer::registerAllExternGlobals() {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        ModuleScope &mod = modules_[mid];
        for (const auto &g : mod.ast->externGlobals) {
            if (mod.globals.find(g.name) != mod.globals.end()) {
                diags_.error("E2074", "duplicate extern global declaration '" + g.name + "'",
                             g.nameSpan);
                continue;
            }
            const TypeId gTy = g.type ? resolveType(*g.type) : TypeRegistry::kError;
            if (!program_.types.isError(gTy)) {
                (void)checkNotOpaqueByValue(gTy, g.type ? g.type->span : g.span, "extern global");
                std::string reason;
                std::string help;
                if (!isValidCAbiType(gTy, /*allowArray=*/true, /*allowUnit=*/false, reason, help)) {
                    std::vector<std::string> helps;
                    if (!help.empty()) helps.push_back(std::move(help));
                    diags_.error("E2095",
                                 "extern global '" + g.name + "' is not C ABI compatible: " +
                                     reason,
                                 g.type ? g.type->span : g.span, {}, std::move(helps));
                }
            }
            const hir::GlobalId gid = static_cast<hir::GlobalId>(program_.externGlobals.size());
            if (!program_.types.isError(gTy)) {
                if (auto prev = externGlobalSymbols_.find(g.name);
                    prev != externGlobalSymbols_.end()) {
                    if (!program_.types.isError(prev->second.type) && prev->second.type != gTy) {
                        diags_.error("E2099",
                                     "conflicting extern global declaration for symbol '" + g.name +
                                         "': expected '" +
                                         program_.types.format(prev->second.type) + "', found '" +
                                         program_.types.format(gTy) + "'",
                                     g.nameSpan,
                                     {DiagnosticNote{"previous declaration here", prev->second.span}});
                    }
                } else {
                    externGlobalSymbols_.emplace(g.name, ExternGlobalSymInfo{gid, gTy, g.nameSpan});
                }
            }
            program_.externGlobals.push_back(hir::ExternGlobal{
                gid, /*isExtern=*/true, /*isInternal=*/false, g.name, g.name, gTy, g.isMutable,
                std::nullopt, g.span});
            mod.globals.emplace(g.name, gid);
        }
    }
}

void SemanticAnalyzer::registerAllStatics() {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        ModuleScope &mod = modules_[mid];
        for (const std::string &sName : mod.staticOrder) {
            StaticEntry &se = mod.statics.at(sName);
            const ast::StaticDecl &st = *se.decl;
            if (mod.globals.find(st.name) != mod.globals.end()) {
                diags_.error("E2074", "duplicate global/static declaration '" + st.name + "'",
                             st.nameSpan);
                continue;
            }
            const TypeId gTy = st.type ? resolveType(*st.type) : TypeRegistry::kError;
            if (!program_.types.isError(gTy)) {
                if (program_.types.isNever(gTy) || program_.types.isSlice(gTy)) {
                    diags_.error("E2077",
                                 "unsupported static variable type '" + program_.types.format(gTy) +
                                     "'",
                                 st.type ? st.type->span : st.span);
                } else {
                    (void)checkNotOpaqueByValue(gTy, st.type ? st.type->span : st.span,
                                                "static variable");
                }
            }
            const hir::GlobalId gid = static_cast<hir::GlobalId>(program_.externGlobals.size());
            const std::string irName =
                mod.manglePrefix.empty()
                    ? (st.isPub ? st.name : ("__stag_static$" + st.name))
                    : (mod.manglePrefix + "$static$" + st.name);
            program_.externGlobals.push_back(hir::ExternGlobal{
                gid, /*isExtern=*/false, /*isInternal=*/!st.isPub, st.name, irName, gTy,
                st.isMutable, std::nullopt, st.span});
            mod.globals.emplace(st.name, gid);
            se.globalId = gid;
        }
    }
}

void SemanticAnalyzer::evaluateAllStatics() {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        ModuleScope &mod = modules_[mid];
        for (const std::string &sName : mod.staticOrder) {
            StaticEntry &se = mod.statics.at(sName);
            if (se.globalId == hir::kInvalidGlobalId || se.state == 2) {
                continue;
            }
            se.state = 1;
            const ast::StaticDecl &st = *se.decl;
            const TypeId gTy = program_.externGlobals[se.globalId].type;
            if (program_.types.isError(gTy) || !st.value) {
                se.state = 2;
                continue;
            }
            auto valOpt = evalConstExpr(*st.value, gTy);
            se.state = 2;
            if (!valOpt.has_value()) {
                continue;
            }
            if (valOpt->type != gTy) {
                diags_.error("E2020",
                             "mismatched type in static '" + st.name + "': expected '" +
                                 program_.types.format(gTy) + "', found '" +
                                 program_.types.format(valOpt->type) + "'",
                             st.value->span, {}, mismatchHelp(gTy, valOpt->type));
                continue;
            }
            program_.externGlobals[se.globalId].init = std::move(*valOpt);
        }
    }
}

std::optional<SemanticAnalyzer::TraitId> SemanticAnalyzer::lookupVisibleTrait(
    const std::optional<std::string> &modAlias, const std::string &name, Span useSpan,
    bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto midOpt = lookupModuleAlias(*modAlias);
        if (!midOpt.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*midOpt];
        auto it = target.traits.find(name);
        if (it == target.traits.end()) return std::nullopt;
        if (*midOpt != currentModId_ && !target.traitIsPub.at(name)) {
            if (emitVisibilityError) {
                diags_.error("E2093",
                             "trait '" + name + "' in module '" + target.name + "' is private",
                             useSpan,
                             {DiagnosticNote{"trait declared here", traits_[it->second].decl->span}},
                             {"mark '" + name + "' with 'pub trait' to export it"});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().traits.find(name); it != curMod().traits.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const ModuleScope &target = modules_[sit->second.first];
        if (auto it = target.traits.find(sit->second.second); it != target.traits.end()) {
            return it->second;
        }
    }
    if (name == "Drop" && dropTraitId_ != kInvalidTraitId) {
        return dropTraitId_;
    }
    if (auto opTid = lookupBuiltinOpTrait(name)) {
        return *opTid;
    }
    return std::nullopt;
}

void SemanticAnalyzer::resolveAllTraitSupertraits() {
    for (TraitId tid = 0; tid < traits_.size(); ++tid) {
        auto saved = saveSemaState();
        currentModId_ = traits_[tid].modId;
        const ast::TraitDecl &decl = *traits_[tid].decl;
        std::unordered_set<TraitId> seenSupers;
        for (const auto &supRef : decl.supertraits) {
            const size_t errsBefore = diags_.errorCount();
            auto supOpt = lookupVisibleTrait(supRef.moduleAlias, supRef.name, supRef.span);
            if (!supOpt.has_value()) {
                if (diags_.errorCount() == errsBefore) {
                    diags_.error("E2120", "unknown supertrait '" + supRef.name + "'", supRef.span);
                }
                continue;
            }
            if (seenSupers.insert(*supOpt).second) {
                traits_[tid].supertraits.push_back(*supOpt);
            }
        }
        restoreSemaState(std::move(saved));
    }

    // 3-color DFS cycle detection across supertrait hierarchy (E2126).
    std::vector<uint8_t> color(traits_.size(), 0); // 0=unvisited, 1=visiting, 2=done
    auto dfs = [&](TraitId cur, auto &self) -> bool {
        color[cur] = 1;
        for (TraitId sup : traits_[cur].supertraits) {
            if (color[sup] == 1) {
                diags_.error("E2126",
                             "cyclic supertrait hierarchy involving trait '" + traits_[cur].name +
                                 "' and '" + traits_[sup].name + "'",
                             traits_[cur].decl->nameSpan);
                return false;
            }
            if (color[sup] == 0) {
                if (!self(sup, self)) return false;
            }
        }
        color[cur] = 2;
        return true;
    };
    for (TraitId tid = 0; tid < traits_.size(); ++tid) {
        if (color[tid] == 0) {
            (void)dfs(tid, dfs);
        }
    }
}

void SemanticAnalyzer::registerAllTraitImpls() {
    struct PendingSuperCheck {
        TypeId targetTy;
        TraitId traitId;
        Span span;
    };
    std::vector<PendingSuperCheck> pendingSupers;

    struct PendingConcreteImpl {
        ModuleId mid;
        const ast::OnDecl *onBlk;
        TraitId traitId;
        TypeId targetTy;
    };
    std::vector<PendingConcreteImpl> concreteNoSupers;
    std::vector<PendingConcreteImpl> concreteWithSupers;

    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        const ast::Program &astProg = *modules_[mid].ast;
        for (const auto &onBlk : astProg.onBlocks) {
            if (!onBlk.forTrait.has_value()) {
                continue;
            }
            const ast::TraitRef &trRef = *onBlk.forTrait;
            const size_t errsBefore = diags_.errorCount();
            auto trOpt = lookupVisibleTrait(trRef.moduleAlias, trRef.name, trRef.span);
            if (!trOpt.has_value()) {
                if (diags_.errorCount() == errsBefore) {
                    diags_.error("E2120", "unknown trait '" + trRef.name + "'", trRef.span);
                }
                continue;
            }
            const TraitId traitId = *trOpt;

            if (!onBlk.typeParams.empty()) {
                // Generic trait impl: `on Pair<A: Ord, B: Ord> for Ord { ... }`
                ModuleId originMod = mid;
                std::string originName = onBlk.targetType;
                size_t expectedArity = 0;
                if (auto gr = lookupVisibleGenericRecord(std::nullopt, onBlk.targetType,
                                                         onBlk.targetTypeSpan, false)) {
                    originMod = gr->modId;
                    originName = gr->decl->name;
                    expectedArity = gr->decl->typeParams.size();
                } else if (auto gc = lookupVisibleGenericChoice(std::nullopt, onBlk.targetType,
                                                                onBlk.targetTypeSpan, false)) {
                    originMod = gc->modId;
                    originName = gc->decl->name;
                    expectedArity = gc->decl->typeParams.size();
                } else {
                    diags_.error("E2085",
                                 "cannot implement trait '" + traits_[traitId].name +
                                     "' for generic type '" + onBlk.targetType +
                                     "': no visible generic record or choice with that name",
                                 onBlk.targetTypeSpan);
                    continue;
                }
                if (onBlk.typeParams.size() != expectedArity) {
                    diags_.error("E2101",
                                 "wrong number of generic type parameters on 'on " +
                                     onBlk.targetType + " for " + traits_[traitId].name +
                                     "': expected " + std::to_string(expectedArity) + ", found " +
                                     std::to_string(onBlk.typeParams.size()),
                                 onBlk.targetTypeSpan);
                    continue;
                }
                const std::string originKey = std::to_string(originMod) + "#" + originName;
                genericTraitImpls_[originKey].push_back(
                    GenericTraitImplTemplate{mid, traitId, &onBlk});
                continue;
            }

            // Concrete trait impl: primitive type, concrete record, or concrete choice.
            TypeId targetTy = TypeRegistry::kError;
            if (auto prim = lookupPrimitiveType(onBlk.targetType)) {
                if (program_.types.isNever(*prim)) {
                    diags_.error("E2085", "cannot implement trait for 'never'",
                                 onBlk.targetTypeSpan);
                    continue;
                }
                targetTy = *prim;
            } else if (auto rid = lookupVisibleRecord(std::nullopt, onBlk.targetType,
                                                      onBlk.targetTypeSpan, false)) {
                targetTy = program_.types.getRecord(*rid).typeId;
            } else if (auto cid = lookupVisibleChoice(std::nullopt, onBlk.targetType,
                                                      onBlk.targetTypeSpan, false)) {
                targetTy = program_.types.getChoice(*cid).typeId;
            } else {
                diags_.error("E2085",
                             "unknown target type '" + onBlk.targetType + "' in 'on " +
                                 onBlk.targetType + " for " + traits_[traitId].name + "'",
                             onBlk.targetTypeSpan);
                continue;
            }

            if (traits_[traitId].supertraits.empty()) {
                concreteNoSupers.push_back(PendingConcreteImpl{mid, &onBlk, traitId, targetTy});
            } else {
                concreteWithSupers.push_back(PendingConcreteImpl{mid, &onBlk, traitId, targetTy});
            }
        }
    }

    auto registerBatch = [&](const std::vector<PendingConcreteImpl> &batch) {
        for (const auto &item : batch) {
            currentModId_ = item.mid;
            if (registerConcreteTraitImpl(item.mid, *item.onBlk, item.traitId, item.targetTy, {},
                                          true)) {
                pendingSupers.push_back(
                    PendingSuperCheck{item.targetTy, item.traitId, item.onBlk->span});
            }
        }
    };
    registerBatch(concreteNoSupers);
    registerBatch(concreteWithSupers);

    // Verify supertrait obligations for all concrete impls (declaration-order independent).
    for (const auto &chk : pendingSupers) {
        for (TraitId supId : traits_[chk.traitId].supertraits) {
            if (!ensureTypeSatisfiesTrait(chk.targetTy, supId, chk.span, /*emitError=*/false)) {
                diags_.error("E2125",
                             "type '" + program_.types.format(chk.targetTy) +
                                 "' must implement supertrait '" + traits_[supId].name +
                                 "' required by trait '" + traits_[chk.traitId].name + "'",
                             chk.span,
                             {DiagnosticNote{"trait declared here",
                                             traits_[chk.traitId].decl->span}});
            }
        }
    }
}

bool SemanticAnalyzer::registerConcreteTraitImpl(
    ModuleId implModId, const ast::OnDecl &onBlk, TraitId traitId, TypeId targetTy,
    const std::unordered_map<std::string, TypeId> &paramBindings, bool emitDupError) {
    const uint64_t implKey = makeTraitImplKey(targetTy, traitId);
    if (traitId == dropTraitId_) {
        if (!program_.types.isRecord(targetTy) && !program_.types.isChoice(targetTy)) {
            diags_.error("E2131",
                         "built-in trait 'Drop' can only be implemented for record or choice "
                         "types, found '" +
                             program_.types.format(targetTy) + "'",
                         onBlk.span);
            return false;
        }
        if (program_.types.isUnionRecord(targetTy)) {
            diags_.error("E2131",
                         "cannot implement 'Drop' for extern union '" +
                             program_.types.format(targetTy) + "'",
                         onBlk.span, {},
                         {"untagged unions cannot automatically run destructors"});
            return false;
        }
    }
    if (auto existing = traitImpls_.find(implKey); existing != traitImpls_.end()) {
        if (emitDupError) {
            diags_.error("E2124",
                         "duplicate implementation of trait '" + traits_[traitId].name +
                             "' for type '" + program_.types.format(targetTy) + "'",
                         onBlk.span,
                         {DiagnosticNote{"previous implementation here", existing->second.span}});
        }
        return false;
    }

    const TraitInfo traitCopy = traits_[traitId];
    const ast::TraitDecl &traitDecl = *traitCopy.decl;

    std::unordered_map<std::string, const ast::FnDecl *> traitMethods;
    for (const auto &tm : traitDecl.methods) {
        if (traitMethods.find(tm.name) != traitMethods.end()) {
            diags_.error("E2001",
                         "duplicate method '" + tm.name + "' in trait '" + traitDecl.name + "'",
                         tm.nameSpan);
            continue;
        }
        traitMethods.emplace(tm.name, &tm);
    }

    auto implBindings = paramBindings;
    implBindings["Self"] = targetTy;
    std::unordered_map<std::string, TypeId> traitSelfBindings;
    traitSelfBindings["Self"] = targetTy;

    TraitImplInfo info;
    info.traitId = traitId;
    info.targetType = targetTy;
    info.implModId = implModId;
    info.span = onBlk.span;

    // Resolve and validate associated types (including supertrait associated types for e.g. IndexMut: Index).
    std::unordered_map<std::string, const ast::AssocTypeDecl *> traitAssocDecls;
    for (const auto &at : traitDecl.assocTypes) {
        if (!traitAssocDecls.emplace(at.name, &at).second) {
            diags_.error("E2001",
                         "duplicate associated type '" + at.name + "' in trait '" +
                             traitDecl.name + "'",
                         at.nameSpan);
        }
    }

    // Pull supertrait associated types into Self::* bindings so e.g. `IndexMut` can reference `Self::Output`.
    for (TraitId supId : traitCopy.supertraits) {
        if (ensureTypeSatisfiesTrait(targetTy, supId, onBlk.span, false)) {
            if (auto sit = traitImpls_.find(makeTraitImplKey(targetTy, supId));
                sit != traitImpls_.end()) {
                for (const auto &[aName, aTy] : sit->second.assocTypes) {
                    implBindings["Self::" + aName] = aTy;
                    traitSelfBindings["Self::" + aName] = aTy;
                }
            }
        }
    }

    std::unordered_set<std::string> providedAssocs;
    for (const auto &at : onBlk.assocTypes) {
        if (traitAssocDecls.find(at.name) == traitAssocDecls.end()) {
            diags_.error("E2151",
                         "associated type '" + at.name + "' is not a member of trait '" +
                             traitDecl.name + "'",
                         at.nameSpan, {DiagnosticNote{"trait declared here", traitDecl.span}});
            continue;
        }
        if (!providedAssocs.insert(at.name).second) {
            diags_.error("E2001",
                         "duplicate associated type '" + at.name + "' in implementation of '" +
                             traitDecl.name + "'",
                         at.nameSpan);
            continue;
        }
        TypeId boundTy = TypeRegistry::kError;
        {
            auto saved = saveSemaState();
            currentModId_ = implModId;
            typeParamBindings_ = implBindings;
            boundTy = at.defaultType ? resolveType(*at.defaultType) : TypeRegistry::kError;
            restoreSemaState(std::move(saved));
        }
        info.assocTypes[at.name] = boundTy;
        implBindings["Self::" + at.name] = boundTy;
        traitSelfBindings["Self::" + at.name] = boundTy;
    }

    for (const auto &at : traitDecl.assocTypes) {
        if (providedAssocs.count(at.name)) continue;
        if (at.defaultType != nullptr) {
            TypeId defTy = TypeRegistry::kError;
            {
                auto saved = saveSemaState();
                currentModId_ = traitCopy.modId;
                typeParamBindings_ = traitSelfBindings;
                defTy = resolveType(*at.defaultType);
                restoreSemaState(std::move(saved));
            }
            info.assocTypes[at.name] = defTy;
            implBindings["Self::" + at.name] = defTy;
            traitSelfBindings["Self::" + at.name] = defTy;
        } else {
            diags_.error("E2150",
                         "missing required associated type '" + at.name +
                             "' in implementation of trait '" + traitDecl.name + "' for '" +
                             program_.types.format(targetTy) + "'",
                         onBlk.span,
                         {DiagnosticNote{"associated type declared here", at.span}},
                         {"bind it inside the 'attach' block: 'type " + at.name + " = <Type>'"});
        }
    }

    std::unordered_set<std::string> providedNames;
    for (const auto &mFn : onBlk.methods) {
        auto tmIt = traitMethods.find(mFn.name);
        if (tmIt == traitMethods.end()) {
            diags_.error("E2123",
                         "method '" + mFn.name + "' is not a member of trait '" + traitDecl.name +
                             "'",
                         mFn.nameSpan,
                         {DiagnosticNote{"trait declared here", traitDecl.span}});
            continue;
        }
        if (!providedNames.insert(mFn.name).second) {
            diags_.error("E2001",
                         "duplicate method '" + mFn.name + "' in implementation of trait '" +
                             traitDecl.name + "'",
                         mFn.nameSpan);
            continue;
        }
        const ast::FnDecl &tm = *tmIt->second;
        bool sigOk = true;
        if (mFn.selfKind != tm.selfKind) {
            diags_.error("E2122",
                         "method '" + mFn.name + "' receiver does not match trait '" +
                             traitDecl.name + "'",
                         mFn.nameSpan, {DiagnosticNote{"trait method declared here", tm.span}});
            sigOk = false;
        }
        if (mFn.typeParams.size() != tm.typeParams.size()) {
            diags_.error("E2122",
                         "method '" + mFn.name + "' generic parameter count does not match trait '" +
                             traitDecl.name + "'",
                         mFn.nameSpan, {DiagnosticNote{"trait method declared here", tm.span}});
            sigOk = false;
        }
        if (mFn.params.size() != tm.params.size()) {
            diags_.error("E2122",
                         "method '" + mFn.name + "' parameter count does not match trait '" +
                             traitDecl.name + "': expected " + std::to_string(tm.params.size()) +
                             ", found " + std::to_string(mFn.params.size()),
                         mFn.nameSpan, {DiagnosticNote{"trait method declared here", tm.span}});
            sigOk = false;
        }
        if (tm.isConst && !mFn.isConst) {
            diags_.error("E2122",
                         "method '" + mFn.name + "' must be declared 'const fn' to implement '" +
                             traitDecl.name + "'",
                         mFn.nameSpan, {DiagnosticNote{"trait method declared here", tm.span}});
            sigOk = false;
        }
        if (!sigOk) continue;

        if (!mFn.typeParams.empty()) {
            info.genericMethods.emplace(
                mFn.name, GenericMethodTemplate{implModId, targetTy, &mFn, implBindings, true});
            continue;
        }

        // Resolve trait method's expected signature with Self = targetTy and compare.
        TypeId expectedRet = TypeRegistry::kUnit;
        std::vector<TypeId> expectedParams;
        {
            auto saved = saveSemaState();
            currentModId_ = traitCopy.modId;
            typeParamBindings_ = traitSelfBindings;
            expectedRet = tm.returnType ? resolveType(*tm.returnType) : TypeRegistry::kUnit;
            for (const auto &tp : tm.params) {
                expectedParams.push_back(tp.type ? resolveType(*tp.type) : TypeRegistry::kError);
            }
            restoreSemaState(std::move(saved));
        }

        const hir::FnId fnId =
            instantiateFn(implModId, mFn, implBindings, {}, targetTy, mFn.span, traitId);
        if (fnId == hir::kInvalidFnId) continue;

        const hir::Function &instFn = program_.functions[fnId];
        const size_t selfOff = (mFn.selfKind != ast::SelfKind::None) ? 1U : 0U;
        if (!program_.types.isError(expectedRet) && !program_.types.isError(instFn.returnType) &&
            instFn.returnType != expectedRet) {
            diags_.error("E2122",
                         "method '" + mFn.name + "' return type mismatch for trait '" +
                             traitDecl.name + "': expected '" + program_.types.format(expectedRet) +
                             "', found '" + program_.types.format(instFn.returnType) + "'",
                         mFn.returnType ? mFn.returnType->span : mFn.nameSpan,
                         {DiagnosticNote{"trait method declared here", tm.span}});
        }
        for (size_t i = 0; i < expectedParams.size() && (i + selfOff) < instFn.paramTypes.size();
             ++i) {
            const TypeId actual = instFn.paramTypes[i + selfOff];
            if (!program_.types.isError(expectedParams[i]) && !program_.types.isError(actual) &&
                actual != expectedParams[i]) {
                diags_.error("E2122",
                             "method '" + mFn.name + "' parameter " + std::to_string(i + 1) +
                                 " type mismatch for trait '" + traitDecl.name + "': expected '" +
                                 program_.types.format(expectedParams[i]) + "', found '" +
                                 program_.types.format(actual) + "'",
                             mFn.params[i].span,
                             {DiagnosticNote{"trait method declared here", tm.span}});
            }
        }

        info.methods.emplace(mFn.name, MethodInfo{fnId, mFn.selfKind, true, implModId, mFn.span});
    }

    // Check required methods & instantiate default method bodies.
    for (const auto &tm : traitDecl.methods) {
        if (providedNames.count(tm.name)) continue;
        if (tm.body == nullptr) {
            diags_.error("E2121",
                         "missing required method '" + tm.name + "' in implementation of trait '" +
                             traitDecl.name + "' for '" + program_.types.format(targetTy) + "'",
                         onBlk.span, {DiagnosticNote{"required method declared here", tm.span}});
            continue;
        }
        if (!tm.typeParams.empty()) {
            info.genericMethods.emplace(
                tm.name,
                GenericMethodTemplate{traitCopy.modId, targetTy, &tm, traitSelfBindings, true});
            continue;
        }
        const hir::FnId fnId = instantiateFn(traitCopy.modId, tm, traitSelfBindings, {}, targetTy,
                                             onBlk.span, traitId);
        if (fnId != hir::kInvalidFnId) {
            info.methods.emplace(tm.name,
                                 MethodInfo{fnId, tm.selfKind, true, traitCopy.modId, tm.span});
        }
    }

    if (traitId == dropTraitId_) {
        if (auto dit = info.methods.find("drop"); dit != info.methods.end()) {
            program_.dropImplFns[targetTy] = dit->second.fnId;
        }
    }

    traitImpls_.emplace(implKey, std::move(info));
    typeImplementedTraits_[targetTy].push_back(traitId);
    return true;
}

bool SemanticAnalyzer::ensureTypeSatisfiesTrait(TypeId concreteTy, TraitId traitId, Span useSpan,
                                                bool emitError) {
    if (program_.types.isError(concreteTy) || traitId >= traits_.size()) {
        return true;
    }
    const uint64_t key = makeTraitImplKey(concreteTy, traitId);
    if (traitImpls_.find(key) != traitImpls_.end()) {
        return true;
    }
    if (!activeTraitChecks_.insert(key).second) {
        return false;
    }

    bool satisfied = false;
    std::string originKey;
    std::vector<TypeId> originArgs;
    if (program_.types.isRecord(concreteTy)) {
        const RecordDef &rd = program_.types.getRecord(program_.types.get(concreteTy).recordId);
        if (rd.isGenericInstantiation) {
            originKey = std::to_string(rd.genericOriginMod) + "#" + rd.genericOriginName;
            originArgs = rd.genericTypeArgs;
        }
    } else if (program_.types.isChoice(concreteTy)) {
        const ChoiceDef &cd = program_.types.getChoice(program_.types.get(concreteTy).choiceId);
        if (cd.isGenericInstantiation) {
            originKey = std::to_string(cd.genericOriginMod) + "#" + cd.genericOriginName;
            originArgs = cd.genericTypeArgs;
        }
    }

    if (!originKey.empty()) {
        if (auto it = genericTraitImpls_.find(originKey); it != genericTraitImpls_.end()) {
            const auto templates = it->second;
            for (const auto &gt : templates) {
                if (gt.traitId != traitId) continue;
                if (gt.decl->typeParams.size() != originArgs.size()) continue;
                if (!checkGenericBounds(gt.implModId, gt.decl->typeParams, originArgs, useSpan,
                                        /*emitError=*/false)) {
                    continue;
                }
                // Also verify supertraits for this concrete instantiation.
                bool supersOk = true;
                for (TraitId supId : traits_[traitId].supertraits) {
                    if (!ensureTypeSatisfiesTrait(concreteTy, supId, useSpan,
                                                  /*emitError=*/false)) {
                        supersOk = false;
                        break;
                    }
                }
                if (!supersOk) continue;

                std::unordered_map<std::string, TypeId> ownerBinds;
                for (size_t i = 0; i < gt.decl->typeParams.size(); ++i) {
                    ownerBinds.emplace(gt.decl->typeParams[i].name, originArgs[i]);
                }
                if (registerConcreteTraitImpl(gt.implModId, *gt.decl, traitId, concreteTy,
                                              ownerBinds, /*emitDupError=*/false)) {
                    satisfied = true;
                    break;
                }
            }
        }
    }

    activeTraitChecks_.erase(key);
    if (!satisfied && emitError) {
        diags_.error("E2125",
                     "type '" + program_.types.format(concreteTy) + "' does not implement trait '" +
                         traits_[traitId].name + "'",
                     useSpan, {DiagnosticNote{"trait declared here", traits_[traitId].decl->span}},
                     {"implement it with 'on " + program_.types.format(concreteTy) + " for " +
                      traits_[traitId].name + " { ... }'"});
    }
    return satisfied;
}

void SemanticAnalyzer::ensureAllGenericTraitImplsFor(TypeId concreteTy) {
    std::string originKey;
    if (program_.types.isRecord(concreteTy)) {
        const RecordDef &rd = program_.types.getRecord(program_.types.get(concreteTy).recordId);
        if (rd.isGenericInstantiation) {
            originKey = std::to_string(rd.genericOriginMod) + "#" + rd.genericOriginName;
        }
    } else if (program_.types.isChoice(concreteTy)) {
        const ChoiceDef &cd = program_.types.getChoice(program_.types.get(concreteTy).choiceId);
        if (cd.isGenericInstantiation) {
            originKey = std::to_string(cd.genericOriginMod) + "#" + cd.genericOriginName;
        }
    }
    if (originKey.empty()) return;
    auto it = genericTraitImpls_.find(originKey);
    if (it == genericTraitImpls_.end()) return;
    const auto templates = it->second;
    for (const auto &gt : templates) {
        (void)ensureTypeSatisfiesTrait(concreteTy, gt.traitId, gt.decl->span, /*emitError=*/false);
    }
}

bool SemanticAnalyzer::checkGenericBounds(ModuleId defMod,
                                          const std::vector<ast::GenericParam> &params,
                                          const std::vector<TypeId> &concreteArgs, Span useSpan,
                                          bool emitError) {
    if (deferGenericBoundChecks_) {
        bool hasAnyBound = false;
        for (size_t i = 0; i < params.size() && i < concreteArgs.size(); ++i) {
            if (!params[i].bounds.empty()) {
                hasAnyBound = true;
                break;
            }
        }
        if (hasAnyBound && emitError) {
            deferredBoundChecks_.push_back(
                DeferredBoundCheck{defMod, &params, concreteArgs, useSpan});
        }
        return true;
    }
    bool allOk = true;
    for (size_t i = 0; i < params.size() && i < concreteArgs.size(); ++i) {
        if (params[i].bounds.empty()) continue;
        for (const auto &bRef : params[i].bounds) {
            auto saved = saveSemaState();
            currentModId_ = defMod;
            const size_t errsBefore = diags_.errorCount();
            auto trOpt = lookupVisibleTrait(bRef.moduleAlias, bRef.name, bRef.span, emitError);
            restoreSemaState(std::move(saved));
            if (!trOpt.has_value()) {
                if (emitError && diags_.errorCount() == errsBefore) {
                    diags_.error("E2120", "unknown trait '" + bRef.name + "' in generic bound",
                                 bRef.span);
                }
                allOk = false;
                continue;
            }
            if (!ensureTypeSatisfiesTrait(concreteArgs[i], *trOpt, useSpan, emitError)) {
                allOk = false;
            }
        }
    }
    return allOk;
}

std::string SemanticAnalyzer::makeInstKey(ModuleId modId, const std::string &name,
                                          const std::vector<TypeId> &args, TypeId ownerTy,
                                          TraitId traitId) const {
    std::string key = std::to_string(modId) + "#" + std::to_string(ownerTy) + "#" +
                      std::to_string(traitId) + "#" + name + "<";
    for (size_t i = 0; i < args.size(); ++i) {
        if (i > 0) key += ",";
        key += std::to_string(args[i]);
    }
    key += ">";
    return key;
}

std::string SemanticAnalyzer::formatGenericDisplayName(const std::string &baseName,
                                                       const std::vector<TypeId> &args) const {
    std::string s = baseName + "<";
    for (size_t i = 0; i < args.size(); ++i) {
        if (i > 0) s += ", ";
        s += program_.types.format(args[i]);
    }
    s += ">";
    return s;
}

std::string SemanticAnalyzer::makeMangledInstName(ModuleId modId, const std::string &baseName,
                                                  const std::vector<TypeId> &args,
                                                  TypeId /*ownerTy*/) {
    std::string s = "__stag_g" + std::to_string(nextInstMangleId_++) + "_m" +
                    std::to_string(modId) + "_" + baseName;
    for (TypeId t : args) {
        s += "_t" + std::to_string(t);
    }
    return s;
}

std::optional<SemanticAnalyzer::GenericRecordTemplate>
SemanticAnalyzer::lookupVisibleGenericRecord(const std::optional<std::string> &modAlias,
                                             const std::string &name, Span useSpan,
                                             bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto midOpt = lookupModuleAlias(*modAlias);
        if (!midOpt.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*midOpt];
        auto it = target.genericRecords.find(name);
        if (it == target.genericRecords.end()) return std::nullopt;
        if (*midOpt != currentModId_ && !it->second.isPub) {
            if (emitVisibilityError) {
                diags_.error("E2093",
                             "generic record '" + name + "' in module '" + target.name +
                                 "' is private",
                             useSpan,
                             {DiagnosticNote{"declared here", it->second.decl->span}});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().genericRecords.find(name); it != curMod().genericRecords.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const ModuleScope &target = modules_[sit->second.first];
        if (auto it = target.genericRecords.find(sit->second.second);
            it != target.genericRecords.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

std::optional<SemanticAnalyzer::GenericChoiceTemplate>
SemanticAnalyzer::lookupVisibleGenericChoice(const std::optional<std::string> &modAlias,
                                             const std::string &name, Span useSpan,
                                             bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto midOpt = lookupModuleAlias(*modAlias);
        if (!midOpt.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*midOpt];
        auto it = target.genericChoices.find(name);
        if (it == target.genericChoices.end()) return std::nullopt;
        if (*midOpt != currentModId_ && !it->second.isPub) {
            if (emitVisibilityError) {
                diags_.error("E2093",
                             "generic choice '" + name + "' in module '" + target.name +
                                 "' is private",
                             useSpan,
                             {DiagnosticNote{"declared here", it->second.decl->span}});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().genericChoices.find(name); it != curMod().genericChoices.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const ModuleScope &target = modules_[sit->second.first];
        if (auto it = target.genericChoices.find(sit->second.second);
            it != target.genericChoices.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

std::optional<SemanticAnalyzer::GenericFnTemplate>
SemanticAnalyzer::lookupVisibleGenericFn(const std::optional<std::string> &modAlias,
                                         const std::string &name, Span useSpan,
                                         bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto midOpt = lookupModuleAlias(*modAlias);
        if (!midOpt.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*midOpt];
        auto it = target.genericFns.find(name);
        if (it == target.genericFns.end()) return std::nullopt;
        if (*midOpt != currentModId_ && !it->second.isPub) {
            if (emitVisibilityError) {
                diags_.error("E2093",
                             "generic function '" + name + "' in module '" + target.name +
                                 "' is private",
                             useSpan,
                             {DiagnosticNote{"declared here", it->second.decl->span}});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().genericFns.find(name); it != curMod().genericFns.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const ModuleScope &target = modules_[sit->second.first];
        if (auto it = target.genericFns.find(sit->second.second);
            it != target.genericFns.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

RecordId SemanticAnalyzer::instantiateRecord(const GenericRecordTemplate &tpl,
                                             const std::vector<TypeId> &typeArgs, Span useSpan) {
    const ast::RecordDecl &astRec = *tpl.decl;
    const std::string key = makeInstKey(tpl.modId, astRec.name, typeArgs);
    if (auto it = recordInstCache_.find(key); it != recordInstCache_.end()) {
        return it->second;
    }
    if (!checkGenericBounds(tpl.modId, astRec.typeParams, typeArgs, useSpan, true)) {
        return kInvalidRecordId;
    }
    const uint32_t effectiveDepth = currentTaskInstDepth_ + instantiationDepth_;
    if (effectiveDepth >= kMaxInstantiationDepth ||
        totalInstantiations_ >= kMaxTotalInstantiations) {
        diags_.error("E2105",
                     "maximum generic instantiation depth (" +
                         std::to_string(kMaxInstantiationDepth) + ") exceeded while instantiating '" +
                         formatGenericDisplayName(astRec.name, typeArgs) + "'",
                     useSpan);
        return kInvalidRecordId;
    }
    ++totalInstantiations_;

    const std::string dispName = formatGenericDisplayName(astRec.name, typeArgs);
    const std::string irName = makeMangledInstName(tpl.modId, astRec.name, typeArgs);
    const RecordId rid = program_.types.registerRecord(
        dispName, astRec.span, irName, /*isExtern=*/false, /*isOpaque=*/false,
        /*isUnion=*/false, astRec.isPacked);
    {
        RecordDef &def = program_.types.getRecordMut(rid);
        def.isGenericInstantiation = true;
        def.genericOriginMod = tpl.modId;
        def.genericOriginName = astRec.name;
        def.genericTypeArgs = typeArgs;
    }
    recordInstCache_.emplace(key, rid);

    ++instantiationDepth_;
    auto saved = saveSemaState();
    currentModId_ = tpl.modId;
    for (size_t i = 0; i < astRec.typeParams.size() && i < typeArgs.size(); ++i) {
        typeParamBindings_.emplace(astRec.typeParams[i].name, typeArgs[i]);
    }

    std::vector<RecordFieldInfo> fields;
    std::unordered_map<std::string, Span> seenFields;
    for (const auto &f : astRec.fields) {
        if (auto fit = seenFields.find(f.name); fit != seenFields.end()) {
            diags_.error("E2062",
                         "duplicate field '" + f.name + "' in record '" + dispName + "'",
                         f.nameSpan, {DiagnosticNote{"previous field here", fit->second}});
            continue;
        }
        seenFields.emplace(f.name, f.nameSpan);
        const TypeId fTy = f.type ? resolveType(*f.type) : TypeRegistry::kError;
        if (program_.types.isNever(fTy)) {
            diags_.error("E2063", "record field cannot have type 'never'",
                         f.type ? f.type->span : f.span);
        } else {
            (void)checkNotOpaqueByValue(fTy, f.type ? f.type->span : f.span, "record field");
        }
        fields.push_back(RecordFieldInfo{f.name, fTy, f.span});
    }
    program_.types.setRecordFields(rid, std::move(fields));

    // Check value-containment cycle for this newly instantiated record (e.g. `record Bad<T> { x: Bad<T> }`).
    checkAggregateCycles();
    program_.types.computeAggregateLayoutFlags();

    const TypeId concreteOwnerTy = program_.types.getRecord(rid).typeId;
    attachGenericOnMethods(tpl.modId, astRec.name, concreteOwnerTy, typeArgs);
    if (dropTraitId_ != kInvalidTraitId) {
        (void)ensureTypeSatisfiesTrait(concreteOwnerTy, dropTraitId_, useSpan, false);
    }

    restoreSemaState(std::move(saved));
    --instantiationDepth_;
    return rid;
}

ChoiceId SemanticAnalyzer::instantiateChoice(const GenericChoiceTemplate &tpl,
                                             const std::vector<TypeId> &typeArgs, Span useSpan) {
    const ast::ChoiceDecl &astCh = *tpl.decl;
    const std::string key = makeInstKey(tpl.modId, astCh.name, typeArgs);
    if (auto it = choiceInstCache_.find(key); it != choiceInstCache_.end()) {
        return it->second;
    }
    if (!checkGenericBounds(tpl.modId, astCh.typeParams, typeArgs, useSpan, true)) {
        return kInvalidChoiceId;
    }
    const uint32_t effectiveDepth = currentTaskInstDepth_ + instantiationDepth_;
    if (effectiveDepth >= kMaxInstantiationDepth ||
        totalInstantiations_ >= kMaxTotalInstantiations) {
        diags_.error("E2105",
                     "maximum generic instantiation depth (" +
                         std::to_string(kMaxInstantiationDepth) + ") exceeded while instantiating '" +
                         formatGenericDisplayName(astCh.name, typeArgs) + "'",
                     useSpan);
        return kInvalidChoiceId;
    }
    ++totalInstantiations_;

    const std::string dispName = formatGenericDisplayName(astCh.name, typeArgs);
    const std::string irName = makeMangledInstName(tpl.modId, astCh.name, typeArgs);
    const ChoiceId cid = program_.types.registerChoice(dispName, astCh.span, irName);
    {
        ChoiceDef &def = program_.types.getChoiceMut(cid);
        def.isGenericInstantiation = true;
        def.genericOriginMod = tpl.modId;
        def.genericOriginName = astCh.name;
        def.genericTypeArgs = typeArgs;
    }
    choiceInstCache_.emplace(key, cid);

    ++instantiationDepth_;
    auto saved = saveSemaState();
    currentModId_ = tpl.modId;
    for (size_t i = 0; i < astCh.typeParams.size() && i < typeArgs.size(); ++i) {
        typeParamBindings_.emplace(astCh.typeParams[i].name, typeArgs[i]);
    }

    if (astCh.variants.empty()) {
        diags_.error("E2079", "choice '" + dispName + "' must declare at least one variant",
                     astCh.span);
    }
    std::vector<ChoiceVariantInfo> variants;
    std::unordered_map<std::string, Span> seenVars;
    for (const auto &v : astCh.variants) {
        if (auto vit = seenVars.find(v.name); vit != seenVars.end()) {
            diags_.error("E2062",
                         "duplicate variant '" + v.name + "' in choice '" + dispName + "'",
                         v.nameSpan, {DiagnosticNote{"previous variant here", vit->second}});
            continue;
        }
        seenVars.emplace(v.name, v.nameSpan);
        ChoiceVariantInfo info;
        info.name = v.name;
        info.kind = v.kind;
        info.span = v.span;
        if (v.kind == VariantKind::Tuple) {
            info.tuplePayloadType =
                v.tuplePayloadType ? resolveType(*v.tuplePayloadType) : TypeRegistry::kError;
            if (program_.types.isNever(info.tuplePayloadType)) {
                diags_.error("E2063", "choice variant payload cannot have type 'never'",
                             v.tuplePayloadType ? v.tuplePayloadType->span : v.span);
            } else {
                (void)checkNotOpaqueByValue(info.tuplePayloadType,
                                            v.tuplePayloadType ? v.tuplePayloadType->span : v.span,
                                            "choice variant payload");
            }
        } else if (v.kind == VariantKind::Record) {
            std::unordered_map<std::string, Span> seenFields;
            for (const auto &f : v.fields) {
                if (auto fit = seenFields.find(f.name); fit != seenFields.end()) {
                    diags_.error("E2062",
                                 "duplicate field '" + f.name + "' in variant '" + dispName +
                                     "::" + v.name + "'",
                                 f.nameSpan, {DiagnosticNote{"previous field here", fit->second}});
                    continue;
                }
                seenFields.emplace(f.name, f.nameSpan);
                const TypeId fTy = f.type ? resolveType(*f.type) : TypeRegistry::kError;
                if (program_.types.isNever(fTy)) {
                    diags_.error("E2063", "variant field cannot have type 'never'",
                                 f.type ? f.type->span : f.span);
                } else {
                    (void)checkNotOpaqueByValue(fTy, f.type ? f.type->span : f.span,
                                                "choice variant field");
                }
                info.fields.push_back(RecordFieldInfo{f.name, fTy, f.span});
            }
        }
        variants.push_back(std::move(info));
    }
    program_.types.setChoiceVariants(cid, std::move(variants));
    checkAggregateCycles();
    program_.types.computeAggregateLayoutFlags();

    const TypeId concreteOwnerTy = program_.types.getChoice(cid).typeId;
    attachGenericOnMethods(tpl.modId, astCh.name, concreteOwnerTy, typeArgs);
    if (dropTraitId_ != kInvalidTraitId) {
        (void)ensureTypeSatisfiesTrait(concreteOwnerTy, dropTraitId_, useSpan, false);
    }

    restoreSemaState(std::move(saved));
    --instantiationDepth_;
    return cid;
}

void SemanticAnalyzer::attachGenericOnMethods(ModuleId originMod, const std::string &originName,
                                              TypeId concreteOwnerTy,
                                              const std::vector<TypeId> &ownerTypeArgs) {
    if (originMod >= modules_.size()) return;
    auto onIt = modules_[originMod].genericOnBlocks.find(originName);
    if (onIt == modules_[originMod].genericOnBlocks.end()) return;
    const auto onTpls = onIt->second;

    for (const auto &onTpl : onTpls) {
        const ast::OnDecl &onBlk = *onTpl.decl;
        if (!checkGenericBounds(originMod, onBlk.typeParams, ownerTypeArgs, onBlk.span,
                                /*emitError=*/false)) {
            continue;
        }
        std::unordered_map<std::string, TypeId> ownerBindings;
        for (size_t i = 0; i < onBlk.typeParams.size() && i < ownerTypeArgs.size(); ++i) {
            ownerBindings.emplace(onBlk.typeParams[i].name, ownerTypeArgs[i]);
        }
        ownerBindings["Self"] = concreteOwnerTy;

        for (const auto &mFn : onBlk.methods) {
            if (!mFn.typeParams.empty()) {
                if (typeGenericMethods_[concreteOwnerTy].find(mFn.name) !=
                        typeGenericMethods_[concreteOwnerTy].end() ||
                    typeMethods_[concreteOwnerTy].find(mFn.name) !=
                        typeMethods_[concreteOwnerTy].end()) {
                    diags_.error("E2001",
                                 "duplicate method '" + mFn.name + "' on type '" +
                                     program_.types.format(concreteOwnerTy) + "'",
                                 mFn.nameSpan);
                    continue;
                }
                typeGenericMethods_[concreteOwnerTy].emplace(
                    mFn.name, GenericMethodTemplate{originMod, concreteOwnerTy, &mFn,
                                                    ownerBindings, mFn.isPub});
                continue;
            }
            if (typeMethods_[concreteOwnerTy].find(mFn.name) !=
                    typeMethods_[concreteOwnerTy].end() ||
                typeGenericMethods_[concreteOwnerTy].find(mFn.name) !=
                    typeGenericMethods_[concreteOwnerTy].end()) {
                diags_.error("E2001",
                             "duplicate method '" + mFn.name + "' on type '" +
                                 program_.types.format(concreteOwnerTy) + "'",
                             mFn.nameSpan);
                continue;
            }
            const hir::FnId fnId =
                instantiateFn(originMod, mFn, ownerBindings, {}, concreteOwnerTy, mFn.span);
            if (fnId != hir::kInvalidFnId) {
                typeMethods_[concreteOwnerTy].emplace(
                    mFn.name, MethodInfo{fnId, mFn.selfKind, mFn.isPub, originMod, mFn.span});
            }
        }
    }
}

hir::FnId SemanticAnalyzer::instantiateFn(ModuleId defMod, const ast::FnDecl &astFn,
                                          const std::unordered_map<std::string, TypeId> &bindings,
                                          const std::vector<TypeId> &fnTypeArgs,
                                          TypeId selfOwnerType, Span useSpan, TraitId traitId) {
    const std::string key = makeInstKey(defMod, astFn.name, fnTypeArgs, selfOwnerType, traitId);
    if (auto it = fnInstCache_.find(key); it != fnInstCache_.end()) {
        return it->second;
    }
    if (!fnTypeArgs.empty() &&
        !checkGenericBounds(defMod, astFn.typeParams, fnTypeArgs, useSpan, true)) {
        return hir::kInvalidFnId;
    }
    const uint32_t effectiveDepth = currentTaskInstDepth_ + instantiationDepth_;
    if (effectiveDepth >= kMaxInstantiationDepth ||
        totalInstantiations_ >= kMaxTotalInstantiations) {
        diags_.error("E2105",
                     "maximum generic instantiation depth (" +
                         std::to_string(kMaxInstantiationDepth) + ") exceeded while instantiating '" +
                         astFn.name + "'",
                     useSpan);
        return hir::kInvalidFnId;
    }
    ++totalInstantiations_;

    ++instantiationDepth_;
    const uint32_t nextTaskDepth = effectiveDepth + 1;
    auto saved = saveSemaState();
    currentModId_ = defMod;
    typeParamBindings_ = bindings;
    if (selfOwnerType != TypeRegistry::kError) {
        typeParamBindings_["Self"] = selfOwnerType;
    }
    const auto taskBindings = typeParamBindings_;

    hir::Function hirFn;
    hirFn.isExtern = false;
    hirFn.isConst = astFn.isConst;
    hirFn.hasBody = (astFn.body != nullptr);
    hirFn.isVariadic = false;
    hirFn.isInternal = true;
    hirFn.callingConv = CallingConv::Stag;
    std::string dispBase =
        (selfOwnerType != TypeRegistry::kError)
            ? (program_.types.format(selfOwnerType) + "::" + astFn.name)
            : astFn.name;
    hirFn.name =
        fnTypeArgs.empty() ? dispBase : formatGenericDisplayName(dispBase, fnTypeArgs);
    hirFn.irName = makeMangledInstName(defMod, astFn.name, fnTypeArgs, selfOwnerType);
    hirFn.span = astFn.span;

    hirFn.returnType = astFn.returnType ? resolveType(*astFn.returnType) : TypeRegistry::kUnit;
    if (program_.types.isZone(hirFn.returnType)) {
        diags_.error("E4006", "function cannot return a lexical zone handle",
                     astFn.returnType ? astFn.returnType->span : astFn.nameSpan);
    }
    (void)checkNotOpaqueByValue(hirFn.returnType,
                                astFn.returnType ? astFn.returnType->span : astFn.nameSpan,
                                "function return type");

    if (selfOwnerType != TypeRegistry::kError) {
        if (astFn.selfKind == ast::SelfKind::Value || astFn.selfKind == ast::SelfKind::MutValue) {
            (void)checkNotOpaqueByValue(selfOwnerType, astFn.nameSpan, "method receiver 'self'");
            hirFn.paramTypes.push_back(selfOwnerType);
            hirFn.paramNoAlias.push_back(false);
        } else if (astFn.selfKind == ast::SelfKind::Ref) {
            hirFn.paramTypes.push_back(program_.types.getPointer(selfOwnerType, false));
            hirFn.paramNoAlias.push_back(false);
        } else if (astFn.selfKind == ast::SelfKind::MutRef) {
            hirFn.paramTypes.push_back(program_.types.getPointer(selfOwnerType, true));
            hirFn.paramNoAlias.push_back(false);
        }
    }

    std::unordered_map<std::string, Span> seenParams;
    for (const auto &param : astFn.params) {
        if (auto pit = seenParams.find(param.name); pit != seenParams.end()) {
            diags_.error("E2002", "duplicate parameter name '" + param.name + "'", param.nameSpan,
                         {DiagnosticNote{"previous parameter here", pit->second}});
        } else {
            seenParams.emplace(param.name, param.nameSpan);
        }
        const TypeId pTy = param.type ? resolveType(*param.type) : TypeRegistry::kError;
        if (program_.types.isNever(pTy)) {
            diags_.error("E2003", "function parameter cannot have type 'never'",
                         param.type ? param.type->span : param.span);
        } else if (program_.types.isZone(pTy)) {
            if (param.isMutable) {
                diags_.error("E4006", "borrowed zone parameter cannot be marked 'var'", param.span);
            }
            if (astFn.isConst) {
                diags_.error("E4006", "'const func' cannot take a 'zone' parameter", param.span);
            }
        } else {
            (void)checkNotOpaqueByValue(pTy, param.type ? param.type->span : param.span,
                                        "function parameter");
        }
        bool isManualNoAlias = false;
        if (param.isNoAlias) {
            if (requireLowLevel(param.noAliasSpan, "@noalias")) {
                if (!program_.types.isError(pTy) && !program_.types.isPointer(pTy) &&
                    !program_.types.isSlice(pTy)) {
                    diags_.error("E7002",
                                 "'@noalias' parameter '" + param.name +
                                     "' must have a pointer or slice type, found '" +
                                     program_.types.format(pTy) + "'",
                                 param.noAliasSpan);
                } else {
                    isManualNoAlias = true;
                }
            }
        }
        hirFn.paramTypes.push_back(pTy);
        hirFn.paramNoAlias.push_back(isManualNoAlias);
    }

    // Assign FnId right before push_back so nested resolveType instantiations cannot shift it!
    const hir::FnId id = static_cast<hir::FnId>(program_.functions.size());
    hirFn.id = id;
    program_.functions.push_back(std::move(hirFn));
    if (fnBodyState_.size() <= id) {
        fnBodyState_.resize(id + 1, 0);
    }
    fnParamMeta_[id] = FnParamMeta{defMod, &astFn, taskBindings};
    fnInstCache_.emplace(key, id);

    if (astFn.body != nullptr) {
        const size_t taskIdx = bodyTasks_.size();
        bodyTasks_.push_back(
            BodyCheckTask{defMod, &astFn, id, selfOwnerType, taskBindings, nextTaskDepth});
        fnIdToTaskIdx_.emplace(id, taskIdx);
    }

    restoreSemaState(std::move(saved));
    --instantiationDepth_;
    return id;
}

bool SemanticAnalyzer::unifyTypePattern(
    const ast::TypeExpr &pattern, TypeId concrete, const std::vector<ast::GenericParam> &params,
    ModuleId patternMod, std::vector<std::optional<TypeId>> &inferred,
    const std::unordered_map<std::string, TypeId> &fixedBindings) const {
    const auto &tr = program_.types;
    if (tr.isError(concrete) || tr.isNever(concrete)) {
        return true;
    }
    return std::visit(
        [&](const auto &node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, ast::NamedTypeExpr>) {
                if (!node.moduleAlias.has_value() && node.typeArgs.empty()) {
                    for (size_t i = 0; i < params.size(); ++i) {
                        if (params[i].name == node.name) {
                            if (!inferred[i].has_value()) {
                                inferred[i] = concrete;
                                return true;
                            }
                            return *inferred[i] == concrete;
                        }
                    }
                    if (auto fit = fixedBindings.find(node.name); fit != fixedBindings.end()) {
                        return fit->second == concrete;
                    }
                }
                // Match generic record or choice instantiations structurally: `Option<T>` vs `Option<i64>`
                if (!node.typeArgs.empty()) {
                    ModuleId targetMod = patternMod;
                    std::string targetName = node.name;
                    if (node.moduleAlias.has_value()) {
                        auto mit = modules_[patternMod].aliasToModule.find(*node.moduleAlias);
                        if (mit != modules_[patternMod].aliasToModule.end()) {
                            targetMod = mit->second;
                        } else if (auto fit =
                                       modules_[patternMod].fullPathToModule.find(*node.moduleAlias);
                                   fit != modules_[patternMod].fullPathToModule.end()) {
                            targetMod = fit->second;
                        } else {
                            return false;
                        }
                    } else if (auto sit = modules_[patternMod].selectiveImports.find(node.name);
                               sit != modules_[patternMod].selectiveImports.end()) {
                        targetMod = sit->second.first;
                        targetName = sit->second.second;
                    }
                    if (tr.isRecord(concrete)) {
                        const RecordDef &rd = tr.getRecord(tr.get(concrete).recordId);
                        if (!rd.isGenericInstantiation || rd.genericOriginMod != targetMod ||
                            rd.genericOriginName != targetName ||
                            rd.genericTypeArgs.size() != node.typeArgs.size()) {
                            return false;
                        }
                        for (size_t i = 0; i < node.typeArgs.size(); ++i) {
                            if (!unifyTypePattern(*node.typeArgs[i], rd.genericTypeArgs[i], params,
                                                  patternMod, inferred, fixedBindings)) {
                                return false;
                            }
                        }
                        return true;
                    }
                    if (tr.isChoice(concrete)) {
                        const ChoiceDef &cd = tr.getChoice(tr.get(concrete).choiceId);
                        if (!cd.isGenericInstantiation || cd.genericOriginMod != targetMod ||
                            cd.genericOriginName != targetName ||
                            cd.genericTypeArgs.size() != node.typeArgs.size()) {
                            return false;
                        }
                        for (size_t i = 0; i < node.typeArgs.size(); ++i) {
                            if (!unifyTypePattern(*node.typeArgs[i], cd.genericTypeArgs[i], params,
                                                  patternMod, inferred, fixedBindings)) {
                                return false;
                            }
                        }
                        return true;
                    }
                }
                return true;
            } else if constexpr (std::is_same_v<T, ast::PtrTypeExpr>) {
                if (!tr.isPointer(concrete) || !node.pointee) return false;
                return unifyTypePattern(*node.pointee, tr.get(concrete).ptrInfo.pointee, params,
                                        patternMod, inferred, fixedBindings);
            } else if constexpr (std::is_same_v<T, ast::SliceTypeExpr>) {
                if (!tr.isSlice(concrete) || !node.element) return false;
                return unifyTypePattern(*node.element, tr.get(concrete).sliceInfo.element, params,
                                        patternMod, inferred, fixedBindings);
            } else if constexpr (std::is_same_v<T, ast::ArrayTypeExpr>) {
                if (!tr.isArray(concrete) || !node.element) return false;
                return unifyTypePattern(*node.element, tr.get(concrete).arrayInfo.element, params,
                                        patternMod, inferred, fixedBindings);
            } else if constexpr (std::is_same_v<T, ast::VectorTypeExpr>) {
                if (!tr.isVector(concrete) || !node.element) return false;
                return unifyTypePattern(*node.element, tr.get(concrete).vecInfo.element, params,
                                        patternMod, inferred, fixedBindings);
            } else if constexpr (std::is_same_v<T, ast::TupleTypeExpr>) {
                if (!tr.isTuple(concrete)) return false;
                const auto &elems = tr.get(concrete).tupleInfo.elements;
                if (elems.size() != node.elements.size()) return false;
                for (size_t i = 0; i < node.elements.size(); ++i) {
                    if (node.elements[i] &&
                        !unifyTypePattern(*node.elements[i], elems[i], params, patternMod, inferred,
                                          fixedBindings)) {
                        return false;
                    }
                }
                return true;
            } else if constexpr (std::is_same_v<T, ast::ErrorUnionTypeExpr>) {
                if (!tr.isErrorUnion(concrete)) return false;
                const auto &members = tr.getChoice(tr.get(concrete).choiceId).errorUnionMembers;
                if (members.size() != node.members.size()) return false;
                for (size_t i = 0; i < node.members.size(); ++i) {
                    if (node.members[i] &&
                        !unifyTypePattern(*node.members[i], members[i], params, patternMod,
                                          inferred, fixedBindings)) {
                        return false;
                    }
                }
                return true;
            } else if constexpr (std::is_same_v<T, ast::FnPtrTypeExpr>) {
                if (!tr.isFnPtr(concrete)) return false;
                const auto &fi = tr.get(concrete).fnPtrInfo;
                if (fi.params.size() != node.paramTypes.size()) return false;
                for (size_t i = 0; i < node.paramTypes.size(); ++i) {
                    if (node.paramTypes[i] &&
                        !unifyTypePattern(*node.paramTypes[i], fi.params[i], params, patternMod,
                                          inferred, fixedBindings)) {
                        return false;
                    }
                }
                if (node.returnType) {
                    return unifyTypePattern(*node.returnType, fi.returnType, params, patternMod,
                                            inferred, fixedBindings);
                }
                return true;
            }
        },
        pattern.node);
}

hir::ExprPtr SemanticAnalyzer::checkGenericFnCall(
    ModuleId defMod, const ast::FnDecl &astFn,
    const std::unordered_map<std::string, TypeId> &outerBindings, TypeId selfOwnerType,
    hir::ExprPtr selfArg, const std::vector<ast::TypeExprPtr> &explicitTypeArgs,
    const std::vector<const ast::Expr *> &rawArgs, std::optional<TypeId> expectedRet,
    Span calleeSpan, Span fullSpan, const std::vector<std::optional<std::string>> *argNames,
    const std::vector<Span> *argNameSpans) {
    const size_t nParams = astFn.typeParams.size();
    std::vector<std::optional<TypeId>> inferred(nParams, std::nullopt);

    if (!explicitTypeArgs.empty()) {
        if (explicitTypeArgs.size() != nParams) {
            diags_.error("E2101",
                         "wrong number of generic type arguments for '" + astFn.name +
                             "': expected " + std::to_string(nParams) + ", found " +
                             std::to_string(explicitTypeArgs.size()),
                         calleeSpan);
            for (const auto *a : rawArgs) {
                if (a) (void)checkExpr(*a, std::nullopt);
            }
            return makeErrorExpr(fullSpan);
        }
        for (size_t i = 0; i < nParams; ++i) {
            const TypeId t = explicitTypeArgs[i] ? resolveType(*explicitTypeArgs[i])
                                                 : TypeRegistry::kError;
            if (program_.types.isError(t)) return makeErrorExpr(fullSpan);
            inferred[i] = t;
        }
    }

    // Resolve positional + named arguments and default parameter values.
    std::vector<const ast::Expr *> args;
    std::vector<bool> fromDefault;
    if (!resolveCallArgs(astFn.name, astFn.span, fullSpan, astFn.params, astFn.isVariadic, rawArgs,
                         argNames, argNameSpans, args, fromDefault)) {
        for (const auto *a : rawArgs) {
            if (a) (void)checkExpr(*a, std::nullopt);
        }
        return makeErrorExpr(fullSpan);
    }

    // Step 1: unify return type with `expectedRet` if available (enables `let x: i32 = id(42);`!).
    if (expectedRet.has_value() && astFn.returnType) {
        (void)unifyTypePattern(*astFn.returnType, *expectedRet, astFn.typeParams, defMod, inferred,
                               outerBindings);
    }

    // Helper: try resolving an AST type using currently known bindings (returns nullopt if any
    // unbound generic param is referenced).
    auto tryResolvePartial = [&](const ast::TypeExpr &tyExpr) -> std::optional<TypeId> {
        if (const auto *nt = std::get_if<ast::NamedTypeExpr>(&tyExpr.node)) {
            if (!nt->moduleAlias.has_value() && nt->typeArgs.empty() && nt->name == "zone") {
                return TypeRegistry::kZone;
            }
        }
        bool allKnown = true;
        for (const auto &opt : inferred) {
            if (!opt.has_value()) {
                allKnown = false;
                break;
            }
        }
        if (!allKnown) {
            // If it's a direct single known type param, return it directly!
            if (const auto *nt = std::get_if<ast::NamedTypeExpr>(&tyExpr.node)) {
                if (!nt->moduleAlias.has_value() && nt->typeArgs.empty()) {
                    for (size_t i = 0; i < nParams; ++i) {
                        if (astFn.typeParams[i].name == nt->name && inferred[i].has_value()) {
                            return *inferred[i];
                        }
                    }
                    if (auto fit = outerBindings.find(nt->name); fit != outerBindings.end()) {
                        return fit->second;
                    }
                }
            }
            return std::nullopt;
        }
        auto saved = saveSemaState();
        currentModId_ = defMod;
        typeParamBindings_ = outerBindings;
        for (size_t i = 0; i < nParams; ++i) {
            typeParamBindings_[astFn.typeParams[i].name] = *inferred[i];
        }
        const TypeId resolved = resolveType(tyExpr);
        restoreSemaState(std::move(saved));
        return program_.types.isError(resolved) ? std::nullopt : std::optional<TypeId>(resolved);
    };

    auto evalGenericArg = [&](size_t idx, std::optional<TypeId> expParam) -> hir::ExprPtr {
        if (expParam.has_value() && program_.types.isZone(*expParam)) {
            auto zArg = checkPlaceExpr(*args[idx]);
            const auto *lr = std::get_if<hir::LocalRef>(&zArg->node);
            if (!program_.types.isError(zArg->type) &&
                (!program_.types.isZone(zArg->type) || !lr ||
                 lr->local >= curFn().locals.size() ||
                 curFn().locals[lr->local].boundZoneId == hir::kInvalidZoneId)) {
                diags_.error("E4006", "expected an active lexical zone handle for 'zone' parameter",
                             zArg->span);
                return makeErrorExpr(zArg->span);
            }
            return zArg;
        }
        if (fromDefault[idx]) {
            return checkDefaultArgExpr(*args[idx], expParam, defMod, outerBindings);
        }
        return checkExpr(*args[idx], expParam);
    };

    // Step 2: check arguments (two-pass when inference is incomplete: first check arguments that
    // don't depend on unknown type params, unify, then re-check deferred unsuffixed/null args!).
    std::vector<hir::ExprPtr> checkedArgs(args.size());
    std::vector<bool> deferred(args.size(), false);
    for (size_t i = 0; i < args.size(); ++i) {
        std::optional<TypeId> expParam =
            astFn.params[i].type ? tryResolvePartial(*astFn.params[i].type) : std::nullopt;
        const bool isFlexible =
            !expParam.has_value() &&
            (isUnsuffixedNumericTree(*args[i]) ||
             std::holds_alternative<ast::NullLitExpr>(args[i]->node));
        if (isFlexible) {
            deferred[i] = true;
            continue;
        }
        checkedArgs[i] = evalGenericArg(i, expParam);
        if (!program_.types.isError(checkedArgs[i]->type) && astFn.params[i].type) {
            (void)unifyTypePattern(*astFn.params[i].type, checkedArgs[i]->type, astFn.typeParams,
                                   defMod, inferred, outerBindings);
        }
    }
    for (size_t i = 0; i < args.size(); ++i) {
        if (!deferred[i]) continue;
        std::optional<TypeId> expParam =
            astFn.params[i].type ? tryResolvePartial(*astFn.params[i].type) : std::nullopt;
        checkedArgs[i] = evalGenericArg(i, expParam);
        if (!program_.types.isError(checkedArgs[i]->type) && astFn.params[i].type) {
            (void)unifyTypePattern(*astFn.params[i].type, checkedArgs[i]->type, astFn.typeParams,
                                   defMod, inferred, outerBindings);
        }
    }

    // Verify every generic type parameter was inferred (if an argument already diverged
    // with `never`, the call is unreachable and evaluates to `never` without instantiating).
    bool anyDivergedDuringInfer = false;
    for (const auto &ca : checkedArgs) {
        if (ca && program_.types.isNever(ca->type)) {
            anyDivergedDuringInfer = true;
            break;
        }
    }
    std::vector<TypeId> concreteTypeArgs;
    concreteTypeArgs.reserve(nParams);
    for (size_t i = 0; i < nParams; ++i) {
        if (!inferred[i].has_value() || program_.types.isError(*inferred[i])) {
            if (anyDivergedDuringInfer) {
                hir::BlockExpr blk;
                if (selfArg) {
                    blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(selfArg)}, fullSpan});
                }
                for (auto &ca : checkedArgs) {
                    if (ca) {
                        const Span sp = ca->span;
                        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(ca)}, sp});
                    }
                }
                return std::make_unique<hir::Expr>(
                    hir::Expr{std::move(blk), TypeRegistry::kNever, fullSpan});
            }
            diags_.error("E2102",
                         "cannot infer generic type parameter '" + astFn.typeParams[i].name +
                             "' for '" + astFn.name + "'",
                         calleeSpan, {},
                         {"specify explicit type arguments, e.g. '" + astFn.name + "::<i64>(...)'"});
            return makeErrorExpr(fullSpan);
        }
        concreteTypeArgs.push_back(*inferred[i]);
    }

    std::unordered_map<std::string, TypeId> fullBindings = outerBindings;
    for (size_t i = 0; i < nParams; ++i) {
        fullBindings[astFn.typeParams[i].name] = concreteTypeArgs[i];
    }

    const hir::FnId fnId =
        instantiateFn(defMod, astFn, fullBindings, concreteTypeArgs, selfOwnerType, calleeSpan);
    if (fnId == hir::kInvalidFnId) {
        return makeErrorExpr(fullSpan);
    }

    const std::string calleeName = program_.functions[fnId].name;
    const std::vector<TypeId> calleeParamTypes = program_.functions[fnId].paramTypes;
    const TypeId calleeReturnType = program_.functions[fnId].returnType;
    const size_t selfOffset = (selfArg != nullptr) ? 1U : 0U;
    std::vector<hir::ExprPtr> finalArgs;
    finalArgs.reserve(selfOffset + checkedArgs.size());
    if (selfArg != nullptr) {
        finalArgs.push_back(std::move(selfArg));
    }

    bool hadTypeError = false;
    bool anyArgDiverges = false;
    for (size_t i = 0; i < checkedArgs.size(); ++i) {
        const TypeId expTy = (selfOffset + i < calleeParamTypes.size())
                                 ? calleeParamTypes[selfOffset + i]
                                 : TypeRegistry::kError;
        auto &ca = checkedArgs[i];
        if (program_.types.isError(ca->type)) {
            hadTypeError = true;
        } else if (program_.types.isNever(ca->type)) {
            anyArgDiverges = true;
        } else if (!program_.types.isError(expTy) && ca->type != expTy) {
            // Allow `*mut T` -> `^T` implicit widening when passing pointer args to generic fns
            if (program_.types.isPointer(ca->type) && program_.types.isPointer(expTy) &&
                !program_.types.get(expTy).ptrInfo.isMutable &&
                program_.types.get(ca->type).ptrInfo.pointee ==
                    program_.types.get(expTy).ptrInfo.pointee) {
                ca = std::make_unique<hir::Expr>(hir::Expr{hir::CastExpr{std::move(ca), expTy}, expTy, ca->span});
            } else {
                diags_.error("E2026",
                             "argument " + std::to_string(i + 1) + " of '" + calleeName +
                                 "': expected '" + program_.types.format(expTy) + "', found '" +
                                 program_.types.format(ca->type) + "'",
                             ca->span, {}, mismatchHelp(expTy, ca->type));
                hadTypeError = true;
            }
        }
        finalArgs.push_back(std::move(ca));
    }

    if (hadTypeError) return makeErrorExpr(fullSpan);

    // Static @noalias verification: reject call sites where two pointer/slice arguments provably
    // derive from the same local root and at least one parameter carries `@noalias` (with mutation
    // or dual `@noalias`).
    {
        const auto &noAliasFlags = program_.functions[fnId].paramNoAlias;
        bool anyNoAlias = false;
        for (bool b : noAliasFlags) {
            if (b) {
                anyNoAlias = true;
                break;
            }
        }
        if (anyNoAlias) {
            auto extractRootLocal = [](const hir::Expr *e) -> std::optional<hir::LocalId> {
                while (e != nullptr) {
                    if (const auto *lr = std::get_if<hir::LocalRef>(&e->node)) {
                        return lr->local;
                    }
                    if (const auto *ao = std::get_if<hir::AddrOfExpr>(&e->node)) {
                        e = ao->operand.get();
                        continue;
                    }
                    if (const auto *po = std::get_if<hir::PtrOffsetExpr>(&e->node)) {
                        e = po->base.get();
                        continue;
                    }
                    if (const auto *sl = std::get_if<hir::SliceExpr>(&e->node)) {
                        e = sl->base.get();
                        continue;
                    }
                    if (const auto *ca = std::get_if<hir::CastExpr>(&e->node)) {
                        e = ca->expr.get();
                        continue;
                    }
                    break;
                }
                return std::nullopt;
            };
            auto isPtrOrSliceMut = [&](TypeId ty) -> bool {
                if (program_.types.isPointer(ty)) return program_.types.get(ty).ptrInfo.isMutable;
                if (program_.types.isSlice(ty)) return program_.types.get(ty).sliceInfo.isMutable;
                return false;
            };
            const size_t nCheck = std::min(finalArgs.size(), noAliasFlags.size());
            std::vector<std::optional<hir::LocalId>> roots(nCheck);
            for (size_t i = 0; i < nCheck; ++i) {
                const TypeId pTy = calleeParamTypes[i];
                if (program_.types.isPointer(pTy) || program_.types.isSlice(pTy)) {
                    roots[i] = extractRootLocal(finalArgs[i].get());
                }
            }
            for (size_t i = 0; i < nCheck; ++i) {
                if (!roots[i].has_value()) continue;
                for (size_t j = i + 1; j < nCheck; ++j) {
                    if (!roots[j].has_value() || *roots[i] != *roots[j]) continue;
                    if (!noAliasFlags[i] && !noAliasFlags[j]) continue;
                    const bool anyMut = isPtrOrSliceMut(calleeParamTypes[i]) ||
                                        isPtrOrSliceMut(calleeParamTypes[j]);
                    if (anyMut || (noAliasFlags[i] && noAliasFlags[j])) {
                        diags_.error("E7003",
                                     "arguments " + std::to_string(i + 1) + " and " +
                                         std::to_string(j + 1) + " of '" + calleeName +
                                         "' provably alias local '" + curFn().locals[*roots[i]].name +
                                         "', violating '@noalias' contract",
                                     finalArgs[j]->span,
                                     {DiagnosticNote{"conflicting argument passed here",
                                                     finalArgs[i]->span}});
                        return makeErrorExpr(fullSpan);
                    }
                }
            }
        }
    }

    if (curFn().isConst && !program_.functions[fnId].isConst) {
        diags_.error("E2078",
                     "cannot call non-const function '" + calleeName + "' in constant context",
                     calleeSpan,
                     {DiagnosticNote{"function declared here", program_.functions[fnId].span}},
                     {"mark '" + calleeName + "' as 'const fn'"});
        return makeErrorExpr(fullSpan);
    }
    const TypeId resTy = anyArgDiverges ? TypeRegistry::kNever : calleeReturnType;
    return std::make_unique<hir::Expr>(hir::Expr{hir::CallExpr{fnId, std::move(finalArgs)}, resTy, fullSpan});
}

TypeId SemanticAnalyzer::fnIdToFnPtrType(hir::FnId fnId) {
    const hir::Function &fn = program_.functions[fnId];
    return program_.types.getFnPtr(fn.paramTypes, fn.returnType, fn.isExtern, fn.isVariadic,
                                   fn.callingConv);
}

bool SemanticAnalyzer::isValidCAbiType(TypeId tid, bool allowArray, bool allowUnit,
                                       std::string &reason, std::string &help) const {
    const auto &tr = program_.types;
    if (tr.isError(tid)) return true;
    const TypeEntry &e = tr.get(tid);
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
        return true;
    case TypeKind::Unit:
        if (allowUnit) return true;
        reason = "'unit' is zero-sized and has no C representation";
        return false;
    case TypeKind::Never:
        if (allowUnit) return true;
        reason = "'never' is only valid as a return type";
        return false;
    case TypeKind::Zone:
        reason = "lexical 'zone' handles cannot cross C FFI boundaries";
        return false;
    case TypeKind::Str:
        reason = "Stag 'str' is a fat pointer '{ ptr, i64 }', not a C string";
        help = "use '*u8' (and pass 's.ptr') for C string parameters";
        return false;
    case TypeKind::Slice:
        reason = "Stag slice '" + tr.format(tid) + "' is a fat pointer, not a C pointer";
        help = "pass '.ptr' and '.len' separately to C functions";
        return false;
    case TypeKind::Choice:
        reason = "tagged union choice '" + tr.format(tid) + "' does not have a C ABI layout";
        return false;
    case TypeKind::Tuple:
        reason = "anonymous tuple '" + tr.format(tid) + "' does not have a C ABI layout";
        help = "define an 'extern record' for C FFI structs";
        return false;
    case TypeKind::Vector:
        reason = "explicit vector type '" + tr.format(tid) + "' does not have a portable C ABI";
        help = "pass SIMD data across C FFI via raw pointers '*T' / '*mut T'";
        return false;
    case TypeKind::Record: {
        const RecordDef &rec = tr.getRecord(e.recordId);
        if (rec.isOpaque) {
            reason = "opaque extern record '" + rec.name + "' cannot be passed by value";
            help = "use a pointer '*" + rec.name + "' or '*mut " + rec.name + "'";
            return false;
        }
        if (!rec.isExtern) {
            reason = "record '" + rec.name + "' is not marked 'extern record'";
            help = "declare '" + rec.name + "' as 'extern record " + rec.name + " { ... }'";
            return false;
        }
        return true;
    }
    case TypeKind::Array:
        if (!allowArray) {
            reason = "fixed-size array '" + tr.format(tid) +
                     "' cannot be passed directly by value in C ABI";
            help = "pass a pointer '*T' or wrap the array inside an 'extern record'";
            return false;
        }
        if (e.arrayInfo.length == 0) {
            reason = "zero-length array '" + tr.format(tid) + "' is not standard ISO C ABI compatible";
            return false;
        }
        return isValidCAbiType(e.arrayInfo.element, true, false, reason, help);
    case TypeKind::FnPtr:
        if (!e.fnPtrInfo.isExtern) {
            reason = "Stag function pointer '" + tr.format(tid) +
                     "' does not use the C calling convention";
            help = "use 'extern fn(...)' for C ABI callbacks";
            return false;
        }
        return true;
    case TypeKind::Error:
        return true;
    }
    return false;
}

bool SemanticAnalyzer::checkNotOpaqueByValue(TypeId tid, Span span, const char *context) {
    if (program_.types.isOpaqueRecord(tid)) {
        diags_.error("E2097",
                     std::string("opaque extern record '") + program_.types.format(tid) +
                         "' cannot be used by value in " + context,
                     span, {},
                     {"opaque extern records can only be used behind pointers '*" +
                      program_.types.format(tid) + "' or '*mut " + program_.types.format(tid) + "'"});
        return false;
    }
    return true;
}

bool SemanticAnalyzer::checkTypeLayoutReady(TypeId tid, Span span, bool isAlignof) {
    const auto &tr = program_.types;
    std::unordered_set<RecordId> seenRecs;
    std::unordered_set<ChoiceId> seenChoices;

    auto walk = [&](TypeId t, auto &self) -> bool {
        const TypeEntry &e = tr.get(t);
        switch (e.kind) {
        case TypeKind::Array:
            return self(e.arrayInfo.element, self);
        case TypeKind::Record: {
            const RecordDef &rec = tr.getRecord(e.recordId);
            if (rec.isOpaque) {
                diags_.error("E2097",
                             std::string("cannot compute ") + (isAlignof ? "alignof" : "sizeof") +
                                 " of opaque extern record '" + rec.name + "'",
                             span);
                return false;
            }
            if (rec.hasCycle) {
                return false;
            }
            if (!rec.bodyResolved) {
                diags_.error("E2075",
                             "cyclic constant or type layout dependency involving '" + rec.name + "'",
                             span);
                return false;
            }
            if (!seenRecs.insert(e.recordId).second) return true;
            for (const auto &f : rec.fields) {
                if (!self(f.type, self)) return false;
            }
            return true;
        }
        case TypeKind::Choice: {
            const ChoiceDef &ch = tr.getChoice(e.choiceId);
            if (ch.hasCycle) return false;
            if (!ch.bodyResolved) {
                diags_.error("E2075",
                             "cyclic constant or type layout dependency involving '" + ch.name + "'",
                             span);
                return false;
            }
            if (!seenChoices.insert(e.choiceId).second) return true;
            for (const auto &v : ch.variants) {
                if (v.kind == VariantKind::Tuple) {
                    if (!self(v.tuplePayloadType, self)) return false;
                } else if (v.kind == VariantKind::Record) {
                    for (const auto &f : v.fields) {
                        if (!self(f.type, self)) return false;
                    }
                }
            }
            return true;
        }
        default:
            return true;
        }
    };
    return walk(tid, walk);
}

bool SemanticAnalyzer::checkCAbiTargetSupported(CallingConv cc, Span span) {
    if (targetTriple_.str().empty()) {
        return true;
    }
    std::string reason;
    if (!isSupportedCAbiTarget(targetTriple_, cc, reason)) {
        diags_.error("E2098", reason, span);
        return false;
    }
    return true;
}

std::optional<hir::GlobalId> SemanticAnalyzer::lookupVisibleGlobal(
    const std::optional<std::string> &modAlias, const std::string &name, Span useSpan,
    bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto mid = lookupModuleAlias(*modAlias);
        if (!mid.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*mid];
        auto it = target.globals.find(name);
        if (it == target.globals.end()) return std::nullopt;
        if (*mid != currentModId_ && !target.globalIsPub.at(name)) {
            if (emitVisibilityError) {
                const auto &gInfo = program_.externGlobals[it->second];
                diags_.error("E2093",
                             std::string(gInfo.isExtern ? "extern global '" : "static variable '") +
                                 name + "' in module '" + target.name + "' is private",
                             useSpan,
                             {DiagnosticNote{"declared here", gInfo.span}},
                             {std::string("mark '") + name + "' with '" +
                              (gInfo.isExtern ? "pub extern" : "pub static") + "' to export it"});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().globals.find(name); it != curMod().globals.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const auto &[mid, orig] = sit->second;
        if (auto it = modules_[mid].globals.find(orig); it != modules_[mid].globals.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

std::optional<ModuleId> SemanticAnalyzer::lookupModuleAlias(const std::string &alias) const {
    const auto &aliases = curMod().aliasToModule;
    if (auto it = aliases.find(alias); it != aliases.end()) {
        return it->second;
    }
    const auto &fullPaths = curMod().fullPathToModule;
    if (auto it = fullPaths.find(alias); it != fullPaths.end()) {
        return it->second;
    }
    return std::nullopt;
}

std::optional<std::pair<ModuleId, std::string>> SemanticAnalyzer::resolveConstTarget(
    const std::optional<std::string> &modAlias, const std::string &name, Span /*useSpan*/) {
    if (modAlias.has_value()) {
        auto mid = lookupModuleAlias(*modAlias);
        if (!mid.has_value()) return std::nullopt;
        if (modules_[*mid].consts.find(name) != modules_[*mid].consts.end()) {
            return std::make_pair(*mid, name);
        }
        return std::nullopt;
    }
    if (curMod().consts.find(name) != curMod().consts.end()) {
        return std::make_pair(currentModId_, name);
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const auto &[mid, orig] = sit->second;
        if (modules_[mid].consts.find(orig) != modules_[mid].consts.end()) {
            return std::make_pair(mid, orig);
        }
    }
    return std::nullopt;
}

std::optional<RecordId> SemanticAnalyzer::lookupVisibleRecord(
    const std::optional<std::string> &modAlias, const std::string &name, Span useSpan,
    bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto mid = lookupModuleAlias(*modAlias);
        if (!mid.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*mid];
        if (auto it = target.records.find(name); it != target.records.end()) {
            if (*mid != currentModId_ && !target.recordIsPub.at(name)) {
                if (emitVisibilityError) {
                    diags_.error("E2093",
                                 "record '" + name + "' in module '" + target.name + "' is private",
                                 useSpan,
                                 {DiagnosticNote{"record declared here",
                                                 program_.types.getRecord(it->second).span}},
                                 {"mark '" + name + "' with 'pub record' to export it"});
                }
                return std::nullopt;
            }
            return it->second;
        }
        if (auto tait = target.cTypeAliases.find(name); tait != target.cTypeAliases.end()) {
            const TypeEntry &te = program_.types.get(tait->second);
            if (te.kind == TypeKind::Record) {
                return te.recordId;
            }
        }
        return std::nullopt;
    }
    if (auto it = curMod().records.find(name); it != curMod().records.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const auto &[mid, orig] = sit->second;
        if (auto it = modules_[mid].records.find(orig); it != modules_[mid].records.end()) {
            return it->second;
        }
        if (auto tait = modules_[mid].cTypeAliases.find(orig);
            tait != modules_[mid].cTypeAliases.end()) {
            const TypeEntry &te = program_.types.get(tait->second);
            if (te.kind == TypeKind::Record) {
                return te.recordId;
            }
        }
    }
    return std::nullopt;
}

std::optional<TypeId> SemanticAnalyzer::lookupVisibleCTypeAlias(
    const std::optional<std::string> &modAlias, const std::string &name) {
    if (modAlias.has_value()) {
        auto mid = lookupModuleAlias(*modAlias);
        if (!mid.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*mid];
        if (auto it = target.cTypeAliases.find(name); it != target.cTypeAliases.end()) {
            return it->second;
        }
        return std::nullopt;
    }
    if (auto it = curMod().cTypeAliases.find(name); it != curMod().cTypeAliases.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const auto &[mid, orig] = sit->second;
        if (auto it = modules_[mid].cTypeAliases.find(orig);
            it != modules_[mid].cTypeAliases.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

std::optional<ChoiceId> SemanticAnalyzer::lookupVisibleChoice(
    const std::optional<std::string> &modAlias, const std::string &name, Span useSpan,
    bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto mid = lookupModuleAlias(*modAlias);
        if (!mid.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*mid];
        auto it = target.choices.find(name);
        if (it == target.choices.end()) return std::nullopt;
        if (*mid != currentModId_ && !target.choiceIsPub.at(name)) {
            if (emitVisibilityError) {
                diags_.error("E2093",
                             "choice '" + name + "' in module '" + target.name + "' is private",
                             useSpan,
                             {DiagnosticNote{"choice declared here",
                                             program_.types.getChoice(it->second).span}},
                             {"mark '" + name + "' with 'pub choice' to export it"});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().choices.find(name); it != curMod().choices.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const auto &[mid, orig] = sit->second;
        if (auto it = modules_[mid].choices.find(orig); it != modules_[mid].choices.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

std::optional<hir::FnId> SemanticAnalyzer::lookupVisibleFn(
    const std::optional<std::string> &modAlias, const std::string &name, Span useSpan,
    bool emitVisibilityError) {
    if (modAlias.has_value()) {
        auto mid = lookupModuleAlias(*modAlias);
        if (!mid.has_value()) return std::nullopt;
        const ModuleScope &target = modules_[*mid];
        auto it = target.functions.find(name);
        if (it == target.functions.end()) return std::nullopt;
        if (*mid != currentModId_ && !target.fnIsPub.at(name)) {
            if (emitVisibilityError) {
                diags_.error("E2093",
                             "function '" + name + "' in module '" + target.name + "' is private",
                             useSpan,
                             {DiagnosticNote{"function declared here",
                                             program_.functions[it->second].span}},
                             {"mark '" + name + "' with 'pub fn' to export it"});
            }
            return std::nullopt;
        }
        return it->second;
    }
    if (auto it = curMod().functions.find(name); it != curMod().functions.end()) {
        return it->second;
    }
    if (auto sit = curMod().selectiveImports.find(name); sit != curMod().selectiveImports.end()) {
        const auto &[mid, orig] = sit->second;
        if (auto it = modules_[mid].functions.find(orig); it != modules_[mid].functions.end()) {
            return it->second;
        }
    }
    return std::nullopt;
}

std::vector<std::string> SemanticAnalyzer::collectTypeNames() const {
    std::vector<std::string> names = {
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64",
        "f32", "f64", "bool", "unit", "never", "str",
    };
    for (const auto &[recName, _] : curMod().records) {
        names.push_back(recName);
    }
    for (const auto &[gRecName, _] : curMod().genericRecords) {
        names.push_back(gRecName);
    }
    for (const auto &[chName, _] : curMod().choices) {
        names.push_back(chName);
    }
    for (const auto &[gChName, _] : curMod().genericChoices) {
        names.push_back(gChName);
    }
    for (const auto &[impName, target] : curMod().selectiveImports) {
        const auto &tm = modules_[target.first];
        if (tm.records.count(target.second) || tm.choices.count(target.second) ||
            tm.genericRecords.count(target.second) || tm.genericChoices.count(target.second)) {
            names.push_back(impName);
        }
    }
    return names;
}

std::optional<TypeId> SemanticAnalyzer::resolveAssociatedType(TypeId baseTy,
                                                              const std::string &assocName,
                                                              Span useSpan, bool emitError) {
    if (program_.types.isError(baseTy)) return TypeRegistry::kError;
    ensureAllGenericTraitImplsFor(baseTy);
    std::vector<std::pair<TraitId, TypeId>> matches;
    if (auto tiIt = typeImplementedTraits_.find(baseTy); tiIt != typeImplementedTraits_.end()) {
        for (TraitId tid : tiIt->second) {
            auto implIt = traitImpls_.find(makeTraitImplKey(baseTy, tid));
            if (implIt == traitImpls_.end()) continue;
            if (auto ait = implIt->second.assocTypes.find(assocName);
                ait != implIt->second.assocTypes.end()) {
                matches.emplace_back(tid, ait->second);
            }
        }
    }
    if (matches.size() == 1) {
        return matches[0].second;
    }
    if (matches.size() > 1) {
        // Check if all matches resolve to the same concrete type; otherwise ambiguous.
        bool allSame = true;
        for (size_t i = 1; i < matches.size(); ++i) {
            if (matches[i].second != matches[0].second) {
                allSame = false;
                break;
            }
        }
        if (allSame) return matches[0].second;
        if (emitError) {
            diags_.error("E2152",
                         "ambiguous associated type '" + assocName + "' on type '" +
                             program_.types.format(baseTy) + "'",
                         useSpan);
        }
        return std::nullopt;
    }
    if (emitError) {
        diags_.error("E2152",
                     "type '" + program_.types.format(baseTy) + "' has no associated type '" +
                         assocName + "'",
                     useSpan, {},
                     {"implement a trait declaring 'type " + assocName + "' for '" +
                      program_.types.format(baseTy) + "'"});
    }
    return std::nullopt;
}

SemanticAnalyzer::SemaDepthGuard::SemaDepthGuard(SemanticAnalyzer &s, Span span) : sema(s) {
    if (sema.semaDepth_ >= SemanticAnalyzer::kMaxSemaDepth) {
        ok = false;
        if (!sema.semaDepthReported_) {
            sema.semaDepthReported_ = true;
            sema.diags_.error("E2195", "maximum semantic nesting depth exceeded", span);
        }
        return;
    }
    ++sema.semaDepth_;
}

SemanticAnalyzer::SemaDepthGuard::~SemaDepthGuard() {
    if (ok && sema.semaDepth_ > 0) {
        --sema.semaDepth_;
    }
}

TypeId SemanticAnalyzer::resolveType(const ast::TypeExpr &tyExpr) {
    SemaDepthGuard dg(*this, tyExpr.span);
    if (!dg.ok) return TypeRegistry::kError;
    return std::visit(
        [&](const auto &node) -> TypeId {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, ast::NamedTypeExpr>) {
                if (!node.moduleAlias.has_value()) {
                    if (auto tpit = typeParamBindings_.find(node.name);
                        tpit != typeParamBindings_.end()) {
                        if (!node.typeArgs.empty()) {
                            diags_.error("E2101",
                                         "type parameter '" + node.name +
                                             "' cannot take generic type arguments",
                                         tyExpr.span);
                            return TypeRegistry::kError;
                        }
                        return tpit->second;
                    }
                    if (auto prim = lookupPrimitiveType(node.name)) {
                        if (!node.typeArgs.empty()) {
                            diags_.error("E2101",
                                         "primitive type '" + node.name +
                                             "' cannot take generic type arguments",
                                         tyExpr.span);
                            return TypeRegistry::kError;
                        }
                        return *prim;
                    }
                } else {
                    // Compile-time reflection type projection: `f.type` / `v.payload_type` inside `const for`
                    if (auto rIt = reflectBindings_.find(*node.moduleAlias);
                        rIt != reflectBindings_.end()) {
                        const auto &rb = rIt->second;
                        if ((rb.kind == ast::ReflectKind::FieldsOf && node.name == "type") ||
                            (rb.kind == ast::ReflectKind::VariantsOf &&
                             (node.name == "payload_type" || node.name == "type"))) {
                            return rb.type;
                        }
                        diags_.error("E2082",
                                     "reflection variable '" + *node.moduleAlias +
                                         "' has no type property named '" + node.name + "'",
                                     tyExpr.span, {},
                                     {rb.kind == ast::ReflectKind::FieldsOf
                                          ? "use '" + *node.moduleAlias + ".type' for the field's static type"
                                          : "use '" + *node.moduleAlias + ".payload_type' for the variant's payload type"});
                        return TypeRegistry::kError;
                    }
                    // Associated type projection: `Self::Item`, `T::Item`, or `ConcreteType::Item`.
                    const std::string projKey = *node.moduleAlias + "::" + node.name;
                    if (auto pit = typeParamBindings_.find(projKey);
                        pit != typeParamBindings_.end()) {
                        return pit->second;
                    }
                    if (auto tpit = typeParamBindings_.find(*node.moduleAlias);
                        tpit != typeParamBindings_.end()) {
                        auto assoc = resolveAssociatedType(tpit->second, node.name, tyExpr.span);
                        return assoc.value_or(TypeRegistry::kError);
                    }
                    if (!lookupModuleAlias(*node.moduleAlias).has_value()) {
                        if (auto prim = lookupPrimitiveType(*node.moduleAlias)) {
                            auto assoc = resolveAssociatedType(*prim, node.name, tyExpr.span);
                            return assoc.value_or(TypeRegistry::kError);
                        }
                        if (auto rec = lookupVisibleRecord(std::nullopt, *node.moduleAlias,
                                                           tyExpr.span, false)) {
                            auto assoc = resolveAssociatedType(
                                program_.types.getRecord(*rec).typeId, node.name, tyExpr.span);
                            return assoc.value_or(TypeRegistry::kError);
                        }
                        if (auto ch = lookupVisibleChoice(std::nullopt, *node.moduleAlias,
                                                          tyExpr.span, false)) {
                            auto assoc = resolveAssociatedType(
                                program_.types.getChoice(*ch).typeId, node.name, tyExpr.span);
                            return assoc.value_or(TypeRegistry::kError);
                        }
                        diags_.error("E1002", "unknown module or type '" + *node.moduleAlias + "'",
                                     tyExpr.span);
                        return TypeRegistry::kError;
                    }
                }
                const size_t errsBefore = diags_.errorCount();
                if (auto rec = lookupVisibleRecord(node.moduleAlias, node.name, tyExpr.span)) {
                    if (!node.typeArgs.empty()) {
                        diags_.error("E2101",
                                     "record '" + node.name +
                                         "' is not generic and takes no type arguments",
                                     tyExpr.span);
                        return TypeRegistry::kError;
                    }
                    return program_.types.getRecord(*rec).typeId;
                }
                if (auto cAlias = lookupVisibleCTypeAlias(node.moduleAlias, node.name)) {
                    if (!node.typeArgs.empty()) {
                        diags_.error("E2101",
                                     "C typedef '" + node.name +
                                         "' is not generic and takes no type arguments",
                                     tyExpr.span);
                        return TypeRegistry::kError;
                    }
                    return *cAlias;
                }
                if (diags_.errorCount() > errsBefore) {
                    return TypeRegistry::kError;
                }
                if (auto grec =
                        lookupVisibleGenericRecord(node.moduleAlias, node.name, tyExpr.span)) {
                    const size_t expectedArity = grec->decl->typeParams.size();
                    if (node.typeArgs.size() != expectedArity) {
                        diags_.error("E2101",
                                     "generic record '" + node.name + "' expects " +
                                         std::to_string(expectedArity) +
                                         " type argument(s), found " +
                                         std::to_string(node.typeArgs.size()),
                                     tyExpr.span);
                        return TypeRegistry::kError;
                    }
                    std::vector<TypeId> resolvedArgs;
                    resolvedArgs.reserve(expectedArity);
                    for (const auto &ta : node.typeArgs) {
                        const TypeId t = ta ? resolveType(*ta) : TypeRegistry::kError;
                        if (program_.types.isError(t)) return TypeRegistry::kError;
                        if (program_.types.isNever(t)) {
                            diags_.error("E2063", "generic type argument cannot be 'never'",
                                         ta->span);
                            return TypeRegistry::kError;
                        }
                        resolvedArgs.push_back(t);
                    }
                    const RecordId rid = instantiateRecord(*grec, resolvedArgs, tyExpr.span);
                    return (rid == kInvalidRecordId) ? TypeRegistry::kError
                                                     : program_.types.getRecord(rid).typeId;
                }
                if (diags_.errorCount() > errsBefore) {
                    return TypeRegistry::kError;
                }
                if (auto ch = lookupVisibleChoice(node.moduleAlias, node.name, tyExpr.span)) {
                    if (!node.typeArgs.empty()) {
                        diags_.error("E2101",
                                     "choice '" + node.name +
                                         "' is not generic and takes no type arguments",
                                     tyExpr.span);
                        return TypeRegistry::kError;
                    }
                    return program_.types.getChoice(*ch).typeId;
                }
                if (diags_.errorCount() > errsBefore) {
                    return TypeRegistry::kError;
                }
                if (auto gch =
                        lookupVisibleGenericChoice(node.moduleAlias, node.name, tyExpr.span)) {
                    const size_t expectedArity = gch->decl->typeParams.size();
                    if (node.typeArgs.size() != expectedArity) {
                        diags_.error("E2101",
                                     "generic choice '" + node.name + "' expects " +
                                         std::to_string(expectedArity) +
                                         " type argument(s), found " +
                                         std::to_string(node.typeArgs.size()),
                                     tyExpr.span);
                        return TypeRegistry::kError;
                    }
                    std::vector<TypeId> resolvedArgs;
                    resolvedArgs.reserve(expectedArity);
                    for (const auto &ta : node.typeArgs) {
                        const TypeId t = ta ? resolveType(*ta) : TypeRegistry::kError;
                        if (program_.types.isError(t)) return TypeRegistry::kError;
                        if (program_.types.isNever(t)) {
                            diags_.error("E2063", "generic type argument cannot be 'never'",
                                         ta->span);
                            return TypeRegistry::kError;
                        }
                        resolvedArgs.push_back(t);
                    }
                    const ChoiceId cid = instantiateChoice(*gch, resolvedArgs, tyExpr.span);
                    return (cid == kInvalidChoiceId) ? TypeRegistry::kError
                                                     : program_.types.getChoice(cid).typeId;
                }
                if (diags_.errorCount() > errsBefore) {
                    return TypeRegistry::kError;
                }
                std::vector<std::string> helps;
                if (!node.moduleAlias.has_value()) {
                    if (node.name == "int" || node.name == "long") {
                        helps.push_back(
                            "Stag requires explicit integer widths: i8, i16, i32, i64, u8, u16, u32, u64");
                    } else if (node.name == "float" || node.name == "double") {
                        helps.push_back("Stag uses 'f32' and 'f64' for floating-point types");
                    } else if (node.name == "void") {
                        helps.push_back("Stag uses 'unit' instead of 'void'");
                    } else if (node.name == "string" || node.name == "String") {
                        helps.push_back("Stag uses 'str' for UTF-8 string slices");
                    } else if (auto closest = findClosestMatch(node.name, collectTypeNames())) {
                        helps.push_back("did you mean type '" + *closest + "'?");
                    }
                }
                const std::string display = node.moduleAlias.has_value()
                                                ? (*node.moduleAlias + "::" + node.name)
                                                : node.name;
                diags_.error("E1002", "unknown type '" + display + "'", tyExpr.span, {},
                             std::move(helps));
                return TypeRegistry::kError;
            } else if constexpr (std::is_same_v<T, ast::PtrTypeExpr>) {
                const TypeId pointee = node.pointee ? resolveType(*node.pointee)
                                                    : TypeRegistry::kError;
                if (program_.types.isError(pointee)) return TypeRegistry::kError;
                if (program_.types.isNever(pointee)) {
                    diags_.error("E2063", "pointer target cannot have type 'never'",
                                 node.pointee->span);
                    return TypeRegistry::kError;
                }
                if (program_.types.isZone(pointee)) {
                    diags_.error("E4006", "cannot form pointer to lexical zone handle",
                                 node.pointee->span);
                    return TypeRegistry::kError;
                }
                return program_.types.getPointer(pointee, node.isMutable);
            } else if constexpr (std::is_same_v<T, ast::SliceTypeExpr>) {
                const TypeId elem = node.element ? resolveType(*node.element)
                                                 : TypeRegistry::kError;
                if (program_.types.isError(elem)) return TypeRegistry::kError;
                if (program_.types.isNever(elem)) {
                    diags_.error("E2063", "slice element cannot have type 'never'",
                                 node.element->span);
                    return TypeRegistry::kError;
                }
                if (program_.types.isZone(elem)) {
                    diags_.error("E4006", "slice element cannot have type 'zone'",
                                 node.element->span);
                    return TypeRegistry::kError;
                }
                if (!checkNotOpaqueByValue(elem, node.element->span, "slice element")) {
                    return TypeRegistry::kError;
                }
                return program_.types.getSlice(elem, node.isMutable);
            } else if constexpr (std::is_same_v<T, ast::ArrayTypeExpr>) {
                const auto lenOpt = node.lengthExpr
                                        ? resolveArrayLengthExpr(*node.lengthExpr, node.lengthSpan)
                                        : std::nullopt;
                const TypeId elem = node.element ? resolveType(*node.element)
                                                 : TypeRegistry::kError;
                if (!lenOpt.has_value() || program_.types.isError(elem)) {
                    return TypeRegistry::kError;
                }
                if (program_.types.isNever(elem)) {
                    diags_.error("E2063", "array element cannot have type 'never'",
                                 node.element->span);
                    return TypeRegistry::kError;
                }
                if (program_.types.isZone(elem)) {
                    diags_.error("E4006", "array element cannot have type 'zone'",
                                 node.element->span);
                    return TypeRegistry::kError;
                }
                if (!checkNotOpaqueByValue(elem, node.element->span, "array element")) {
                    return TypeRegistry::kError;
                }
                return program_.types.getArray(elem, *lenOpt);
            } else if constexpr (std::is_same_v<T, ast::VectorTypeExpr>) {
                if (!requireLowLevel(tyExpr.span, "explicit vector type 'vec[N]T'")) {
                    return TypeRegistry::kError;
                }
                const auto lanesOpt = node.lengthExpr
                                          ? resolveArrayLengthExpr(*node.lengthExpr, node.lengthSpan)
                                          : std::nullopt;
                const TypeId elem = node.element ? resolveType(*node.element)
                                                 : TypeRegistry::kError;
                if (!lanesOpt.has_value() || program_.types.isError(elem)) {
                    return TypeRegistry::kError;
                }
                const uint64_t lanes = *lanesOpt;
                const bool validLanes = (lanes == 2 || lanes == 4 || lanes == 8 || lanes == 16 ||
                                         lanes == 32 || lanes == 64);
                if (!validLanes) {
                    diags_.error("E7005",
                                 "vector lane count must be a power of two in {2, 4, 8, 16, 32, 64}, "
                                 "found " +
                                     std::to_string(lanes),
                                 node.lengthSpan);
                    return TypeRegistry::kError;
                }
                if (!program_.types.isValidVectorElement(elem)) {
                    diags_.error("E7005",
                                 "vector element type must be a fixed-width integer, float, or "
                                 "'bool', found '" +
                                     program_.types.format(elem) + "'",
                                 node.element->span);
                    return TypeRegistry::kError;
                }
                return program_.types.getVector(elem, static_cast<uint32_t>(lanes));
            } else if constexpr (std::is_same_v<T, ast::TupleTypeExpr>) {
                std::vector<TypeId> elems;
                elems.reserve(node.elements.size());
                for (const auto &el : node.elements) {
                    const TypeId et = el ? resolveType(*el) : TypeRegistry::kError;
                    if (program_.types.isError(et)) return TypeRegistry::kError;
                    if (program_.types.isNever(et)) {
                        diags_.error("E2063", "tuple element cannot have type 'never'", el->span);
                        return TypeRegistry::kError;
                    }
                    if (program_.types.isZone(et)) {
                        diags_.error("E4006", "tuple element cannot have type 'zone'", el->span);
                        return TypeRegistry::kError;
                    }
                    if (!checkNotOpaqueByValue(et, el->span, "tuple element")) {
                        return TypeRegistry::kError;
                    }
                    elems.push_back(et);
                }
                return program_.types.getTuple(std::move(elems));
            } else if constexpr (std::is_same_v<T, ast::ErrorUnionTypeExpr>) {
                std::vector<TypeId> members;
                members.reserve(node.members.size());
                for (const auto &m : node.members) {
                    const TypeId mt = m ? resolveType(*m) : TypeRegistry::kError;
                    if (program_.types.isError(mt)) return TypeRegistry::kError;
                    if (program_.types.isNever(mt)) {
                        diags_.error("E2063", "error union member cannot have type 'never'",
                                     m->span);
                        return TypeRegistry::kError;
                    }
                    if (program_.types.isZone(mt)) {
                        diags_.error("E4006", "error union member cannot have type 'zone'",
                                     m->span);
                        return TypeRegistry::kError;
                    }
                    if (!checkNotOpaqueByValue(mt, m->span, "error union member")) {
                        return TypeRegistry::kError;
                    }
                    members.push_back(mt);
                }
                return program_.types.getErrorUnion(std::move(members), tyExpr.span);
            } else if constexpr (std::is_same_v<T, ast::FnPtrTypeExpr>) {
                std::vector<TypeId> pTypes;
                pTypes.reserve(node.paramTypes.size());
                bool bad = false;
                for (const auto &pt : node.paramTypes) {
                    const TypeId t = pt ? resolveType(*pt) : TypeRegistry::kError;
                    if (program_.types.isError(t)) {
                        bad = true;
                        continue;
                    }
                    if (program_.types.isNever(t)) {
                        diags_.error("E2003", "function pointer parameter cannot have type 'never'",
                                     pt->span);
                        bad = true;
                    } else if (program_.types.isZone(t)) {
                        diags_.error("E4006", "function pointer parameter cannot have type 'zone'",
                                     pt->span);
                        bad = true;
                    } else if (!checkNotOpaqueByValue(t, pt->span, "function pointer parameter")) {
                        bad = true;
                    } else if (node.isExtern) {
                        std::string reason;
                        std::string help;
                        if (!isValidCAbiType(t, /*allowArray=*/false, /*allowUnit=*/false, reason,
                                             help)) {
                            std::vector<std::string> helps;
                            if (!help.empty()) helps.push_back(std::move(help));
                            diags_.error("E2095",
                                         "extern function pointer parameter is not C ABI "
                                         "compatible: " +
                                             reason,
                                         pt->span, {}, std::move(helps));
                            bad = true;
                        }
                    }
                    pTypes.push_back(t);
                }
                const TypeId retTy =
                    node.returnType ? resolveType(*node.returnType) : TypeRegistry::kUnit;
                if (program_.types.isError(retTy)) {
                    bad = true;
                } else if (!checkNotOpaqueByValue(retTy,
                                                  node.returnType ? node.returnType->span
                                                                  : tyExpr.span,
                                                  "function pointer return type")) {
                    bad = true;
                } else if (node.isExtern) {
                    std::string reason;
                    std::string help;
                    if (!isValidCAbiType(retTy, /*allowArray=*/false, /*allowUnit=*/true, reason,
                                         help)) {
                        std::vector<std::string> helps;
                        if (!help.empty()) helps.push_back(std::move(help));
                        diags_.error("E2095",
                                     "extern function pointer return type is not C ABI "
                                     "compatible: " +
                                         reason,
                                     node.returnType ? node.returnType->span : tyExpr.span, {},
                                     std::move(helps));
                        bad = true;
                    }
                }
                if (node.isExtern) {
                    if (!checkCAbiTargetSupported(node.callingConv, tyExpr.span)) {
                        bad = true;
                    }
                }
                if (bad) return TypeRegistry::kError;
                return program_.types.getFnPtr(std::move(pTypes), retTy, node.isExtern,
                                               node.isVariadic, node.callingConv);
            }
        },
        tyExpr.node);
}

void SemanticAnalyzer::registerAllFunctionAndMethodSignatures(bool onlyConstFns) {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        currentModId_ = mid;
        ModuleScope &mod = modules_[mid];
        const ast::Program &astProgram = *mod.ast;

        // 1. Top-level functions and extern functions (skip generic templates).
        for (const auto &astFn : astProgram.functions) {
            if (!astFn.typeParams.empty()) {
                continue;
            }
            if (onlyConstFns ? (!astFn.isConst || astFn.isExtern) : (astFn.isConst && !astFn.isExtern)) {
                continue;
            }
            if (auto existing = mod.functions.find(astFn.name); existing != mod.functions.end()) {
                const Span prevSpan = program_.functions[existing->second].span;
                diags_.error("E2001", "duplicate function declaration '" + astFn.name + "'",
                             astFn.nameSpan,
                             {DiagnosticNote{"previous declaration here", prevSpan}});
                continue;
            }

            hir::Function hirFn;
            hirFn.isExtern = astFn.isExtern;
            hirFn.isConst = astFn.isConst;
            hirFn.hasBody = (astFn.body != nullptr);
            hirFn.isVariadic = astFn.isVariadic;
            hirFn.isInternal = (!astFn.isExtern && mid != kRootModuleId && !astFn.isPub);
            hirFn.callingConv = astFn.isExtern ? astFn.callingConv : CallingConv::Stag;
            hirFn.name = astFn.name;
            if (astFn.isExtern) {
                (void)checkCAbiTargetSupported(hirFn.callingConv, astFn.nameSpan);
            }
            if (astFn.isExtern || (mid == kRootModuleId && astFn.name == "main")) {
                hirFn.irName = astFn.name;
            } else if (mod.manglePrefix.empty()) {
                hirFn.irName = astFn.name;
            } else {
                hirFn.irName = mod.manglePrefix + "$" + astFn.name;
            }
            hirFn.returnType =
                astFn.returnType ? resolveType(*astFn.returnType) : TypeRegistry::kUnit;
            hirFn.span = astFn.span;
            if (program_.types.isZone(hirFn.returnType)) {
                diags_.error("E4006", "function cannot return a lexical zone handle",
                             astFn.returnType ? astFn.returnType->span : astFn.nameSpan);
            }

            (void)checkNotOpaqueByValue(hirFn.returnType,
                                        astFn.returnType ? astFn.returnType->span : astFn.nameSpan,
                                        "function return type");
            if (astFn.isExtern && !program_.types.isError(hirFn.returnType)) {
                std::string reason;
                std::string help;
                if (!isValidCAbiType(hirFn.returnType, /*allowArray=*/false, /*allowUnit=*/true,
                                     reason, help)) {
                    std::vector<std::string> helps;
                    if (!help.empty()) helps.push_back(std::move(help));
                    diags_.error("E2095",
                                 "extern function '" + astFn.name +
                                     "' return type is not C ABI compatible: " + reason,
                                 astFn.returnType ? astFn.returnType->span : astFn.nameSpan, {},
                                 std::move(helps));
                }
            }

            std::unordered_map<std::string, Span> seenParams;
            for (const auto &param : astFn.params) {
                if (auto pit = seenParams.find(param.name); pit != seenParams.end()) {
                    diags_.error("E2002", "duplicate parameter name '" + param.name + "'",
                                 param.nameSpan,
                                 {DiagnosticNote{"previous parameter here", pit->second}});
                } else {
                    seenParams.emplace(param.name, param.nameSpan);
                }

                const TypeId pTy = param.type ? resolveType(*param.type) : TypeRegistry::kError;
                if (program_.types.isNever(pTy)) {
                    diags_.error("E2003", "function parameter cannot have type 'never'",
                                 param.type ? param.type->span : param.span);
                } else if (program_.types.isZone(pTy)) {
                    if (param.isMutable) {
                        diags_.error("E4006", "borrowed zone parameter cannot be marked 'var'",
                                     param.span);
                    }
                    if (astFn.isConst) {
                        diags_.error("E4006", "'const func' cannot take a 'zone' parameter",
                                     param.span);
                    }
                } else {
                    (void)checkNotOpaqueByValue(pTy, param.type ? param.type->span : param.span,
                                                "function parameter");
                }
                if (astFn.isExtern && !program_.types.isError(pTy)) {
                    if (program_.types.isZeroSized(pTy)) {
                        diags_.error("E2004",
                                     "extern function parameter cannot have zero-sized type '" +
                                         program_.types.format(pTy) + "'",
                                     param.type ? param.type->span : param.span, {},
                                     {"C ABI functions do not accept zero-sized parameters"});
                    } else {
                        std::string reason;
                        std::string help;
                        if (!isValidCAbiType(pTy, /*allowArray=*/false, /*allowUnit=*/false,
                                             reason, help)) {
                            std::vector<std::string> helps;
                            if (!help.empty()) helps.push_back(std::move(help));
                            diags_.error("E2095",
                                         "extern function '" + astFn.name + "' parameter '" +
                                             param.name + "' is not C ABI compatible: " + reason,
                                         param.type ? param.type->span : param.span, {},
                                         std::move(helps));
                        }
                    }
                }
                if (astFn.isExtern && !hirFn.hasBody && param.isMutable) {
                    diags_.error("E2005", "extern function declaration parameter cannot be marked 'var'",
                                 param.span, {},
                                 {"remove 'var' from the extern parameter declaration"});
                }
                bool isManualNoAlias = false;
                if (param.isNoAlias) {
                    if (requireLowLevel(param.noAliasSpan, "@noalias")) {
                        if (!program_.types.isError(pTy) && !program_.types.isPointer(pTy) &&
                            !program_.types.isSlice(pTy)) {
                            diags_.error("E7002",
                                         "'@noalias' parameter '" + param.name +
                                             "' must have a pointer or slice type, found '" +
                                             program_.types.format(pTy) + "'",
                                         param.noAliasSpan);
                        } else {
                            isManualNoAlias = true;
                        }
                    }
                }
                hirFn.paramTypes.push_back(pTy);
                hirFn.paramNoAlias.push_back(isManualNoAlias);
            }

            // Assign FnId AFTER all resolveType calls so nested generic instantiations cannot shift it!
            const hir::FnId id = static_cast<hir::FnId>(program_.functions.size());
            hirFn.id = id;
            fnParamMeta_[id] = FnParamMeta{mid, &astFn, {}};

            if (mid == kRootModuleId && astFn.name == "main") {
                if (astFn.isExtern) {
                    diags_.error("E2006", "'main' cannot be declared as 'extern'", astFn.nameSpan);
                } else {
                    const bool validNoArgs = astFn.params.empty();
                    const bool validStrSliceArg =
                        (hirFn.paramTypes.size() == 1 &&
                         program_.types.isSlice(hirFn.paramTypes[0]) &&
                         !program_.types.get(hirFn.paramTypes[0]).sliceInfo.isMutable &&
                         program_.types.isStr(
                             program_.types.get(hirFn.paramTypes[0]).sliceInfo.element));
                    if (!validNoArgs && !validStrSliceArg) {
                        diags_.error("E2007",
                                     "'main' must take either no parameters or a single '[]str' "
                                     "argument slice",
                                     astFn.nameSpan, {},
                                     {"declare 'fn main() -> i32', 'fn main()', or 'fn main(args: []str) -> i32'"});
                    }
                    if (hirFn.returnType != TypeRegistry::kI32 &&
                        !program_.types.isUnit(hirFn.returnType) &&
                        !program_.types.isNever(hirFn.returnType) &&
                        !program_.types.isError(hirFn.returnType)) {
                        diags_.error("E2008",
                                     "'main' must return 'i32', 'unit', or 'never', found '" +
                                         program_.types.format(hirFn.returnType) + "'",
                                     astFn.returnType ? astFn.returnType->span : astFn.nameSpan, {},
                                     {"change the return type of 'main' to '-> i32' or omit it"});
                    }
                    program_.mainFn = id;
                }
            }

            if (astFn.isExtern) {
                if (auto prev = externFnSymbols_.find(astFn.name); prev != externFnSymbols_.end()) {
                    const hir::Function &prevFn = program_.functions[prev->second.fnId];
                    if (prev->second.hasBody && hirFn.hasBody) {
                        diags_.error("E2001",
                                     "duplicate extern function definition for symbol '" +
                                         astFn.name + "'",
                                     astFn.nameSpan,
                                     {DiagnosticNote{"previous definition here", prev->second.span}});
                    }
                    const bool sigMatch = (prevFn.callingConv == hirFn.callingConv &&
                                           prevFn.isVariadic == hirFn.isVariadic &&
                                           prevFn.returnType == hirFn.returnType &&
                                           prevFn.paramTypes == hirFn.paramTypes);
                    if (!sigMatch) {
                        diags_.error("E2099",
                                     "conflicting extern function declaration for symbol '" +
                                         astFn.name + "' across modules",
                                     astFn.nameSpan,
                                     {DiagnosticNote{"previous declaration here", prev->second.span}});
                    }
                    if (!prev->second.hasBody && hirFn.hasBody) {
                        prev->second.hasBody = true;
                        prev->second.span = astFn.nameSpan;
                    }
                } else {
                    externFnSymbols_.emplace(
                        astFn.name, ExternFnSymInfo{id, hirFn.hasBody, astFn.nameSpan});
                }
            }

            const bool shouldCheckBody = hirFn.hasBody;
            mod.functions.emplace(astFn.name, id);
            program_.functions.push_back(std::move(hirFn));
            if (fnBodyState_.size() <= id) {
                fnBodyState_.resize(id + 1, 0);
            }
            if (shouldCheckBody) {
                const size_t taskIdx = bodyTasks_.size();
                bodyTasks_.push_back(BodyCheckTask{mid, &astFn, id, TypeRegistry::kError, {}, 0});
                fnIdToTaskIdx_.emplace(id, taskIdx);
            }
        }

        // 2. Methods & associated functions in non-generic inherent `on Type { ... }` blocks.
        for (const auto &onBlk : astProgram.onBlocks) {
            if (!onBlk.typeParams.empty() || onBlk.forTrait.has_value()) {
                continue;
            }
            TypeId ownerTy = TypeRegistry::kError;
            if (auto rit = mod.records.find(onBlk.targetType); rit != mod.records.end()) {
                ownerTy = program_.types.getRecord(rit->second).typeId;
            } else if (auto cit = mod.choices.find(onBlk.targetType); cit != mod.choices.end()) {
                ownerTy = program_.types.getChoice(cit->second).typeId;
            } else {
                if (!onlyConstFns) {
                    diags_.error("E2085",
                                 "cannot define 'on " + onBlk.targetType +
                                     "': type must be a record or choice declared in the same module",
                                 onBlk.targetTypeSpan);
                }
                continue;
            }

            for (const auto &mFn : onBlk.methods) {
                if (!mFn.typeParams.empty()) {
                    if (onlyConstFns) continue;
                    if (typeGenericMethods_[ownerTy].find(mFn.name) !=
                            typeGenericMethods_[ownerTy].end() ||
                        typeMethods_[ownerTy].find(mFn.name) != typeMethods_[ownerTy].end()) {
                        diags_.error("E2001",
                                     "duplicate method '" + mFn.name + "' on type '" +
                                         onBlk.targetType + "'",
                                     mFn.nameSpan);
                        continue;
                    }
                    std::unordered_map<std::string, TypeId> selfBind;
                    selfBind["Self"] = ownerTy;
                    typeGenericMethods_[ownerTy].emplace(
                        mFn.name,
                        GenericMethodTemplate{mid, ownerTy, &mFn, std::move(selfBind), mFn.isPub});
                    continue;
                }
                if (onlyConstFns ? !mFn.isConst : mFn.isConst) {
                    continue;
                }
                if (auto existing = typeMethods_[ownerTy].find(mFn.name);
                    existing != typeMethods_[ownerTy].end()) {
                    diags_.error("E2001",
                                 "duplicate method '" + mFn.name + "' on type '" +
                                     onBlk.targetType + "'",
                                 mFn.nameSpan,
                                 {DiagnosticNote{"previous method here", existing->second.span}});
                    continue;
                }

                auto savedSelf = saveSemaState();
                currentModId_ = mid;
                typeParamBindings_["Self"] = ownerTy;

                hir::Function hirFn;
                hirFn.isExtern = false;
                hirFn.isConst = mFn.isConst;
                hirFn.hasBody = (mFn.body != nullptr);
                hirFn.isInternal = (mid != kRootModuleId && !mFn.isPub);
                hirFn.name = onBlk.targetType + "::" + mFn.name;
                hirFn.irName = (mod.manglePrefix.empty() ? "" : (mod.manglePrefix + "$")) +
                               onBlk.targetType + "$" + mFn.name;
                hirFn.returnType =
                    mFn.returnType ? resolveType(*mFn.returnType) : TypeRegistry::kUnit;
                hirFn.span = mFn.span;

                (void)checkNotOpaqueByValue(hirFn.returnType,
                                            mFn.returnType ? mFn.returnType->span : mFn.nameSpan,
                                            "method return type");

                // Prepend implicit `self` parameter type when present.
                if (mFn.selfKind == ast::SelfKind::Value ||
                    mFn.selfKind == ast::SelfKind::MutValue) {
                    (void)checkNotOpaqueByValue(ownerTy, mFn.nameSpan, "method receiver 'self'");
                    hirFn.paramTypes.push_back(ownerTy);
                    hirFn.paramNoAlias.push_back(false);
                } else if (mFn.selfKind == ast::SelfKind::Ref) {
                    hirFn.paramTypes.push_back(program_.types.getPointer(ownerTy, false));
                    hirFn.paramNoAlias.push_back(false);
                } else if (mFn.selfKind == ast::SelfKind::MutRef) {
                    hirFn.paramTypes.push_back(program_.types.getPointer(ownerTy, true));
                    hirFn.paramNoAlias.push_back(false);
                }

                std::unordered_map<std::string, Span> seenParams;
                for (const auto &param : mFn.params) {
                    if (auto pit = seenParams.find(param.name); pit != seenParams.end()) {
                        diags_.error("E2002", "duplicate parameter name '" + param.name + "'",
                                     param.nameSpan,
                                     {DiagnosticNote{"previous parameter here", pit->second}});
                    } else {
                        seenParams.emplace(param.name, param.nameSpan);
                    }
                    const TypeId pTy = param.type ? resolveType(*param.type) : TypeRegistry::kError;
                    if (program_.types.isNever(pTy)) {
                        diags_.error("E2003", "method parameter cannot have type 'never'",
                                     param.type ? param.type->span : param.span);
                    } else {
                        (void)checkNotOpaqueByValue(pTy, param.type ? param.type->span : param.span,
                                                    "method parameter");
                    }
                    bool isManualNoAlias = false;
                    if (param.isNoAlias) {
                        if (requireLowLevel(param.noAliasSpan, "@noalias")) {
                            if (!program_.types.isError(pTy) && !program_.types.isPointer(pTy) &&
                                !program_.types.isSlice(pTy)) {
                                diags_.error("E7002",
                                             "'@noalias' parameter '" + param.name +
                                                 "' must have a pointer or slice type, found '" +
                                                 program_.types.format(pTy) + "'",
                                             param.noAliasSpan);
                            } else {
                                isManualNoAlias = true;
                            }
                        }
                    }
                    hirFn.paramTypes.push_back(pTy);
                    hirFn.paramNoAlias.push_back(isManualNoAlias);
                }

                restoreSemaState(std::move(savedSelf));

                const hir::FnId id = static_cast<hir::FnId>(program_.functions.size());
                hirFn.id = id;
                typeMethods_[ownerTy].emplace(
                    mFn.name, MethodInfo{id, mFn.selfKind, mFn.isPub, mid, mFn.span});
                program_.functions.push_back(std::move(hirFn));
                if (fnBodyState_.size() <= id) {
                    fnBodyState_.resize(id + 1, 0);
                }
                const size_t taskIdx = bodyTasks_.size();
                std::unordered_map<std::string, TypeId> taskSelf;
                taskSelf["Self"] = ownerTy;
                fnParamMeta_[id] = FnParamMeta{mid, &mFn, taskSelf};
                bodyTasks_.push_back(
                    BodyCheckTask{mid, &mFn, id, ownerTy, std::move(taskSelf), 0});
                fnIdToTaskIdx_.emplace(id, taskIdx);
            }
        }

        // 3. Built-in root-module `test "name" { ... }` blocks.
        if (!onlyConstFns && mid == kRootModuleId) {
            std::unordered_map<std::string, Span> seenTestNames;
            for (const auto &astTest : astProgram.tests) {
                if (auto prev = seenTestNames.find(astTest.name); prev != seenTestNames.end()) {
                    diags_.error("E2165",
                                 "duplicate test name '" + astTest.name + "'",
                                 astTest.nameSpan,
                                 {DiagnosticNote{"previous test with this name declared here",
                                                 prev->second}},
                                 {"give each 'test' block a unique name"});
                    continue;
                }
                seenTestNames.emplace(astTest.name, astTest.nameSpan);

                const hir::FnId id = static_cast<hir::FnId>(program_.functions.size());
                hir::Function hirFn;
                hirFn.id = id;
                hirFn.name = "__stag_test_" + std::to_string(program_.tests.size());
                hirFn.irName = hirFn.name;
                hirFn.returnType = TypeRegistry::kUnit;
                hirFn.hasBody = true;
                hirFn.isInternal = true;
                hirFn.span = astTest.span;

                program_.tests.push_back(hir::TestEntry{astTest.name, id, astTest.span});
                program_.functions.push_back(std::move(hirFn));
                if (fnBodyState_.size() <= id) {
                    fnBodyState_.resize(id + 1, 0);
                }
                const size_t taskIdx = bodyTasks_.size();
                bodyTasks_.push_back(
                    BodyCheckTask{mid, nullptr, id, TypeRegistry::kError, {}, 0, &astTest});
                fnIdToTaskIdx_.emplace(id, taskIdx);
            }
        }
    }
}

void SemanticAnalyzer::checkTestBody(const ast::TestDecl &astTest, hir::FnId fnId) {
    currentFnId_ = fnId;
    syntheticFn_ = nullptr;
    localUsage_.clear();
    localMovedAt_.clear();
    scopes_.clear();
    loopStack_.clear();
    dispatchStack_.clear();
    nextLoopId_ = 0;
    nextZoneId_ = 0;
    nextDispatchId_ = 0;
    deferDepth_ = 0;
    activeCleanupDepth_ = 0;
    inPlaceContext_ = false;
    activeClosureCaptures_.clear();

    const size_t errorsBefore = diags_.errorCount();
    pushScope();
    if (astTest.body) {
        hir::ExprPtr bodyExpr = checkBlock(*astTest.body, TypeRegistry::kUnit);
        hir::Function &hirFn = curFn();
        hirFn.body = std::move(bodyExpr);
        if (hirFn.body && !program_.types.isError(hirFn.body->type) &&
            !program_.types.isNever(hirFn.body->type) &&
            !program_.types.isUnit(hirFn.body->type)) {
            diags_.error("E2010",
                         "test '" + astTest.name + "' body must evaluate to 'unit', found '" +
                             program_.types.format(hirFn.body->type) + "'",
                         hirFn.body->span);
        }
    }
    popScope();
    if (curFn().hints.criticalHint && inCriticalDepth_ > 0) {
        --inCriticalDepth_;
    }

    if (diags_.errorCount() == errorsBefore) {
        emitLocalUsageWarnings(curFn());
    }
    currentFnId_ = hir::kInvalidFnId;
}

void SemanticAnalyzer::checkFunctionBody(const ast::FnDecl &astFn, hir::FnId fnId,
                                         TypeId selfOwnerType) {
    currentFnId_ = fnId;
    syntheticFn_ = nullptr;
    localUsage_.clear();
    localMovedAt_.clear();
    scopes_.clear();
    loopStack_.clear();
    dispatchStack_.clear();
    nextLoopId_ = 0;
    localUsage_.clear();
    localInCritical_.clear();
    localMovedAt_.clear();
    scopes_.clear();
    loopStack_.clear();
    dispatchStack_.clear();
    nextLoopId_ = 0;
    nextZoneId_ = 0;
    nextDispatchId_ = 0;
    deferDepth_ = 0;
    activeCleanupDepth_ = 0;
    inCriticalDepth_ = 0;
    inPlaceContext_ = false;
    activeClosureCaptures_.clear();

    const size_t errorsBefore = diags_.errorCount();

    if (!astFn.hints.empty()) {
        curFn().hints = lowerFnHints(astFn.hints, diags_);
    }
    if (curFn().hints.criticalHint) {
        ++inCriticalDepth_;
    }

    pushScope();
    uint32_t paramIdx = 0;
    if (astFn.selfKind != ast::SelfKind::None && !program_.types.isError(selfOwnerType)) {
        const bool selfMut = (astFn.selfKind == ast::SelfKind::MutValue);
        declareLocal("self", curFn().paramTypes[0], selfMut, true, paramIdx++, astFn.selfSpan);
        // Mark `self` read so unused-self never triggers spurious warnings, while still checking `stag self`.
        localUsage_[0].read = true;
    }
    for (uint32_t i = 0; i < astFn.params.size(); ++i) {
        const auto &p = astFn.params[i];
        const TypeId pTy = curFn().paramTypes[paramIdx];
        if (p.defaultValue) {
            // Validate default parameter expression once against its declared type (in empty local scope).
            auto defHir = checkDefaultArgExpr(*p.defaultValue, pTy, currentModId_, typeParamBindings_);
            if (defHir && !program_.types.isError(defHir->type) &&
                !program_.types.isNever(defHir->type) && !program_.types.isError(pTy) &&
                defHir->type != pTy && !canImplicitlyCoerce(defHir->type, pTy)) {
                diags_.error("E2026",
                             "default value for parameter '" + p.name + "': expected '" +
                                 program_.types.format(pTy) + "', found '" +
                                 program_.types.format(defHir->type) + "'",
                             defHir->span, {}, mismatchHelp(pTy, defHir->type));
            }
        }
        const hir::LocalId loc =
            declareLocal(p.name, pTy, p.isMutable, true, paramIdx, p.nameSpan);
        if (paramIdx < curFn().paramNoAlias.size() && curFn().paramNoAlias[paramIdx]) {
            curFn().locals[loc].isManualNoAlias = true;
        }
        if (program_.types.isZone(pTy)) {
            curFn().locals[loc].boundZoneId = nextZoneId_++;
            localUsage_[loc].read = true;
        }
        ++paramIdx;
    }

    if (!astFn.hints.empty()) {
        checkFnContracts(astFn, curFn());
    }

    if (astFn.body) {
        const TypeId expectedRet = curFn().returnType;
        hir::ExprPtr bodyExpr = checkExpr(*astFn.body, expectedRet);
        hir::Function &hirFn = curFn();
        hirFn.body = std::move(bodyExpr);
        if (hirFn.body && !program_.types.isError(hirFn.body->type) &&
            program_.types.isRecord(hirFn.body->type)) {
            if (auto clIt = closureRecords_.find(program_.types.get(hirFn.body->type).recordId);
                clIt != closureRecords_.end() && clIt->second.capturesByRef) {
                diags_.error("E2142",
                             "closure capturing local variable by reference cannot escape its "
                             "defining function",
                             hirFn.body->span, {},
                             {"only closures capturing immutable values by copy can be returned"});
            }
        }
        if (hirFn.body && !program_.types.isError(hirFn.body->type) &&
            !program_.types.isNever(hirFn.body->type) &&
            !program_.types.isError(hirFn.returnType) &&
            hirFn.body->type != hirFn.returnType &&
            canImplicitlyCoerce(hirFn.body->type, hirFn.returnType)) {
            hirFn.body = coerceExpr(std::move(hirFn.body), hirFn.returnType);
        }
        if (hirFn.body && !program_.types.isError(hirFn.body->type) &&
            !program_.types.isNever(hirFn.body->type) &&
            !program_.types.isError(hirFn.returnType) &&
            hirFn.body->type != hirFn.returnType) {
            std::vector<DiagnosticNote> notes;
            std::vector<std::string> helps = mismatchHelp(hirFn.returnType, hirFn.body->type);

            if (program_.types.isUnit(hirFn.body->type) &&
                !program_.types.isUnit(hirFn.returnType)) {
                if (const auto *blk = std::get_if<hir::BlockExpr>(&hirFn.body->node)) {
                    if (!blk->tail && !blk->stmts.empty()) {
                        if (const auto *lastEs =
                                std::get_if<hir::ExprStmt>(&blk->stmts.back().node)) {
                            if (lastEs->expr && lastEs->expr->type == hirFn.returnType) {
                                notes.push_back(DiagnosticNote{
                                    "final statement evaluates to '" +
                                        program_.types.format(hirFn.returnType) +
                                        "' but is terminated by ';'",
                                    blk->stmts.back().span,
                                });
                                helps.push_back(
                                    "remove the trailing ';' on the final expression to return its value");
                            }
                        }
                    }
                }
            }

            diags_.error("E2010",
                         "mismatched return type in function '" + hirFn.name + "': expected '" +
                             program_.types.format(hirFn.returnType) + "', found '" +
                             program_.types.format(hirFn.body->type) + "'",
                         hirFn.body->span, std::move(notes), std::move(helps));
        }
    }

    if (curFn().hints.criticalHint && inCriticalDepth_ > 0) {
        --inCriticalDepth_;
    }

    if (diags_.errorCount() == errorsBefore) {
        emitLocalUsageWarnings(curFn());
    }

    popScope();
    currentFnId_ = hir::kInvalidFnId;
}

void SemanticAnalyzer::emitLocalUsageWarnings(const hir::Function &hirFn) {
    if (hirFn.hints.criticalHint) {
        return;
    }
    for (size_t i = 0; i < hirFn.locals.size() && i < localUsage_.size(); ++i) {
        if (i < localInCritical_.size() && localInCritical_[i]) {
            continue;
        }
        const hir::LocalDecl &loc = hirFn.locals[i];
        const LocalUsage &usage = localUsage_[i];
        if (loc.name.empty() || loc.name[0] == '_') {
            continue;
        }
        if (!loc.isParam && !usage.read && !usage.mutated) {
            diags_.warning("W2002", "unused local variable '" + loc.name + "'", loc.span, {},
                           {"prefix with an underscore ('_" + loc.name +
                            "') if this binding is intentionally unused"});
        } else if (loc.isMutable && !usage.mutated) {
            diags_.warning("W2003", "mutable binding '" + loc.name + "' is never mutated", loc.span,
                           {},
                           {"consider declaring '" + loc.name + "' with ':=' instead of 'var'"});
        }
    }
}

void SemanticAnalyzer::pushScope() {
    scopes_.emplace_back();
}

void SemanticAnalyzer::popScope() {
    if (!scopes_.empty()) {
        scopes_.pop_back();
    }
}

hir::LocalId SemanticAnalyzer::declareLocal(const std::string &name, TypeId type, bool isMutable,
                                            bool isParam, uint32_t paramIndex, Span span) {
    const hir::LocalId id = static_cast<hir::LocalId>(curFn().locals.size());
    curFn().locals.push_back(hir::LocalDecl{
        id,
        name,
        type,
        isMutable,
        isParam,
        paramIndex,
        span,
    });
    localUsage_.push_back(LocalUsage{false, false});
    localInCritical_.push_back(inCriticalDepth_ > 0);
    localMovedAt_.push_back(std::nullopt);
    if (!scopes_.empty()) {
        scopes_.back()[name] = id;
    }
    return id;
}

std::optional<hir::LocalId> SemanticAnalyzer::lookupLocal(const std::string &name) const {
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
        if (auto found = it->find(name); found != it->end()) {
            return found->second;
        }
    }
    return std::nullopt;
}

std::vector<std::string> SemanticAnalyzer::collectVisibleValueNames() const {
    std::vector<std::string> names;
    std::unordered_set<std::string> seen;
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
        for (const auto &[k, _] : *it) {
            if (seen.insert(k).second) names.push_back(k);
        }
    }
    for (const auto &[k, _] : curMod().consts) {
        if (seen.insert(k).second) names.push_back(k);
    }
    for (const auto &[k, _] : curMod().globals) {
        if (seen.insert(k).second) names.push_back(k);
    }
    for (const auto &[impName, target] : curMod().selectiveImports) {
        const auto &tm = modules_[target.first];
        if ((tm.consts.count(target.second) || tm.globals.count(target.second)) &&
            seen.insert(impName).second) {
            names.push_back(impName);
        }
    }
    return names;
}

std::vector<std::string> SemanticAnalyzer::collectFunctionNames() const {
    std::vector<std::string> names;
    for (const auto &[k, _] : curMod().functions) {
        names.push_back(k);
    }
    for (const auto &[k, _] : curMod().genericFns) {
        names.push_back(k);
    }
    for (const auto &[impName, target] : curMod().selectiveImports) {
        const auto &tm = modules_[target.first];
        if (tm.functions.count(target.second) || tm.genericFns.count(target.second)) {
            names.push_back(impName);
        }
    }
    return names;
}

std::vector<std::string> SemanticAnalyzer::collectActiveLoopLabels() const {
    std::vector<std::string> labels;
    for (const auto &ctx : loopStack_) {
        if (ctx.label.has_value()) {
            labels.push_back(*ctx.label);
        }
    }
    return labels;
}

hir::ExprPtr SemanticAnalyzer::constValueToHir(const ConstValue &cv, Span span) const {
    const auto &tr = program_.types;
    switch (cv.kind) {
    case ConstKind::Int:
        return std::make_unique<hir::Expr>(hir::Expr{hir::IntConst{cv.intBits}, cv.type, span});
    case ConstKind::Float:
        return std::make_unique<hir::Expr>(hir::Expr{hir::FloatConst{cv.floatVal}, cv.type, span});
    case ConstKind::Bool:
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::BoolConst{cv.boolVal}, TypeRegistry::kBool, span});
    case ConstKind::Str:
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::StrConst{cv.strVal}, TypeRegistry::kStr, span});
    case ConstKind::NullPtr:
        return std::make_unique<hir::Expr>(hir::Expr{hir::NullConst{}, cv.type, span});
    case ConstKind::FnPtr:
        return std::make_unique<hir::Expr>(hir::Expr{hir::FnRef{cv.fnId}, cv.type, span});
    case ConstKind::Array: {
        hir::ArrayLitExpr arr;
        arr.elements.reserve(cv.elements.size());
        for (const auto &el : cv.elements) {
            arr.elements.push_back(constValueToHir(el, span));
        }
        return std::make_unique<hir::Expr>(hir::Expr{std::move(arr), cv.type, span});
    }
    case ConstKind::Record: {
        const RecordId rid = tr.get(cv.type).recordId;
        const RecordDef &rec = tr.getRecord(rid);
        hir::RecordLitExpr lit;
        lit.recordId = rid;
        if (rec.isUnion) {
            if (cv.activeIndex < cv.elements.size()) {
                lit.fieldInits.emplace_back(cv.activeIndex,
                                            constValueToHir(cv.elements[cv.activeIndex], span));
            }
        } else {
            for (uint32_t i = 0; i < cv.elements.size(); ++i) {
                lit.fieldInits.emplace_back(i, constValueToHir(cv.elements[i], span));
            }
        }
        return std::make_unique<hir::Expr>(hir::Expr{std::move(lit), cv.type, span});
    }
    case ConstKind::Choice: {
        const ChoiceId cid = tr.get(cv.type).choiceId;
        const ChoiceDef &ch = tr.getChoice(cid);
        const ChoiceVariantInfo &vInfo = ch.variants[cv.activeIndex];
        hir::ChoiceLitExpr lit;
        lit.choiceId = cid;
        lit.variantIndex = cv.activeIndex;
        if (vInfo.kind == VariantKind::Tuple && !cv.elements.empty()) {
            lit.tuplePayload = constValueToHir(cv.elements[0], span);
        } else if (vInfo.kind == VariantKind::Record) {
            for (uint32_t i = 0; i < cv.elements.size(); ++i) {
                lit.fieldInits.emplace_back(i, constValueToHir(cv.elements[i], span));
            }
        }
        return std::make_unique<hir::Expr>(hir::Expr{std::move(lit), cv.type, span});
    }
    case ConstKind::Tuple: {
        hir::TupleLitExpr lit;
        lit.elements.reserve(cv.elements.size());
        for (const auto &el : cv.elements) {
            lit.elements.push_back(constValueToHir(el, span));
        }
        return std::make_unique<hir::Expr>(hir::Expr{std::move(lit), cv.type, span});
    }
    case ConstKind::Unit:
    case ConstKind::Error:
        break;
    }
    return std::make_unique<hir::Expr>(hir::Expr{hir::UnitConst{}, TypeRegistry::kUnit, span});
}

bool SemanticAnalyzer::isAddressablePlace(const hir::Expr &e) const noexcept {
    if (std::holds_alternative<hir::LocalRef>(e.node) ||
        std::holds_alternative<hir::GlobalRef>(e.node)) {
        return true;
    }
    if (std::holds_alternative<hir::DerefExpr>(e.node)) {
        return true;
    }
    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&e.node)) {
        return fa->autoDeref || (fa->base && isAddressablePlace(*fa->base));
    }
    if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&e.node)) {
        return ti->autoDeref || (ti->base && isAddressablePlace(*ti->base));
    }
    if (const auto *ix = std::get_if<hir::IndexExpr>(&e.node)) {
        if (program_.types.isSlice(ix->containerType) || program_.types.isStr(ix->containerType)) {
            return true;
        }
        return ix->autoDeref || (ix->base && isAddressablePlace(*ix->base));
    }
    return false;
}

bool SemanticAnalyzer::isMutablePlace(const hir::Expr &e) const noexcept {
    if (const auto *lr = std::get_if<hir::LocalRef>(&e.node)) {
        return curFn().locals[lr->local].isMutable;
    }
    if (const auto *gr = std::get_if<hir::GlobalRef>(&e.node)) {
        return program_.externGlobals[gr->global].isMutable;
    }
    if (const auto *dr = std::get_if<hir::DerefExpr>(&e.node)) {
        return dr->operand && program_.types.isPointer(dr->operand->type) &&
               program_.types.get(dr->operand->type).ptrInfo.isMutable;
    }
    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&e.node)) {
        const RecordDef &rd = program_.types.getRecord(fa->recordId);
        if (fa->fieldIndex < rd.fields.size() && rd.fields[fa->fieldIndex].isConst) {
            return false;
        }
        if (fa->autoDeref) {
            return fa->base && program_.types.isPointer(fa->base->type) &&
                   program_.types.get(fa->base->type).ptrInfo.isMutable;
        }
        return fa->base && isMutablePlace(*fa->base);
    }
    if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&e.node)) {
        if (ti->autoDeref) {
            return ti->base && program_.types.isPointer(ti->base->type) &&
                   program_.types.get(ti->base->type).ptrInfo.isMutable;
        }
        return ti->base && isMutablePlace(*ti->base);
    }
    if (const auto *ix = std::get_if<hir::IndexExpr>(&e.node)) {
        if (program_.types.isSlice(ix->containerType)) {
            return program_.types.get(ix->containerType).sliceInfo.isMutable;
        }
        if (program_.types.isStr(ix->containerType)) {
            return false;
        }
        if (ix->autoDeref) {
            return ix->base && program_.types.isPointer(ix->base->type) &&
                   program_.types.get(ix->base->type).ptrInfo.isMutable;
        }
        return ix->base && isMutablePlace(*ix->base);
    }
    return false;
}

void SemanticAnalyzer::markPlaceMutated(const hir::Expr &e) noexcept {
    if (const auto *lr = std::get_if<hir::LocalRef>(&e.node)) {
        localUsage_[lr->local].mutated = true;
        return;
    }
    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&e.node)) {
        if (!fa->autoDeref && fa->base) {
            markPlaceMutated(*fa->base);
        }
        return;
    }
    if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&e.node)) {
        if (!ti->autoDeref && ti->base) {
            markPlaceMutated(*ti->base);
        }
        return;
    }
    if (const auto *ix = std::get_if<hir::IndexExpr>(&e.node)) {
        if ((program_.types.isArray(ix->containerType) ||
             program_.types.isVector(ix->containerType)) &&
            !ix->autoDeref && ix->base) {
            markPlaceMutated(*ix->base);
        }
    }
}

void SemanticAnalyzer::diagnoseImmutablePlace(const hir::Expr &place, Span span,
                                              const char *action) {
    const hir::Expr *cur = &place;
    while (cur) {
        if (const auto *lr = std::get_if<hir::LocalRef>(&cur->node)) {
            const auto &loc = curFn().locals[lr->local];
            diags_.error("E2022",
                         std::string("cannot ") + action + " immutable " +
                             (loc.isParam ? "parameter" : "binding") + " '" + loc.name + "'",
                         span, {DiagnosticNote{"immutable binding declared here", loc.span}},
                         {"declare '" + loc.name + "' with 'var' to allow mutation"});
            return;
        }
        if (const auto *gr = std::get_if<hir::GlobalRef>(&cur->node)) {
            const auto &g = program_.externGlobals[gr->global];
            diags_.error("E2022",
                         std::string("cannot ") + action + " immutable " +
                             (g.isExtern ? "extern global '" : "static variable '") + g.name + "'",
                         span,
                         {DiagnosticNote{g.isExtern ? "extern global declared here"
                                                    : "static variable declared here",
                                         g.span}},
                         {std::string("declare '") + g.name + "' with '" +
                          (g.isExtern ? "extern var" : "static var") + "' to allow mutation"});
            return;
        }
        if (const auto *dr = std::get_if<hir::DerefExpr>(&cur->node)) {
            diags_.error("E2022",
                         std::string("cannot ") + action + " through read-only pointer '" +
                             program_.types.format(dr->operand->type) + "'",
                         span, {},
                         {"use a mutable pointer '*mut T' obtained via '&mut ...'"});
            return;
        }
        if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
            const RecordDef &rd = program_.types.getRecord(fa->recordId);
            if (fa->fieldIndex < rd.fields.size() && rd.fields[fa->fieldIndex].isConst) {
                diags_.error("E2022",
                             std::string("cannot ") + action + " const field '" +
                                 rd.fields[fa->fieldIndex].name + "' of record '" + rd.name + "'",
                             span, {},
                             {"field '" + rd.fields[fa->fieldIndex].name +
                              "' is declared 'const' in its C record definition and cannot be "
                              "mutated"});
                return;
            }
            if (fa->autoDeref) {
                diags_.error("E2022",
                             std::string("cannot ") + action + " through read-only pointer '" +
                                 program_.types.format(fa->base->type) + "'",
                             span, {},
                             {"use a mutable pointer '*mut T' obtained via '&mut ...'"});
                return;
            }
            cur = fa->base.get();
            continue;
        }
        if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
            if (ti->autoDeref) {
                diags_.error("E2022",
                             std::string("cannot ") + action + " through read-only pointer '" +
                                 program_.types.format(ti->base->type) + "'",
                             span, {},
                             {"use a mutable pointer '*mut T' obtained via '&mut ...'"});
                return;
            }
            cur = ti->base.get();
            continue;
        }
        if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
            if (program_.types.isStr(ix->containerType)) {
                diags_.error("E2022",
                             std::string("cannot ") + action + " into immutable 'str' slice",
                             span);
                return;
            }
            if (program_.types.isSlice(ix->containerType)) {
                diags_.error("E2022",
                             std::string("cannot ") + action + " through read-only slice '" +
                                 program_.types.format(ix->containerType) + "'",
                             span, {},
                             {"use a mutable slice '[]mut T' to allow element writes"});
                return;
            }
            if (ix->autoDeref) {
                diags_.error("E2022",
                             std::string("cannot ") + action + " through read-only pointer '" +
                                 program_.types.format(ix->base->type) + "'",
                             span, {},
                             {"use a mutable pointer '*mut T' obtained via '&mut ...'"});
                return;
            }
            cur = ix->base.get();
            continue;
        }
        break;
    }
    diags_.error("E2022", std::string("cannot ") + action + " immutable place", span);
}

bool SemanticAnalyzer::isSafeWidening(TypeId from, TypeId to) const noexcept {
    // Mathematically injective, 100% lossless widening conversions ONLY:
    // Signed -> wider signed, Unsigned -> wider unsigned, Unsigned -> strictly wider signed, f32 -> f64.
    switch (from) {
    case TypeRegistry::kI8:
        return to == TypeRegistry::kI16 || to == TypeRegistry::kI32 || to == TypeRegistry::kI64;
    case TypeRegistry::kI16:
        return to == TypeRegistry::kI32 || to == TypeRegistry::kI64;
    case TypeRegistry::kI32:
        return to == TypeRegistry::kI64;
    case TypeRegistry::kU8:
        return to == TypeRegistry::kU16 || to == TypeRegistry::kU32 || to == TypeRegistry::kU64 ||
               to == TypeRegistry::kI16 || to == TypeRegistry::kI32 || to == TypeRegistry::kI64;
    case TypeRegistry::kU16:
        return to == TypeRegistry::kU32 || to == TypeRegistry::kU64 ||
               to == TypeRegistry::kI32 || to == TypeRegistry::kI64;
    case TypeRegistry::kU32:
        return to == TypeRegistry::kU64 || to == TypeRegistry::kI64;
    case TypeRegistry::kF32:
        return to == TypeRegistry::kF64;
    default:
        return false;
    }
}

std::optional<TypeId> SemanticAnalyzer::findKitTextType() const noexcept {
    for (const auto &m : modules_) {
        if (m.name == "kit::text") {
            if (auto it = m.records.find("Text"); it != m.records.end()) {
                return program_.types.getRecord(it->second).typeId;
            }
        }
    }
    return std::nullopt;
}

std::optional<hir::FnId> SemanticAnalyzer::findKitTextAsStrFn(TypeId textTy) const noexcept {
    if (auto tit = typeMethods_.find(textTy); tit != typeMethods_.end()) {
        if (auto mit = tit->second.find("as_str"); mit != tit->second.end()) {
            return mit->second.fnId;
        }
    }
    return std::nullopt;
}

bool SemanticAnalyzer::isKitTextType(TypeId ty) const noexcept {
    auto textTy = findKitTextType();
    return textTy.has_value() && ty == *textTy;
}

bool SemanticAnalyzer::canImplicitlyCoerce(TypeId from, TypeId to) const noexcept {
    const auto &tr = program_.types;
    if (from == to) return true;
    if (tr.isError(from) || tr.isError(to) || tr.isNever(from)) return true;
    // Safe lossless numeric widening
    if (isSafeWidening(from, to)) return true;
    // Safe mutability weakening: `*mut T` -> `*T` and `[]mut T` -> `[]T`
    if (tr.isPointer(from) && tr.isPointer(to)) {
        const auto fp = tr.get(from).ptrInfo;
        const auto tp = tr.get(to).ptrInfo;
        return fp.pointee == tp.pointee && fp.isMutable && !tp.isMutable;
    }
    if (tr.isSlice(from) && tr.isSlice(to)) {
        const auto fs = tr.get(from).sliceInfo;
        const auto ts = tr.get(to).sliceInfo;
        return fs.element == ts.element && fs.isMutable && !ts.isMutable;
    }
    // Safe non-moving borrow coercion: `Text` / `*Text` / `*mut Text` -> `str` via `Text.as_str()`
    if (tr.isStr(to)) {
        if (auto textTy = findKitTextType(); textTy.has_value() && findKitTextAsStrFn(*textTy)) {
            if (from == *textTy) return true;
            if (tr.isPointer(from) && tr.get(from).ptrInfo.pointee == *textTy) return true;
        }
    }
    // Safe structural error union widening: `E1` -> `E1 | E2` and `E1 | E2` -> `E1 | E2 | E3`
    if (tr.isErrorUnion(to)) {
        if (tr.findErrorUnionMember(to, from).has_value()) {
            return true;
        }
        if (tr.isErrorUnion(from)) {
            const auto &srcMembers = tr.getChoice(tr.get(from).choiceId).errorUnionMembers;
            bool allInDst = !srcMembers.empty();
            for (TypeId sm : srcMembers) {
                if (!tr.findErrorUnionMember(to, sm).has_value()) {
                    allInDst = false;
                    break;
                }
            }
            if (allInDst) return true;
        }
    }
    return false;
}

hir::ExprPtr SemanticAnalyzer::coerceExpr(hir::ExprPtr expr, TypeId targetTy) {
    if (!expr || expr->type == targetTy || program_.types.isError(expr->type) ||
        program_.types.isNever(expr->type) || program_.types.isError(targetTy)) {
        return expr;
    }
    if (!canImplicitlyCoerce(expr->type, targetTy)) {
        return expr;
    }
    const Span sp = expr->span;
    const auto &tr = program_.types;
    // Structural error union widening: lift member or subset union into superset error union
    if (tr.isErrorUnion(targetTy)) {
        const ChoiceId dstCid = tr.get(targetTy).choiceId;
        if (auto memberIdx = tr.findErrorUnionMember(targetTy, expr->type)) {
            hir::ChoiceLitExpr lit;
            lit.choiceId = dstCid;
            lit.variantIndex = *memberIdx;
            lit.tuplePayload = std::move(expr);
            return std::make_unique<hir::Expr>(hir::Expr{std::move(lit), targetTy, sp});
        }
        if (tr.isErrorUnion(expr->type)) {
            const ChoiceId srcCid = tr.get(expr->type).choiceId;
            const auto srcMembers = tr.getChoice(srcCid).errorUnionMembers;
            hir::WhenMatchExpr wm;
            wm.subject = std::move(expr);
            for (uint32_t i = 0; i < srcMembers.size(); ++i) {
                const TypeId sm = srcMembers[i];
                const auto dstIdx = tr.findErrorUnionMember(targetTy, sm);
                if (!dstIdx.has_value()) continue;
                pushScope();
                const hir::LocalId payLoc =
                    declareLocal("_eu_lift_" + std::to_string(i), sm, false, false, 0, sp);
                popScope();
                hir::ChoiceLitExpr lit;
                lit.choiceId = dstCid;
                lit.variantIndex = *dstIdx;
                lit.tuplePayload = std::make_unique<hir::Expr>(
                    hir::Expr{hir::LocalRef{payLoc, typeNeedsDrop(sm)}, sm, sp});
                hir::MatchArm arm;
                arm.kind = hir::MatchArmKind::ChoiceVariant;
                arm.choiceId = srcCid;
                arm.variantIndex = i;
                arm.tupleBindLocal = payLoc;
                arm.body = std::make_unique<hir::Expr>(hir::Expr{std::move(lit), targetTy, sp});
                arm.span = sp;
                wm.arms.push_back(std::move(arm));
            }
            return std::make_unique<hir::Expr>(hir::Expr{std::move(wm), targetTy, sp});
        }
    }
    if (tr.isStr(targetTy)) {
        if (auto textTy = findKitTextType(); textTy.has_value()) {
            if (auto asStrFn = findKitTextAsStrFn(*textTy); asStrFn.has_value()) {
                const TypeId textPtrTy = program_.types.getPointer(*textTy, false);
                if (expr->type == *textTy) {
                    // Undo move if `expr` was a LocalRef checked without `expected = str` (e.g. `t == "ok"`).
                    if (auto *lr = std::get_if<hir::LocalRef>(&expr->node)) {
                        if (lr->isMove && lr->local < localMovedAt_.size() &&
                            localMovedAt_[lr->local].has_value() &&
                            localMovedAt_[lr->local]->begin == sp.begin &&
                            localMovedAt_[lr->local]->end == sp.end) {
                            lr->isMove = false;
                            localMovedAt_[lr->local] = std::nullopt;
                        }
                    }
                    auto addrArg = std::make_unique<hir::Expr>(
                        hir::Expr{hir::AddrOfExpr{std::move(expr), true}, textPtrTy, sp});
                    std::vector<hir::ExprPtr> callArgs;
                    callArgs.push_back(std::move(addrArg));
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::CallExpr{*asStrFn, std::move(callArgs)}, targetTy, sp});
                }
                if (tr.isPointer(expr->type) && tr.get(expr->type).ptrInfo.pointee == *textTy) {
                    hir::ExprPtr ptrArg = std::move(expr);
                    if (tr.get(ptrArg->type).ptrInfo.isMutable) {
                        ptrArg = std::make_unique<hir::Expr>(
                            hir::Expr{hir::CastExpr{std::move(ptrArg), textPtrTy}, textPtrTy, sp});
                    }
                    std::vector<hir::ExprPtr> callArgs;
                    callArgs.push_back(std::move(ptrArg));
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::CallExpr{*asStrFn, std::move(callArgs)}, targetTy, sp});
                }
            }
        }
    }
    return std::make_unique<hir::Expr>(hir::Expr{hir::CastExpr{std::move(expr), targetTy}, targetTy, sp});
}

bool SemanticAnalyzer::resolveCallArgs(
    const std::string &calleeName, Span declSpan, Span fullSpan,
    const std::vector<ast::Param> &params, bool isVariadic,
    const std::vector<const ast::Expr *> &rawArgs,
    const std::vector<std::optional<std::string>> *argNames,
    const std::vector<Span> *argNameSpans, std::vector<const ast::Expr *> &orderedArgs,
    std::vector<bool> &fromDefault) {
    const bool hasNamed = argNames != nullptr && !argNames->empty();
    bool hasAnyDefault = false;
    for (const auto &p : params) {
        if (p.defaultValue) {
            hasAnyDefault = true;
            break;
        }
    }

    // Fast path: positional-only call to function with no default parameter values.
    if (!hasNamed && !hasAnyDefault) {
        const size_t fixedCount = params.size();
        const bool okArity =
            isVariadic ? (rawArgs.size() >= fixedCount) : (rawArgs.size() == fixedCount);
        if (!okArity) {
            diags_.error("E2025",
                         "function '" + calleeName + "' expects " +
                             std::string(isVariadic ? "at least " : "") +
                             std::to_string(fixedCount) + " argument(s), found " +
                             std::to_string(rawArgs.size()),
                         fullSpan, {DiagnosticNote{"function declared here", declSpan}});
            return false;
        }
        orderedArgs = rawArgs;
        fromDefault.assign(rawArgs.size(), false);
        return true;
    }

    const size_t nParams = params.size();
    orderedArgs.assign(nParams, nullptr);
    fromDefault.assign(nParams, false);
    std::vector<bool> filled(nParams, false);
    std::vector<const ast::Expr *> variadicExtras;

    bool sawNamed = false;
    bool hadError = false;
    size_t posIdx = 0;

    for (size_t i = 0; i < rawArgs.size(); ++i) {
        const bool isNamed = hasNamed && i < argNames->size() && (*argNames)[i].has_value();
        if (isNamed) {
            sawNamed = true;
            const std::string &pName = *(*argNames)[i];
            const Span pSpan =
                (argNameSpans && i < argNameSpans->size()) ? (*argNameSpans)[i] : rawArgs[i]->span;
            std::optional<size_t> matchIdx;
            for (size_t k = 0; k < nParams; ++k) {
                if (params[k].name == pName) {
                    matchIdx = k;
                    break;
                }
            }
            if (!matchIdx.has_value()) {
                diags_.error("E2171",
                             "function '" + calleeName + "' has no parameter named '" + pName + "'",
                             pSpan, {DiagnosticNote{"function declared here", declSpan}});
                hadError = true;
                continue;
            }
            if (filled[*matchIdx]) {
                diags_.error("E2172",
                             "duplicate argument for parameter '" + pName + "' of '" + calleeName +
                                 "'",
                             pSpan);
                hadError = true;
                continue;
            }
            orderedArgs[*matchIdx] = rawArgs[i];
            filled[*matchIdx] = true;
        } else {
            if (sawNamed) {
                diags_.error("E2170",
                             "positional argument cannot follow a named argument in call to '" +
                                 calleeName + "'",
                             rawArgs[i]->span);
                hadError = true;
                continue;
            }
            if (posIdx < nParams) {
                orderedArgs[posIdx] = rawArgs[i];
                filled[posIdx] = true;
                ++posIdx;
            } else if (isVariadic) {
                variadicExtras.push_back(rawArgs[i]);
            } else {
                diags_.error("E2025",
                             "too many arguments for '" + calleeName + "': expected at most " +
                                 std::to_string(nParams) + ", found " +
                                 std::to_string(rawArgs.size()),
                             rawArgs[i]->span,
                             {DiagnosticNote{"function declared here", declSpan}});
                hadError = true;
            }
        }
    }

    for (size_t k = 0; k < nParams; ++k) {
        if (filled[k]) continue;
        if (params[k].defaultValue) {
            orderedArgs[k] = params[k].defaultValue.get();
            fromDefault[k] = true;
        } else {
            diags_.error("E2173",
                         "missing required argument for parameter '" + params[k].name + "' of '" +
                             calleeName + "'",
                         fullSpan, {DiagnosticNote{"parameter declared here", params[k].span}});
            hadError = true;
        }
    }

    for (const ast::Expr *ex : variadicExtras) {
        orderedArgs.push_back(ex);
        fromDefault.push_back(false);
    }
    return !hadError;
}

hir::ExprPtr SemanticAnalyzer::checkDefaultArgExpr(
    const ast::Expr &expr, std::optional<TypeId> expected, ModuleId defMod,
    const std::unordered_map<std::string, TypeId> &bindings) {
    const ModuleId prevMod = currentModId_;
    auto prevBindings = std::move(typeParamBindings_);
    auto prevScopes = std::move(scopes_);
    auto prevCaps = std::move(activeClosureCaptures_);

    currentModId_ = defMod;
    typeParamBindings_ = bindings;
    scopes_.clear();
    activeClosureCaptures_.clear();

    hir::ExprPtr res = checkExpr(expr, expected);

    activeClosureCaptures_ = std::move(prevCaps);
    scopes_ = std::move(prevScopes);
    typeParamBindings_ = std::move(prevBindings);
    currentModId_ = prevMod;
    return res;
}

hir::ExprPtr SemanticAnalyzer::checkTupleLit(const ast::TupleLitExpr &tup, Span span,
                                             std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    const std::vector<TypeId> *expElems = nullptr;
    if (expected.has_value() && tr.isTuple(*expected) &&
        tr.get(*expected).tupleInfo.elements.size() == tup.elements.size()) {
        expElems = &tr.get(*expected).tupleInfo.elements;
    }

    hir::TupleLitExpr hirTup;
    hirTup.elements.reserve(tup.elements.size());
    std::vector<TypeId> elemTypes;
    elemTypes.reserve(tup.elements.size());
    bool hadError = false;
    bool anyDiverges = false;

    for (size_t i = 0; i < tup.elements.size(); ++i) {
        std::optional<TypeId> expEl;
        if (expElems) expEl = (*expElems)[i];
        auto el = checkExpr(*tup.elements[i], expEl);
        if (tr.isError(el->type)) {
            hadError = true;
        } else if (tr.isNever(el->type)) {
            anyDiverges = true;
        } else if (expEl.has_value() && !tr.isError(*expEl) && el->type != *expEl) {
            if (canImplicitlyCoerce(el->type, *expEl)) {
                el = coerceExpr(std::move(el), *expEl);
            }
        }
        elemTypes.push_back(el->type);
        hirTup.elements.push_back(std::move(el));
    }
    if (hadError) return makeErrorExpr(span);
    const TypeId tupTy = anyDiverges ? TypeRegistry::kNever
                                     : program_.types.getTuple(std::move(elemTypes));
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirTup), tupTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkTupleIndex(const ast::TupleIndexExpr &ti, Span span) {
    const auto &tr = program_.types;
    auto base = checkPlaceExpr(*ti.base);
    if (tr.isError(base->type)) return makeErrorExpr(span);
    if (tr.isNever(base->type)) {
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::TupleIndexExpr{std::move(base), ti.index, false}, TypeRegistry::kNever,
                      span});
    }

    bool autoDeref = false;
    TypeId tupTy = base->type;
    if (tr.isPointer(tupTy)) {
        tupTy = tr.get(tupTy).ptrInfo.pointee;
        autoDeref = true;
    }
    if (!tr.isTuple(tupTy)) {
        diags_.error("E2068",
                     "cannot tuple-index value of non-tuple type '" + tr.format(base->type) + "'",
                     ti.indexSpan);
        return makeErrorExpr(span);
    }
    const auto &elems = tr.get(tupTy).tupleInfo.elements;
    if (ti.index >= elems.size()) {
        diags_.error("E2068",
                     "tuple index ." + std::to_string(ti.index) + " out of bounds for tuple '" +
                         tr.format(tupTy) + "' (length " + std::to_string(elems.size()) + ")",
                     ti.indexSpan);
        return makeErrorExpr(span);
    }
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::TupleIndexExpr{std::move(base), ti.index, autoDeref}, elems[ti.index], span});
}

void SemanticAnalyzer::lowerTupleDestruct(hir::BlockExpr &hirBlock, hir::LocalId srcLocal,
                                          TypeId srcTy, const std::vector<ast::DestructItem> &items,
                                          Span stmtSpan) {
    const auto &tr = program_.types;
    if (!tr.isTuple(srcTy)) {
        if (!tr.isError(srcTy)) {
            diags_.error("E2020",
                         "cannot destructure non-tuple type '" + tr.format(srcTy) + "'", stmtSpan);
        }
        return;
    }
    const std::vector<TypeId> elems = tr.get(srcTy).tupleInfo.elements;
    if (items.size() != elems.size()) {
        diags_.error("E2020",
                     "tuple destructuring expects " + std::to_string(elems.size()) +
                         " element(s) for type '" + tr.format(srcTy) + "', found " +
                         std::to_string(items.size()),
                     stmtSpan);
        return;
    }

    const bool parentNeedsDrop = typeNeedsDrop(srcTy);
    for (size_t i = 0; i < items.size(); ++i) {
        const auto &item = items[i];
        const TypeId elTy = elems[i];
        auto makeElemRead = [&]() -> hir::ExprPtr {
            auto srcRef = std::make_unique<hir::Expr>(
                hir::Expr{hir::LocalRef{srcLocal, false}, srcTy, item.span});
            return std::make_unique<hir::Expr>(hir::Expr{
                hir::TupleIndexExpr{std::move(srcRef), static_cast<uint32_t>(i), false},
                elTy,
                item.span,
            });
        };

        if (item.isWildcard) {
            if (parentNeedsDrop && typeNeedsDrop(elTy)) {
                // Bind dropped wildcard element to a hidden local so it drops cleanly when `$tup` is forgotten.
                const hir::LocalId dropLoc =
                    declareLocal("$drop_" + std::to_string(curFn().locals.size()), elTy, false,
                                 false, 0, item.span);
                localUsage_[dropLoc].read = true;
                hirBlock.stmts.push_back(
                    hir::Stmt{hir::BindingStmt{dropLoc, makeElemRead()}, item.span});
            }
            continue;
        }
        if (item.isNested) {
            const hir::LocalId subTmp =
                declareLocal("$tup_" + std::to_string(curFn().locals.size()), elTy, false, false, 0,
                             item.span);
            localUsage_[subTmp].read = true;
            hirBlock.stmts.push_back(
                hir::Stmt{hir::BindingStmt{subTmp, makeElemRead()}, item.span});
            lowerTupleDestruct(hirBlock, subTmp, elTy, item.nested, item.span);
            continue;
        }
        const hir::LocalId loc =
            declareLocal(item.name, elTy, item.isMutable, false, 0, item.nameSpan);
        hirBlock.stmts.push_back(hir::Stmt{hir::BindingStmt{loc, makeElemRead()}, item.span});
    }

    if (parentNeedsDrop) {
        // Ownership of every Drop element has moved into individual locals (or `$drop_*`);
        // forget the aggregate temp so CodeGen will not double-drop its elements!
        std::vector<hir::ExprPtr> forgetArgs;
        forgetArgs.push_back(std::make_unique<hir::Expr>(
            hir::Expr{hir::LocalRef{srcLocal, true}, srcTy, stmtSpan}));
        auto forgetCall = std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::Forget, srcTy, std::move(forgetArgs)},
            TypeRegistry::kUnit,
            stmtSpan,
        });
        hirBlock.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(forgetCall)}, stmtSpan});
    }
}

std::vector<std::string> SemanticAnalyzer::mismatchHelp(TypeId expected, TypeId found) const {
    const auto &tr = program_.types;
    if (tr.isNumeric(expected) && tr.isNumeric(found) && expected != found) {
        return {"only lossless widening conversions are implicit; convert explicitly with 'as " +
                tr.format(expected) + "'"};
    }
    if (tr.isBool(expected) && tr.isConcreteInt(found)) {
        return {"convert integer explicitly with 'as bool' or compare with '!= 0'"};
    }
    if (tr.isConcreteInt(expected) && tr.isBool(found)) {
        return {"convert 'bool' explicitly with 'as " + tr.format(expected) + "'"};
    }
    if (tr.isPointer(expected) && tr.isPointer(found) && expected != found) {
        const auto ep = tr.get(expected).ptrInfo;
        const auto fp = tr.get(found).ptrInfo;
        if (ep.pointee == fp.pointee && ep.isMutable && !fp.isMutable) {
            return {"cannot implicitly upgrade read-only pointer '" + tr.format(found) +
                    "' to mutable '" + tr.format(expected) +
                    "'; declare the target with 'var' and borrow with '&mut'"};
        }
        return {"convert pointer type explicitly with 'as " + tr.format(expected) + "'"};
    }
    if (tr.isSlice(expected) && tr.isSlice(found) && expected != found) {
        const auto es = tr.get(expected).sliceInfo;
        const auto fs = tr.get(found).sliceInfo;
        if (es.element == fs.element && es.isMutable && !fs.isMutable) {
            return {"cannot implicitly upgrade read-only slice '" + tr.format(found) +
                    "' to mutable '" + tr.format(expected) + "'"};
        }
    }
    if (tr.isPointer(expected) && tr.get(expected).ptrInfo.pointee == TypeRegistry::kU8 &&
        !tr.get(expected).ptrInfo.isMutable && tr.isStr(found)) {
        return {"use '.ptr' to obtain a read-only C byte pointer '*u8' from 'str'"};
    }
    if (tr.isFnPtr(expected) && tr.isFnPtr(found) && expected != found) {
        const auto &ef = tr.get(expected).fnPtrInfo;
        const auto &ff = tr.get(found).fnPtrInfo;
        if (ef.isExtern != ff.isExtern) {
            return {ef.isExtern
                        ? "declare the function with 'extern fn' to match the C calling convention"
                        : "expected a Stag calling-convention function pointer, not 'extern fn'"};
        }
    }
    if (tr.isSlice(expected) && tr.isArray(found) &&
        tr.get(expected).sliceInfo.element == tr.get(found).arrayInfo.element) {
        return {"slice the array explicitly with 'arr[..]'"};
    }
    if (tr.isUnit(found) && !tr.isUnit(expected)) {
        return {"an expression terminated with ';' evaluates to 'unit'; remove the trailing ';' if "
                "you intended to produce a '" +
                tr.format(expected) + "' value"};
    }
    return {};
}

bool SemanticAnalyzer::isUnsuffixedNumericTree(const ast::Expr &expr) const noexcept {
    if (const auto *lit = std::get_if<ast::IntLitExpr>(&expr.node)) {
        return lit->suffix == LiteralSuffix::None;
    }
    if (const auto *fl = std::get_if<ast::FloatLitExpr>(&expr.node)) {
        return fl->suffix == LiteralSuffix::None;
    }
    if (const auto *u = std::get_if<ast::UnaryExpr>(&expr.node)) {
        if (u->op == ast::UnaryOp::Neg || u->op == ast::UnaryOp::Pos ||
            u->op == ast::UnaryOp::BitNot) {
            return u->operand && isUnsuffixedNumericTree(*u->operand);
        }
        return false;
    }
    if (const auto *b = std::get_if<ast::BinaryExpr>(&expr.node)) {
        switch (b->op) {
        case ast::BinaryOp::Add:
        case ast::BinaryOp::Sub:
        case ast::BinaryOp::Mul:
        case ast::BinaryOp::Div:
        case ast::BinaryOp::Rem:
        case ast::BinaryOp::BitAnd:
        case ast::BinaryOp::BitOr:
        case ast::BinaryOp::BitXor:
        case ast::BinaryOp::Shl:
        case ast::BinaryOp::Shr:
            return b->lhs && b->rhs && isUnsuffixedNumericTree(*b->lhs) &&
                   isUnsuffixedNumericTree(*b->rhs);
        default:
            return false;
        }
    }
    return false;
}

TypeId SemanticAnalyzer::unifyBranchTypes(TypeId a, TypeId b, Span span) {
    const auto &tr = program_.types;
    if (tr.isError(a) || tr.isError(b)) return TypeRegistry::kError;
    if (tr.isNever(a)) return b;
    if (tr.isNever(b)) return a;
    if (a == b) return a;
    // Never unify owned `Text` with borrowed `str` across branches (branch-local temp would dangle).
    const bool textStrMix =
        (tr.isStr(a) && isKitTextType(b)) || (tr.isStr(b) && isKitTextType(a));
    if (!textStrMix) {
        if (canImplicitlyCoerce(a, b)) return b;
        if (canImplicitlyCoerce(b, a)) return a;
    }
    diags_.error("E2010",
                 "incompatible branch types: '" + tr.format(a) + "' and '" + tr.format(b) + "'",
                 span, {}, mismatchHelp(a, b));
    return TypeRegistry::kError;
}

bool SemanticAnalyzer::isCastAllowed(TypeId from, TypeId to) const noexcept {
    const auto &tr = program_.types;
    if (tr.isError(from) || tr.isError(to)) return true;
    if (tr.isNever(to)) return false;
    if (tr.isNever(from)) return true;
    if (from == to) return true;
    if (tr.isNumeric(from) && tr.isNumeric(to)) return true;
    if (tr.isBool(from) && tr.isConcreteInt(to)) return true;
    if (tr.isConcreteInt(from) && tr.isBool(to)) return true;
    if (tr.isPointer(from) && tr.isPointer(to)) return true;
    if (tr.isSlice(from) && tr.isSlice(to) &&
        tr.get(from).sliceInfo.element == tr.get(to).sliceInfo.element &&
        tr.get(from).sliceInfo.isMutable && !tr.get(to).sliceInfo.isMutable) {
        return true;
    }
    if (tr.isPointer(from) && (to == TypeRegistry::kI64 || to == TypeRegistry::kU64)) return true;
    if ((from == TypeRegistry::kI64 || from == TypeRegistry::kU64) && tr.isPointer(to)) return true;
    if (tr.isPointer(from) && tr.isBool(to)) return true;
    if (tr.isFnPtr(from) && (tr.isFnPtr(to) || tr.isPointer(to) || tr.isBool(to) ||
                             to == TypeRegistry::kI64 || to == TypeRegistry::kU64)) {
        return true;
    }
    if ((tr.isPointer(from) || from == TypeRegistry::kI64 || from == TypeRegistry::kU64) &&
        tr.isFnPtr(to)) {
        return true;
    }
    return false;
}

bool SemanticAnalyzer::isBinaryOpValid(ast::BinaryOp op, TypeId operandType,
                                       TypeId &resultType) const noexcept {
    const auto &tr = program_.types;
    if (tr.isError(operandType)) {
        resultType = TypeRegistry::kError;
        return true;
    }
    switch (op) {
    case ast::BinaryOp::Add:
    case ast::BinaryOp::Sub:
    case ast::BinaryOp::Mul:
    case ast::BinaryOp::Div:
    case ast::BinaryOp::Rem:
        if (tr.isNumeric(operandType)) {
            resultType = operandType;
            return true;
        }
        if (tr.isVector(operandType) && tr.isNumeric(tr.get(operandType).vecInfo.element)) {
            resultType = operandType;
            return true;
        }
        return false;

    case ast::BinaryOp::BitAnd:
    case ast::BinaryOp::BitOr:
    case ast::BinaryOp::BitXor:
        if (tr.isConcreteInt(operandType)) {
            resultType = operandType;
            return true;
        }
        if (tr.isVector(operandType)) {
            const TypeId el = tr.get(operandType).vecInfo.element;
            if (tr.isConcreteInt(el) || tr.isBool(el)) {
                resultType = operandType;
                return true;
            }
        }
        return false;

    case ast::BinaryOp::Shl:
    case ast::BinaryOp::Shr:
        if (tr.isConcreteInt(operandType)) {
            resultType = operandType;
            return true;
        }
        if (tr.isVector(operandType) && tr.isConcreteInt(tr.get(operandType).vecInfo.element)) {
            resultType = operandType;
            return true;
        }
        return false;

    case ast::BinaryOp::LogAnd:
    case ast::BinaryOp::LogOr:
        if (tr.isBool(operandType)) {
            resultType = TypeRegistry::kBool;
            return true;
        }
        return false;

    case ast::BinaryOp::Eq:
    case ast::BinaryOp::Ne:
        if (tr.isNumeric(operandType) || tr.isBool(operandType) || tr.isUnit(operandType) ||
            tr.isPointer(operandType) || tr.isFnPtr(operandType) || tr.isStr(operandType) ||
            (tr.isChoice(operandType) &&
             tr.getChoice(tr.get(operandType).choiceId).isTagOnly)) {
            resultType = TypeRegistry::kBool;
            return true;
        }
        return false;

    case ast::BinaryOp::Lt:
    case ast::BinaryOp::Le:
    case ast::BinaryOp::Gt:
    case ast::BinaryOp::Ge:
        if (tr.isNumeric(operandType)) {
            resultType = TypeRegistry::kBool;
            return true;
        }
        return false;
    }
    return false;
}

void SemanticAnalyzer::checkShiftAmountWarning(ast::BinaryOp op, TypeId lhsType,
                                               const hir::Expr &rhsExpr) {
    if (op != ast::BinaryOp::Shl && op != ast::BinaryOp::Shr) return;
    const auto &tr = program_.types;
    if (!tr.isConcreteInt(lhsType)) return;
    const auto *ic = std::get_if<hir::IntConst>(&rhsExpr.node);
    if (!ic) return;
    const uint32_t width = tr.bitWidth(lhsType);
    if (tr.isSignedInt(rhsExpr.type)) {
        const int64_t sval = static_cast<int64_t>(ic->bits);
        if (sval < 0 || static_cast<uint64_t>(sval) >= width) {
            diags_.warning("W2001",
                           "shift count " + std::to_string(sval) + " is outside [0, " +
                               std::to_string(width - 1) + "] for '" + tr.format(lhsType) +
                               "'; shift amount will be masked modulo bit width",
                           rhsExpr.span);
        }
    } else if (ic->bits >= width) {
        diags_.warning("W2001",
                       "shift count " + std::to_string(ic->bits) + " is >= bit width of '" +
                           tr.format(lhsType) +
                           "'; shift amount will be masked modulo bit width",
                       rhsExpr.span);
    }
}

void SemanticAnalyzer::checkDivByZeroWarning(ast::BinaryOp op, TypeId lhsType,
                                             const hir::Expr &rhsExpr) {
    if (op != ast::BinaryOp::Div && op != ast::BinaryOp::Rem) return;
    if (!program_.types.isConcreteInt(lhsType)) return;
    const auto *ic = std::get_if<hir::IntConst>(&rhsExpr.node);
    if (ic && ic->bits == 0) {
        diags_.warning("W2005",
                       "integer " +
                           std::string(op == ast::BinaryOp::Div ? "division" : "remainder") +
                           " by constant zero",
                       rhsExpr.span);
    }
}

hir::ExprPtr SemanticAnalyzer::checkIntLiteral(uint64_t magnitude, LiteralSuffix suffix,
                                               bool isNegative, Span span,
                                               std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    TypeId targetType = TypeRegistry::kI64;
    if (const auto explicitTy = suffixToType(suffix)) {
        targetType = *explicitTy;
    } else if (expected.has_value() && tr.isConcreteInt(*expected)) {
        targetType = *expected;
    }

    if (isNegative && tr.isUnsignedInt(targetType)) {
        diags_.error("E2012",
                     "cannot apply unary '-' to unsigned type '" + tr.format(targetType) + "'",
                     span, {},
                     {"use a signed integer type or cast explicitly with 'as " +
                      tr.format(targetType) + "'"});
        return makeErrorExpr(span);
    }

    const bool ok = tr.isSignedInt(targetType)
                        ? tr.fitsSignedRange(magnitude, isNegative, targetType)
                        : tr.fitsUnsignedRange(magnitude, targetType);
    if (!ok) {
        diags_.error("E2011",
                     "integer literal " + std::string(isNegative ? "-" : "") +
                         std::to_string(magnitude) + " is out of range for type '" +
                         tr.format(targetType) + "'",
                     span, {},
                     {"use a wider integer type or explicit type suffix"});
        return makeErrorExpr(span);
    }

    const uint64_t bits = normalizeIntBits(encodeSignedMagnitude(magnitude, isNegative),
                                           tr.bitWidth(targetType), tr.isSignedInt(targetType));
    return std::make_unique<hir::Expr>(hir::Expr{hir::IntConst{bits}, targetType, span});
}

hir::ExprPtr SemanticAnalyzer::checkFloatLiteral(double value, LiteralSuffix suffix, Span span,
                                                 std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    TypeId targetType = TypeRegistry::kF64;
    if (const auto explicitTy = suffixToType(suffix)) {
        targetType = *explicitTy;
    } else if (expected.has_value() && tr.isConcreteFloat(*expected)) {
        targetType = *expected;
    }

    if (targetType == TypeRegistry::kF32) {
        if (!fitsF32FiniteRange(value)) {
            diags_.error("E2013", "floating-point literal overflows 'f32'", span, {},
                         {"use 'f64' for larger floating-point magnitudes"});
            return makeErrorExpr(span);
        }
        value = doubleToF32NoUb(value);
    }

    return std::make_unique<hir::Expr>(hir::Expr{hir::FloatConst{value}, targetType, span});
}

hir::ExprPtr SemanticAnalyzer::checkNullLiteral(Span span, std::optional<TypeId> expected) {
    if (expected.has_value() &&
        (program_.types.isPointer(*expected) || program_.types.isFnPtr(*expected))) {
        return std::make_unique<hir::Expr>(hir::Expr{hir::NullConst{}, *expected, span});
    }
    diags_.error("E2060", "cannot infer pointer type for 'null'", span, {},
                 {"add an explicit pointer type annotation or cast, e.g. 'null as ^i64'"});
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkPlaceExpr(const ast::Expr &expr) {
    const bool prev = inPlaceContext_;
    inPlaceContext_ = true;
    auto res = checkExpr(expr, std::nullopt);
    inPlaceContext_ = prev;
    return res;
}

void SemanticAnalyzer::consumePlaceAsValue(hir::Expr &expr, Span useSpan) {
    if (program_.types.isError(expr.type) || program_.types.isNever(expr.type)) return;
    if (!typeNeedsDrop(expr.type)) return;
    if (auto *lr = std::get_if<hir::LocalRef>(&expr.node)) {
        if (lr->local < localMovedAt_.size() && localMovedAt_[lr->local].has_value()) {
            diags_.error("E2133",
                         "use of moved value '" + curFn().locals[lr->local].name + "'", useSpan,
                         {DiagnosticNote{"value moved here", *localMovedAt_[lr->local]}});
            return;
        }
        lr->isMove = true;
        if (lr->local < localMovedAt_.size()) {
            localMovedAt_[lr->local] = useSpan;
        }
        return;
    }
    if (std::holds_alternative<hir::DerefExpr>(expr.node)) {
        diags_.error("E2134",
                     "cannot move out of dereferenced pointer of Drop type '" +
                         program_.types.format(expr.type) + "'",
                     useSpan, {}, {"borrow with '&' or use an 'in self'/'mut self' method instead"});
        return;
    }
    if (std::holds_alternative<hir::IndexExpr>(expr.node)) {
        diags_.error("E2134",
                     "cannot move out of indexed element of Drop type '" +
                         program_.types.format(expr.type) + "'",
                     useSpan, {}, {"borrow with '&arr[i]' instead of moving out"});
        return;
    }
    if (std::holds_alternative<hir::GlobalRef>(expr.node)) {
        diags_.error("E2134",
                     "cannot move out of static or extern global of Drop type '" +
                         program_.types.format(expr.type) + "'",
                     useSpan);
        return;
    }
    if (std::holds_alternative<hir::FieldAccessExpr>(expr.node)) {
        diags_.error("E2135",
                     "cannot move out of field of Drop type '" +
                         program_.types.format(expr.type) + "'",
                     useSpan, {}, {"borrow the field with '&' instead of moving out"});
        return;
    }
}

hir::ExprPtr SemanticAnalyzer::checkExpr(const ast::Expr &expr, std::optional<TypeId> expected) {
    SemaDepthGuard dg(*this, expr.span);
    if (!dg.ok) return makeErrorExpr(expr.span);
    const bool outerPlaceCtx = inPlaceContext_;
    inPlaceContext_ = false;
    struct RestorePlaceCtx {
        bool &dst;
        bool val;
        ~RestorePlaceCtx() { dst = val; }
    } restorePlace{inPlaceContext_, outerPlaceCtx};

    const bool expectBorrowedStr = expected.has_value() && program_.types.isStr(*expected);
    auto shouldBorrowAsStr = [&](TypeId t) -> bool {
        return expectBorrowedStr && isKitTextType(t);
    };

    return std::visit(
        [&](const auto &node) -> hir::ExprPtr {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, ast::IntLitExpr>) {
                return checkIntLiteral(node.value, node.suffix, false, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::FloatLitExpr>) {
                return checkFloatLiteral(node.value, node.suffix, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::BoolLitExpr>) {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::BoolConst{node.value}, TypeRegistry::kBool, expr.span});
            } else if constexpr (std::is_same_v<T, ast::UnitLitExpr>) {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::UnitConst{}, TypeRegistry::kUnit, expr.span});
            } else if constexpr (std::is_same_v<T, ast::NullLitExpr>) {
                return checkNullLiteral(expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::StringLitExpr>) {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::StrConst{node.value}, TypeRegistry::kStr, expr.span});
            } else if constexpr (std::is_same_v<T, ast::IdentExpr>) {
                if (auto loc = lookupLocal(node.name)) {
                    localUsage_[*loc].read = true;
                    const TypeId ty = curFn().locals[*loc].type;
                    if (!outerPlaceCtx && program_.types.isZone(ty)) {
                        diags_.error("E4006",
                                     "lexical zone handle '" + node.name +
                                         "' cannot be copied, moved, or used as a value",
                                     expr.span, {},
                                     {"call methods directly on the zone handle (e.g. '" +
                                      node.name + ".new(...)' or '" + node.name +
                                      ".alloc[T](n)')'"});
                        return makeErrorExpr(expr.span);
                    }
                    if (*loc < localMovedAt_.size() && localMovedAt_[*loc].has_value()) {
                        diags_.error("E2133", "use of moved value '" + node.name + "'", expr.span,
                                     {DiagnosticNote{"value moved here", *localMovedAt_[*loc]}});
                        return makeErrorExpr(expr.span);
                    }
                    bool isMove = false;
                    if (!outerPlaceCtx && !shouldBorrowAsStr(ty) && typeNeedsDrop(ty)) {
                        isMove = true;
                        if (*loc < localMovedAt_.size()) {
                            localMovedAt_[*loc] = expr.span;
                        }
                    }
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::LocalRef{*loc, isMove}, ty, expr.span});
                }
                if (auto capIt = activeClosureCaptures_.find(node.name);
                    capIt != activeClosureCaptures_.end()) {
                    const auto [selfLoc, recId, fieldIdx, isByRef] = capIt->second;
                    const TypeId selfTy = curFn().locals[selfLoc].type;
                    const TypeId fieldTy = program_.types.getRecord(recId).fields[fieldIdx].type;
                    auto selfRef = std::make_unique<hir::Expr>(
                        hir::Expr{hir::LocalRef{selfLoc, false}, selfTy, expr.span});
                    auto fieldAcc = std::make_unique<hir::Expr>(hir::Expr{
                        hir::FieldAccessExpr{std::move(selfRef), recId, fieldIdx, true},
                        fieldTy,
                        expr.span,
                    });
                    if (isByRef && program_.types.isPointer(fieldTy)) {
                        const TypeId pointee = program_.types.get(fieldTy).ptrInfo.pointee;
                        auto deref = std::make_unique<hir::Expr>(
                            hir::Expr{hir::DerefExpr{std::move(fieldAcc)}, pointee, expr.span});
                        if (!outerPlaceCtx && !shouldBorrowAsStr(pointee) &&
                            typeNeedsDrop(pointee)) {
                            consumePlaceAsValue(*deref, expr.span);
                        }
                        return deref;
                    }
                    if (!outerPlaceCtx && !shouldBorrowAsStr(fieldTy) && typeNeedsDrop(fieldTy)) {
                        consumePlaceAsValue(*fieldAcc, expr.span);
                    }
                    return fieldAcc;
                }
                if (node.name == "self") {
                    diags_.error("E2085",
                                 "'self' can only be used inside a method with a 'self' receiver",
                                 expr.span);
                    return makeErrorExpr(expr.span);
                }
                if (auto ct = resolveConstTarget(std::nullopt, node.name, expr.span)) {
                    auto cv = evaluateConstInModule(ct->first, ct->second, expr.span, true);
                    if (cv.has_value()) {
                        return constValueToHir(*cv, expr.span);
                    }
                    return makeErrorExpr(expr.span);
                }
                if (auto gid = lookupVisibleGlobal(std::nullopt, node.name, expr.span)) {
                    const TypeId gTy = program_.externGlobals[*gid].type;
                    auto gref = std::make_unique<hir::Expr>(
                        hir::Expr{hir::GlobalRef{*gid}, gTy, expr.span});
                    if (!outerPlaceCtx && !shouldBorrowAsStr(gTy) && typeNeedsDrop(gTy)) {
                        consumePlaceAsValue(*gref, expr.span);
                    }
                    return gref;
                }
                // Built-in compile-time target constants (`TARGET_OS`, `TARGET_ARCH`, `TARGET_PTR_BITS`)
                if (node.name == "TARGET_OS") {
                    std::string osName = "unknown";
                    if (targetTriple_.isOSWindows()) osName = "windows";
                    else if (targetTriple_.isOSLinux()) osName = "linux";
                    else if (targetTriple_.isOSDarwin()) osName = "macos";
                    else if (targetTriple_.isOSFreeBSD()) osName = "freebsd";
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::StrConst{std::move(osName)}, TypeRegistry::kStr, expr.span});
                }
                if (node.name == "TARGET_ARCH") {
                    std::string archName = "unknown";
                    switch (targetTriple_.getArch()) {
                    case llvm::Triple::x86_64: archName = "x86_64"; break;
                    case llvm::Triple::aarch64:
                    case llvm::Triple::aarch64_be: archName = "aarch64"; break;
                    case llvm::Triple::x86: archName = "x86"; break;
                    case llvm::Triple::arm:
                    case llvm::Triple::armeb: archName = "arm"; break;
                    case llvm::Triple::riscv64: archName = "riscv64"; break;
                    case llvm::Triple::riscv32: archName = "riscv32"; break;
                    case llvm::Triple::wasm32: archName = "wasm32"; break;
                    case llvm::Triple::wasm64: archName = "wasm64"; break;
                    default: archName = targetTriple_.getArchName().str(); break;
                    }
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::StrConst{std::move(archName)}, TypeRegistry::kStr, expr.span});
                }
                if (node.name == "TARGET_PTR_BITS") {
                    const uint64_t ptrBits =
                        dataLayout_ ? static_cast<uint64_t>(dataLayout_->getPointerSizeInBits())
                                    : 64ULL;
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::IntConst{ptrBits}, TypeRegistry::kI64, expr.span});
                }
                if (auto fnId = lookupVisibleFn(std::nullopt, node.name, expr.span, false)) {
                    const TypeId fnTy = fnIdToFnPtrType(*fnId);
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::FnRef{*fnId}, fnTy, expr.span});
                }
                if (auto gfn = lookupVisibleGenericFn(std::nullopt, node.name, expr.span, false)) {
                    if (expected.has_value() && program_.types.isFnPtr(*expected)) {
                        const auto &fi = program_.types.get(*expected).fnPtrInfo;
                        const ast::FnDecl &decl = *gfn->decl;
                        if (fi.params.size() == decl.params.size()) {
                            std::vector<std::optional<TypeId>> inf(decl.typeParams.size(),
                                                                   std::nullopt);
                            for (size_t i = 0; i < decl.params.size(); ++i) {
                                if (decl.params[i].type) {
                                    (void)unifyTypePattern(*decl.params[i].type, fi.params[i],
                                                           decl.typeParams, gfn->modId, inf, {});
                                }
                            }
                            if (decl.returnType) {
                                (void)unifyTypePattern(*decl.returnType, fi.returnType,
                                                       decl.typeParams, gfn->modId, inf, {});
                            }
                            bool allOk = true;
                            std::vector<TypeId> args;
                            std::unordered_map<std::string, TypeId> binds;
                            for (size_t i = 0; i < decl.typeParams.size(); ++i) {
                                if (!inf[i].has_value()) {
                                    allOk = false;
                                    break;
                                }
                                args.push_back(*inf[i]);
                                binds[decl.typeParams[i].name] = *inf[i];
                            }
                            if (allOk) {
                                const hir::FnId instId = instantiateFn(
                                    gfn->modId, decl, binds, args, TypeRegistry::kError, expr.span);
                                if (instId != hir::kInvalidFnId) {
                                    return std::make_unique<hir::Expr>(hir::Expr{
                                        hir::FnRef{instId}, fnIdToFnPtrType(instId), expr.span});
                                }
                            }
                        }
                    }
                    diags_.error("E2102",
                                 "cannot reference generic function '" + node.name +
                                     "' without type arguments",
                                 expr.span, {},
                                 {"specify explicit type arguments, e.g. '" + node.name + "::<i64>'"});
                    return makeErrorExpr(expr.span);
                }
                {
                    std::vector<std::string> helps;
                    if (auto closestVar = findClosestMatch(node.name, collectVisibleValueNames())) {
                        const bool isLocal = lookupLocal(*closestVar).has_value();
                        helps.push_back(std::string("did you mean ") +
                                        (isLocal ? "local variable '" : "constant '") +
                                        *closestVar + "'?");
                    } else if (auto closestFn = findClosestMatch(node.name, collectFunctionNames())) {
                        helps.push_back("did you mean function '" + *closestFn + "'?");
                    }
                    diags_.error("E2015", "undefined identifier '" + node.name + "'", expr.span, {},
                                 std::move(helps));
                }
                return makeErrorExpr(expr.span);
            } else if constexpr (std::is_same_v<T, ast::PathExpr>) {
                return checkPathExpr(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::UnaryExpr>) {
                return checkUnary(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::AddrOfExpr>) {
                return checkAddrOf(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::DerefExpr>) {
                auto d = checkDeref(node, expr.span);
                if (!outerPlaceCtx && !shouldBorrowAsStr(d->type) && typeNeedsDrop(d->type)) {
                    consumePlaceAsValue(*d, expr.span);
                }
                return d;
            } else if constexpr (std::is_same_v<T, ast::TryExpr>) {
                return checkTryExpr(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::CoalesceExpr>) {
                return checkCoalesceExpr(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::OrElseExpr>) {
                return checkOrElseExpr(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::ReflectFieldExpr>) {
                auto rf = checkReflectField(node, expr.span);
                if (!outerPlaceCtx && !shouldBorrowAsStr(rf->type) && typeNeedsDrop(rf->type) &&
                    isAddressablePlace(*rf)) {
                    consumePlaceAsValue(*rf, expr.span);
                }
                return rf;
            } else if constexpr (std::is_same_v<T, ast::ConstForExpr>) {
                return checkConstFor(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::FStringExpr>) {
                return checkFStringExpr(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::FieldAccessExpr>) {
                auto fa = checkFieldAccess(node, expr.span, expected);
                if (!outerPlaceCtx && !shouldBorrowAsStr(fa->type) && typeNeedsDrop(fa->type) &&
                    isAddressablePlace(*fa)) {
                    consumePlaceAsValue(*fa, expr.span);
                }
                return fa;
            } else if constexpr (std::is_same_v<T, ast::TupleLitExpr>) {
                return checkTupleLit(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::TupleIndexExpr>) {
                auto ti = checkTupleIndex(node, expr.span);
                if (!outerPlaceCtx && !shouldBorrowAsStr(ti->type) && typeNeedsDrop(ti->type) &&
                    isAddressablePlace(*ti)) {
                    consumePlaceAsValue(*ti, expr.span);
                }
                return ti;
            } else if constexpr (std::is_same_v<T, ast::MethodCallExpr>) {
                return checkMethodCall(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::IndexExpr>) {
                auto ix = checkIndex(node, expr.span);
                if (!outerPlaceCtx && !shouldBorrowAsStr(ix->type) && typeNeedsDrop(ix->type)) {
                    consumePlaceAsValue(*ix, expr.span);
                }
                return ix;
            } else if constexpr (std::is_same_v<T, ast::SliceExpr>) {
                return checkSlice(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::RangeExpr>) {
                return checkRangeExpr(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::ClosureExpr>) {
                return checkClosureExpr(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::RecordLitExpr>) {
                return checkRecordOrVariantLit(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::ArrayLitExpr>) {
                return checkArrayLit(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::ArrayRepeatExpr>) {
                return checkArrayRepeat(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::BinaryExpr>) {
                return checkBinary(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::AssignExpr>) {
                return checkAssign(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::PipeExpr>) {
                return checkPipe(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::SizeofExpr>) {
                return checkSizeofExpr(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::CastExpr>) {
                return checkCast(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::CallExpr>) {
                // Pure built-in formal contract predicates inside @requires/@ensures/@invariant/@assert
                if (contractExprDepth_ > 0 && node.path.size() == 1 &&
                    (node.pathTypeArgs.empty() || node.pathTypeArgs[0].empty())) {
                    const std::string &cname = node.path[0];
                    auto isPtrOrSlice = [&](TypeId t) {
                        return program_.types.isPointer(t) || program_.types.isSlice(t) ||
                               program_.types.isStr(t);
                    };
                    if (cname == "old") {
                        if (!inEnsuresContract_) {
                            diags_.error("E6009",
                                         "'old(...)' is only valid inside '@ensures(...)'",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        if (node.args.size() != 1) {
                            diags_.error("E6009", "'old(...)' expects exactly 1 argument",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        auto a0 = checkExpr(*node.args[0], expected);
                        const TypeId resTy = a0->type;
                        std::vector<hir::ExprPtr> hargs;
                        hargs.push_back(std::move(a0));
                        return std::make_unique<hir::Expr>(hir::Expr{
                            hir::ContractPredExpr{hir::ContractPredKind::Old, std::move(hargs)},
                            resTy, expr.span});
                    }
                    if (cname == "valid_ptr") {
                        if (node.args.size() != 1) {
                            diags_.error("E6009", "'valid_ptr(p)' expects exactly 1 argument",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        auto a0 = checkExpr(*node.args[0], std::nullopt);
                        if (!program_.types.isError(a0->type) && !isPtrOrSlice(a0->type)) {
                            diags_.error("E6009",
                                         "'valid_ptr(p)' requires a pointer or slice argument",
                                         a0->span);
                            return makeErrorExpr(expr.span);
                        }
                        std::vector<hir::ExprPtr> hargs;
                        hargs.push_back(std::move(a0));
                        return std::make_unique<hir::Expr>(hir::Expr{
                            hir::ContractPredExpr{hir::ContractPredKind::ValidPtr,
                                                  std::move(hargs)},
                            TypeRegistry::kBool, expr.span});
                    }
                    if (cname == "valid_range") {
                        if (node.args.size() != 2) {
                            diags_.error("E6009", "'valid_range(p, n)' expects exactly 2 arguments",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        auto a0 = checkExpr(*node.args[0], std::nullopt);
                        auto a1 = checkExpr(*node.args[1], TypeRegistry::kI64);
                        if (!program_.types.isError(a0->type) && !isPtrOrSlice(a0->type)) {
                            diags_.error("E6009",
                                         "'valid_range(p, n)' first argument must be a pointer or "
                                         "slice",
                                         a0->span);
                            return makeErrorExpr(expr.span);
                        }
                        if (!program_.types.isError(a1->type) &&
                            !program_.types.isConcreteInt(a1->type)) {
                            diags_.error("E6009",
                                         "'valid_range(p, n)' second argument must be an integer",
                                         a1->span);
                            return makeErrorExpr(expr.span);
                        }
                        std::vector<hir::ExprPtr> hargs;
                        hargs.push_back(std::move(a0));
                        hargs.push_back(std::move(a1));
                        return std::make_unique<hir::Expr>(hir::Expr{
                            hir::ContractPredExpr{hir::ContractPredKind::ValidRange,
                                                  std::move(hargs)},
                            TypeRegistry::kBool, expr.span});
                    }
                    if (cname == "disjoint") {
                        if (node.args.size() != 4) {
                            diags_.error("E6009",
                                         "'disjoint(p1, n1, p2, n2)' expects exactly 4 arguments",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        auto a0 = checkExpr(*node.args[0], std::nullopt);
                        auto a1 = checkExpr(*node.args[1], TypeRegistry::kI64);
                        auto a2 = checkExpr(*node.args[2], std::nullopt);
                        auto a3 = checkExpr(*node.args[3], TypeRegistry::kI64);
                        if ((!program_.types.isError(a0->type) && !isPtrOrSlice(a0->type)) ||
                            (!program_.types.isError(a2->type) && !isPtrOrSlice(a2->type))) {
                            diags_.error("E6009",
                                         "'disjoint(p1, n1, p2, n2)' pointer arguments must be "
                                         "pointers or slices",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        if ((!program_.types.isError(a1->type) &&
                             !program_.types.isConcreteInt(a1->type)) ||
                            (!program_.types.isError(a3->type) &&
                             !program_.types.isConcreteInt(a3->type))) {
                            diags_.error("E6009",
                                         "'disjoint(p1, n1, p2, n2)' length arguments must be "
                                         "integers",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        std::vector<hir::ExprPtr> hargs;
                        hargs.push_back(std::move(a0));
                        hargs.push_back(std::move(a1));
                        hargs.push_back(std::move(a2));
                        hargs.push_back(std::move(a3));
                        return std::make_unique<hir::Expr>(hir::Expr{
                            hir::ContractPredExpr{hir::ContractPredKind::Disjoint,
                                                  std::move(hargs)},
                            TypeRegistry::kBool, expr.span});
                    }
                    if (cname == "same_alloc") {
                        if (node.args.size() != 2) {
                            diags_.error("E6009",
                                         "'same_alloc(p1, p2)' expects exactly 2 arguments",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        auto a0 = checkExpr(*node.args[0], std::nullopt);
                        auto a1 = checkExpr(*node.args[1], std::nullopt);
                        if ((!program_.types.isError(a0->type) && !isPtrOrSlice(a0->type)) ||
                            (!program_.types.isError(a1->type) && !isPtrOrSlice(a1->type))) {
                            diags_.error("E6009",
                                         "'same_alloc(p1, p2)' requires pointer or slice arguments",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        std::vector<hir::ExprPtr> hargs;
                        hargs.push_back(std::move(a0));
                        hargs.push_back(std::move(a1));
                        return std::make_unique<hir::Expr>(hir::Expr{
                            hir::ContractPredExpr{hir::ContractPredKind::SameAlloc,
                                                  std::move(hargs)},
                            TypeRegistry::kBool, expr.span});
                    }
                    if (cname == "in_bounds") {
                        if (node.args.size() != 2) {
                            diags_.error("E6009", "'in_bounds(p, idx)' expects exactly 2 arguments",
                                         expr.span);
                            return makeErrorExpr(expr.span);
                        }
                        auto a0 = checkExpr(*node.args[0], std::nullopt);
                        auto a1 = checkExpr(*node.args[1], TypeRegistry::kI64);
                        if (!program_.types.isError(a0->type) && !isPtrOrSlice(a0->type) &&
                            !program_.types.isArray(a0->type)) {
                            diags_.error("E6009",
                                         "'in_bounds(p, idx)' first argument must be a pointer, "
                                         "slice, or array",
                                         a0->span);
                            return makeErrorExpr(expr.span);
                        }
                        if (!program_.types.isError(a1->type) &&
                            !program_.types.isConcreteInt(a1->type)) {
                            diags_.error("E6009",
                                         "'in_bounds(p, idx)' second argument must be an integer",
                                         a1->span);
                            return makeErrorExpr(expr.span);
                        }
                        std::vector<hir::ExprPtr> hargs;
                        hargs.push_back(std::move(a0));
                        hargs.push_back(std::move(a1));
                        return std::make_unique<hir::Expr>(hir::Expr{
                            hir::ContractPredExpr{hir::ContractPredKind::InBounds,
                                                  std::move(hargs)},
                            TypeRegistry::kBool, expr.span});
                    }
                }
                std::vector<const ast::Expr *> argPtrs;
                argPtrs.reserve(node.args.size());
                for (const auto &a : node.args) argPtrs.push_back(a.get());
                const auto *namesPtr = node.argNames.empty() ? nullptr : &node.argNames;
                const auto *spansPtr = node.argNameSpans.empty() ? nullptr : &node.argNameSpans;
                return checkPathCall(node.path, node.pathSpans, node.pathTypeArgs, argPtrs,
                                     expr.span, expected, nullptr, namesPtr, spansPtr);
            } else if constexpr (std::is_same_v<T, ast::IndirectCallExpr>) {
                const auto *namesPtr = node.argNames.empty() ? nullptr : &node.argNames;
                const auto *spansPtr = node.argNameSpans.empty() ? nullptr : &node.argNameSpans;
                // Disambiguate modern `id[Text](s)`, `mod.id[Text](s)`, or `obj.method[Text](s)`
                // where a single-identifier type argument parsed as `IndexExpr`.
                if (const auto *ix = std::get_if<ast::IndexExpr>(&node.callee->node)) {
                    if (auto ta = tryExprToTypeExpr(*ix->index)) {
                        std::vector<std::string> segs;
                        std::vector<Span> spans;
                        if (tryExtractStaticBracketHead(*ix->base, segs, spans,
                                                        /*allowGenericFn=*/true)) {
                            std::vector<std::vector<ast::TypeExprPtr>> pathTA(segs.size());
                            pathTA.back().push_back(std::move(ta));
                            std::vector<const ast::Expr *> argPtrs;
                            argPtrs.reserve(node.args.size());
                            for (const auto &a : node.args) argPtrs.push_back(a.get());
                            return checkPathCall(segs, spans, pathTA, argPtrs, expr.span, expected,
                                                 nullptr, namesPtr, spansPtr);
                        }
                        if (const auto *fa = std::get_if<ast::FieldAccessExpr>(&ix->base->node)) {
                            bool idxIsValue = false;
                            if (const auto *idIdx = std::get_if<ast::IdentExpr>(&ix->index->node)) {
                                const ModuleScope &m = modules_[currentModId_];
                                idxIsValue = lookupLocal(idIdx->name).has_value() ||
                                             activeClosureCaptures_.count(idIdx->name) > 0 ||
                                             m.consts.count(idIdx->name) > 0 ||
                                             m.statics.count(idIdx->name) > 0 ||
                                             m.globals.count(idIdx->name) > 0;
                            }
                            if (!idxIsValue) {
                                // `obj.generic_method[Text](args)` -> construct temporary MethodCallExpr
                                ast::MethodCallExpr synthMc;
                                synthMc.method = fa->field;
                                synthMc.methodSpan = fa->fieldSpan;
                                synthMc.typeArgs.push_back(std::move(ta));
                                // Borrow receiver and args via const_cast? Avoid const_cast by
                                // checking receiver & dispatching via helper? Even cleaner: check
                                // if it's a static path first (`mod.id[Text](args)` was handled above).
                                // For runtime `obj.convert[Text](args)`, check receiver type below!
                                auto savedRec = checkPlaceExpr(*fa->base);
                                const auto &tr2 = program_.types;
                                if (!tr2.isError(savedRec->type)) {
                                    if (tr2.isZone(savedRec->type)) {
                                        const auto *lr = std::get_if<hir::LocalRef>(&savedRec->node);
                                        if (!lr || lr->local >= curFn().locals.size() ||
                                            curFn().locals[lr->local].boundZoneId ==
                                                hir::kInvalidZoneId) {
                                            diags_.error("E4006", "invalid lexical zone receiver",
                                                         savedRec->span);
                                            return makeErrorExpr(expr.span);
                                        }
                                        std::vector<const ast::Expr *> argPtrs;
                                        argPtrs.reserve(node.args.size());
                                        for (const auto &a : node.args) argPtrs.push_back(a.get());
                                        return checkZoneMethodCall(
                                            lr->local, curFn().locals[lr->local].boundZoneId,
                                            fa->field, fa->fieldSpan, synthMc.typeArgs, argPtrs,
                                            expr.span, expected);
                                    }
                                    const TypeId recBase =
                                        tr2.isPointer(savedRec->type)
                                            ? tr2.get(savedRec->type).ptrInfo.pointee
                                            : savedRec->type;
                                    const bool hasGenMethod =
                                        typeGenericMethods_.count(recBase) > 0 &&
                                        typeGenericMethods_.at(recBase).count(fa->field) > 0;
                                    if (hasGenMethod) {
                                        const auto &tpl =
                                            typeGenericMethods_.at(recBase).at(fa->field);
                                        std::vector<const ast::Expr *> argPtrs;
                                        argPtrs.reserve(node.args.size());
                                        for (const auto &a : node.args) argPtrs.push_back(a.get());
                                        const bool recIsPtr = tr2.isPointer(savedRec->type);
                                        const bool recPtrMut =
                                            recIsPtr && tr2.get(savedRec->type).ptrInfo.isMutable;
                                        hir::ExprPtr selfArg;
                                        const ast::SelfKind sk = tpl.decl->selfKind;
                                        if (sk == ast::SelfKind::Value ||
                                            sk == ast::SelfKind::MutValue) {
                                            if (recIsPtr) {
                                                selfArg = std::make_unique<hir::Expr>(hir::Expr{
                                                    hir::DerefExpr{std::move(savedRec)}, recBase,
                                                    fa->base->span});
                                                consumePlaceAsValue(*selfArg, fa->base->span);
                                            } else {
                                                consumePlaceAsValue(*savedRec, fa->base->span);
                                                selfArg = std::move(savedRec);
                                            }
                                        } else if (sk == ast::SelfKind::Ref) {
                                            const TypeId refTy =
                                                program_.types.getPointer(recBase, false);
                                            if (recIsPtr) {
                                                selfArg = recPtrMut
                                                              ? std::make_unique<hir::Expr>(
                                                                    hir::Expr{
                                                                        hir::CastExpr{
                                                                            std::move(savedRec),
                                                                            refTy},
                                                                        refTy, fa->base->span})
                                                              : std::move(savedRec);
                                            } else {
                                                selfArg = std::make_unique<hir::Expr>(hir::Expr{
                                                    hir::AddrOfExpr{std::move(savedRec), true},
                                                    refTy, fa->base->span});
                                            }
                                        } else if (sk == ast::SelfKind::MutRef) {
                                            const TypeId mutRefTy =
                                                program_.types.getPointer(recBase, true);
                                            if (recIsPtr) {
                                                selfArg = std::move(savedRec);
                                            } else {
                                                selfArg = std::make_unique<hir::Expr>(hir::Expr{
                                                    hir::AddrOfExpr{std::move(savedRec), true},
                                                    mutRefTy, fa->base->span});
                                            }
                                        }
                                        return checkGenericFnCall(
                                            tpl.ownerModId, *tpl.decl, tpl.ownerBindings, recBase,
                                            std::move(selfArg), synthMc.typeArgs, argPtrs, expected,
                                            fa->fieldSpan, expr.span, namesPtr, spansPtr);
                                    }
                                }
                            }
                        }
                    }
                }
                if (namesPtr != nullptr) {
                    Span badSpan = expr.span;
                    for (size_t i = 0; i < node.argNames.size(); ++i) {
                        if (node.argNames[i].has_value() && i < node.argNameSpans.size()) {
                            badSpan = node.argNameSpans[i];
                            break;
                        }
                    }
                    diags_.error("E2151",
                                 "named arguments are not supported on indirect function-pointer calls",
                                 badSpan);
                    return makeErrorExpr(expr.span);
                }
                auto callee = checkExpr(*node.callee, std::nullopt);
                std::vector<const ast::Expr *> argPtrs;
                argPtrs.reserve(node.args.size());
                for (const auto &a : node.args) argPtrs.push_back(a.get());
                return checkIndirectCall(std::move(callee), argPtrs, expr.span);
            } else if constexpr (std::is_same_v<T, std::unique_ptr<ast::BlockExpr>>) {
                return checkBlock(*node, expected);
            } else if constexpr (std::is_same_v<T, ast::IfExpr>) {
                return checkIf(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::WhenExpr>) {
                return checkWhen(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::WhenMatchExpr>) {
                return checkWhenMatch(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::LoopExpr>) {
                return checkLoop(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::ForExpr>) {
                return checkForExpr(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::ZoneExpr>) {
                return checkZoneExpr(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::BreakExpr>) {
                return checkBreak(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::ContinueExpr>) {
                return checkContinue(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::ReturnExpr>) {
                return checkReturn(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::DispatchExpr>) {
                return checkDispatch(node, expr.span, expected);
            } else if constexpr (std::is_same_v<T, ast::JumpExpr>) {
                return checkJump(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::DispatchAddrExpr>) {
                return checkDispatchAddr(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::AsmExpr>) {
                return checkAsm(node, expr.span);
            } else if constexpr (std::is_same_v<T, ast::ProofAssertExpr>) {
                const auto savedUsage = localUsage_;
                const auto savedMoved = localMovedAt_;
                ++contractExprDepth_;
                auto cond = checkExpr(*node.condition, TypeRegistry::kBool);
                --contractExprDepth_;
                for (size_t i = 0; i < savedUsage.size() && i < localUsage_.size(); ++i) {
                    localUsage_[i] = savedUsage[i];
                }
                for (size_t i = 0; i < savedMoved.size() && i < localMovedAt_.size(); ++i) {
                    localMovedAt_[i] = savedMoved[i];
                }
                if (!program_.types.isError(cond->type) && !program_.types.isBool(cond->type)) {
                    diags_.error("E6009",
                                 "'@assert(...)' condition must have type 'bool', found '" +
                                     program_.types.format(cond->type) + "'",
                                 cond->span);
                    return makeErrorExpr(expr.span);
                }
                if (checkContractExprPure(*cond, "assert")) {
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::ProofAssertExpr{std::move(cond)}, TypeRegistry::kUnit,
                                  expr.span});
                }
                return makeErrorExpr(expr.span);
            } else if constexpr (std::is_same_v<T, ast::ForallExpr>) {
                if (contractExprDepth_ == 0) {
                    diags_.error("E6009",
                                 "'forall(...)' quantifier is only valid inside formal contracts "
                                 "('@requires', '@ensures', '@invariant', '@assert')",
                                 expr.span);
                    return makeErrorExpr(expr.span);
                }
                auto st = checkExpr(*node.start, TypeRegistry::kI64);
                auto en = checkExpr(*node.end, TypeRegistry::kI64);
                if (!program_.types.isError(st->type) && !program_.types.isConcreteInt(st->type)) {
                    diags_.error("E6009", "'forall' range start must have an integer type",
                                 st->span);
                    return makeErrorExpr(expr.span);
                }
                if (!program_.types.isError(en->type) && !program_.types.isConcreteInt(en->type)) {
                    diags_.error("E6009", "'forall' range end must have an integer type", en->span);
                    return makeErrorExpr(expr.span);
                }
                pushScope();
                const hir::LocalId qVar =
                    declareLocal(node.varName, TypeRegistry::kI64, false, false, 0, node.varSpan);
                if (qVar < localUsage_.size()) localUsage_[qVar].read = true;
                auto body = checkExpr(*node.body, TypeRegistry::kBool);
                popScope();
                if (!program_.types.isError(body->type) && !program_.types.isBool(body->type)) {
                    diags_.error("E6009",
                                 "'forall' predicate body must have type 'bool', found '" +
                                     program_.types.format(body->type) + "'",
                                 body->span);
                    return makeErrorExpr(expr.span);
                }
                return std::make_unique<hir::Expr>(hir::Expr{
                    hir::ForallExpr{qVar, std::move(st), std::move(en), node.inclusive,
                                    std::move(body)},
                    TypeRegistry::kBool, expr.span});
            }
        },
        expr.node);
}

hir::ExprPtr SemanticAnalyzer::checkUnary(const ast::UnaryExpr &u, Span span,
                                          std::optional<TypeId> expected) {
    if (u.op == ast::UnaryOp::Neg) {
        if (const auto *intLit = std::get_if<ast::IntLitExpr>(&u.operand->node)) {
            return checkIntLiteral(intLit->value, intLit->suffix, true, span, expected);
        }
    }

    const auto &tr = program_.types;
    std::optional<TypeId> operandExpected;
    if (u.op == ast::UnaryOp::Not) {
        operandExpected = TypeRegistry::kBool;
    } else if (expected.has_value() && tr.isNumeric(*expected)) {
        operandExpected = expected;
    }

    hir::ExprPtr operand;
    if (u.op == ast::UnaryOp::Neg) {
        // Unary `-` on custom types borrows `&self` via `Neg::neg(&self)`, never moves.
        const bool prevPlace = inPlaceContext_;
        inPlaceContext_ = true;
        operand = checkExpr(*u.operand, operandExpected);
        inPlaceContext_ = prevPlace;
    } else {
        operand = checkExpr(*u.operand, operandExpected);
    }
    const TypeId opTy = operand->type;
    if (tr.isError(opTy)) return makeErrorExpr(span);
    if (tr.isNever(opTy)) {
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::UnaryExpr{u.op, std::move(operand)}, TypeRegistry::kNever, span});
    }

    switch (u.op) {
    case ast::UnaryOp::Neg: {
        const bool isNegVec =
            tr.isVector(opTy) && (tr.isSignedInt(tr.get(opTy).vecInfo.element) ||
                                  tr.isConcreteFloat(tr.get(opTy).vecInfo.element));
        if (!tr.isSignedInt(opTy) && !tr.isConcreteFloat(opTy) && !isNegVec) {
            // Operator overloading: check built-in `Neg` trait on records/choices.
            if (tr.isRecord(opTy) || tr.isChoice(opTy)) {
                if (auto negTid = lookupBuiltinOpTrait("Neg");
                    negTid.has_value() && ensureTypeSatisfiesTrait(opTy, *negTid, span, false)) {
                    const auto &impl = traitImpls_.at(makeTraitImplKey(opTy, *negTid));
                    if (auto mit = impl.methods.find("neg"); mit != impl.methods.end()) {
                        const hir::FnId fnId = mit->second.fnId;
                        const TypeId refTy = program_.types.getPointer(opTy, false);
                        const Span opSpan = operand->span;
                        auto selfArg = std::make_unique<hir::Expr>(
                            hir::Expr{hir::AddrOfExpr{std::move(operand), true}, refTy, opSpan});
                        std::vector<hir::ExprPtr> callArgs;
                        callArgs.push_back(std::move(selfArg));
                        const TypeId retTy = program_.functions[fnId].returnType;
                        return std::make_unique<hir::Expr>(
                            hir::Expr{hir::CallExpr{fnId, std::move(callArgs)}, retTy, span});
                    }
                }
                diags_.error("E2012",
                             "cannot apply unary '-' to type '" + tr.format(opTy) + "'", span, {},
                             {"implement 'Neg' with 'on " + tr.format(opTy) +
                              " for Neg { type Output = ...; fn neg(&self) -> Self::Output { ... } }'"});
                return makeErrorExpr(span);
            }
            diags_.error("E2012",
                         "cannot apply unary '-' to type '" + tr.format(opTy) + "'", span, {},
                         {"unary '-' requires a signed integer, floating-point, or 'Neg' type"});
            return makeErrorExpr(span);
        }
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::UnaryExpr{u.op, std::move(operand)}, opTy, span});
    }

    case ast::UnaryOp::Pos: {
        const bool isPosVec = tr.isVector(opTy) && tr.isNumeric(tr.get(opTy).vecInfo.element);
        if (!tr.isNumeric(opTy) && !isPosVec) {
            diags_.error("E2016", "cannot apply unary '+' to type '" + tr.format(opTy) + "'",
                         span);
            return makeErrorExpr(span);
        }
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::UnaryExpr{u.op, std::move(operand)}, opTy, span});
    }

    case ast::UnaryOp::Not: {
        const bool isBoolVec = tr.isVector(opTy) && tr.isBool(tr.get(opTy).vecInfo.element);
        if (!tr.isBool(opTy) && !isBoolVec) {
            std::vector<std::string> helps;
            if (tr.isConcreteInt(opTy)) {
                helps.push_back("use '~' for bitwise NOT on integers, or compare with '== 0'");
            }
            diags_.error("E2017",
                         "cannot apply logical '!' to type '" + tr.format(opTy) +
                             "'; expected 'bool'",
                         span, {}, std::move(helps));
            return makeErrorExpr(span);
        }
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::UnaryExpr{u.op, std::move(operand)}, opTy, span});
    }

    case ast::UnaryOp::BitNot: {
        const bool isIntVec =
            tr.isVector(opTy) && tr.isConcreteInt(tr.get(opTy).vecInfo.element);
        if (!tr.isConcreteInt(opTy) && !isIntVec) {
            std::vector<std::string> helps;
            if (tr.isBool(opTy)) helps.push_back("use '!' for logical NOT on 'bool'");
            diags_.error("E2018",
                         "cannot apply bitwise '~' to type '" + tr.format(opTy) +
                             "'; expected integer type",
                         span, {}, std::move(helps));
            return makeErrorExpr(span);
        }
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::UnaryExpr{u.op, std::move(operand)}, opTy, span});
    }
    }
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkAddrOf(const ast::AddrOfExpr &a, Span span) {
    const bool prevMut = inMutPlaceContext_;
    if (a.isMutable) inMutPlaceContext_ = true;
    auto operand = checkPlaceExpr(*a.operand);
    inMutPlaceContext_ = prevMut;
    const TypeId opTy = operand->type;
    if (program_.types.isError(opTy)) return makeErrorExpr(span);
    if (program_.types.isNever(opTy)) {
        hir::BlockExpr blk;
        blk.tail = std::move(operand);
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }
    if (program_.types.isZone(opTy)) {
        diags_.error("E4006", "cannot take address of a lexical zone handle", a.operand->span, {},
                     {"zone handles are compile-time lexical capabilities and cannot escape"});
        return makeErrorExpr(span);
    }
    if (!isAddressablePlace(*operand)) {
        diags_.error("E2021", "cannot take address of a temporary value", a.operand->span, {},
                     {"bind the value to a local variable first"});
        return makeErrorExpr(span);
    }
    if (const auto *ix = std::get_if<hir::IndexExpr>(&operand->node)) {
        if (program_.types.isVector(ix->containerType)) {
            diags_.error("E7005",
                         "cannot take address of an individual lane of vector type '" +
                             program_.types.format(ix->containerType) + "'",
                         a.operand->span, {},
                         {"extract the lane into a local variable or convert with 'simd_to_array'"});
            return makeErrorExpr(span);
        }
    }
    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&operand->node)) {
        const RecordDef &rec = program_.types.getRecord(fa->recordId);
        if (fa->fieldIndex < rec.fields.size() && rec.fields[fa->fieldIndex].isBitfield) {
            diags_.error("E2097",
                         "cannot take address of C bitfield '" + rec.name + "." +
                             rec.fields[fa->fieldIndex].name + "'",
                         a.operand->span, {},
                         {"copy the bitfield value into a local variable first"});
            return makeErrorExpr(span);
        }
    }
    if (a.isMutable) {
        if (!isMutablePlace(*operand)) {
            diagnoseImmutablePlace(*operand, a.operand->span, "take mutable address '&mut' of");
            return makeErrorExpr(span);
        }
        markPlaceMutated(*operand);
    }

    // Taking an aligned pointer to a field of a `packed` record is unsound if alignof(T) > 1.
    const uint64_t targetAlign =
        computeTypeLayout(program_.types, opTy, *dataLayout_, layoutCtx_).align;
    if (targetAlign > 1) {
        const hir::Expr *cur = operand.get();
        while (cur != nullptr) {
            if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                const RecordDef &rec = program_.types.getRecord(fa->recordId);
                if (rec.isPacked) {
                    const std::string &fName = rec.fields[fa->fieldIndex].name;
                    diags_.error("E2094",
                                 "cannot take aligned pointer to field '" + fName +
                                     "' of packed record '" + rec.name + "' (field requires " +
                                     std::to_string(targetAlign) + "-byte alignment)",
                                 a.operand->span, {},
                                 {"copy the field to a local binding first, e.g. 'let tmp = x." +
                                  fName + "; &tmp'"});
                    return makeErrorExpr(span);
                }
                if (fa->autoDeref) break;
                cur = fa->base.get();
            } else if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
                if (ix->autoDeref || program_.types.isSlice(ix->containerType) ||
                    program_.types.isStr(ix->containerType)) {
                    break;
                }
                cur = ix->base.get();
            } else {
                break;
            }
        }
    }

    const TypeId ptrTy = program_.types.getPointer(opTy, a.isMutable);
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::AddrOfExpr{std::move(operand)}, ptrTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkDeref(const ast::DerefExpr &d, Span span) {
    auto operand = checkExpr(*d.operand, std::nullopt);
    const TypeId opTy = operand->type;
    if (program_.types.isError(opTy)) return makeErrorExpr(span);
    if (program_.types.isNever(opTy)) {
        hir::BlockExpr blk;
        blk.tail = std::move(operand);
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }
    if (!program_.types.isPointer(opTy)) {
        diags_.error("E2069",
                     "cannot dereference non-pointer type '" + program_.types.format(opTy) + "'",
                     span, {}, {"dereference '*' can only be applied to '*T' or '*mut T' pointers"});
        return makeErrorExpr(span);
    }
    const TypeId pointee = program_.types.get(opTy).ptrInfo.pointee;
    if (!checkNotOpaqueByValue(pointee, span, "dereference")) {
        return makeErrorExpr(span);
    }
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::DerefExpr{std::move(operand)}, pointee, span});
}

bool SemanticAnalyzer::tryExtractStaticDotPath(const ast::Expr &baseExpr,
                                               const std::string &lastName, Span lastSpan,
                                               std::vector<std::string> &outSegs,
                                               std::vector<Span> &outSpans) const {
    outSegs.clear();
    outSpans.clear();
    const ast::Expr *cur = &baseExpr;
    while (cur != nullptr) {
        if (const auto *fa = std::get_if<ast::FieldAccessExpr>(&cur->node)) {
            outSegs.push_back(fa->field);
            outSpans.push_back(fa->fieldSpan);
            cur = fa->base.get();
        } else if (const auto *id = std::get_if<ast::IdentExpr>(&cur->node)) {
            outSegs.push_back(id->name);
            outSpans.push_back(cur->span);
            cur = nullptr;
        } else {
            return false;
        }
    }
    std::reverse(outSegs.begin(), outSegs.end());
    std::reverse(outSpans.begin(), outSpans.end());
    outSegs.push_back(lastName);
    outSpans.push_back(lastSpan);

    const std::string &root = outSegs[0];
    if (lookupLocal(root).has_value() || activeClosureCaptures_.count(root) > 0) {
        return false;
    }

    const ModuleScope &mod = modules_[currentModId_];
    if (mod.consts.count(root) > 0 || mod.statics.count(root) > 0 || mod.globals.count(root) > 0) {
        return false;
    }

    auto isTypeOrTraitInMod = [](const ModuleScope &m, const std::string &name) -> bool {
        return m.records.count(name) > 0 || m.genericRecords.count(name) > 0 ||
               m.choices.count(name) > 0 || m.genericChoices.count(name) > 0 ||
               m.traits.count(name) > 0;
    };

    // Case 1: Module alias (`mod.CONST`, `mod.fn(...)`, `mod.Type.member`, `mod.Choice.Variant`)
    if (auto ait = mod.aliasToModule.find(root); ait != mod.aliasToModule.end()) {
        if (outSegs.size() == 2) {
            return true;
        }
        if (outSegs.size() == 3) {
            const ModuleScope &targetMod = modules_[ait->second];
            return isTypeOrTraitInMod(targetMod, outSegs[1]);
        }
        return false;
    }

    // Case 2: Type / Choice / Trait / Self / TypeParam (`Type.member`, `Choice.Variant`, `Self.new`)
    if (outSegs.size() != 2) {
        return false;
    }
    if (typeParamBindings_.count(root) > 0 || isTypeOrTraitInMod(mod, root) ||
        builtinOpTraits_.count(root) > 0 || root == "Drop") {
        return true;
    }
    if (auto sit = mod.selectiveImports.find(root); sit != mod.selectiveImports.end()) {
        const ModuleScope &srcMod = modules_[sit->second.first];
        const std::string &orig = sit->second.second;
        if (srcMod.consts.count(orig) > 0 || srcMod.statics.count(orig) > 0 ||
            srcMod.globals.count(orig) > 0) {
            return false;
        }
        return isTypeOrTraitInMod(srcMod, orig);
    }
    return false;
}

ast::TypeExprPtr SemanticAnalyzer::tryExprToTypeExpr(const ast::Expr &expr) const {
    if (const auto *id = std::get_if<ast::IdentExpr>(&expr.node)) {
        return std::make_unique<ast::TypeExpr>(
            ast::TypeExpr{ast::NamedTypeExpr{std::nullopt, id->name, {}}, expr.span});
    }
    if (const auto *dr = std::get_if<ast::DerefExpr>(&expr.node)) {
        if (!dr->operand) return nullptr;
        auto pointee = tryExprToTypeExpr(*dr->operand);
        if (!pointee) return nullptr;
        return std::make_unique<ast::TypeExpr>(
            ast::TypeExpr{ast::PtrTypeExpr{false, std::move(pointee)}, expr.span});
    }
    if (const auto *fa = std::get_if<ast::FieldAccessExpr>(&expr.node)) {
        if (const auto *baseId = std::get_if<ast::IdentExpr>(&fa->base->node)) {
            return std::make_unique<ast::TypeExpr>(
                ast::TypeExpr{ast::NamedTypeExpr{baseId->name, fa->field, {}}, expr.span});
        }
        return nullptr;
    }
    if (const auto *bin = std::get_if<ast::BinaryExpr>(&expr.node);
        bin && bin->op == ast::BinaryOp::BitOr && bin->lhs && bin->rhs) {
        auto lhsTy = tryExprToTypeExpr(*bin->lhs);
        auto rhsTy = tryExprToTypeExpr(*bin->rhs);
        if (!lhsTy || !rhsTy) {
            return nullptr;
        }
        ast::ErrorUnionTypeExpr eu;
        if (auto *leu = std::get_if<ast::ErrorUnionTypeExpr>(&lhsTy->node)) {
            for (auto &m : leu->members) eu.members.push_back(std::move(m));
        } else {
            eu.members.push_back(std::move(lhsTy));
        }
        if (auto *reu = std::get_if<ast::ErrorUnionTypeExpr>(&rhsTy->node)) {
            for (auto &m : reu->members) eu.members.push_back(std::move(m));
        } else {
            eu.members.push_back(std::move(rhsTy));
        }
        return std::make_unique<ast::TypeExpr>(ast::TypeExpr{std::move(eu), expr.span});
    }
    if (const auto *ix = std::get_if<ast::IndexExpr>(&expr.node)) {
        auto headTy = tryExprToTypeExpr(*ix->base);
        auto argTy = tryExprToTypeExpr(*ix->index);
        if (!headTy || !argTy) {
            return nullptr;
        }
        if (auto *named = std::get_if<ast::NamedTypeExpr>(&headTy->node)) {
            named->typeArgs.push_back(std::move(argTy));
            headTy->span = expr.span;
            return headTy;
        }
        return nullptr;
    }
    return nullptr;
}

bool SemanticAnalyzer::tryExtractStaticBracketHead(const ast::Expr &baseExpr,
                                                   std::vector<std::string> &outSegs,
                                                   std::vector<Span> &outSpans,
                                                   bool allowGenericFn) const {
    outSegs.clear();
    outSpans.clear();
    if (const auto *id = std::get_if<ast::IdentExpr>(&baseExpr.node)) {
        outSegs.push_back(id->name);
        outSpans.push_back(baseExpr.span);
    } else if (const auto *fa = std::get_if<ast::FieldAccessExpr>(&baseExpr.node)) {
        if (const auto *rootId = std::get_if<ast::IdentExpr>(&fa->base->node)) {
            outSegs.push_back(rootId->name);
            outSpans.push_back(fa->base->span);
            outSegs.push_back(fa->field);
            outSpans.push_back(fa->fieldSpan);
        } else {
            return false;
        }
    } else {
        return false;
    }

    const std::string &root = outSegs[0];
    if (lookupLocal(root).has_value() || activeClosureCaptures_.count(root) > 0) {
        return false;
    }
    const ModuleScope &mod = modules_[currentModId_];
    if (mod.consts.count(root) > 0 || mod.statics.count(root) > 0 || mod.globals.count(root) > 0) {
        return false;
    }

    auto isGenericTargetInMod = [&](const ModuleScope &m, const std::string &name) -> bool {
        if (m.genericRecords.count(name) > 0 || m.genericChoices.count(name) > 0) {
            return true;
        }
        if (allowGenericFn && m.genericFns.count(name) > 0) {
            return true;
        }
        return false;
    };

    if (outSegs.size() == 2) {
        auto ait = mod.aliasToModule.find(root);
        if (ait == mod.aliasToModule.end()) {
            return false;
        }
        return isGenericTargetInMod(modules_[ait->second], outSegs[1]);
    }
    if (outSegs.size() == 1 && allowGenericFn) {
        // Built-in generic compiler intrinsics taking `[T]` type arguments (including type introspection).
        static const std::unordered_set<std::string> kBuiltinGenericIntrinsics = {
            "type_name", "field_count", "variant_count",
            "is_int", "is_signed", "is_unsigned", "is_float", "is_bool",
            "is_ptr", "is_slice", "is_array", "is_record", "is_choice", "is_str", "is_tuple",
            "has_field", "has_method",
            "bit_cast", "simd_splat", "simd_load", "simd_load_unaligned", "simd_bitcast",
            "ptr_offset", "ptr_read", "ptr_write", "ptr_read_unaligned", "ptr_write_unaligned",
            "ptr_read_volatile", "ptr_write_volatile", "ptr_read_nontemporal",
            "ptr_write_nontemporal", "slice_from_raw", "drop_in_place", "forget",
            "mem_copy", "mem_move", "assume_aligned", "black_box",
            "select_branchless", "ct_select", "atomic_load", "atomic_load_acquire",
            "atomic_load_relaxed", "atomic_store", "atomic_store_release",
            "atomic_store_relaxed", "atomic_cas", "atomic_xchg",
            "atomic_fetch_add", "atomic_fetch_sub", "atomic_fetch_and",
            "atomic_fetch_or", "atomic_fetch_xor",
        };
        if (kBuiltinGenericIntrinsics.count(root) > 0) {
            return true;
        }
    }
    if (isGenericTargetInMod(mod, root)) {
        return true;
    }
    if (auto sit = mod.selectiveImports.find(root); sit != mod.selectiveImports.end()) {
        return isGenericTargetInMod(modules_[sit->second.first], sit->second.second);
    }
    return false;
}

hir::ExprPtr SemanticAnalyzer::checkFieldAccess(const ast::FieldAccessExpr &f, Span span,
                                                std::optional<TypeId> expected) {
    // Compile-time reflection properties inside `const for f in fields_of[T]` / `variants_of[T]`
    if (const auto *id = std::get_if<ast::IdentExpr>(&f.base->node)) {
        if (auto rIt = reflectBindings_.find(id->name); rIt != reflectBindings_.end()) {
            const auto &rb = rIt->second;
            if (f.field == "name") {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::StrConst{rb.name}, TypeRegistry::kStr, span});
            }
            if (f.field == "index") {
                return std::make_unique<hir::Expr>(hir::Expr{
                    hir::IntConst{static_cast<uint64_t>(rb.index)}, TypeRegistry::kI64, span});
            }
            if (rb.kind == ast::ReflectKind::FieldsOf && f.field == "is_bitfield") {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::BoolConst{rb.isBitfield}, TypeRegistry::kBool, span});
            }
            if (rb.kind == ast::ReflectKind::VariantsOf && f.field == "has_payload") {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::BoolConst{rb.hasPayload}, TypeRegistry::kBool, span});
            }
            diags_.error("E2082",
                         "reflection variable '" + id->name + "' has no value property named '" +
                             f.field + "'",
                         f.fieldSpan, {},
                         {rb.kind == ast::ReflectKind::FieldsOf
                              ? "valid field reflection properties are '.name', '.index', '.is_bitfield', and type '.type'"
                              : "valid variant reflection properties are '.name', '.index', '.has_payload', and type '.payload_type'"});
            return makeErrorExpr(span);
        }
    }
    // Disambiguate modern `Maybe[Text].None` / `mod.Maybe[Text].None`
    if (const auto *ix = std::get_if<ast::IndexExpr>(&f.base->node)) {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticBracketHead(*ix->base, segs, spans, /*allowGenericFn=*/false)) {
            if (auto ta = tryExprToTypeExpr(*ix->index)) {
                ast::PathExpr pe;
                pe.segments = std::move(segs);
                pe.segmentSpans = std::move(spans);
                pe.segmentTypeArgs.resize(pe.segments.size());
                pe.segmentTypeArgs.back().push_back(std::move(ta));
                pe.segments.push_back(f.field);
                pe.segmentSpans.push_back(f.fieldSpan);
                pe.segmentTypeArgs.emplace_back();
                return checkPathExpr(pe, span, expected);
            }
        }
    }
    {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticDotPath(*f.base, f.field, f.fieldSpan, segs, spans)) {
            ast::PathExpr pe;
            pe.segments = std::move(segs);
            pe.segmentSpans = std::move(spans);
            pe.segmentTypeArgs.resize(pe.segments.size());
            return checkPathExpr(pe, span, expected);
        }
    }
    auto base = checkPlaceExpr(*f.base);
    const TypeId origTy = base->type;
    if (program_.types.isError(origTy)) return makeErrorExpr(span);
    if (program_.types.isNever(origTy)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(base)}, span});
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }

    bool autoDeref = false;
    TypeId effectiveTy = origTy;
    if (program_.types.isPointer(origTy)) {
        autoDeref = true;
        effectiveTy = program_.types.get(origTy).ptrInfo.pointee;
    }

    // `.len` and `.ptr` on slices (`[]T`, `[]mut T`) and `str`
    if (program_.types.isSlice(effectiveTy) || program_.types.isStr(effectiveTy)) {
        if (f.field == "len") {
            return std::make_unique<hir::Expr>(hir::Expr{
                hir::SlicePropExpr{std::move(base), false, autoDeref},
                TypeRegistry::kI64,
                span,
            });
        }
        if (f.field == "ptr") {
            TypeId ptrTy = TypeRegistry::kError;
            if (program_.types.isStr(effectiveTy)) {
                ptrTy = program_.types.getPointer(TypeRegistry::kU8, false);
            } else {
                const auto si = program_.types.get(effectiveTy).sliceInfo;
                ptrTy = program_.types.getPointer(si.element, si.isMutable);
            }
            return std::make_unique<hir::Expr>(hir::Expr{
                hir::SlicePropExpr{std::move(base), true, autoDeref},
                ptrTy,
                span,
            });
        }
        diags_.error("E2068",
                     "type '" + program_.types.format(effectiveTy) + "' has no field '" + f.field +
                         "'",
                     f.fieldSpan, {},
                     {"slices and 'str' support '.len', '.ptr', indexing '[i]', and slicing '[a..b]'"});
        return makeErrorExpr(span);
    }

    // Built-in `.len` on fixed-size arrays.
    if (program_.types.isArray(effectiveTy)) {
        if (f.field == "len") {
            const uint64_t len = program_.types.get(effectiveTy).arrayInfo.length;
            if (std::holds_alternative<hir::LocalRef>(base->node)) {
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::IntConst{len}, TypeRegistry::kI64, span});
            }
            hir::BlockExpr blk;
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(base)}, f.base->span});
            blk.tail = std::make_unique<hir::Expr>(
                hir::Expr{hir::IntConst{len}, TypeRegistry::kI64, f.fieldSpan});
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kI64, span});
        }
        diags_.error("E2068",
                     "array type '" + program_.types.format(effectiveTy) + "' has no field '" +
                         f.field + "'",
                     f.fieldSpan, {},
                     {"arrays only support '.len', indexing 'arr[i]', and slicing 'arr[a..b]'"});
        return makeErrorExpr(span);
    }

    if (!program_.types.isRecord(effectiveTy)) {
        diags_.error("E2068",
                     "cannot access field '" + f.field + "' on non-record type '" +
                         program_.types.format(origTy) + "'",
                     f.fieldSpan);
        return makeErrorExpr(span);
    }

    const RecordId rid = program_.types.get(effectiveTy).recordId;
    const RecordDef &rec = program_.types.getRecord(rid);
    std::vector<std::string> fieldNames;
    fieldNames.reserve(rec.fields.size());
    for (uint32_t i = 0; i < rec.fields.size(); ++i) {
        if (rec.fields[i].name == f.field) {
            return std::make_unique<hir::Expr>(hir::Expr{
                hir::FieldAccessExpr{std::move(base), rid, i, autoDeref},
                rec.fields[i].type,
                span,
            });
        }
        fieldNames.push_back(rec.fields[i].name);
    }

    std::vector<std::string> helps;
    if (auto closest = findClosestMatch(f.field, fieldNames)) {
        helps.push_back("did you mean field '" + *closest + "'?");
    }
    diags_.error("E2068",
                 "record '" + rec.name + "' has no field named '" + f.field + "'",
                 f.fieldSpan, {DiagnosticNote{"record declared here", rec.span}}, std::move(helps));
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkIndex(const ast::IndexExpr &idx, Span span) {
    // Disambiguate modern generic function value reference: `fp := id[Text]` or `mod.id[Text]`
    {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticBracketHead(*idx.base, segs, spans, /*allowGenericFn=*/true)) {
            if (auto ta = tryExprToTypeExpr(*idx.index)) {
                ast::PathExpr pe;
                pe.segments = std::move(segs);
                pe.segmentSpans = std::move(spans);
                pe.segmentTypeArgs.resize(pe.segments.size());
                pe.segmentTypeArgs.back().push_back(std::move(ta));
                return checkPathExpr(pe, span, std::nullopt);
            }
        }
    }
    auto base = checkPlaceExpr(*idx.base);
    auto index = checkExpr(*idx.index, TypeRegistry::kI64);

    const auto &tr = program_.types;
    if (tr.isError(base->type) || tr.isError(index->type)) return makeErrorExpr(span);
    if (tr.isNever(base->type)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(base)}, span});
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }

    bool autoDeref = false;
    TypeId containerTy = base->type;
    if (tr.isPointer(containerTy)) {
        autoDeref = true;
        containerTy = tr.get(containerTy).ptrInfo.pointee;
    }

    if (!tr.isArray(containerTy) && !tr.isSlice(containerTy) && !tr.isStr(containerTy) &&
        !tr.isVector(containerTy)) {
        // Operator overloading: `Index` / `IndexMut` traits on records and choices!
        if (tr.isRecord(containerTy) || tr.isChoice(containerTy)) {
            if (tr.isNever(index->type)) {
                hir::BlockExpr blk;
                blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(base)}, idx.base->span});
                blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(index)}, idx.index->span});
                return std::make_unique<hir::Expr>(
                    hir::Expr{std::move(blk), TypeRegistry::kNever, span});
            }
            if (index->type != TypeRegistry::kI64) {
                diags_.error("E2069",
                             "index for trait 'Index' must have type 'i64', found '" +
                                 tr.format(index->type) + "'",
                             index->span, {}, {"convert the index explicitly with 'as i64'"});
                return makeErrorExpr(span);
            }
            const bool baseIsMut = autoDeref ? tr.get(base->type).ptrInfo.isMutable
                                             : (isAddressablePlace(*base) && isMutablePlace(*base));
            if (inMutPlaceContext_) {
                if (auto imTid = lookupBuiltinOpTrait("IndexMut");
                    imTid.has_value() &&
                    ensureTypeSatisfiesTrait(containerTy, *imTid, span, false)) {
                    if (!baseIsMut) {
                        diagnoseImmutablePlace(*base, idx.base->span, "mutably index");
                        return makeErrorExpr(span);
                    }
                    if (!autoDeref) markPlaceMutated(*base);
                    const auto &impl = traitImpls_.at(makeTraitImplKey(containerTy, *imTid));
                    if (auto mit = impl.methods.find("index_mut"); mit != impl.methods.end()) {
                        const hir::FnId fnId = mit->second.fnId;
                        const TypeId mutPtrTy = program_.types.getPointer(containerTy, true);
                        const Span bSpan = base->span;
                        hir::ExprPtr selfArg =
                            autoDeref ? std::move(base)
                                      : std::make_unique<hir::Expr>(hir::Expr{
                                            hir::AddrOfExpr{std::move(base), false}, mutPtrTy,
                                            bSpan});
                        std::vector<hir::ExprPtr> callArgs;
                        callArgs.push_back(std::move(selfArg));
                        callArgs.push_back(std::move(index));
                        const TypeId retPtrTy = program_.functions[fnId].returnType;
                        const TypeId elemTy = tr.isPointer(retPtrTy)
                                                  ? tr.get(retPtrTy).ptrInfo.pointee
                                                  : TypeRegistry::kError;
                        auto ptrCall = std::make_unique<hir::Expr>(
                            hir::Expr{hir::CallExpr{fnId, std::move(callArgs)}, retPtrTy, span});
                        return std::make_unique<hir::Expr>(
                            hir::Expr{hir::DerefExpr{std::move(ptrCall)}, elemTy, span});
                    }
                }
            }
            if (auto iTid = lookupBuiltinOpTrait("Index");
                iTid.has_value() && ensureTypeSatisfiesTrait(containerTy, *iTid, span, false)) {
                const auto &impl = traitImpls_.at(makeTraitImplKey(containerTy, *iTid));
                if (auto mit = impl.methods.find("index"); mit != impl.methods.end()) {
                    const hir::FnId fnId = mit->second.fnId;
                    const TypeId refPtrTy = program_.types.getPointer(containerTy, false);
                    const Span bSpan = base->span;
                    hir::ExprPtr selfArg;
                    if (autoDeref) {
                        selfArg = coerceExpr(std::move(base), refPtrTy);
                    } else {
                        selfArg = std::make_unique<hir::Expr>(
                            hir::Expr{hir::AddrOfExpr{std::move(base), true}, refPtrTy, bSpan});
                    }
                    std::vector<hir::ExprPtr> callArgs;
                    callArgs.push_back(std::move(selfArg));
                    callArgs.push_back(std::move(index));
                    const TypeId retPtrTy = program_.functions[fnId].returnType;
                    const TypeId elemTy = tr.isPointer(retPtrTy) ? tr.get(retPtrTy).ptrInfo.pointee
                                                                 : TypeRegistry::kError;
                    auto ptrCall = std::make_unique<hir::Expr>(
                        hir::Expr{hir::CallExpr{fnId, std::move(callArgs)}, retPtrTy, span});
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::DerefExpr{std::move(ptrCall)}, elemTy, span});
                }
            }
            diags_.error("E2069", "cannot index into type '" + tr.format(base->type) + "'",
                         idx.base->span, {},
                         {"implement 'Index' with 'on " + tr.format(containerTy) +
                          " for Index { type Output = ...; fn index(&self, idx: i64) -> ^Self::Output { ... } }'"});
            return makeErrorExpr(span);
        }
        diags_.error("E2069",
                     "cannot index into type '" + tr.format(base->type) + "'", idx.base->span, {},
                     {"indexing is supported on arrays '[N]T', slices '[]T'/'[]mut T', 'str', "
                      "and types implementing 'Index'"});
        return makeErrorExpr(span);
    }

    if (tr.isNever(index->type)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(base)}, idx.base->span});
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(index)}, idx.index->span});
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }

    if (index->type != TypeRegistry::kI64 && index->type != TypeRegistry::kU64) {
        diags_.error("E2069",
                     "index must have type 'i64' or 'u64', found '" + tr.format(index->type) + "'",
                     index->span, {}, {"convert the index explicitly with 'as i64' or 'as u64'"});
        return makeErrorExpr(span);
    }

    TypeId elemTy = TypeRegistry::kU8;
    if (tr.isArray(containerTy)) {
        const auto arrInfo = tr.get(containerTy).arrayInfo;
        elemTy = arrInfo.element;
        if (const auto *ic = std::get_if<hir::IntConst>(&index->node)) {
            if (index->type == TypeRegistry::kI64) {
                const int64_t sval = static_cast<int64_t>(ic->bits);
                if (sval < 0 || static_cast<uint64_t>(sval) >= arrInfo.length) {
                    diags_.error("E2070",
                                 "array index " + std::to_string(sval) +
                                     " is out of bounds for array of length " +
                                     std::to_string(arrInfo.length),
                                 index->span);
                    return makeErrorExpr(span);
                }
            } else if (ic->bits >= arrInfo.length) {
                diags_.error("E2070",
                             "array index " + std::to_string(ic->bits) +
                                 " is out of bounds for array of length " +
                                 std::to_string(arrInfo.length),
                             index->span);
                return makeErrorExpr(span);
            }
        }
    } else if (tr.isVector(containerTy)) {
        const auto vecInfo = tr.get(containerTy).vecInfo;
        elemTy = vecInfo.element;
        if (const auto *ic = std::get_if<hir::IntConst>(&index->node)) {
            if (index->type == TypeRegistry::kI64) {
                const int64_t sval = static_cast<int64_t>(ic->bits);
                if (sval < 0 || static_cast<uint64_t>(sval) >= vecInfo.lanes) {
                    diags_.error("E2070",
                                 "vector lane index " + std::to_string(sval) +
                                     " is out of bounds for vector of " +
                                     std::to_string(vecInfo.lanes) + " lanes",
                                 index->span);
                    return makeErrorExpr(span);
                }
            } else if (ic->bits >= vecInfo.lanes) {
                diags_.error("E2070",
                             "vector lane index " + std::to_string(ic->bits) +
                                 " is out of bounds for vector of " +
                                 std::to_string(vecInfo.lanes) + " lanes",
                             index->span);
                return makeErrorExpr(span);
            }
        }
    } else if (tr.isSlice(containerTy)) {
        elemTy = tr.get(containerTy).sliceInfo.element;
        if (const auto *ic = std::get_if<hir::IntConst>(&index->node)) {
            if (index->type == TypeRegistry::kI64 && static_cast<int64_t>(ic->bits) < 0) {
                diags_.error("E2070",
                             "negative slice index " +
                                 std::to_string(static_cast<int64_t>(ic->bits)),
                             index->span);
                return makeErrorExpr(span);
            }
        }
    } else {
        elemTy = TypeRegistry::kU8;
        if (const auto *ic = std::get_if<hir::IntConst>(&index->node)) {
            if (index->type == TypeRegistry::kI64 && static_cast<int64_t>(ic->bits) < 0) {
                diags_.error("E2070",
                             "negative string index " +
                                 std::to_string(static_cast<int64_t>(ic->bits)),
                             index->span);
                return makeErrorExpr(span);
            }
        }
    }

    return std::make_unique<hir::Expr>(hir::Expr{
        hir::IndexExpr{std::move(base), std::move(index), containerTy, autoDeref},
        elemTy,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkSlice(const ast::SliceExpr &sl, Span span,
                                          std::optional<TypeId> expected) {
    auto base = checkPlaceExpr(*sl.base);
    hir::ExprPtr startExpr;
    hir::ExprPtr endExpr;
    if (sl.start) startExpr = checkExpr(*sl.start, TypeRegistry::kI64);
    if (sl.end) endExpr = checkExpr(*sl.end, TypeRegistry::kI64);

    const auto &tr = program_.types;
    if (tr.isError(base->type) || (startExpr && tr.isError(startExpr->type)) ||
        (endExpr && tr.isError(endExpr->type))) {
        return makeErrorExpr(span);
    }
    if (tr.isNever(base->type)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(base)}, span});
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }

    bool autoDeref = false;
    bool basePtrMut = false;
    TypeId containerTy = base->type;
    if (tr.isPointer(containerTy)) {
        autoDeref = true;
        basePtrMut = tr.get(containerTy).ptrInfo.isMutable;
        containerTy = tr.get(containerTy).ptrInfo.pointee;
    }

    if (!tr.isArray(containerTy) && !tr.isSlice(containerTy) && !tr.isStr(containerTy)) {
        diags_.error("E2069", "cannot slice value of type '" + tr.format(base->type) + "'",
                     sl.base->span, {},
                     {"slicing '[lo..hi]' is supported on arrays, slices, and 'str'"});
        return makeErrorExpr(span);
    }

    if (tr.isArray(containerTy) && !autoDeref && !isAddressablePlace(*base)) {
        diags_.error("E2021", "cannot take a slice of a temporary array", sl.base->span, {},
                     {"bind the array to a local variable first"});
        return makeErrorExpr(span);
    }

    const bool startDiv = startExpr && tr.isNever(startExpr->type);
    const bool endDiv = endExpr && tr.isNever(endExpr->type);

    auto checkBoundType = [&](const hir::ExprPtr &e) -> bool {
        if (!e || tr.isNever(e->type)) return true;
        if (e->type != TypeRegistry::kI64 && e->type != TypeRegistry::kU64) {
            diags_.error("E2069",
                         "slice bound must have type 'i64' or 'u64', found '" +
                             tr.format(e->type) + "'",
                         e->span);
            return false;
        }
        return true;
    };
    if (!checkBoundType(startExpr) || !checkBoundType(endExpr)) {
        return makeErrorExpr(span);
    }

    // Constant slice bounds validation.
    std::optional<int64_t> cStart;
    std::optional<int64_t> cEnd;
    if (startExpr) {
        if (const auto *ic = std::get_if<hir::IntConst>(&startExpr->node)) {
            const int64_t v = static_cast<int64_t>(ic->bits);
            if (startExpr->type == TypeRegistry::kI64 && v < 0) {
                diags_.error("E2071", "slice start index cannot be negative", startExpr->span);
                return makeErrorExpr(span);
            }
            cStart = v;
        }
    } else {
        cStart = 0;
    }
    if (endExpr) {
        if (const auto *ic = std::get_if<hir::IntConst>(&endExpr->node)) {
            const int64_t v = static_cast<int64_t>(ic->bits);
            if (endExpr->type == TypeRegistry::kI64 && v < 0) {
                diags_.error("E2071", "slice end index cannot be negative", endExpr->span);
                return makeErrorExpr(span);
            }
            cEnd = v;
        }
    } else if (tr.isArray(containerTy)) {
        cEnd = static_cast<int64_t>(tr.get(containerTy).arrayInfo.length);
    }

    if (sl.inclusive && cEnd.has_value()) {
        if (*cEnd == std::numeric_limits<int64_t>::max()) {
            diags_.error("E2071", "inclusive slice end overflows i64", endExpr ? endExpr->span : span);
            return makeErrorExpr(span);
        }
        *cEnd += 1;
    }

    if (cStart.has_value() && cEnd.has_value() && *cStart > *cEnd) {
        diags_.error("E2071",
                     "slice start (" + std::to_string(*cStart) + ") exceeds end (" +
                         std::to_string(*cEnd) + ")",
                     span);
        return makeErrorExpr(span);
    }
    if (tr.isArray(containerTy)) {
        const uint64_t arrLen = tr.get(containerTy).arrayInfo.length;
        if (cEnd.has_value() && static_cast<uint64_t>(*cEnd) > arrLen) {
            diags_.error("E2071",
                         "slice end (" + std::to_string(*cEnd) +
                             ") exceeds array length (" + std::to_string(arrLen) + ")",
                         endExpr ? endExpr->span : span);
            return makeErrorExpr(span);
        }
    }

    TypeId resultTy = TypeRegistry::kError;
    if (tr.isStr(containerTy)) {
        resultTy = TypeRegistry::kStr;
    } else {
        const TypeId elemTy = tr.isArray(containerTy) ? tr.get(containerTy).arrayInfo.element
                                                      : tr.get(containerTy).sliceInfo.element;
        const bool baseCanBeMut =
            tr.isSlice(containerTy) ? tr.get(containerTy).sliceInfo.isMutable
                                    : (autoDeref ? basePtrMut : isMutablePlace(*base));

        bool wantMut = false;
        if (expected.has_value() && tr.isSlice(*expected)) {
            wantMut = tr.get(*expected).sliceInfo.isMutable;
            if (wantMut && !baseCanBeMut) {
                diagnoseImmutablePlace(*base, sl.base->span, "create mutable slice from");
                return makeErrorExpr(span);
            }
        } else {
            wantMut = (tr.isSlice(containerTy) && tr.get(containerTy).sliceInfo.isMutable) ||
                      (tr.isArray(containerTy) && autoDeref && basePtrMut);
        }
        if (wantMut && tr.isArray(containerTy) && !autoDeref) {
            markPlaceMutated(*base);
        }
        resultTy = program_.types.getSlice(elemTy, wantMut);
    }

    if (startDiv || endDiv) {
        resultTy = TypeRegistry::kNever;
    }

    return std::make_unique<hir::Expr>(hir::Expr{
        hir::SliceExpr{std::move(base), std::move(startExpr), std::move(endExpr), containerTy,
                       autoDeref, sl.inclusive},
        resultTy,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkRecordOrVariantLit(const ast::RecordLitExpr &r, Span span,
                                                       std::optional<TypeId> expected) {
    auto instantiateGenRecForLit = [&](const GenericRecordTemplate &tpl,
                                       const std::vector<ast::TypeExprPtr> &explicitArgs,
                                       Span nameSpan,
                                       hir::ExprPtr &divergingOut) -> std::optional<RecordId> {
        const ast::RecordDecl &decl = *tpl.decl;
        const size_t nParams = decl.typeParams.size();
        std::vector<std::optional<TypeId>> inf(nParams, std::nullopt);
        hir::ExprPtr firstDiverging;
        if (!explicitArgs.empty()) {
            if (explicitArgs.size() != nParams) {
                diags_.error("E2101",
                             "generic record '" + decl.name + "' expects " +
                                 std::to_string(nParams) + " type argument(s), found " +
                                 std::to_string(explicitArgs.size()),
                             nameSpan);
                return std::nullopt;
            }
            for (size_t i = 0; i < nParams; ++i) {
                const TypeId t = explicitArgs[i] ? resolveType(*explicitArgs[i]) : TypeRegistry::kError;
                if (program_.types.isError(t)) return std::nullopt;
                inf[i] = t;
            }
        } else {
            if (expected.has_value() && program_.types.isRecord(*expected)) {
                const RecordDef &rd = program_.types.getRecord(program_.types.get(*expected).recordId);
                if (rd.isGenericInstantiation && rd.genericOriginMod == tpl.modId &&
                    rd.genericOriginName == decl.name && rd.genericTypeArgs.size() == nParams) {
                    for (size_t i = 0; i < nParams; ++i) inf[i] = rd.genericTypeArgs[i];
                }
            }
            // Infer remaining params from field initializer expressions (skip `null` which needs context).
            auto allInferred = [&]() {
                for (const auto &opt : inf) {
                    if (!opt.has_value()) return false;
                }
                return true;
            };
            for (int pass = 0; pass < 2 && !allInferred(); ++pass) {
                for (const auto &fInit : r.fields) {
                    if (allInferred()) break;
                    if (!fInit.value || std::holds_alternative<ast::NullLitExpr>(fInit.value->node)) {
                        continue;
                    }
                    const bool isUnsuffixed = isUnsuffixedNumericTree(*fInit.value);
                    if (pass == 0 && isUnsuffixed) continue;
                    if (pass == 1 && !isUnsuffixed) continue;
                    for (const auto &fDecl : decl.fields) {
                        if (fDecl.name == fInit.name && fDecl.type) {
                            auto probe = checkExpr(*fInit.value, std::nullopt);
                            if (program_.types.isNever(probe->type) && !firstDiverging) {
                                firstDiverging = std::move(probe);
                            } else if (!program_.types.isError(probe->type)) {
                                (void)unifyTypePattern(*fDecl.type, probe->type, decl.typeParams,
                                                       tpl.modId, inf, {});
                            }
                            break;
                        }
                    }
                }
            }
        }
        std::vector<TypeId> concreteArgs;
        concreteArgs.reserve(nParams);
        for (size_t i = 0; i < nParams; ++i) {
            if (!inf[i].has_value()) {
                if (firstDiverging) {
                    hir::BlockExpr blk;
                    const Span sp = firstDiverging->span;
                    blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(firstDiverging)}, sp});
                    divergingOut = std::make_unique<hir::Expr>(
                        hir::Expr{std::move(blk), TypeRegistry::kNever, span});
                    return std::nullopt;
                }
                diags_.error("E2102",
                             "cannot infer type parameter '" + decl.typeParams[i].name +
                                 "' for record '" + decl.name + "'",
                             nameSpan, {},
                             {"specify explicit type arguments, e.g. '" + decl.name + "::<i64> { ... }'"});
                return std::nullopt;
            }
            concreteArgs.push_back(*inf[i]);
        }
        const RecordId rid = instantiateRecord(tpl, concreteArgs, nameSpan);
        return (rid == kInvalidRecordId) ? std::nullopt : std::optional<RecordId>(rid);
    };

    auto instantiateGenChoiceForRecVar = [&](const GenericChoiceTemplate &tpl,
                                             const std::string &varName,
                                             const std::vector<ast::TypeExprPtr> &explicitArgs,
                                             Span nameSpan) -> std::optional<ChoiceId> {
        const ast::ChoiceDecl &decl = *tpl.decl;
        const size_t nParams = decl.typeParams.size();
        std::vector<std::optional<TypeId>> inf(nParams, std::nullopt);
        if (!explicitArgs.empty()) {
            if (explicitArgs.size() != nParams) {
                diags_.error("E2101",
                             "generic choice '" + decl.name + "' expects " +
                                 std::to_string(nParams) + " type argument(s), found " +
                                 std::to_string(explicitArgs.size()),
                             nameSpan);
                return std::nullopt;
            }
            for (size_t i = 0; i < nParams; ++i) {
                const TypeId t = explicitArgs[i] ? resolveType(*explicitArgs[i]) : TypeRegistry::kError;
                if (program_.types.isError(t)) return std::nullopt;
                inf[i] = t;
            }
        } else {
            if (expected.has_value() && program_.types.isChoice(*expected)) {
                const ChoiceDef &cd = program_.types.getChoice(program_.types.get(*expected).choiceId);
                if (cd.isGenericInstantiation && cd.genericOriginMod == tpl.modId &&
                    cd.genericOriginName == decl.name && cd.genericTypeArgs.size() == nParams) {
                    for (size_t i = 0; i < nParams; ++i) inf[i] = cd.genericTypeArgs[i];
                }
            }
            auto allInferred = [&]() {
                for (const auto &opt : inf) {
                    if (!opt.has_value()) return false;
                }
                return true;
            };
            for (const auto &vDecl : decl.variants) {
                if (vDecl.name == varName && vDecl.kind == VariantKind::Record) {
                    for (int pass = 0; pass < 2 && !allInferred(); ++pass) {
                        for (const auto &fInit : r.fields) {
                            if (allInferred()) break;
                            if (!fInit.value ||
                                std::holds_alternative<ast::NullLitExpr>(fInit.value->node)) {
                                continue;
                            }
                            const bool isUnsuffixed = isUnsuffixedNumericTree(*fInit.value);
                            if (pass == 0 && isUnsuffixed) continue;
                            if (pass == 1 && !isUnsuffixed) continue;
                            for (const auto &fDecl : vDecl.fields) {
                                if (fDecl.name == fInit.name && fDecl.type) {
                                    auto probe = checkExpr(*fInit.value, std::nullopt);
                                    if (!program_.types.isError(probe->type)) {
                                        (void)unifyTypePattern(*fDecl.type, probe->type,
                                                               decl.typeParams, tpl.modId, inf, {});
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    break;
                }
            }
        }
        std::vector<TypeId> concreteArgs;
        concreteArgs.reserve(nParams);
        for (size_t i = 0; i < nParams; ++i) {
            if (!inf[i].has_value()) {
                diags_.error("E2102",
                             "cannot infer type parameter '" + decl.typeParams[i].name +
                                 "' for choice '" + decl.name + "'",
                             nameSpan, {},
                             {"specify explicit type arguments, e.g. '" + decl.name +
                              "::<i64>::" + varName + " { ... }'"});
                return std::nullopt;
            }
            concreteArgs.push_back(*inf[i]);
        }
        const ChoiceId cid = instantiateChoice(tpl, concreteArgs, nameSpan);
        return (cid == kInvalidChoiceId) ? std::nullopt : std::optional<ChoiceId>(cid);
    };

    const std::vector<ast::TypeExprPtr> kEmptyArgs;
    auto segArgs = [&](size_t idx) -> const std::vector<ast::TypeExprPtr> & {
        return (idx < r.pathTypeArgs.size()) ? r.pathTypeArgs[idx] : kEmptyArgs;
    };

    if (r.path.size() == 1) {
        if (auto tpIt = typeParamBindings_.find(r.path[0]); tpIt != typeParamBindings_.end()) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101",
                             "type parameter '" + r.path[0] + "' cannot take type arguments",
                             r.pathSpans[0]);
                return makeErrorExpr(span);
            }
            if (program_.types.isRecord(tpIt->second)) {
                return checkRecordLitById(program_.types.get(tpIt->second).recordId, r.fields,
                                          span);
            }
            diags_.error("E2068",
                         "'" + r.path[0] + "' resolves to non-record type '" +
                             program_.types.format(tpIt->second) + "'",
                         r.pathSpans[0]);
            return makeErrorExpr(span);
        }
        const size_t errsBefore = diags_.errorCount();
        auto rid = lookupVisibleRecord(std::nullopt, r.path[0], r.pathSpans[0]);
        if (rid.has_value()) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101", "record '" + r.path[0] + "' is not generic", r.pathSpans[0]);
                return makeErrorExpr(span);
            }
            return checkRecordLitById(*rid, r.fields, span);
        }
        if (diags_.errorCount() == errsBefore) {
            if (auto grec = lookupVisibleGenericRecord(std::nullopt, r.path[0], r.pathSpans[0])) {
                hir::ExprPtr diverging;
                if (auto instRid =
                        instantiateGenRecForLit(*grec, segArgs(0), r.pathSpans[0], diverging)) {
                    return checkRecordLitById(*instRid, r.fields, span);
                }
                if (diverging) return diverging;
                return makeErrorExpr(span);
            }
        }
        if (diags_.errorCount() == errsBefore) {
            std::vector<std::string> recNames;
            for (const auto &[k, _] : curMod().records) recNames.push_back(k);
            for (const auto &[k, _] : curMod().genericRecords) recNames.push_back(k);
            std::vector<std::string> helps;
            if (auto closest = findClosestMatch(r.path[0], recNames)) {
                helps.push_back("did you mean record '" + *closest + "'?");
            }
            diags_.error("E2068", "unknown record type '" + r.path[0] + "'", r.pathSpans[0], {},
                         std::move(helps));
        }
        for (const auto &f : r.fields) {
            if (f.value) (void)checkExpr(*f.value, std::nullopt);
        }
        return makeErrorExpr(span);
    }

    if (r.path.size() == 2) {
        if (lookupModuleAlias(r.path[0]).has_value()) {
            const size_t errsBefore = diags_.errorCount();
            auto rid = lookupVisibleRecord(r.path[0], r.path[1], r.pathSpans[1]);
            if (rid.has_value()) {
                return checkRecordLitById(*rid, r.fields, span);
            }
            if (diags_.errorCount() == errsBefore) {
                if (auto grec = lookupVisibleGenericRecord(r.path[0], r.path[1], r.pathSpans[1])) {
                    hir::ExprPtr diverging;
                    if (auto instRid =
                            instantiateGenRecForLit(*grec, segArgs(1), r.pathSpans[1], diverging)) {
                        return checkRecordLitById(*instRid, r.fields, span);
                    }
                    if (diverging) return diverging;
                    return makeErrorExpr(span);
                }
            }
            if (diags_.errorCount() == errsBefore) {
                diags_.error("E2068",
                             "module '" + r.path[0] + "' has no record named '" + r.path[1] + "'",
                             r.pathSpans[1]);
            }
            for (const auto &f : r.fields) {
                if (f.value) (void)checkExpr(*f.value, std::nullopt);
            }
            return makeErrorExpr(span);
        }
        auto cid = lookupVisibleChoice(std::nullopt, r.path[0], r.pathSpans[0]);
        if (cid.has_value()) {
            return checkChoiceRecordLit(*cid, r.path[1], r.pathSpans[1], r.fields, span);
        }
        if (auto gch = lookupVisibleGenericChoice(std::nullopt, r.path[0], r.pathSpans[0])) {
            if (auto instCid =
                    instantiateGenChoiceForRecVar(*gch, r.path[1], segArgs(0), r.pathSpans[0])) {
                return checkChoiceRecordLit(*instCid, r.path[1], r.pathSpans[1], r.fields, span);
            }
            return makeErrorExpr(span);
        }
        diags_.error("E2083", "unknown choice or module '" + r.path[0] + "'", r.pathSpans[0]);
        for (const auto &f : r.fields) {
            if (f.value) (void)checkExpr(*f.value, std::nullopt);
        }
        return makeErrorExpr(span);
    }

    if (r.path.size() == 3) {
        if (!lookupModuleAlias(r.path[0]).has_value()) {
            diags_.error("E2083", "unknown module alias '" + r.path[0] + "'", r.pathSpans[0]);
            return makeErrorExpr(span);
        }
        const size_t errsBefore = diags_.errorCount();
        auto cid = lookupVisibleChoice(r.path[0], r.path[1], r.pathSpans[1]);
        if (cid.has_value()) {
            return checkChoiceRecordLit(*cid, r.path[2], r.pathSpans[2], r.fields, span);
        }
        if (diags_.errorCount() == errsBefore) {
            if (auto gch = lookupVisibleGenericChoice(r.path[0], r.path[1], r.pathSpans[1])) {
                if (auto instCid =
                        instantiateGenChoiceForRecVar(*gch, r.path[2], segArgs(1), r.pathSpans[1])) {
                    return checkChoiceRecordLit(*instCid, r.path[2], r.pathSpans[2], r.fields, span);
                }
                return makeErrorExpr(span);
            }
        }
        if (diags_.errorCount() == errsBefore) {
            diags_.error("E2083",
                         "module '" + r.path[0] + "' has no choice named '" + r.path[1] + "'",
                         r.pathSpans[1]);
        }
        return makeErrorExpr(span);
    }

    diags_.error("E2068", "invalid qualified literal path", span);
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkRecordLitById(RecordId rid,
                                                  const std::vector<ast::RecordFieldInit> &fields,
                                                  Span span) {
    const RecordDef recCopy = program_.types.getRecord(rid);
    if (recCopy.isOpaque) {
        diags_.error("E2097", "cannot instantiate opaque extern record '" + recCopy.name + "'",
                     span, {DiagnosticNote{"opaque record declared here", recCopy.span}});
        for (const auto &init : fields) {
            if (init.value) (void)checkExpr(*init.value, std::nullopt);
        }
        return makeErrorExpr(span);
    }
    std::vector<bool> initialized(recCopy.fields.size(), false);
    std::vector<std::string> allFieldNames;
    allFieldNames.reserve(recCopy.fields.size());
    for (const auto &fd : recCopy.fields) allFieldNames.push_back(fd.name);

    hir::RecordLitExpr hirLit;
    hirLit.recordId = rid;
    bool hadError = false;
    bool anyDiverges = false;

    for (const auto &init : fields) {
        std::optional<uint32_t> fieldIdx;
        for (uint32_t i = 0; i < recCopy.fields.size(); ++i) {
            if (recCopy.fields[i].name == init.name) {
                fieldIdx = i;
                break;
            }
        }
        if (!fieldIdx.has_value()) {
            std::vector<std::string> helps;
            if (auto closest = findClosestMatch(init.name, allFieldNames)) {
                helps.push_back("did you mean field '" + *closest + "'?");
            }
            diags_.error("E2068",
                         "record '" + recCopy.name + "' has no field named '" + init.name + "'",
                         init.nameSpan, {}, std::move(helps));
            (void)checkExpr(*init.value, std::nullopt);
            hadError = true;
            continue;
        }
        if (initialized[*fieldIdx]) {
            diags_.error("E2067",
                         "duplicate initializer for field '" + init.name + "' in record '" +
                             recCopy.name + "'",
                         init.nameSpan);
            (void)checkExpr(*init.value, recCopy.fields[*fieldIdx].type);
            hadError = true;
            continue;
        }
        initialized[*fieldIdx] = true;

        const TypeId expectedFieldTy = recCopy.fields[*fieldIdx].type;
        auto val = checkExpr(*init.value, expectedFieldTy);
        if (program_.types.isError(val->type)) {
            hadError = true;
        } else if (program_.types.isNever(val->type)) {
            anyDiverges = true;
        } else if (!program_.types.isError(expectedFieldTy) && val->type != expectedFieldTy) {
            if (canImplicitlyCoerce(val->type, expectedFieldTy)) {
                val = coerceExpr(std::move(val), expectedFieldTy);
            } else {
                diags_.error("E2020",
                             "mismatched type for field '" + init.name + "' of '" + recCopy.name +
                                 "': expected '" + program_.types.format(expectedFieldTy) +
                                 "', found '" + program_.types.format(val->type) + "'",
                             val->span, {}, mismatchHelp(expectedFieldTy, val->type));
                hadError = true;
            }
        }
        hirLit.fieldInits.emplace_back(*fieldIdx, std::move(val));
    }

    if (recCopy.isUnion) {
        if (fields.size() != 1) {
            diags_.error("E2066",
                         "union literal for '" + recCopy.name +
                             "' must initialize exactly one field, found " +
                             std::to_string(fields.size()),
                         span);
            hadError = true;
        }
    } else if (!recCopy.hasExplicitCLayout) {
        for (size_t i = 0; i < recCopy.fields.size(); ++i) {
            if (!initialized[i]) {
                diags_.error("E2066",
                             "missing field '" + recCopy.fields[i].name + "' in initializer for '" +
                                 recCopy.name + "'",
                             span, {DiagnosticNote{"field declared here", recCopy.fields[i].span}});
                hadError = true;
            }
        }
    }

    if (hadError) return makeErrorExpr(span);

    const TypeId resultTy = anyDiverges ? TypeRegistry::kNever : recCopy.typeId;
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirLit), resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkChoiceUnitLit(ChoiceId cid, const std::string &variantName,
                                                  Span variantSpan, Span fullSpan) {
    const ChoiceDef chCopy = program_.types.getChoice(cid);
    std::optional<uint32_t> varIdx;
    std::vector<std::string> varNames;
    for (uint32_t i = 0; i < chCopy.variants.size(); ++i) {
        if (chCopy.variants[i].name == variantName) {
            varIdx = i;
            break;
        }
        varNames.push_back(chCopy.variants[i].name);
    }
    if (!varIdx.has_value()) {
        std::vector<std::string> helps;
        if (auto closest = findClosestMatch(variantName, varNames)) {
            helps.push_back("did you mean '" + chCopy.name + "::" + *closest + "'?");
        }
        diags_.error("E2083",
                     "choice '" + chCopy.name + "' has no variant named '" + variantName + "'",
                     variantSpan, {DiagnosticNote{"choice declared here", chCopy.span}},
                     std::move(helps));
        return makeErrorExpr(fullSpan);
    }
    const ChoiceVariantInfo &vInfo = chCopy.variants[*varIdx];
    if (vInfo.kind != VariantKind::Unit) {
        std::string form = chCopy.name + "::" + vInfo.name +
                           (vInfo.kind == VariantKind::Tuple ? "(<value>)" : " { ... }");
        diags_.error("E2084",
                     "mismatched construction form for variant '" + chCopy.name + "::" +
                         vInfo.name + "'",
                     fullSpan, {DiagnosticNote{"variant declared here", vInfo.span}},
                     {"construct this variant as '" + form + "'"});
        return makeErrorExpr(fullSpan);
    }
    hir::ChoiceLitExpr hirLit;
    hirLit.choiceId = cid;
    hirLit.variantIndex = *varIdx;
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirLit), chCopy.typeId, fullSpan});
}

hir::ExprPtr SemanticAnalyzer::checkChoiceTupleLit(ChoiceId cid, const std::string &variantName,
                                                   Span variantSpan,
                                                   const std::vector<const ast::Expr *> &args,
                                                   Span fullSpan) {
    const ChoiceDef chCopy = program_.types.getChoice(cid);
    std::optional<uint32_t> varIdx;
    for (uint32_t i = 0; i < chCopy.variants.size(); ++i) {
        if (chCopy.variants[i].name == variantName) {
            varIdx = i;
            break;
        }
    }
    if (!varIdx.has_value()) {
        diags_.error("E2083",
                     "choice '" + chCopy.name + "' has no variant named '" + variantName + "'",
                     variantSpan);
        return makeErrorExpr(fullSpan);
    }
    const ChoiceVariantInfo &vInfo = chCopy.variants[*varIdx];
    if (vInfo.kind != VariantKind::Tuple) {
        std::string form = chCopy.name + "::" + vInfo.name +
                           (vInfo.kind == VariantKind::Record ? " { ... }" : "");
        diags_.error("E2084",
                     "mismatched construction form for variant '" + chCopy.name + "::" +
                         vInfo.name + "'",
                     fullSpan, {DiagnosticNote{"variant declared here", vInfo.span}},
                     {"construct this variant as '" + form + "'"});
        return makeErrorExpr(fullSpan);
    }
    if (args.size() != 1) {
        diags_.error("E2084",
                     "tuple variant '" + chCopy.name + "::" + vInfo.name +
                         "' expects exactly 1 payload argument, found " +
                         std::to_string(args.size()),
                     fullSpan);
        return makeErrorExpr(fullSpan);
    }
    auto val = checkExpr(*args[0], vInfo.tuplePayloadType);
    if (program_.types.isError(val->type)) return makeErrorExpr(fullSpan);
    const bool diverges = program_.types.isNever(val->type);
    if (!diverges && !program_.types.isError(vInfo.tuplePayloadType) &&
        val->type != vInfo.tuplePayloadType) {
        if (canImplicitlyCoerce(val->type, vInfo.tuplePayloadType)) {
            val = coerceExpr(std::move(val), vInfo.tuplePayloadType);
        } else {
            diags_.error("E2020",
                         "mismatched payload type for '" + chCopy.name + "::" + vInfo.name +
                             "': expected '" + program_.types.format(vInfo.tuplePayloadType) +
                             "', found '" + program_.types.format(val->type) + "'",
                         val->span, {}, mismatchHelp(vInfo.tuplePayloadType, val->type));
            return makeErrorExpr(fullSpan);
        }
    }
    hir::ChoiceLitExpr hirLit;
    hirLit.choiceId = cid;
    hirLit.variantIndex = *varIdx;
    hirLit.tuplePayload = std::move(val);
    const TypeId resultTy = diverges ? TypeRegistry::kNever : chCopy.typeId;
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirLit), resultTy, fullSpan});
}

hir::ExprPtr SemanticAnalyzer::checkChoiceRecordLit(ChoiceId cid, const std::string &variantName,
                                                    Span variantSpan,
                                                    const std::vector<ast::RecordFieldInit> &fields,
                                                    Span fullSpan) {
    const ChoiceDef chCopy = program_.types.getChoice(cid);
    std::optional<uint32_t> varIdx;
    std::vector<std::string> varNames;
    for (uint32_t i = 0; i < chCopy.variants.size(); ++i) {
        if (chCopy.variants[i].name == variantName) {
            varIdx = i;
            break;
        }
        varNames.push_back(chCopy.variants[i].name);
    }
    if (!varIdx.has_value()) {
        std::vector<std::string> helps;
        if (auto closest = findClosestMatch(variantName, varNames)) {
            helps.push_back("did you mean '" + chCopy.name + "::" + *closest + "'?");
        }
        diags_.error("E2083",
                     "choice '" + chCopy.name + "' has no variant named '" + variantName + "'",
                     variantSpan, {DiagnosticNote{"choice declared here", chCopy.span}},
                     std::move(helps));
        return makeErrorExpr(fullSpan);
    }

    const ChoiceVariantInfo &vInfo = chCopy.variants[*varIdx];
    if (vInfo.kind != VariantKind::Record) {
        std::string form = chCopy.name + "::" + vInfo.name +
                           (vInfo.kind == VariantKind::Tuple ? "(<value>)" : "");
        diags_.error("E2084",
                     "mismatched construction form for variant '" + chCopy.name + "::" +
                         vInfo.name + "'",
                     fullSpan, {DiagnosticNote{"variant declared here", vInfo.span}},
                     {"construct this variant as '" + form + "'"});
        return makeErrorExpr(fullSpan);
    }

    hir::ChoiceLitExpr hirLit;
    hirLit.choiceId = cid;
    hirLit.variantIndex = *varIdx;
    bool hadError = false;
    bool anyDiverges = false;

    std::vector<bool> initialized(vInfo.fields.size(), false);
    std::vector<std::string> allFieldNames;
    for (const auto &fd : vInfo.fields) allFieldNames.push_back(fd.name);

    for (const auto &init : fields) {
        std::optional<uint32_t> fIdx;
        for (uint32_t i = 0; i < vInfo.fields.size(); ++i) {
            if (vInfo.fields[i].name == init.name) {
                fIdx = i;
                break;
            }
        }
        if (!fIdx.has_value()) {
            std::vector<std::string> helps;
            if (auto closest = findClosestMatch(init.name, allFieldNames)) {
                helps.push_back("did you mean field '" + *closest + "'?");
            }
            diags_.error("E2068",
                         "variant '" + chCopy.name + "::" + vInfo.name +
                             "' has no field named '" + init.name + "'",
                         init.nameSpan, {}, std::move(helps));
            (void)checkExpr(*init.value, std::nullopt);
            hadError = true;
            continue;
        }
        if (initialized[*fIdx]) {
            diags_.error("E2067", "duplicate initializer for field '" + init.name + "'",
                         init.nameSpan);
            (void)checkExpr(*init.value, vInfo.fields[*fIdx].type);
            hadError = true;
            continue;
        }
        initialized[*fIdx] = true;

        const TypeId expTy = vInfo.fields[*fIdx].type;
        auto val = checkExpr(*init.value, expTy);
        if (program_.types.isError(val->type)) {
            hadError = true;
        } else if (program_.types.isNever(val->type)) {
            anyDiverges = true;
        } else if (!program_.types.isError(expTy) && val->type != expTy) {
            diags_.error("E2020",
                         "mismatched type for field '" + init.name + "': expected '" +
                             program_.types.format(expTy) + "', found '" +
                             program_.types.format(val->type) + "'",
                         val->span, {}, mismatchHelp(expTy, val->type));
            hadError = true;
        }
        hirLit.fieldInits.emplace_back(*fIdx, std::move(val));
    }

    for (size_t i = 0; i < vInfo.fields.size(); ++i) {
        if (!initialized[i]) {
            diags_.error("E2066",
                         "missing field '" + vInfo.fields[i].name + "' in variant '" +
                             chCopy.name + "::" + vInfo.name + "'",
                         fullSpan, {DiagnosticNote{"field declared here", vInfo.fields[i].span}});
            hadError = true;
        }
    }

    if (hadError) return makeErrorExpr(fullSpan);

    const TypeId resultTy = anyDiverges ? TypeRegistry::kNever : chCopy.typeId;
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirLit), resultTy, fullSpan});
}

hir::ExprPtr SemanticAnalyzer::checkPathExpr(const ast::PathExpr &p, Span span,
                                             std::optional<TypeId> expected) {
    const std::vector<ast::TypeExprPtr> kEmptyArgs;
    auto segArgs = [&](size_t idx) -> const std::vector<ast::TypeExprPtr> & {
        return (idx < p.segmentTypeArgs.size()) ? p.segmentTypeArgs[idx] : kEmptyArgs;
    };

    auto instantiateGenFnAsRef = [&](const GenericFnTemplate &tpl,
                                     const std::vector<ast::TypeExprPtr> &explicitArgs,
                                     Span nameSpan) -> hir::ExprPtr {
        const ast::FnDecl &decl = *tpl.decl;
        const size_t nParams = decl.typeParams.size();
        std::vector<TypeId> concreteArgs;
        if (!explicitArgs.empty()) {
            if (explicitArgs.size() != nParams) {
                diags_.error("E2101",
                             "generic function '" + decl.name + "' expects " +
                                 std::to_string(nParams) + " type argument(s), found " +
                                 std::to_string(explicitArgs.size()),
                             nameSpan);
                return makeErrorExpr(span);
            }
            for (const auto &ta : explicitArgs) {
                const TypeId t = ta ? resolveType(*ta) : TypeRegistry::kError;
                if (program_.types.isError(t)) return makeErrorExpr(span);
                concreteArgs.push_back(t);
            }
        } else if (expected.has_value() && program_.types.isFnPtr(*expected)) {
            const auto &fi = program_.types.get(*expected).fnPtrInfo;
            std::vector<std::optional<TypeId>> inf(nParams, std::nullopt);
            if (fi.params.size() == decl.params.size()) {
                for (size_t i = 0; i < decl.params.size(); ++i) {
                    if (decl.params[i].type) {
                        (void)unifyTypePattern(*decl.params[i].type, fi.params[i], decl.typeParams,
                                               tpl.modId, inf, {});
                    }
                }
            }
            if (decl.returnType) {
                (void)unifyTypePattern(*decl.returnType, fi.returnType, decl.typeParams, tpl.modId,
                                       inf, {});
            }
            for (size_t i = 0; i < nParams; ++i) {
                if (!inf[i].has_value()) {
                    diags_.error("E2102",
                                 "cannot infer type parameter '" + decl.typeParams[i].name +
                                     "' for '" + decl.name + "'",
                                 nameSpan);
                    return makeErrorExpr(span);
                }
                concreteArgs.push_back(*inf[i]);
            }
        } else {
            diags_.error("E2102",
                         "cannot reference generic function '" + decl.name +
                             "' without type arguments",
                         nameSpan, {},
                         {"specify explicit type arguments, e.g. '" + decl.name + "::<i64>'"});
            return makeErrorExpr(span);
        }
        std::unordered_map<std::string, TypeId> binds;
        for (size_t i = 0; i < nParams; ++i) binds[decl.typeParams[i].name] = concreteArgs[i];
        const hir::FnId instId =
            instantiateFn(tpl.modId, decl, binds, concreteArgs, TypeRegistry::kError, nameSpan);
        if (instId == hir::kInvalidFnId) return makeErrorExpr(span);
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::FnRef{instId}, fnIdToFnPtrType(instId), span});
    };

    auto resolveGenChoiceForUnitPath = [&](const GenericChoiceTemplate &tpl,
                                           const std::vector<ast::TypeExprPtr> &explicitArgs,
                                           Span nameSpan) -> std::optional<ChoiceId> {
        const ast::ChoiceDecl &decl = *tpl.decl;
        const size_t nParams = decl.typeParams.size();
        std::vector<TypeId> concreteArgs;
        if (!explicitArgs.empty()) {
            if (explicitArgs.size() != nParams) {
                diags_.error("E2101",
                             "generic choice '" + decl.name + "' expects " +
                                 std::to_string(nParams) + " type argument(s), found " +
                                 std::to_string(explicitArgs.size()),
                             nameSpan);
                return std::nullopt;
            }
            for (const auto &ta : explicitArgs) {
                const TypeId t = ta ? resolveType(*ta) : TypeRegistry::kError;
                if (program_.types.isError(t)) return std::nullopt;
                concreteArgs.push_back(t);
            }
        } else if (expected.has_value() && program_.types.isChoice(*expected)) {
            const ChoiceDef &cd = program_.types.getChoice(program_.types.get(*expected).choiceId);
            if (cd.isGenericInstantiation && cd.genericOriginMod == tpl.modId &&
                cd.genericOriginName == decl.name && cd.genericTypeArgs.size() == nParams) {
                concreteArgs = cd.genericTypeArgs;
            }
        }
        if (concreteArgs.size() != nParams) {
            diags_.error("E2102",
                         "cannot infer generic type arguments for choice '" + decl.name + "'",
                         nameSpan, {},
                         {"specify explicit type arguments, e.g. '" + decl.name +
                          "::<i64>::Variant' or add a type annotation"});
            return std::nullopt;
        }
        const ChoiceId cid = instantiateChoice(tpl, concreteArgs, nameSpan);
        return (cid == kInvalidChoiceId) ? std::nullopt : std::optional<ChoiceId>(cid);
    };

    auto lookupTypeMethodAsFnRef = [&](TypeId ownerTy, const std::string &mName,
                                       const std::vector<ast::TypeExprPtr> &mTypeArgs, Span mSpan)
        -> std::optional<hir::ExprPtr> {
        auto tIt = typeMethods_.find(ownerTy);
        if (tIt != typeMethods_.end()) {
            if (auto mIt = tIt->second.find(mName); mIt != tIt->second.end()) {
                const MethodInfo mInfo = mIt->second;
                if (!mInfo.isPub && mInfo.ownerModule != currentModId_) {
                    diags_.error("E2093",
                                 "method '" + mName + "' on '" + program_.types.format(ownerTy) +
                                     "' is private",
                                 mSpan, {DiagnosticNote{"method declared here", mInfo.span}});
                    return makeErrorExpr(span);
                }
                const TypeId fnTy = fnIdToFnPtrType(mInfo.fnId);
                return std::make_unique<hir::Expr>(hir::Expr{hir::FnRef{mInfo.fnId}, fnTy, span});
            }
        }
        auto gtIt = typeGenericMethods_.find(ownerTy);
        if (gtIt != typeGenericMethods_.end()) {
            if (auto gmIt = gtIt->second.find(mName); gmIt != gtIt->second.end()) {
                const GenericMethodTemplate &gm = gmIt->second;
                if (!gm.isPub && gm.ownerModId != currentModId_) {
                    diags_.error("E2093",
                                 "method '" + mName + "' on '" + program_.types.format(ownerTy) +
                                     "' is private",
                                 mSpan, {DiagnosticNote{"method declared here", gm.decl->span}});
                    return makeErrorExpr(span);
                }
                if (mTypeArgs.size() != gm.decl->typeParams.size()) {
                    diags_.error("E2101",
                                 "generic method '" + mName + "' expects " +
                                     std::to_string(gm.decl->typeParams.size()) +
                                     " type argument(s)",
                                 mSpan);
                    return makeErrorExpr(span);
                }
                std::vector<TypeId> fnArgs;
                auto binds = gm.ownerBindings;
                for (size_t i = 0; i < mTypeArgs.size(); ++i) {
                    const TypeId t = mTypeArgs[i] ? resolveType(*mTypeArgs[i]) : TypeRegistry::kError;
                    if (program_.types.isError(t)) return makeErrorExpr(span);
                    fnArgs.push_back(t);
                    binds[gm.decl->typeParams[i].name] = t;
                }
                const hir::FnId instId =
                    instantiateFn(gm.ownerModId, *gm.decl, binds, fnArgs, ownerTy, mSpan);
                if (instId == hir::kInvalidFnId) return makeErrorExpr(span);
                return std::make_unique<hir::Expr>(
                    hir::Expr{hir::FnRef{instId}, fnIdToFnPtrType(instId), span});
            }
        }
        return std::nullopt;
    };

    if (p.segments.size() == 1) {
        if (auto gfn = lookupVisibleGenericFn(std::nullopt, p.segments[0], p.segmentSpans[0])) {
            return instantiateGenFnAsRef(*gfn, segArgs(0), p.segmentSpans[0]);
        }
        diags_.error("E2101",
                     "'" + p.segments[0] + "' is not a generic function", p.segmentSpans[0]);
        return makeErrorExpr(span);
    }

    if (p.segments.size() == 2) {
        if (lookupModuleAlias(p.segments[0]).has_value()) {
            if (auto ct = resolveConstTarget(p.segments[0], p.segments[1], span)) {
                auto cv = evaluateConstInModule(ct->first, ct->second, span, true);
                if (cv.has_value()) {
                    return constValueToHir(*cv, span);
                }
                return makeErrorExpr(span);
            }
            const size_t errsBefore = diags_.errorCount();
            if (auto gid = lookupVisibleGlobal(p.segments[0], p.segments[1], p.segmentSpans[1])) {
                const TypeId gTy = program_.externGlobals[*gid].type;
                return std::make_unique<hir::Expr>(hir::Expr{hir::GlobalRef{*gid}, gTy, span});
            }
            if (diags_.errorCount() > errsBefore) return makeErrorExpr(span);
            if (auto fnId = lookupVisibleFn(p.segments[0], p.segments[1], p.segmentSpans[1])) {
                const TypeId fnTy = fnIdToFnPtrType(*fnId);
                return std::make_unique<hir::Expr>(hir::Expr{hir::FnRef{*fnId}, fnTy, span});
            }
            if (diags_.errorCount() > errsBefore) return makeErrorExpr(span);
            if (auto gfn = lookupVisibleGenericFn(p.segments[0], p.segments[1], p.segmentSpans[1])) {
                return instantiateGenFnAsRef(*gfn, segArgs(1), p.segmentSpans[1]);
            }
            if (diags_.errorCount() > errsBefore) return makeErrorExpr(span);
            diags_.error("E2015",
                         "module '" + p.segments[0] + "' has no item named '" + p.segments[1] + "'",
                         p.segmentSpans[1]);
            return makeErrorExpr(span);
        }
        if (auto cid = lookupVisibleChoice(std::nullopt, p.segments[0], p.segmentSpans[0], false)) {
            const ChoiceDef &ch = program_.types.getChoice(*cid);
            for (const auto &v : ch.variants) {
                if (v.name == p.segments[1]) {
                    return checkChoiceUnitLit(*cid, p.segments[1], p.segmentSpans[1], span);
                }
            }
            if (auto mRef = lookupTypeMethodAsFnRef(ch.typeId, p.segments[1], segArgs(1),
                                                    p.segmentSpans[1])) {
                return std::move(*mRef);
            }
            return checkChoiceUnitLit(*cid, p.segments[1], p.segmentSpans[1], span);
        }
        if (auto gch = lookupVisibleGenericChoice(std::nullopt, p.segments[0], p.segmentSpans[0], false)) {
            if (auto instCid = resolveGenChoiceForUnitPath(*gch, segArgs(0), p.segmentSpans[0])) {
                const ChoiceDef &ch = program_.types.getChoice(*instCid);
                for (const auto &v : ch.variants) {
                    if (v.name == p.segments[1]) {
                        return checkChoiceUnitLit(*instCid, p.segments[1], p.segmentSpans[1], span);
                    }
                }
                if (auto mRef = lookupTypeMethodAsFnRef(ch.typeId, p.segments[1], segArgs(1),
                                                        p.segmentSpans[1])) {
                    return std::move(*mRef);
                }
                return checkChoiceUnitLit(*instCid, p.segments[1], p.segmentSpans[1], span);
            }
            return makeErrorExpr(span);
        }
        if (auto rid = lookupVisibleRecord(std::nullopt, p.segments[0], p.segmentSpans[0], false)) {
            const TypeId recTy = program_.types.getRecord(*rid).typeId;
            if (auto mRef = lookupTypeMethodAsFnRef(recTy, p.segments[1], segArgs(1),
                                                    p.segmentSpans[1])) {
                return std::move(*mRef);
            }
            diags_.error("E2085",
                         "record '" + p.segments[0] + "' has no method named '" + p.segments[1] +
                             "'",
                         p.segmentSpans[1]);
            return makeErrorExpr(span);
        }
        if (auto grec = lookupVisibleGenericRecord(std::nullopt, p.segments[0], p.segmentSpans[0], false)) {
            const auto &ta = segArgs(0);
            if (ta.size() != grec->decl->typeParams.size()) {
                diags_.error("E2101",
                             "generic record '" + p.segments[0] + "' expects " +
                                 std::to_string(grec->decl->typeParams.size()) +
                                 " type argument(s)",
                             p.segmentSpans[0]);
                return makeErrorExpr(span);
            }
            std::vector<TypeId> resolvedArgs;
            for (const auto &a : ta) {
                const TypeId t = a ? resolveType(*a) : TypeRegistry::kError;
                if (program_.types.isError(t)) return makeErrorExpr(span);
                resolvedArgs.push_back(t);
            }
            const RecordId instRid = instantiateRecord(*grec, resolvedArgs, p.segmentSpans[0]);
            if (instRid == kInvalidRecordId) return makeErrorExpr(span);
            const TypeId recTy = program_.types.getRecord(instRid).typeId;
            if (auto mRef = lookupTypeMethodAsFnRef(recTy, p.segments[1], segArgs(1),
                                                    p.segmentSpans[1])) {
                return std::move(*mRef);
            }
            diags_.error("E2085",
                         "record '" + program_.types.format(recTy) + "' has no method named '" +
                             p.segments[1] + "'",
                         p.segmentSpans[1]);
            return makeErrorExpr(span);
        }
        diags_.error("E2083", "unknown module, record, or choice '" + p.segments[0] + "'",
                     p.segmentSpans[0]);
        return makeErrorExpr(span);
    }

    if (p.segments.size() == 3) {
        if (!lookupModuleAlias(p.segments[0]).has_value()) {
            diags_.error("E2083", "unknown module alias '" + p.segments[0] + "'",
                         p.segmentSpans[0]);
            return makeErrorExpr(span);
        }
        const size_t errsBefore = diags_.errorCount();
        if (auto cid = lookupVisibleChoice(p.segments[0], p.segments[1], p.segmentSpans[1])) {
            const ChoiceDef &ch = program_.types.getChoice(*cid);
            for (const auto &v : ch.variants) {
                if (v.name == p.segments[2]) {
                    return checkChoiceUnitLit(*cid, p.segments[2], p.segmentSpans[2], span);
                }
            }
            if (auto mRef = lookupTypeMethodAsFnRef(ch.typeId, p.segments[2], segArgs(2),
                                                    p.segmentSpans[2])) {
                return std::move(*mRef);
            }
            return checkChoiceUnitLit(*cid, p.segments[2], p.segmentSpans[2], span);
        }
        if (diags_.errorCount() > errsBefore) return makeErrorExpr(span);
        if (auto gch = lookupVisibleGenericChoice(p.segments[0], p.segments[1], p.segmentSpans[1])) {
            if (auto instCid = resolveGenChoiceForUnitPath(*gch, segArgs(1), p.segmentSpans[1])) {
                const ChoiceDef &ch = program_.types.getChoice(*instCid);
                for (const auto &v : ch.variants) {
                    if (v.name == p.segments[2]) {
                        return checkChoiceUnitLit(*instCid, p.segments[2], p.segmentSpans[2], span);
                    }
                }
                if (auto mRef = lookupTypeMethodAsFnRef(ch.typeId, p.segments[2], segArgs(2),
                                                        p.segmentSpans[2])) {
                    return std::move(*mRef);
                }
                return checkChoiceUnitLit(*instCid, p.segments[2], p.segmentSpans[2], span);
            }
            return makeErrorExpr(span);
        }
        if (diags_.errorCount() > errsBefore) return makeErrorExpr(span);
        if (auto rid = lookupVisibleRecord(p.segments[0], p.segments[1], p.segmentSpans[1])) {
            const TypeId recTy = program_.types.getRecord(*rid).typeId;
            if (auto mRef = lookupTypeMethodAsFnRef(recTy, p.segments[2], segArgs(2),
                                                    p.segmentSpans[2])) {
                return std::move(*mRef);
            }
            diags_.error("E2085",
                         "record '" + p.segments[1] + "' has no method named '" + p.segments[2] +
                             "'",
                         p.segmentSpans[2]);
            return makeErrorExpr(span);
        }
        if (diags_.errorCount() > errsBefore) return makeErrorExpr(span);
        if (auto grec = lookupVisibleGenericRecord(p.segments[0], p.segments[1], p.segmentSpans[1])) {
            const auto &ta = segArgs(1);
            if (ta.size() != grec->decl->typeParams.size()) {
                diags_.error("E2101",
                             "generic record '" + p.segments[1] + "' expects " +
                                 std::to_string(grec->decl->typeParams.size()) +
                                 " type argument(s)",
                             p.segmentSpans[1]);
                return makeErrorExpr(span);
            }
            std::vector<TypeId> resolvedArgs;
            for (const auto &a : ta) {
                const TypeId t = a ? resolveType(*a) : TypeRegistry::kError;
                if (program_.types.isError(t)) return makeErrorExpr(span);
                resolvedArgs.push_back(t);
            }
            const RecordId instRid = instantiateRecord(*grec, resolvedArgs, p.segmentSpans[1]);
            if (instRid == kInvalidRecordId) return makeErrorExpr(span);
            const TypeId recTy = program_.types.getRecord(instRid).typeId;
            if (auto mRef = lookupTypeMethodAsFnRef(recTy, p.segments[2], segArgs(2),
                                                    p.segmentSpans[2])) {
                return std::move(*mRef);
            }
            diags_.error("E2085",
                         "record '" + program_.types.format(recTy) + "' has no method named '" +
                             p.segments[2] + "'",
                         p.segmentSpans[2]);
            return makeErrorExpr(span);
        }
        if (diags_.errorCount() == errsBefore) {
            diags_.error("E2083",
                         "module '" + p.segments[0] + "' has no record or choice named '" +
                             p.segments[1] + "'",
                         p.segmentSpans[1]);
        }
        return makeErrorExpr(span);
    }

    diags_.error("E2015", "invalid qualified path", span);
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkMethodCall(const ast::MethodCallExpr &mc, Span span,
                                               std::optional<TypeId> expected) {
    // Disambiguate multi-type-arg static calls: `mod.Outcome[i64, i32].Ok(99)`, `Table[str, i64].new()`
    // Only when the generic type arguments sit on the FINAL segment of `pe` (e.g. `mod.Type[T, U]`),
    // NOT on an earlier segment of a value expression like `mod.Option[i64].None.unwrap_or(13)`.
    if (const auto *pe = std::get_if<ast::PathExpr>(&mc.receiver->node)) {
        const bool isStaticGenericTypeHead =
            !pe->segments.empty() && pe->segmentTypeArgs.size() == pe->segments.size() &&
            !pe->segmentTypeArgs.back().empty() &&
            (pe->segments.size() == 1 ||
             (pe->segments.size() == 2 && lookupModuleAlias(pe->segments[0]).has_value()));
        if (isStaticGenericTypeHead) {
            std::vector<std::string> segs = pe->segments;
            std::vector<Span> spans = pe->segmentSpans;
            segs.push_back(mc.method);
            spans.push_back(mc.methodSpan);
            std::vector<const ast::Expr *> argPtrs;
            argPtrs.reserve(mc.args.size());
            for (const auto &a : mc.args) argPtrs.push_back(a.get());
            const std::vector<ast::TypeExprPtr> *lastTA =
                mc.typeArgs.empty() ? nullptr : &mc.typeArgs;
            const auto *namesPtr = mc.argNames.empty() ? nullptr : &mc.argNames;
            const auto *spansPtr = mc.argNameSpans.empty() ? nullptr : &mc.argNameSpans;
            return checkPathCall(segs, spans, pe->segmentTypeArgs, argPtrs, span, expected, lastTA,
                                 namesPtr, spansPtr);
        }
    }
    // Disambiguate modern `List[Text].new()`, `List[Json].new()`, `mod.List[Text].new()`, `Maybe[Text].Some(s)`
    if (const auto *ix = std::get_if<ast::IndexExpr>(&mc.receiver->node)) {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticBracketHead(*ix->base, segs, spans, /*allowGenericFn=*/false)) {
            if (auto ta = tryExprToTypeExpr(*ix->index)) {
                std::vector<std::vector<ast::TypeExprPtr>> pathTA(segs.size());
                pathTA.back().push_back(std::move(ta));
                segs.push_back(mc.method);
                spans.push_back(mc.methodSpan);
                pathTA.emplace_back();
                std::vector<const ast::Expr *> argPtrs;
                argPtrs.reserve(mc.args.size());
                for (const auto &a : mc.args) argPtrs.push_back(a.get());
                const std::vector<ast::TypeExprPtr> *lastTA =
                    mc.typeArgs.empty() ? nullptr : &mc.typeArgs;
                const auto *namesPtr = mc.argNames.empty() ? nullptr : &mc.argNames;
                const auto *spansPtr = mc.argNameSpans.empty() ? nullptr : &mc.argNameSpans;
                return checkPathCall(segs, spans, pathTA, argPtrs, span, expected, lastTA, namesPtr,
                                     spansPtr);
            }
        }
    }
    {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticDotPath(*mc.receiver, mc.method, mc.methodSpan, segs, spans)) {
            std::vector<const ast::Expr *> argPtrs;
            argPtrs.reserve(mc.args.size());
            for (const auto &a : mc.args) argPtrs.push_back(a.get());
            std::vector<std::vector<ast::TypeExprPtr>> emptyTypeArgs(segs.size());
            const std::vector<ast::TypeExprPtr> *lastTA =
                mc.typeArgs.empty() ? nullptr : &mc.typeArgs;
            const auto *namesPtr = mc.argNames.empty() ? nullptr : &mc.argNames;
            const auto *spansPtr = mc.argNameSpans.empty() ? nullptr : &mc.argNameSpans;
            return checkPathCall(segs, spans, emptyTypeArgs, argPtrs, span, expected, lastTA,
                                 namesPtr, spansPtr);
        }
    }
    auto rec = checkPlaceExpr(*mc.receiver);
    const auto &tr = program_.types;
    if (tr.isError(rec->type)) {
        for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
        return makeErrorExpr(span);
    }
    if (tr.isNever(rec->type)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(rec)}, span});
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }
    if (tr.isZone(rec->type)) {
        const auto *lr = std::get_if<hir::LocalRef>(&rec->node);
        if (!lr || lr->local >= curFn().locals.size() ||
            curFn().locals[lr->local].boundZoneId == hir::kInvalidZoneId) {
            diags_.error("E4006", "invalid lexical zone receiver", rec->span);
            return makeErrorExpr(span);
        }
        std::vector<const ast::Expr *> argPtrs;
        argPtrs.reserve(mc.args.size());
        for (const auto &a : mc.args) argPtrs.push_back(a.get());
        return checkZoneMethodCall(lr->local, curFn().locals[lr->local].boundZoneId, mc.method,
                                   mc.methodSpan, mc.typeArgs, argPtrs, span, expected);
    }

    const bool recIsPtr = tr.isPointer(rec->type);
    const bool recPtrMut = recIsPtr && tr.get(rec->type).ptrInfo.isMutable;
    const TypeId baseTy = recIsPtr ? tr.get(rec->type).ptrInfo.pointee : rec->type;

    auto buildSelfArg = [&](ast::SelfKind selfKind) -> hir::ExprPtr {
        const Span recSpan = rec->span;
        if (selfKind == ast::SelfKind::Value || selfKind == ast::SelfKind::MutValue) {
            if (recIsPtr) {
                auto deref = std::make_unique<hir::Expr>(
                    hir::Expr{hir::DerefExpr{std::move(rec)}, baseTy, recSpan});
                consumePlaceAsValue(*deref, recSpan);
                return deref;
            }
            consumePlaceAsValue(*rec, recSpan);
            return std::move(rec);
        }
        if (selfKind == ast::SelfKind::Ref) {
            const TypeId refTy = program_.types.getPointer(baseTy, false);
            if (recIsPtr) {
                if (recPtrMut) {
                    return std::make_unique<hir::Expr>(
                        hir::Expr{hir::CastExpr{std::move(rec), refTy}, refTy, recSpan});
                }
                return std::move(rec);
            }
            return std::make_unique<hir::Expr>(
                hir::Expr{hir::AddrOfExpr{std::move(rec), true}, refTy, recSpan});
        }
        // MutRef (`&mut self`)
        const TypeId mutRefTy = program_.types.getPointer(baseTy, true);
        if (recIsPtr) {
            if (!recPtrMut) {
                diags_.error("E2022",
                             "cannot call mutable method '" + mc.method +
                                 "' through read-only pointer '" + tr.format(rec->type) + "'",
                             mc.methodSpan, {},
                             {"use a mutable pointer '*mut " + tr.format(baseTy) + "'"});
                return nullptr;
            }
            return std::move(rec);
        }
        if (!isAddressablePlace(*rec)) {
            diags_.error("E2021",
                         "cannot call mutable method '" + mc.method + "' on temporary value",
                         recSpan, {}, {"bind the value to a 'var' variable first"});
            return nullptr;
        }
        if (!isMutablePlace(*rec)) {
            diagnoseImmutablePlace(*rec, recSpan, "call mutable method on");
            return nullptr;
        }
        markPlaceMutated(*rec);
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::AddrOfExpr{std::move(rec), false}, mutRefTy, recSpan});
    };

    // 1. Generic method on `baseTy` (e.g., `opt.map::<f64>(f)` or `opt.map(f)`).
    if (auto gtIt = typeGenericMethods_.find(baseTy); gtIt != typeGenericMethods_.end()) {
        if (auto gmIt = gtIt->second.find(mc.method); gmIt != gtIt->second.end()) {
            const GenericMethodTemplate gm = gmIt->second;
            if (!gm.isPub && gm.ownerModId != currentModId_) {
                diags_.error("E2093",
                             "method '" + mc.method + "' on '" + tr.format(baseTy) + "' is private",
                             mc.methodSpan, {DiagnosticNote{"method declared here", gm.decl->span}},
                             {"mark the method 'pub fn' inside 'on " + tr.format(baseTy) + "'"});
                for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
                return makeErrorExpr(span);
            }
            if (gm.decl->selfKind == ast::SelfKind::None) {
                diags_.error("E2085",
                             "'" + tr.format(baseTy) + "::" + mc.method +
                                 "' has no 'self' receiver and cannot be called with '.'",
                             mc.methodSpan, {DiagnosticNote{"declared here", gm.decl->span}},
                             {"call it as '" + tr.format(baseTy) + "::" + mc.method + "(...)'"});
                for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
                return makeErrorExpr(span);
            }
            hir::ExprPtr selfArg = buildSelfArg(gm.decl->selfKind);
            if (!selfArg) {
                for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
                return makeErrorExpr(span);
            }
            std::vector<const ast::Expr *> argPtrs;
            argPtrs.reserve(mc.args.size());
            for (const auto &a : mc.args) argPtrs.push_back(a.get());
            const auto *nPtr = mc.argNames.empty() ? nullptr : &mc.argNames;
            const auto *nsPtr = mc.argNameSpans.empty() ? nullptr : &mc.argNameSpans;
            return checkGenericFnCall(gm.ownerModId, *gm.decl, gm.ownerBindings, baseTy,
                                      std::move(selfArg), mc.typeArgs, argPtrs, expected,
                                      mc.methodSpan, span, nPtr, nsPtr);
        }
    }

    std::optional<MethodInfo> resolvedMethod;
    auto tIt = typeMethods_.find(baseTy);
    if (tIt != typeMethods_.end()) {
        if (auto mIt = tIt->second.find(mc.method); mIt != tIt->second.end()) {
            resolvedMethod = mIt->second;
        }
    }

    // 1b. Built-in typed pointer arithmetic: `ptr.add(n)`, `ptr.sub(n)`, `ptr.offset(n)`.
    // Checked after inherent pointee methods (so `c: *mut Counter; c.add(n)` still calls
    // `Counter::add`), and before trait methods (so `p: *mut Text; p.add(n)` offsets the pointer
    // instead of colliding with `Text`'s `Add::add`). Generic containers can also use the
    // collision-free `ptr_offset(ptr, n)` intrinsic.
    if (!resolvedMethod.has_value() && recIsPtr && mc.typeArgs.empty() &&
        (mc.method == "add" || mc.method == "sub" || mc.method == "offset")) {
        if (mc.args.size() != 1) {
            diags_.error("E2025",
                         "pointer method '" + mc.method + "' expects 1 argument, found " +
                             std::to_string(mc.args.size()),
                         span);
            for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        if (!checkNotOpaqueByValue(baseTy, mc.methodSpan, "pointer arithmetic")) {
            (void)checkExpr(*mc.args[0], TypeRegistry::kI64);
            return makeErrorExpr(span);
        }
        auto offExpr = checkExpr(*mc.args[0], TypeRegistry::kI64);
        if (tr.isError(offExpr->type)) return makeErrorExpr(span);
        if (tr.isNever(offExpr->type)) {
            hir::BlockExpr blk;
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(rec)}, span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(offExpr)}, span});
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, span});
        }
        if (offExpr->type != TypeRegistry::kI64 && offExpr->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "pointer '" + mc.method + "' offset must have type 'i64' or 'u64', "
                                                   "found '" +
                             tr.format(offExpr->type) + "'",
                         offExpr->span, {}, {"convert offset with 'as i64'"});
            return makeErrorExpr(span);
        }
        if (offExpr->type == TypeRegistry::kU64) {
            const Span os = offExpr->span;
            offExpr = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(offExpr), TypeRegistry::kI64},
                          TypeRegistry::kI64, os});
        }
        if (mc.method == "sub") {
            const Span os = offExpr->span;
            offExpr = std::make_unique<hir::Expr>(
                hir::Expr{hir::UnaryExpr{ast::UnaryOp::Neg, std::move(offExpr)},
                          TypeRegistry::kI64, os});
        }
        const TypeId ptrResTy = rec->type;
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::PtrOffsetExpr{std::move(rec), std::move(offExpr), baseTy},
            ptrResTy,
            span,
        });
    }

    // 2. If no inherent method matched, check trait implementations for `baseTy`.
    if (!resolvedMethod.has_value()) {
        ensureAllGenericTraitImplsFor(baseTy);
        std::vector<std::pair<TraitId, MethodInfo>> traitMatches;
        std::vector<std::pair<TraitId, GenericMethodTemplate>> traitGenMatches;
        if (auto tiIt = typeImplementedTraits_.find(baseTy);
            tiIt != typeImplementedTraits_.end()) {
            const auto traitIds = tiIt->second;
            for (TraitId tid : traitIds) {
                auto implIt = traitImpls_.find(makeTraitImplKey(baseTy, tid));
                if (implIt == traitImpls_.end()) continue;
                if (auto mIt = implIt->second.methods.find(mc.method);
                    mIt != implIt->second.methods.end()) {
                    traitMatches.emplace_back(tid, mIt->second);
                } else if (auto gmIt = implIt->second.genericMethods.find(mc.method);
                           gmIt != implIt->second.genericMethods.end()) {
                    traitGenMatches.emplace_back(tid, gmIt->second);
                }
            }
        }
        const size_t totalTraitMatches = traitMatches.size() + traitGenMatches.size();
        if (totalTraitMatches > 1) {
            std::string tList;
            for (const auto &[tid, _] : traitMatches) {
                if (!tList.empty()) tList += ", ";
                tList += "'" + traits_[tid].name + "'";
            }
            for (const auto &[tid, _] : traitGenMatches) {
                if (!tList.empty()) tList += ", ";
                tList += "'" + traits_[tid].name + "'";
            }
            const std::string firstName = !traitMatches.empty()
                                              ? traits_[traitMatches[0].first].name
                                              : traits_[traitGenMatches[0].first].name;
            diags_.error("E2127",
                         "ambiguous method call '" + mc.method + "' on type '" +
                             tr.format(baseTy) + "': implemented by multiple traits (" + tList +
                             ")",
                         mc.methodSpan, {},
                         {"disambiguate with '" + firstName + "::" + mc.method + "(...)'"});
            for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        if (traitGenMatches.size() == 1) {
            const GenericMethodTemplate gm = traitGenMatches[0].second;
            if (gm.decl->selfKind == ast::SelfKind::None) {
                diags_.error("E2085",
                             "'" + tr.format(baseTy) + "::" + mc.method +
                                 "' has no 'self' receiver and cannot be called with '.'",
                             mc.methodSpan, {DiagnosticNote{"declared here", gm.decl->span}});
                for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
                return makeErrorExpr(span);
            }
            hir::ExprPtr selfArg = buildSelfArg(gm.decl->selfKind);
            if (!selfArg) {
                for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
                return makeErrorExpr(span);
            }
            std::vector<const ast::Expr *> argPtrs;
            argPtrs.reserve(mc.args.size());
            for (const auto &a : mc.args) argPtrs.push_back(a.get());
            const auto *nPtr = mc.argNames.empty() ? nullptr : &mc.argNames;
            const auto *nsPtr = mc.argNameSpans.empty() ? nullptr : &mc.argNameSpans;
            return checkGenericFnCall(gm.ownerModId, *gm.decl, gm.ownerBindings, baseTy,
                                      std::move(selfArg), mc.typeArgs, argPtrs, expected,
                                      mc.methodSpan, span, nPtr, nsPtr);
        }
        if (traitMatches.size() == 1) {
            if (traitMatches[0].first == dropTraitId_ && mc.method == "drop") {
                diags_.error("E2132",
                             "explicit call to 'Drop::drop' is not allowed", mc.methodSpan, {},
                             {"values implementing 'Drop' are dropped automatically when leaving scope"});
                for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
                return makeErrorExpr(span);
            }
            resolvedMethod = traitMatches[0].second;
        }
    }

    if (!resolvedMethod.has_value()) {
        // Fallback: if `baseTy` is a record with a function-pointer field named `mc.method`,
        // invoke that field indirectly (C-style vtable/ops struct ergonomics).
        if (mc.typeArgs.empty() && tr.isRecord(baseTy)) {
            const RecordId rid = tr.get(baseTy).recordId;
            const RecordDef &recDef = tr.getRecord(rid);
            for (uint32_t fi = 0; fi < recDef.fields.size(); ++fi) {
                if (recDef.fields[fi].name == mc.method && tr.isFnPtr(recDef.fields[fi].type)) {
                    const Span recSpan = rec->span;
                    auto fieldExpr = std::make_unique<hir::Expr>(hir::Expr{
                        hir::FieldAccessExpr{std::move(rec), rid, fi, recIsPtr},
                        recDef.fields[fi].type,
                        Span::merge(recSpan, mc.methodSpan),
                    });
                    std::vector<const ast::Expr *> argPtrs;
                    argPtrs.reserve(mc.args.size());
                    for (const auto &a : mc.args) argPtrs.push_back(a.get());
                    return checkIndirectCall(std::move(fieldExpr), argPtrs, span);
                }
            }
        }
        std::vector<std::string> helps;
        std::vector<std::string> mNames;
        if (tIt != typeMethods_.end()) {
            for (const auto &[k, _] : tIt->second) mNames.push_back(k);
        }
        if (auto gtIt2 = typeGenericMethods_.find(baseTy); gtIt2 != typeGenericMethods_.end()) {
            for (const auto &[k, _] : gtIt2->second) mNames.push_back(k);
        }
        if (auto tiIt = typeImplementedTraits_.find(baseTy);
            tiIt != typeImplementedTraits_.end()) {
            for (TraitId tid : tiIt->second) {
                if (auto implIt = traitImpls_.find(makeTraitImplKey(baseTy, tid));
                    implIt != traitImpls_.end()) {
                    for (const auto &[k, _] : implIt->second.methods) mNames.push_back(k);
                    for (const auto &[k, _] : implIt->second.genericMethods) mNames.push_back(k);
                }
            }
        }
        if (!mNames.empty()) {
            if (auto cl = findClosestMatch(mc.method, mNames)) {
                helps.push_back("did you mean method '" + *cl + "'?");
            }
        }
        diags_.error("E2085",
                     "type '" + tr.format(baseTy) + "' has no method named '" + mc.method + "'",
                     mc.methodSpan, {}, std::move(helps));
        for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
        return makeErrorExpr(span);
    }

    const MethodInfo mInfo = *resolvedMethod;
    if (!mc.typeArgs.empty()) {
        diags_.error("E2101",
                     "method '" + mc.method + "' on '" + tr.format(baseTy) +
                         "' is not generic and takes no type arguments",
                     mc.methodSpan);
        for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
        return makeErrorExpr(span);
    }
    if (!mInfo.isPub && mInfo.ownerModule != currentModId_) {
        diags_.error("E2093",
                     "method '" + mc.method + "' on '" + tr.format(baseTy) + "' is private",
                     mc.methodSpan, {DiagnosticNote{"method declared here", mInfo.span}},
                     {"mark the method 'pub fn' inside 'on " + tr.format(baseTy) + "'"});
        return makeErrorExpr(span);
    }
    if (mInfo.selfKind == ast::SelfKind::None) {
        diags_.error("E2085",
                     "'" + tr.format(baseTy) + "::" + mc.method +
                         "' has no 'self' receiver and cannot be called with '.'",
                     mc.methodSpan, {DiagnosticNote{"declared here", mInfo.span}},
                     {"call it as '" + tr.format(baseTy) + "::" + mc.method + "(...)'"});
        return makeErrorExpr(span);
    }

    hir::ExprPtr selfArg = buildSelfArg(mInfo.selfKind);
    if (!selfArg) {
        for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
        return makeErrorExpr(span);
    }

    const std::vector<TypeId> calleeParamTypes = program_.functions[mInfo.fnId].paramTypes;
    const TypeId calleeReturnType = program_.functions[mInfo.fnId].returnType;
    const Span calleeDeclSpan = program_.functions[mInfo.fnId].span;
    const size_t expectedExplicit = calleeParamTypes.size() - 1;

    std::vector<const ast::Expr *> rawArgPtrs;
    rawArgPtrs.reserve(mc.args.size());
    for (const auto &a : mc.args) rawArgPtrs.push_back(a.get());

    std::vector<const ast::Expr *> orderedArgs;
    std::vector<bool> fromDefault;
    bool hadTypeError = false;
    const FnParamMeta *meta = nullptr;
    if (auto mit = fnParamMeta_.find(mInfo.fnId); mit != fnParamMeta_.end()) {
        meta = &mit->second;
    }
    if (meta && meta->astFn) {
        const auto *namesPtr = mc.argNames.empty() ? nullptr : &mc.argNames;
        const auto *spansPtr = mc.argNameSpans.empty() ? nullptr : &mc.argNameSpans;
        if (!resolveCallArgs(mc.method, calleeDeclSpan, span, meta->astFn->params, false, rawArgPtrs,
                             namesPtr, spansPtr, orderedArgs, fromDefault)) {
            for (const auto &a : mc.args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
    } else {
        if (mc.args.size() != expectedExplicit) {
            diags_.error("E2025",
                         "method '" + mc.method + "' expects " + std::to_string(expectedExplicit) +
                             " argument(s), found " + std::to_string(mc.args.size()),
                         span, {DiagnosticNote{"method declared here", calleeDeclSpan}});
            hadTypeError = true;
        }
        orderedArgs = rawArgPtrs;
        fromDefault.assign(rawArgPtrs.size(), false);
    }

    std::vector<hir::ExprPtr> hirArgs;
    hirArgs.reserve(1 + orderedArgs.size());
    hirArgs.push_back(std::move(selfArg));

    bool anyArgDiverges = false;

    for (size_t i = 0; i < orderedArgs.size(); ++i) {
        std::optional<TypeId> expParam;
        if (i + 1 < calleeParamTypes.size()) expParam = calleeParamTypes[i + 1];
        hir::ExprPtr checkedArg;
        if (expParam.has_value() && tr.isZone(*expParam)) {
            checkedArg = checkPlaceExpr(*orderedArgs[i]);
            const auto *lr = std::get_if<hir::LocalRef>(&checkedArg->node);
            if (!tr.isError(checkedArg->type) &&
                (!tr.isZone(checkedArg->type) || !lr || lr->local >= curFn().locals.size() ||
                 curFn().locals[lr->local].boundZoneId == hir::kInvalidZoneId)) {
                diags_.error("E4006", "expected an active lexical zone handle for 'zone' parameter",
                             checkedArg->span);
                hadTypeError = true;
            }
        } else if (fromDefault[i] && meta) {
            checkedArg =
                checkDefaultArgExpr(*orderedArgs[i], expParam, meta->defMod, meta->typeParamBindings);
        } else {
            checkedArg = checkExpr(*orderedArgs[i], expParam);
        }
        if (tr.isError(checkedArg->type)) {
            hadTypeError = true;
        } else if (tr.isNever(checkedArg->type)) {
            anyArgDiverges = true;
        } else if (expParam.has_value() && !tr.isError(*expParam) &&
                   checkedArg->type != *expParam) {
            if (canImplicitlyCoerce(checkedArg->type, *expParam)) {
                checkedArg = coerceExpr(std::move(checkedArg), *expParam);
            } else {
                diags_.error("E2026",
                             "argument " + std::to_string(i + 1) + " of method '" + mc.method +
                                 "': expected '" + tr.format(*expParam) + "', found '" +
                                 tr.format(checkedArg->type) + "'",
                             checkedArg->span, {}, mismatchHelp(*expParam, checkedArg->type));
                hadTypeError = true;
            }
        }
        hirArgs.push_back(std::move(checkedArg));
    }

    if (hadTypeError) return makeErrorExpr(span);
    if (curFn().isConst && !program_.functions[mInfo.fnId].isConst) {
        diags_.error("E2078",
                     "cannot call non-const method '" + mc.method + "' in constant context",
                     mc.methodSpan,
                     {DiagnosticNote{"method declared here", calleeDeclSpan}},
                     {"mark method '" + mc.method + "' as 'const fn'"});
        return makeErrorExpr(span);
    }

    const TypeId resultTy = anyArgDiverges ? TypeRegistry::kNever : calleeReturnType;
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::CallExpr{mInfo.fnId, std::move(hirArgs)}, resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkArrayLit(const ast::ArrayLitExpr &arr, Span span,
                                             std::optional<TypeId> expected) {
    if (arr.elements.empty() || arr.elements.size() > kMaxArrayLength) {
        diags_.error("E2064", "array literal length is out of valid range", span);
        return makeErrorExpr(span);
    }

    std::optional<TypeId> elemExpected;
    if (expected.has_value() && program_.types.isArray(*expected)) {
        elemExpected = program_.types.get(*expected).arrayInfo.element;
    }

    hir::ArrayLitExpr hirArr;
    hirArr.elements.reserve(arr.elements.size());

    TypeId elemTy = TypeRegistry::kNever;
    bool hadError = false;
    bool anyDiverges = false;

    for (const auto &el : arr.elements) {
        auto checked = checkExpr(*el, elemExpected);
        if (program_.types.isError(checked->type)) {
            hadError = true;
        } else if (program_.types.isNever(checked->type)) {
            anyDiverges = true;
        } else {
            if (!elemExpected.has_value()) elemExpected = checked->type;
            elemTy = unifyBranchTypes(elemTy, checked->type, checked->span);
            if (program_.types.isError(elemTy)) hadError = true;
        }
        hirArr.elements.push_back(std::move(checked));
    }

    if (hadError) return makeErrorExpr(span);
    if (anyDiverges) {
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(hirArr), TypeRegistry::kNever, span});
    }

    const TypeId arrTy = program_.types.getArray(elemTy, hirArr.elements.size());
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirArr), arrTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkArrayRepeat(const ast::ArrayRepeatExpr &rep, Span span,
                                                std::optional<TypeId> expected) {
    const auto countOpt = rep.countExpr ? resolveArrayLengthExpr(*rep.countExpr, rep.countSpan)
                                        : std::nullopt;
    if (!countOpt.has_value()) {
        return makeErrorExpr(span);
    }

    std::optional<TypeId> elemExpected;
    if (expected.has_value() && program_.types.isArray(*expected)) {
        elemExpected = program_.types.get(*expected).arrayInfo.element;
    }

    auto val = checkExpr(*rep.value, elemExpected);
    if (program_.types.isError(val->type)) return makeErrorExpr(span);
    if (program_.types.isNever(val->type)) {
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::ArrayRepeatExpr{std::move(val), *countOpt}, TypeRegistry::kNever, span});
    }
    if (*countOpt > 1 && typeNeedsDrop(val->type)) {
        diags_.error("E2134",
                     "cannot repeat Drop value of type '" + program_.types.format(val->type) +
                         "' in array literal",
                     rep.value->span, {},
                     {"Drop values cannot be duplicated; construct each element explicitly"});
        return makeErrorExpr(span);
    }

    const TypeId arrTy = program_.types.getArray(val->type, *countOpt);
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::ArrayRepeatExpr{std::move(val), *countOpt}, arrTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkBinary(const ast::BinaryExpr &b, Span span,
                                           std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    const bool isLogical = (b.op == ast::BinaryOp::LogAnd || b.op == ast::BinaryOp::LogOr);
    const bool isCompare = (b.op == ast::BinaryOp::Eq || b.op == ast::BinaryOp::Ne ||
                            b.op == ast::BinaryOp::Lt || b.op == ast::BinaryOp::Le ||
                            b.op == ast::BinaryOp::Gt || b.op == ast::BinaryOp::Ge);

    std::optional<TypeId> operandExpected;
    if (isLogical) {
        operandExpected = TypeRegistry::kBool;
    } else if (!isCompare && expected.has_value() && tr.isNumeric(*expected)) {
        operandExpected = expected;
    }

    hir::ExprPtr lhs;
    hir::ExprPtr rhs;

    const bool lhsIsNull = std::holds_alternative<ast::NullLitExpr>(b.lhs->node);
    const bool rhsIsNull = std::holds_alternative<ast::NullLitExpr>(b.rhs->node);

    // Operator-overload traits borrow `lhs` (`&self`) for arithmetic & comparisons, and also borrow
    // `rhs` (`&other`) for `Eq`/`Ord` comparisons. Primitives are Copy so `inPlaceContext_ = true`
    // does not alter primitive behavior while preventing spurious moves on Drop records/choices.
    const bool lhsBorrows =
        b.op == ast::BinaryOp::Add || b.op == ast::BinaryOp::Sub || b.op == ast::BinaryOp::Mul ||
        b.op == ast::BinaryOp::Div || b.op == ast::BinaryOp::Rem || b.op == ast::BinaryOp::Eq ||
        b.op == ast::BinaryOp::Ne || b.op == ast::BinaryOp::Lt || b.op == ast::BinaryOp::Le ||
        b.op == ast::BinaryOp::Gt || b.op == ast::BinaryOp::Ge;
    const bool rhsBorrows =
        b.op == ast::BinaryOp::Eq || b.op == ast::BinaryOp::Ne || b.op == ast::BinaryOp::Lt ||
        b.op == ast::BinaryOp::Le || b.op == ast::BinaryOp::Gt || b.op == ast::BinaryOp::Ge;

    auto checkOperand = [&](const ast::Expr &e, std::optional<TypeId> exp, bool borrow) {
        if (!borrow) {
            return checkExpr(e, exp);
        }
        const bool prevPlace = inPlaceContext_;
        inPlaceContext_ = true;
        auto res = checkExpr(e, exp);
        inPlaceContext_ = prevPlace;
        return res;
    };

    if (lhsIsNull && !rhsIsNull) {
        rhs = checkOperand(*b.rhs, std::nullopt, rhsBorrows);
        std::optional<TypeId> lhsExp;
        if (tr.isPointer(rhs->type) || tr.isFnPtr(rhs->type)) lhsExp = rhs->type;
        lhs = checkOperand(*b.lhs, lhsExp, lhsBorrows);
    } else if (!operandExpected.has_value() && isUnsuffixedNumericTree(*b.lhs) &&
               !isUnsuffixedNumericTree(*b.rhs)) {
        rhs = checkOperand(*b.rhs, std::nullopt, rhsBorrows);
        std::optional<TypeId> lhsExp;
        if (tr.isNumeric(rhs->type)) lhsExp = rhs->type;
        lhs = checkOperand(*b.lhs, lhsExp, lhsBorrows);
    } else {
        lhs = checkOperand(*b.lhs, operandExpected, lhsBorrows);
        std::optional<TypeId> rhsExp = operandExpected;
        if (!rhsExp.has_value() && !tr.isError(lhs->type) && !tr.isNever(lhs->type)) {
            rhsExp = lhs->type;
        }
        rhs = checkOperand(*b.rhs, rhsExp, rhsBorrows);
    }

    const TypeId lTy = lhs->type;
    const TypeId rTy = rhs->type;
    if (tr.isError(lTy) || tr.isError(rTy)) return makeErrorExpr(span);

    if (tr.isNever(lTy)) {
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::BinaryExpr{b.op, std::move(lhs), std::move(rhs)}, TypeRegistry::kNever, span});
    }

    TypeId resultTy = TypeRegistry::kError;
    if (!isBinaryOpValid(b.op, lTy, resultTy)) {
        // Operator overloading on records and choices via built-in operator traits!
        if (tr.isRecord(lTy) || tr.isChoice(lTy)) {
            const char *traitName = nullptr;
            const char *methodName = nullptr;
            bool rhsIsRef = false;
            switch (b.op) {
            case ast::BinaryOp::Add: traitName = "Add"; methodName = "add"; break;
            case ast::BinaryOp::Sub: traitName = "Sub"; methodName = "sub"; break;
            case ast::BinaryOp::Mul: traitName = "Mul"; methodName = "mul"; break;
            case ast::BinaryOp::Div: traitName = "Div"; methodName = "div"; break;
            case ast::BinaryOp::Rem: traitName = "Rem"; methodName = "rem"; break;
            case ast::BinaryOp::Eq:
            case ast::BinaryOp::Ne: traitName = "Eq"; methodName = "eq"; rhsIsRef = true; break;
            case ast::BinaryOp::Lt:
            case ast::BinaryOp::Le:
            case ast::BinaryOp::Gt:
            case ast::BinaryOp::Ge: traitName = "Ord"; methodName = "cmp"; rhsIsRef = true; break;
            default: break;
            }
            if ((b.op == ast::BinaryOp::Eq || b.op == ast::BinaryOp::Ne) && tr.isStr(rTy) &&
                canImplicitlyCoerce(lTy, TypeRegistry::kStr)) {
                lhs = coerceExpr(std::move(lhs), TypeRegistry::kStr);
                return std::make_unique<hir::Expr>(hir::Expr{
                    hir::BinaryExpr{b.op, std::move(lhs), std::move(rhs)}, TypeRegistry::kBool,
                    span});
            }
            if (traitName != nullptr) {
                if (auto opTid = lookupBuiltinOpTrait(traitName);
                    opTid.has_value() && ensureTypeSatisfiesTrait(lTy, *opTid, span, false)) {
                    if (tr.isNever(rTy)) {
                        hir::BlockExpr blk;
                        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(lhs)}, span});
                        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(rhs)}, span});
                        return std::make_unique<hir::Expr>(
                            hir::Expr{std::move(blk), TypeRegistry::kNever, span});
                    }
                    if (!canImplicitlyCoerce(rTy, lTy)) {
                        diags_.error("E2020",
                                     "mismatched operand types for '" +
                                         std::string(ast::binaryOpName(b.op)) + "': '" +
                                         tr.format(lTy) + "' and '" + tr.format(rTy) + "'",
                                     span, {}, mismatchHelp(lTy, rTy));
                        return makeErrorExpr(span);
                    }
                    rhs = coerceExpr(std::move(rhs), lTy);
                    const auto &impl = traitImpls_.at(makeTraitImplKey(lTy, *opTid));
                    if (auto mit = impl.methods.find(methodName); mit != impl.methods.end()) {
                        const hir::FnId fnId = mit->second.fnId;
                        const TypeId refTy = program_.types.getPointer(lTy, false);
                        const Span lSpan = lhs->span;
                        const Span rSpan = rhs->span;
                        auto selfArg = std::make_unique<hir::Expr>(
                            hir::Expr{hir::AddrOfExpr{std::move(lhs), true}, refTy, lSpan});
                        hir::ExprPtr rhsArg =
                            rhsIsRef
                                ? std::make_unique<hir::Expr>(hir::Expr{
                                      hir::AddrOfExpr{std::move(rhs), true}, refTy, rSpan})
                                : std::move(rhs);
                        std::vector<hir::ExprPtr> callArgs;
                        callArgs.push_back(std::move(selfArg));
                        callArgs.push_back(std::move(rhsArg));
                        const TypeId retTy = program_.functions[fnId].returnType;
                        auto callExpr = std::make_unique<hir::Expr>(
                            hir::Expr{hir::CallExpr{fnId, std::move(callArgs)}, retTy, span});
                        if (b.op == ast::BinaryOp::Ne) {
                            return std::make_unique<hir::Expr>(hir::Expr{
                                hir::UnaryExpr{ast::UnaryOp::Not, std::move(callExpr)},
                                TypeRegistry::kBool, span});
                        }
                        if (b.op == ast::BinaryOp::Lt || b.op == ast::BinaryOp::Le ||
                            b.op == ast::BinaryOp::Gt || b.op == ast::BinaryOp::Ge) {
                            auto zero = std::make_unique<hir::Expr>(
                                hir::Expr{hir::IntConst{0}, TypeRegistry::kI32, span});
                            return std::make_unique<hir::Expr>(hir::Expr{
                                hir::BinaryExpr{b.op, std::move(callExpr), std::move(zero)},
                                TypeRegistry::kBool, span});
                        }
                        return callExpr;
                    }
                }
                diags_.error("E2019",
                             "operator '" + std::string(ast::binaryOpName(b.op)) +
                                 "' cannot be applied to type '" + tr.format(lTy) + "'",
                             span, {},
                             {"implement trait '" + std::string(traitName) + "' for '" +
                              tr.format(lTy) + "' with 'attach " + tr.format(lTy) + " : " +
                              std::string(traitName) + ":'"});
                return makeErrorExpr(span);
            }
        }
        diags_.error("E2019",
                     "operator '" + std::string(ast::binaryOpName(b.op)) +
                         "' cannot be applied to type '" + tr.format(lTy) + "'",
                     span);
        return makeErrorExpr(span);
    }

    if (tr.isNever(rTy)) {
        const TypeId finalTy = isLogical ? TypeRegistry::kBool : TypeRegistry::kNever;
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::BinaryExpr{b.op, std::move(lhs), std::move(rhs)}, finalTy, span});
    }

    TypeId commonTy = lTy;
    if (lTy != rTy) {
        if (canImplicitlyCoerce(rTy, lTy)) {
            rhs = coerceExpr(std::move(rhs), lTy);
            commonTy = lTy;
        } else if (canImplicitlyCoerce(lTy, rTy)) {
            lhs = coerceExpr(std::move(lhs), rTy);
            commonTy = rTy;
            (void)isBinaryOpValid(b.op, commonTy, resultTy);
        } else {
            diags_.error("E2020",
                         "mismatched operand types for '" + std::string(ast::binaryOpName(b.op)) +
                             "': '" + tr.format(lTy) + "' and '" + tr.format(rTy) + "'",
                         span, {}, mismatchHelp(lTy, rTy));
            return makeErrorExpr(span);
        }
    }

    checkShiftAmountWarning(b.op, commonTy, *rhs);
    checkDivByZeroWarning(b.op, commonTy, *rhs);

    return std::make_unique<hir::Expr>(
        hir::Expr{hir::BinaryExpr{b.op, std::move(lhs), std::move(rhs)}, resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkAssign(const ast::AssignExpr &a, Span span) {
    hir::ExprPtr target;
    std::optional<hir::LocalId> simpleAssignLocal;
    if (const auto *ident = std::get_if<ast::IdentExpr>(&a.target->node)) {
        const auto locOpt = lookupLocal(ident->name);
        if (locOpt.has_value()) {
            const TypeId locTy = curFn().locals[*locOpt].type;
            if (a.op != ast::AssignOp::Assign) {
                if (*locOpt < localMovedAt_.size() && localMovedAt_[*locOpt].has_value()) {
                    diags_.error("E2133", "use of moved value '" + ident->name + "'",
                                 a.target->span,
                                 {DiagnosticNote{"value moved here", *localMovedAt_[*locOpt]}});
                    (void)checkExpr(*a.value, std::nullopt);
                    return makeErrorExpr(span);
                }
                localUsage_[*locOpt].read = true;
            } else {
                simpleAssignLocal = *locOpt;
            }
            target = std::make_unique<hir::Expr>(
                hir::Expr{hir::LocalRef{*locOpt, false}, locTy, a.target->span});
        } else if (auto capIt = activeClosureCaptures_.find(ident->name);
                   capIt != activeClosureCaptures_.end()) {
            target = checkPlaceExpr(*a.target);
        } else if (auto gid = lookupVisibleGlobal(std::nullopt, ident->name, a.target->span)) {
            const TypeId gTy = program_.externGlobals[*gid].type;
            target = std::make_unique<hir::Expr>(
                hir::Expr{hir::GlobalRef{*gid}, gTy, a.target->span});
        } else {
            if (resolveConstTarget(std::nullopt, ident->name, a.target->span).has_value()) {
                diags_.error("E2022", "cannot assign to compile-time constant '" + ident->name + "'",
                             a.target->span);
            } else {
                std::vector<std::string> helps;
                if (auto closest = findClosestMatch(ident->name, collectVisibleValueNames())) {
                    helps.push_back("did you mean '" + *closest + "'?");
                }
                diags_.error("E2015", "undefined identifier '" + ident->name + "'", a.target->span,
                             {}, std::move(helps));
            }
            (void)checkExpr(*a.value, std::nullopt);
            return makeErrorExpr(span);
        }
    } else {
        const bool prevMut = inMutPlaceContext_;
        inMutPlaceContext_ = true;
        target = checkPlaceExpr(*a.target);
        inMutPlaceContext_ = prevMut;
    }

    const TypeId targetTy = target->type;
    if (program_.types.isError(targetTy)) {
        (void)checkExpr(*a.value, std::nullopt);
        return makeErrorExpr(span);
    }

    if (!isAddressablePlace(*target)) {
        diags_.error("E2021", "left-hand side of assignment must be an assignable place",
                     a.target->span);
        (void)checkExpr(*a.value, std::nullopt);
        return makeErrorExpr(span);
    }

    if (!isMutablePlace(*target)) {
        diagnoseImmutablePlace(*target, a.target->span, "write");
    }
    markPlaceMutated(*target);

    auto val = checkExpr(*a.value, targetTy);
    if (program_.types.isError(val->type)) return makeErrorExpr(span);

    // Re-initializing a previously moved mutable local restores it to live state.
    if (simpleAssignLocal.has_value() && *simpleAssignLocal < localMovedAt_.size() &&
        !program_.types.isNever(val->type)) {
        localMovedAt_[*simpleAssignLocal] = std::nullopt;
    }

    if (const auto binOp = compoundAssignToBinaryOp(a.op)) {
        TypeId dummyRes = TypeRegistry::kError;
        if (!isBinaryOpValid(*binOp, targetTy, dummyRes) || dummyRes != targetTy) {
            diags_.error("E2019",
                         "compound assignment '" + std::string(ast::assignOpName(a.op)) +
                             "' cannot be applied to type '" + program_.types.format(targetTy) +
                             "'",
                         span);
            return makeErrorExpr(span);
        }
        if (!program_.types.isNever(val->type) && val->type != targetTy) {
            diags_.error("E2020",
                         "mismatched types in assignment: expected '" +
                             program_.types.format(targetTy) + "', found '" +
                             program_.types.format(val->type) + "'",
                         val->span, {}, mismatchHelp(targetTy, val->type));
            return makeErrorExpr(span);
        }
        checkShiftAmountWarning(*binOp, targetTy, *val);
        checkDivByZeroWarning(*binOp, targetTy, *val);
    } else if (!program_.types.isNever(val->type) && val->type != targetTy) {
        if (canImplicitlyCoerce(val->type, targetTy)) {
            val = coerceExpr(std::move(val), targetTy);
        } else {
            std::vector<std::string> helps = mismatchHelp(targetTy, val->type);
            if (program_.types.isUnit(val->type) &&
                std::holds_alternative<ast::AssignExpr>(a.value->node)) {
                helps.push_back("assignments evaluate to 'unit' and cannot be chained");
            }
            diags_.error("E2020",
                         "mismatched types in assignment: expected '" +
                             program_.types.format(targetTy) + "', found '" +
                             program_.types.format(val->type) + "'",
                         val->span, {}, std::move(helps));
            return makeErrorExpr(span);
        }
    }

    const TypeId exprTy =
        program_.types.isNever(val->type) ? TypeRegistry::kNever : TypeRegistry::kUnit;
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::AssignExpr{a.op, std::move(target), std::move(val)}, exprTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkPipe(const ast::PipeExpr &p, Span span,
                                         std::optional<TypeId> expected) {
    const std::vector<std::vector<ast::TypeExprPtr>> kEmptyTypeArgs;
    if (const auto *ident = std::get_if<ast::IdentExpr>(&p.rhs->node)) {
        std::vector<const ast::Expr *> args = {p.lhs.get()};
        return checkPathCall({ident->name}, {p.rhs->span}, kEmptyTypeArgs, args, span, expected);
    }
    if (const auto *path = std::get_if<ast::PathExpr>(&p.rhs->node)) {
        std::vector<const ast::Expr *> args = {p.lhs.get()};
        return checkPathCall(path->segments, path->segmentSpans, path->segmentTypeArgs, args, span,
                             expected);
    }
    if (const auto *call = std::get_if<ast::CallExpr>(&p.rhs->node)) {
        std::vector<const ast::Expr *> args;
        args.reserve(1 + call->args.size());
        args.push_back(p.lhs.get());
        for (const auto &a : call->args) args.push_back(a.get());
        return checkPathCall(call->path, call->pathSpans, call->pathTypeArgs, args, span, expected);
    }
    if (const auto *fa = std::get_if<ast::FieldAccessExpr>(&p.rhs->node)) {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticDotPath(*fa->base, fa->field, fa->fieldSpan, segs, spans)) {
            std::vector<std::vector<ast::TypeExprPtr>> emptyTypeArgs(segs.size());
            std::vector<const ast::Expr *> args = {p.lhs.get()};
            return checkPathCall(segs, spans, emptyTypeArgs, args, span, expected);
        }
    }
    if (const auto *mc = std::get_if<ast::MethodCallExpr>(&p.rhs->node)) {
        std::vector<std::string> segs;
        std::vector<Span> spans;
        if (tryExtractStaticDotPath(*mc->receiver, mc->method, mc->methodSpan, segs, spans)) {
            std::vector<std::vector<ast::TypeExprPtr>> emptyTypeArgs(segs.size());
            std::vector<const ast::Expr *> args;
            args.reserve(1 + mc->args.size());
            args.push_back(p.lhs.get());
            for (const auto &a : mc->args) args.push_back(a.get());
            const std::vector<ast::TypeExprPtr> *lastTA =
                mc->typeArgs.empty() ? nullptr : &mc->typeArgs;
            return checkPathCall(segs, spans, emptyTypeArgs, args, span, expected, lastTA);
        }
    }
    if (std::holds_alternative<ast::ClosureExpr>(p.rhs->node)) {
        auto rhsCallee = checkExpr(*p.rhs, std::nullopt);
        std::vector<const ast::Expr *> args = {p.lhs.get()};
        return checkIndirectCall(std::move(rhsCallee), args, span);
    }

    diags_.error("E2040", "right-hand side of '|>' must be a function name or function call",
                 p.rhs->span, {},
                 {"pipe into a function name or call, e.g. 'x |> f' or 'x |> mod::f(arg)'"});
    (void)checkExpr(*p.lhs, std::nullopt);
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkCast(const ast::CastExpr &c, Span span) {
    const TypeId target = c.targetType ? resolveType(*c.targetType) : TypeRegistry::kError;
    const auto &tr = program_.types;

    std::optional<TypeId> innerExpected;
    if (std::holds_alternative<ast::NullLitExpr>(c.expr->node) &&
        (tr.isPointer(target) || tr.isFnPtr(target))) {
        innerExpected = target;
    }

    auto inner = checkExpr(*c.expr, innerExpected);
    if (tr.isError(inner->type) || tr.isError(target)) return makeErrorExpr(span);

    if (!isCastAllowed(inner->type, target)) {
        std::vector<std::string> helps;
        if (tr.isConcreteFloat(inner->type) && tr.isBool(target)) {
            helps.push_back(
                "compare floating-point values explicitly against zero, e.g. 'x != 0.0'");
        } else if (tr.isBool(inner->type) && tr.isConcreteFloat(target)) {
            helps.push_back("cast 'bool' via an integer first, e.g. '(b as i32) as " +
                            tr.format(target) + "'");
        }
        diags_.error("E2023",
                     "cannot cast value of type '" + tr.format(inner->type) + "' to '" +
                         tr.format(target) + "'",
                     span, {}, std::move(helps));
        return makeErrorExpr(span);
    }

    if (inner->type == target && !tr.isNever(inner->type) && !isUnsuffixedNumericTree(*c.expr) &&
        !std::holds_alternative<ast::NullLitExpr>(c.expr->node) && typeParamBindings_.empty()) {
        diags_.warning("W2006",
                       "redundant cast from '" + tr.format(target) + "' to '" + tr.format(target) +
                           "'",
                       span);
    }

    const TypeId resultTy = tr.isNever(inner->type) ? TypeRegistry::kNever : target;
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::CastExpr{std::move(inner), target}, resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkDirectFnCall(
    hir::FnId fnId, Span /*calleeSpan*/, const std::vector<const ast::Expr *> &rawArgs,
    Span fullSpan, const std::vector<std::optional<std::string>> *argNames,
    const std::vector<Span> *argNameSpans) {
    const std::string calleeName = program_.functions[fnId].name;
    const std::vector<TypeId> calleeParamTypes = program_.functions[fnId].paramTypes;
    const TypeId calleeReturnType = program_.functions[fnId].returnType;
    const bool calleeIsVariadic = program_.functions[fnId].isVariadic;
    const Span calleeDeclSpan = program_.functions[fnId].span;
    const size_t fixedCount = calleeParamTypes.size();

    std::vector<const ast::Expr *> args;
    std::vector<bool> fromDefault;
    bool hadTypeError = false;

    const FnParamMeta *meta = nullptr;
    if (auto mit = fnParamMeta_.find(fnId); mit != fnParamMeta_.end()) {
        meta = &mit->second;
    }
    if (meta && meta->astFn && meta->astFn->selfKind == ast::SelfKind::None) {
        if (!resolveCallArgs(calleeName, calleeDeclSpan, fullSpan, meta->astFn->params,
                             calleeIsVariadic, rawArgs, argNames, argNameSpans, args,
                             fromDefault)) {
            for (const auto *a : rawArgs) {
                if (a) (void)checkExpr(*a, std::nullopt);
            }
            return makeErrorExpr(fullSpan);
        }
    } else {
        const bool okArity =
            calleeIsVariadic ? (rawArgs.size() >= fixedCount) : (rawArgs.size() == fixedCount);
        if (!okArity) {
            diags_.error("E2025",
                         "function '" + calleeName + "' expects " +
                             std::string(calleeIsVariadic ? "at least " : "") +
                             std::to_string(fixedCount) + " argument(s), found " +
                             std::to_string(rawArgs.size()),
                         fullSpan,
                         {DiagnosticNote{"function declared here", calleeDeclSpan}});
            hadTypeError = true;
        }
        args = rawArgs;
        fromDefault.assign(rawArgs.size(), false);
    }

    std::vector<hir::ExprPtr> hirArgs;
    hirArgs.reserve(args.size());
    bool anyArgDiverges = false;

    for (size_t i = 0; i < args.size(); ++i) {
        std::optional<TypeId> expectedParam;
        if (i < fixedCount) expectedParam = calleeParamTypes[i];
        hir::ExprPtr checkedArg;
        if (expectedParam.has_value() && program_.types.isZone(*expectedParam)) {
            checkedArg = checkPlaceExpr(*args[i]);
            const auto *lr = std::get_if<hir::LocalRef>(&checkedArg->node);
            if (!program_.types.isError(checkedArg->type) &&
                (!program_.types.isZone(checkedArg->type) || !lr ||
                 lr->local >= curFn().locals.size() ||
                 curFn().locals[lr->local].boundZoneId == hir::kInvalidZoneId)) {
                diags_.error("E4006", "expected an active lexical zone handle for 'zone' parameter",
                             checkedArg->span);
                hadTypeError = true;
            }
        } else if (fromDefault[i] && meta) {
            checkedArg =
                checkDefaultArgExpr(*args[i], expectedParam, meta->defMod, meta->typeParamBindings);
        } else {
            checkedArg = checkExpr(*args[i], expectedParam);
        }
        if (program_.types.isError(checkedArg->type)) {
            hadTypeError = true;
        } else if (program_.types.isNever(checkedArg->type)) {
            anyArgDiverges = true;
        } else if (expectedParam.has_value()) {
            if (!program_.types.isError(*expectedParam) && checkedArg->type != *expectedParam) {
                const auto &calleeFn = program_.functions[fnId];
                const bool isCVoidPtrParam =
                    calleeFn.isCImport && i < calleeFn.cParamIsVoidPtr.size() &&
                    calleeFn.cParamIsVoidPtr[i] && program_.types.isPointer(*expectedParam) &&
                    program_.types.isPointer(checkedArg->type);
                const bool canCVoidPtrCoerce =
                    isCVoidPtrParam &&
                    (!program_.types.get(*expectedParam).ptrInfo.isMutable ||
                     program_.types.get(checkedArg->type).ptrInfo.isMutable);
                if (canImplicitlyCoerce(checkedArg->type, *expectedParam)) {
                    checkedArg = coerceExpr(std::move(checkedArg), *expectedParam);
                } else if (canCVoidPtrCoerce) {
                    const Span argSp = checkedArg->span;
                    checkedArg = std::make_unique<hir::Expr>(
                        hir::Expr{hir::CastExpr{std::move(checkedArg), *expectedParam},
                                  *expectedParam, argSp});
                } else {
                    diags_.error("E2026",
                                 "argument " + std::to_string(i + 1) + " of '" + calleeName +
                                     "': expected '" + program_.types.format(*expectedParam) +
                                     "', found '" + program_.types.format(checkedArg->type) + "'",
                                 checkedArg->span, {},
                                 mismatchHelp(*expectedParam, checkedArg->type));
                    hadTypeError = true;
                }
            }
        } else if (calleeIsVariadic) {
            // Variadic C argument: check C ABI compatibility and apply ISO C default promotions.
            std::string reason;
            std::string help;
            if (!isValidCAbiType(checkedArg->type, /*allowArray=*/false, /*allowUnit=*/false,
                                 reason, help)) {
                std::vector<std::string> helps;
                if (!help.empty()) helps.push_back(std::move(help));
                diags_.error("E2095",
                             "variadic argument " + std::to_string(i + 1) + " of '" +
                                 calleeName + "' is not C ABI compatible: " + reason,
                             checkedArg->span, {}, std::move(helps));
                hadTypeError = true;
            } else if (checkedArg->type == TypeRegistry::kF32) {
                const Span sp = checkedArg->span;
                checkedArg = std::make_unique<hir::Expr>(hir::Expr{
                    hir::CastExpr{std::move(checkedArg), TypeRegistry::kF64},
                    TypeRegistry::kF64,
                    sp,
                });
            } else if (checkedArg->type == TypeRegistry::kI8 ||
                       checkedArg->type == TypeRegistry::kI16 ||
                       checkedArg->type == TypeRegistry::kU8 ||
                       checkedArg->type == TypeRegistry::kU16 ||
                       checkedArg->type == TypeRegistry::kBool) {
                const Span sp = checkedArg->span;
                checkedArg = std::make_unique<hir::Expr>(hir::Expr{
                    hir::CastExpr{std::move(checkedArg), TypeRegistry::kI32},
                    TypeRegistry::kI32,
                    sp,
                });
            }
        }
        hirArgs.push_back(std::move(checkedArg));
    }

    if (hadTypeError) return makeErrorExpr(fullSpan);

    // Static @noalias verification: reject call sites where two pointer/slice arguments provably
    // derive from the same local root and at least one parameter carries `@noalias` (with mutation
    // or dual `@noalias`).
    {
        const auto &noAliasFlags = program_.functions[fnId].paramNoAlias;
        bool anyNoAlias = false;
        for (bool b : noAliasFlags) {
            if (b) {
                anyNoAlias = true;
                break;
            }
        }
        if (anyNoAlias) {
            auto extractRootLocal = [](const hir::Expr *e) -> std::optional<hir::LocalId> {
                while (e != nullptr) {
                    if (const auto *lr = std::get_if<hir::LocalRef>(&e->node)) {
                        return lr->local;
                    }
                    if (const auto *ao = std::get_if<hir::AddrOfExpr>(&e->node)) {
                        e = ao->operand.get();
                        continue;
                    }
                    if (const auto *po = std::get_if<hir::PtrOffsetExpr>(&e->node)) {
                        e = po->base.get();
                        continue;
                    }
                    if (const auto *sl = std::get_if<hir::SliceExpr>(&e->node)) {
                        e = sl->base.get();
                        continue;
                    }
                    if (const auto *ca = std::get_if<hir::CastExpr>(&e->node)) {
                        e = ca->expr.get();
                        continue;
                    }
                    break;
                }
                return std::nullopt;
            };
            auto isPtrOrSliceMut = [&](TypeId ty) -> bool {
                if (program_.types.isPointer(ty)) return program_.types.get(ty).ptrInfo.isMutable;
                if (program_.types.isSlice(ty)) return program_.types.get(ty).sliceInfo.isMutable;
                return false;
            };
            const size_t nCheck = std::min(hirArgs.size(), noAliasFlags.size());
            std::vector<std::optional<hir::LocalId>> roots(nCheck);
            for (size_t i = 0; i < nCheck; ++i) {
                const TypeId pTy = calleeParamTypes[i];
                if (program_.types.isPointer(pTy) || program_.types.isSlice(pTy)) {
                    roots[i] = extractRootLocal(hirArgs[i].get());
                }
            }
            for (size_t i = 0; i < nCheck; ++i) {
                if (!roots[i].has_value()) continue;
                for (size_t j = i + 1; j < nCheck; ++j) {
                    if (!roots[j].has_value() || *roots[i] != *roots[j]) continue;
                    if (!noAliasFlags[i] && !noAliasFlags[j]) continue;
                    const bool anyMut = isPtrOrSliceMut(calleeParamTypes[i]) ||
                                        isPtrOrSliceMut(calleeParamTypes[j]);
                    if (anyMut || (noAliasFlags[i] && noAliasFlags[j])) {
                        diags_.error("E7003",
                                     "arguments " + std::to_string(i + 1) + " and " +
                                         std::to_string(j + 1) + " of '" + calleeName +
                                         "' provably alias local '" + curFn().locals[*roots[i]].name +
                                         "', violating '@noalias' contract",
                                     hirArgs[j]->span,
                                     {DiagnosticNote{"conflicting argument passed here",
                                                     hirArgs[i]->span}});
                        return makeErrorExpr(fullSpan);
                    }
                }
            }
        }
    }

    if (curFn().isConst && !program_.functions[fnId].isConst) {
        diags_.error("E2078",
                     "cannot call non-const function '" + calleeName + "' in constant context",
                     fullSpan, {DiagnosticNote{"function declared here", calleeDeclSpan}},
                     {"mark '" + calleeName + "' as 'const fn'"});
        return makeErrorExpr(fullSpan);
    }

    const TypeId resultTy = anyArgDiverges ? TypeRegistry::kNever : calleeReturnType;
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::CallExpr{fnId, std::move(hirArgs)}, resultTy, fullSpan});
}

hir::ExprPtr SemanticAnalyzer::checkIndirectCall(hir::ExprPtr callee,
                                                 const std::vector<const ast::Expr *> &args,
                                                 Span fullSpan) {
    const auto &tr = program_.types;
    if (tr.isError(callee->type)) {
        for (const auto *a : args) {
            if (a) (void)checkExpr(*a, std::nullopt);
        }
        return makeErrorExpr(fullSpan);
    }
    if (tr.isNever(callee->type)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(callee)}, fullSpan});
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(blk), TypeRegistry::kNever, fullSpan});
    }

    // Zero-cost direct static dispatch for capturing closure records (and pointer to closure).
    TypeId maybeClosureTy = callee->type;
    const bool calleeIsPtr = tr.isPointer(maybeClosureTy);
    if (calleeIsPtr) {
        maybeClosureTy = tr.get(maybeClosureTy).ptrInfo.pointee;
    }
    if (tr.isRecord(maybeClosureTy)) {
        const RecordId clRecId = tr.get(maybeClosureTy).recordId;
        if (auto clIt = closureRecords_.find(clRecId); clIt != closureRecords_.end()) {
            const ClosureInfo clInfo = clIt->second;
            if (args.size() != clInfo.paramTypes.size()) {
                diags_.error("E2025",
                             "closure expects " + std::to_string(clInfo.paramTypes.size()) +
                                 " argument(s), found " + std::to_string(args.size()),
                             fullSpan);
                for (const auto *a : args) {
                    if (a) (void)checkExpr(*a, std::nullopt);
                }
                return makeErrorExpr(fullSpan);
            }
            const Span calleeSpan = callee->span;
            const TypeId selfPtrTy = program_.types.getPointer(maybeClosureTy, true);
            hir::ExprPtr selfArg;
            if (calleeIsPtr) {
                selfArg = std::move(callee);
            } else {
                selfArg = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(callee), true}, selfPtrTy, calleeSpan});
            }
            std::vector<hir::ExprPtr> hirArgs;
            hirArgs.reserve(1 + args.size());
            hirArgs.push_back(std::move(selfArg));
            bool anyArgDiverges = false;
            bool hadTypeError = false;
            for (size_t i = 0; i < args.size(); ++i) {
                const TypeId expectedP = clInfo.paramTypes[i];
                auto checkedArg = checkExpr(*args[i], expectedP);
                if (tr.isError(checkedArg->type)) {
                    hadTypeError = true;
                } else if (tr.isNever(checkedArg->type)) {
                    anyArgDiverges = true;
                } else if (!tr.isError(expectedP) && checkedArg->type != expectedP) {
                    if (canImplicitlyCoerce(checkedArg->type, expectedP)) {
                        checkedArg = coerceExpr(std::move(checkedArg), expectedP);
                    } else {
                        diags_.error("E2026",
                                     "argument " + std::to_string(i + 1) +
                                         " of closure call: expected '" + tr.format(expectedP) +
                                         "', found '" + tr.format(checkedArg->type) + "'",
                                     checkedArg->span, {},
                                     mismatchHelp(expectedP, checkedArg->type));
                        hadTypeError = true;
                    }
                }
                hirArgs.push_back(std::move(checkedArg));
            }
            if (hadTypeError) return makeErrorExpr(fullSpan);
            const TypeId resTy = anyArgDiverges ? TypeRegistry::kNever : clInfo.returnType;
            return std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{clInfo.callFnId, std::move(hirArgs)}, resTy, fullSpan});
        }
    }

    if (!tr.isFnPtr(callee->type)) {
        diags_.error("E2024",
                     "cannot call value of non-function type '" + tr.format(callee->type) + "'",
                     callee->span);
        for (const auto *a : args) {
            if (a) (void)checkExpr(*a, std::nullopt);
        }
        return makeErrorExpr(fullSpan);
    }

    const FnPtrTypeInfo fInfo = tr.get(callee->type).fnPtrInfo;
    const size_t fixedCount = fInfo.params.size();
    const bool okArity =
        fInfo.isVariadic ? (args.size() >= fixedCount) : (args.size() == fixedCount);
    if (!okArity) {
        diags_.error("E2025",
                     "function pointer '" + tr.format(callee->type) + "' expects " +
                         std::string(fInfo.isVariadic ? "at least " : "") +
                         std::to_string(fixedCount) + " argument(s), found " +
                         std::to_string(args.size()),
                     fullSpan);
    }

    std::vector<hir::ExprPtr> hirArgs;
    hirArgs.reserve(args.size());
    bool anyArgDiverges = false;
    bool hadTypeError = !okArity;

    for (size_t i = 0; i < args.size(); ++i) {
        std::optional<TypeId> expectedParam;
        if (i < fixedCount) expectedParam = fInfo.params[i];
        auto checkedArg = checkExpr(*args[i], expectedParam);
        if (tr.isError(checkedArg->type)) {
            hadTypeError = true;
        } else if (tr.isNever(checkedArg->type)) {
            anyArgDiverges = true;
        } else if (expectedParam.has_value()) {
            if (!tr.isError(*expectedParam) && checkedArg->type != *expectedParam) {
                if (canImplicitlyCoerce(checkedArg->type, *expectedParam)) {
                    checkedArg = coerceExpr(std::move(checkedArg), *expectedParam);
                } else {
                    diags_.error("E2026",
                                 "argument " + std::to_string(i + 1) +
                                     " of indirect call: expected '" + tr.format(*expectedParam) +
                                     "', found '" + tr.format(checkedArg->type) + "'",
                                 checkedArg->span, {},
                                 mismatchHelp(*expectedParam, checkedArg->type));
                    hadTypeError = true;
                }
            }
        } else if (fInfo.isVariadic) {
            std::string reason;
            std::string help;
            if (!isValidCAbiType(checkedArg->type, /*allowArray=*/false, /*allowUnit=*/false,
                                 reason, help)) {
                std::vector<std::string> helps;
                if (!help.empty()) helps.push_back(std::move(help));
                diags_.error("E2095",
                             "variadic argument " + std::to_string(i + 1) +
                                 " is not C ABI compatible: " + reason,
                             checkedArg->span, {}, std::move(helps));
                hadTypeError = true;
            } else if (checkedArg->type == TypeRegistry::kF32) {
                const Span sp = checkedArg->span;
                checkedArg = std::make_unique<hir::Expr>(hir::Expr{
                    hir::CastExpr{std::move(checkedArg), TypeRegistry::kF64},
                    TypeRegistry::kF64,
                    sp,
                });
            } else if (checkedArg->type == TypeRegistry::kI8 ||
                       checkedArg->type == TypeRegistry::kI16 ||
                       checkedArg->type == TypeRegistry::kU8 ||
                       checkedArg->type == TypeRegistry::kU16 ||
                       checkedArg->type == TypeRegistry::kBool) {
                const Span sp = checkedArg->span;
                checkedArg = std::make_unique<hir::Expr>(hir::Expr{
                    hir::CastExpr{std::move(checkedArg), TypeRegistry::kI32},
                    TypeRegistry::kI32,
                    sp,
                });
            }
        }
        hirArgs.push_back(std::move(checkedArg));
    }

    if (hadTypeError) return makeErrorExpr(fullSpan);

    const TypeId resultTy = anyArgDiverges ? TypeRegistry::kNever : fInfo.returnType;
    return std::make_unique<hir::Expr>(hir::Expr{
        hir::IndirectCallExpr{std::move(callee), std::move(hirArgs), fInfo.isExtern,
                              fInfo.isVariadic, fInfo.callingConv},
        resultTy,
        fullSpan,
    });
}

hir::ExprPtr SemanticAnalyzer::checkSizeofExpr(const ast::SizeofExpr &sz, Span span) {
    const TypeId target = sz.targetType ? resolveType(*sz.targetType) : TypeRegistry::kError;
    if (program_.types.isError(target)) {
        return makeErrorExpr(span);
    }
    if (!checkTypeLayoutReady(target, span, sz.isAlignof)) {
        return makeErrorExpr(span);
    }
    const TypeLayout lay = computeTypeLayout(program_.types, target, *dataLayout_, layoutCtx_);
    return std::make_unique<hir::Expr>(
        hir::Expr{hir::IntConst{sz.isAlignof ? lay.align : lay.size}, TypeRegistry::kI64, span});
}

hir::ExprPtr SemanticAnalyzer::checkPathCall(
    const std::vector<std::string> &path, const std::vector<Span> &pathSpans,
    const std::vector<std::vector<ast::TypeExprPtr>> &pathTypeArgs,
    const std::vector<const ast::Expr *> &args, Span fullSpan, std::optional<TypeId> expected,
    const std::vector<ast::TypeExprPtr> *lastSegTypeArgs,
    const std::vector<std::optional<std::string>> *argNames,
    const std::vector<Span> *argNameSpans) {
    auto evalArgsOnError = [&]() {
        for (const auto *a : args) {
            if (a) (void)checkExpr(*a, std::nullopt);
        }
    };

    const std::vector<ast::TypeExprPtr> kEmptyTypeArgs;
    auto segArgs = [&](size_t idx) -> const std::vector<ast::TypeExprPtr> & {
        if (lastSegTypeArgs != nullptr && idx + 1 == path.size()) {
            return *lastSegTypeArgs;
        }
        return (idx < pathTypeArgs.size()) ? pathTypeArgs[idx] : kEmptyTypeArgs;
    };

    if (path.size() == 1) {
        // Local variable, captured closure variable, or static/extern global holding a callable shadows module fns.
        if (auto loc = lookupLocal(path[0])) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101", "local variable '" + path[0] + "' is not generic",
                             pathSpans[0]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            if (*loc < localMovedAt_.size() && localMovedAt_[*loc].has_value()) {
                diags_.error("E2133", "use of moved value '" + path[0] + "'", pathSpans[0],
                             {DiagnosticNote{"value moved here", *localMovedAt_[*loc]}});
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            localUsage_[*loc].read = true;
            const TypeId locTy = curFn().locals[*loc].type;
            auto calleeExpr = std::make_unique<hir::Expr>(
                hir::Expr{hir::LocalRef{*loc, false}, locTy, pathSpans[0]});
            return checkIndirectCall(std::move(calleeExpr), args, fullSpan);
        }
        if (auto capIt = activeClosureCaptures_.find(path[0]);
            capIt != activeClosureCaptures_.end()) {
            const auto [selfLoc, recId, fieldIdx, isByRef] = capIt->second;
            const TypeId selfTy = curFn().locals[selfLoc].type;
            const TypeId fieldTy = program_.types.getRecord(recId).fields[fieldIdx].type;
            auto selfRef = std::make_unique<hir::Expr>(
                hir::Expr{hir::LocalRef{selfLoc, false}, selfTy, pathSpans[0]});
            hir::ExprPtr calleeExpr = std::make_unique<hir::Expr>(hir::Expr{
                hir::FieldAccessExpr{std::move(selfRef), recId, fieldIdx, true},
                fieldTy,
                pathSpans[0],
            });
            if (isByRef && program_.types.isPointer(fieldTy)) {
                const TypeId pointee = program_.types.get(fieldTy).ptrInfo.pointee;
                calleeExpr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::DerefExpr{std::move(calleeExpr)}, pointee, pathSpans[0]});
            }
            return checkIndirectCall(std::move(calleeExpr), args, fullSpan);
        }
        if (auto gid = lookupVisibleGlobal(std::nullopt, path[0], pathSpans[0], false)) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101", "global variable '" + path[0] + "' is not generic",
                             pathSpans[0]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            const TypeId gTy = program_.externGlobals[*gid].type;
            auto calleeExpr = std::make_unique<hir::Expr>(
                hir::Expr{hir::GlobalRef{*gid}, gTy, pathSpans[0]});
            return checkIndirectCall(std::move(calleeExpr), args, fullSpan);
        }
        const size_t errsBefore = diags_.errorCount();
        const auto fnIdOpt = lookupVisibleFn(std::nullopt, path[0], pathSpans[0]);
        if (fnIdOpt.has_value()) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101",
                             "function '" + path[0] +
                                 "' is not generic and takes no type arguments",
                             pathSpans[0]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            return checkDirectFnCall(*fnIdOpt, pathSpans[0], args, fullSpan, argNames,
                                     argNameSpans);
        }
        if (diags_.errorCount() == errsBefore) {
            if (auto gfn = lookupVisibleGenericFn(std::nullopt, path[0], pathSpans[0])) {
                return checkGenericFnCall(gfn->modId, *gfn->decl, {}, TypeRegistry::kError, nullptr,
                                          segArgs(0), args, expected, pathSpans[0], fullSpan,
                                          argNames, argNameSpans);
            }
        }
        if (diags_.errorCount() == errsBefore) {
            const auto *tArgsPtr = segArgs(0).empty() ? nullptr : &segArgs(0);
            if (auto intr = tryCheckBuiltinIntrinsic(path[0], pathSpans[0], args, fullSpan,
                                                     tArgsPtr)) {
                return std::move(*intr);
            }
        }
        if (diags_.errorCount() == errsBefore) {
            // During Pass 1 (before non-const functions are registered), check whether `path[0]`
            // refers to a non-const function declared in this module so we emit E2078 instead of E2024.
            if (curFn().isConst && curMod().ast != nullptr) {
                for (const auto &astFn : curMod().ast->functions) {
                    if (astFn.name == path[0] && !astFn.isConst) {
                        diags_.error("E2078",
                                     "cannot call non-const function '" + path[0] +
                                         "' in constant context",
                                     pathSpans[0],
                                     {DiagnosticNote{"function declared here", astFn.span}},
                                     {"mark '" + path[0] + "' as 'const fn'"});
                        evalArgsOnError();
                        return makeErrorExpr(fullSpan);
                    }
                }
            }
            std::vector<std::string> helps;
            if (auto closest = findClosestMatch(path[0], collectFunctionNames())) {
                helps.push_back("did you mean function '" + *closest + "'?");
            }
            diags_.error("E2024", "call to undefined function '" + path[0] + "'", pathSpans[0], {},
                         std::move(helps));
        }
        evalArgsOnError();
        return makeErrorExpr(fullSpan);
    }

    auto tryTypeAssocCall = [&](TypeId ownerTy, const std::string &memberName,
                                const std::vector<ast::TypeExprPtr> &memberTypeArgs,
                                Span memberSpan) -> std::optional<hir::ExprPtr> {
        if (auto gtIt = typeGenericMethods_.find(ownerTy); gtIt != typeGenericMethods_.end()) {
            if (auto gmIt = gtIt->second.find(memberName); gmIt != gtIt->second.end()) {
                const GenericMethodTemplate gm = gmIt->second;
                if (!gm.isPub && gm.ownerModId != currentModId_) {
                    diags_.error("E2093",
                                 "method '" + memberName + "' on '" +
                                     program_.types.format(ownerTy) + "' is private",
                                 memberSpan,
                                 {DiagnosticNote{"method declared here", gm.decl->span}},
                                 {"mark the method 'pub fn' inside 'on " +
                                  program_.types.format(ownerTy) + "'"});
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                if (gm.decl->selfKind != ast::SelfKind::None) {
                    // Associated call of a generic method with explicit self as args[0].
                    if (args.empty()) {
                        diags_.error("E2025",
                                     "method '" + memberName + "' expects a 'self' argument",
                                     fullSpan);
                        return makeErrorExpr(fullSpan);
                    }
                    const TypeId selfTy =
                        (gm.decl->selfKind == ast::SelfKind::Ref)
                            ? program_.types.getPointer(ownerTy, false)
                            : ((gm.decl->selfKind == ast::SelfKind::MutRef)
                                   ? program_.types.getPointer(ownerTy, true)
                                   : ownerTy);
                    auto selfVal = checkExpr(*args[0], selfTy);
                    if (program_.types.isError(selfVal->type)) {
                        for (size_t i = 1; i < args.size(); ++i) {
                            if (args[i]) (void)checkExpr(*args[i], std::nullopt);
                        }
                        return makeErrorExpr(fullSpan);
                    }
                    if (!program_.types.isNever(selfVal->type) && selfVal->type != selfTy) {
                        diags_.error("E2026",
                                     "argument 1 of '" + memberName + "': expected '" +
                                         program_.types.format(selfTy) + "', found '" +
                                         program_.types.format(selfVal->type) + "'",
                                     selfVal->span, {}, mismatchHelp(selfTy, selfVal->type));
                        for (size_t i = 1; i < args.size(); ++i) {
                            if (args[i]) (void)checkExpr(*args[i], std::nullopt);
                        }
                        return makeErrorExpr(fullSpan);
                    }
                    std::vector<const ast::Expr *> restArgs(args.begin() + 1, args.end());
                    return checkGenericFnCall(gm.ownerModId, *gm.decl, gm.ownerBindings, ownerTy,
                                              std::move(selfVal), memberTypeArgs, restArgs,
                                              expected, memberSpan, fullSpan);
                }
                return checkGenericFnCall(gm.ownerModId, *gm.decl, gm.ownerBindings, ownerTy,
                                          nullptr, memberTypeArgs, args, expected, memberSpan,
                                          fullSpan, argNames, argNameSpans);
            }
        }
        if (auto tIt = typeMethods_.find(ownerTy); tIt != typeMethods_.end()) {
            if (auto mIt = tIt->second.find(memberName); mIt != tIt->second.end()) {
                const MethodInfo mInfo = mIt->second;
                if (!memberTypeArgs.empty()) {
                    diags_.error("E2101",
                                 "method '" + memberName + "' on '" +
                                     program_.types.format(ownerTy) +
                                     "' is not generic and takes no type arguments",
                                 memberSpan);
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                if (!mInfo.isPub && mInfo.ownerModule != currentModId_) {
                    diags_.error("E2093",
                                 "method '" + memberName + "' on '" +
                                     program_.types.format(ownerTy) + "' is private",
                                 memberSpan, {DiagnosticNote{"method declared here", mInfo.span}},
                                 {"mark the method 'pub fn' inside 'on " +
                                  program_.types.format(ownerTy) + "'"});
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                return checkDirectFnCall(mInfo.fnId, memberSpan, args, fullSpan, argNames,
                                         argNameSpans);
            }
        }
        // Fallback: trait associated functions / methods implemented for `ownerTy`.
        ensureAllGenericTraitImplsFor(ownerTy);
        std::vector<std::pair<TraitId, MethodInfo>> traitMatches;
        if (auto tiIt = typeImplementedTraits_.find(ownerTy);
            tiIt != typeImplementedTraits_.end()) {
            const auto traitIds = tiIt->second;
            for (TraitId tid : traitIds) {
                auto implIt = traitImpls_.find(makeTraitImplKey(ownerTy, tid));
                if (implIt == traitImpls_.end()) continue;
                if (auto mIt = implIt->second.methods.find(memberName);
                    mIt != implIt->second.methods.end()) {
                    traitMatches.emplace_back(tid, mIt->second);
                }
            }
        }
        if (traitMatches.size() > 1) {
            diags_.error("E2127",
                         "ambiguous associated call '" + program_.types.format(ownerTy) +
                             "::" + memberName + "': implemented by multiple traits",
                         memberSpan);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (traitMatches.size() == 1) {
            if (traitMatches[0].first == dropTraitId_ && memberName == "drop") {
                diags_.error("E2132",
                             "explicit call to 'Drop::drop' is not allowed", memberSpan, {},
                             {"values implementing 'Drop' are dropped automatically when leaving scope"});
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            if (!memberTypeArgs.empty()) {
                diags_.error("E2101",
                             "method '" + memberName + "' is not generic and takes no type arguments",
                             memberSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            return checkDirectFnCall(traitMatches[0].second.fnId, memberSpan, args, fullSpan);
        }
        return std::nullopt;
    };

    auto tryExplicitTraitCall = [&](TraitId traitId, const std::string &memberName,
                                    const std::vector<ast::TypeExprPtr> &memberTypeArgs,
                                    Span traitSpan, Span memberSpan) -> hir::ExprPtr {
        if (traitId == dropTraitId_ && memberName == "drop") {
            diags_.error("E2132", "explicit call to 'Drop::drop' is not allowed", memberSpan, {},
                         {"values implementing 'Drop' are dropped automatically when leaving scope"});
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        const TraitInfo &tInfo = traits_[traitId];
        const ast::FnDecl *tmDecl = nullptr;
        for (const auto &tm : tInfo.decl->methods) {
            if (tm.name == memberName) {
                tmDecl = &tm;
                break;
            }
        }
        if (!tmDecl) {
            diags_.error("E2123",
                         "trait '" + tInfo.name + "' has no method named '" + memberName + "'",
                         memberSpan);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (tmDecl->selfKind == ast::SelfKind::None) {
            diags_.error("E2102",
                         "associated trait method '" + tInfo.name + "::" + memberName +
                             "' has no 'self' receiver to infer implementing type; call it via "
                             "'Type::" +
                             memberName + "(...)'",
                         traitSpan);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (args.empty()) {
            diags_.error("E2025",
                         "trait method '" + tInfo.name + "::" + memberName +
                             "' expects a receiver argument",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        if (!memberTypeArgs.empty()) {
            diags_.error("E2101", "explicit trait call does not support method type arguments here",
                         memberSpan);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        auto firstArg = checkExpr(*args[0], std::nullopt);
        if (program_.types.isError(firstArg->type)) {
            for (size_t i = 1; i < args.size(); ++i) (void)checkExpr(*args[i], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        TypeId baseTy = firstArg->type;
        if ((tmDecl->selfKind == ast::SelfKind::Ref || tmDecl->selfKind == ast::SelfKind::MutRef) &&
            program_.types.isPointer(baseTy)) {
            baseTy = program_.types.get(baseTy).ptrInfo.pointee;
        }
        if (!ensureTypeSatisfiesTrait(baseTy, traitId, traitSpan, true)) {
            for (size_t i = 1; i < args.size(); ++i) (void)checkExpr(*args[i], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const auto &impl = traitImpls_.at(makeTraitImplKey(baseTy, traitId));
        auto mIt = impl.methods.find(memberName);
        if (mIt == impl.methods.end()) {
            diags_.error("E2121",
                         "method '" + memberName + "' not implemented on '" +
                             program_.types.format(baseTy) + "'",
                         memberSpan);
            for (size_t i = 1; i < args.size(); ++i) (void)checkExpr(*args[i], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const hir::FnId fnId = mIt->second.fnId;
        const std::vector<TypeId> calleeParamTypes = program_.functions[fnId].paramTypes;
        const TypeId calleeRetTy = program_.functions[fnId].returnType;
        const std::string calleeName = program_.functions[fnId].name;
        const Span calleeDeclSpan = program_.functions[fnId].span;
        if (args.size() != calleeParamTypes.size()) {
            diags_.error("E2025",
                         "method '" + calleeName + "' expects " +
                             std::to_string(calleeParamTypes.size()) + " argument(s), found " +
                             std::to_string(args.size()),
                         fullSpan, {DiagnosticNote{"method declared here", calleeDeclSpan}});
            for (size_t i = 1; i < args.size(); ++i) (void)checkExpr(*args[i], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        // Coerce *mut T -> ^T on arg 0 if needed.
        if (firstArg->type != calleeParamTypes[0]) {
            if (program_.types.isPointer(firstArg->type) &&
                program_.types.isPointer(calleeParamTypes[0]) &&
                !program_.types.get(calleeParamTypes[0]).ptrInfo.isMutable &&
                program_.types.get(firstArg->type).ptrInfo.pointee ==
                    program_.types.get(calleeParamTypes[0]).ptrInfo.pointee) {
                const Span sp = firstArg->span;
                firstArg = std::make_unique<hir::Expr>(hir::Expr{
                    hir::CastExpr{std::move(firstArg), calleeParamTypes[0]},
                    calleeParamTypes[0],
                    sp,
                });
            } else {
                diags_.error("E2026",
                             "argument 1 of '" + calleeName + "': expected '" +
                                 program_.types.format(calleeParamTypes[0]) + "', found '" +
                                 program_.types.format(firstArg->type) + "'",
                             firstArg->span, {},
                             mismatchHelp(calleeParamTypes[0], firstArg->type));
                for (size_t i = 1; i < args.size(); ++i) (void)checkExpr(*args[i], std::nullopt);
                return makeErrorExpr(fullSpan);
            }
        }
        std::vector<hir::ExprPtr> hirArgs;
        hirArgs.reserve(args.size());
        bool anyDiv = program_.types.isNever(firstArg->type);
        bool hadErr = false;
        hirArgs.push_back(std::move(firstArg));
        for (size_t i = 1; i < args.size(); ++i) {
            auto ca = checkExpr(*args[i], calleeParamTypes[i]);
            if (program_.types.isError(ca->type)) {
                hadErr = true;
            } else if (program_.types.isNever(ca->type)) {
                anyDiv = true;
            } else if (!program_.types.isError(calleeParamTypes[i]) &&
                       ca->type != calleeParamTypes[i]) {
                diags_.error("E2026",
                             "argument " + std::to_string(i + 1) + " of '" + calleeName +
                                 "': expected '" + program_.types.format(calleeParamTypes[i]) +
                                 "', found '" + program_.types.format(ca->type) + "'",
                             ca->span, {}, mismatchHelp(calleeParamTypes[i], ca->type));
                hadErr = true;
            }
            hirArgs.push_back(std::move(ca));
        }
        if (hadErr) return makeErrorExpr(fullSpan);
        if (curFn().isConst && !program_.functions[fnId].isConst) {
            diags_.error("E2078",
                         "cannot call non-const trait method '" + calleeName +
                             "' in constant context",
                         memberSpan);
            return makeErrorExpr(fullSpan);
        }
        const TypeId resTy = anyDiv ? TypeRegistry::kNever : calleeRetTy;
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::CallExpr{fnId, std::move(hirArgs)}, resTy, fullSpan});
    };

    auto callGenericChoiceMember = [&](const GenericChoiceTemplate &gch,
                                       const std::vector<ast::TypeExprPtr> &typeArgs,
                                       const std::string &memberName,
                                       const std::vector<ast::TypeExprPtr> &memberTypeArgs,
                                       Span typeSpan, Span memberSpan) -> hir::ExprPtr {
        const ast::ChoiceDecl &decl = *gch.decl;
        const size_t nParams = decl.typeParams.size();

        // Check if `memberName` is a variant of `decl`.
        const ast::ChoiceVariantDecl *matchedVar = nullptr;
        uint32_t matchedVarIdx = 0;
        for (uint32_t vi = 0; vi < decl.variants.size(); ++vi) {
            if (decl.variants[vi].name == memberName) {
                matchedVar = &decl.variants[vi];
                matchedVarIdx = vi;
                break;
            }
        }
        if (matchedVar != nullptr) {
            if (!memberTypeArgs.empty()) {
                diags_.error("E2101",
                             "variant '" + memberName + "' does not take generic type arguments",
                             memberSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            std::vector<std::optional<TypeId>> inf(nParams, std::nullopt);
            if (!typeArgs.empty()) {
                if (typeArgs.size() != nParams) {
                    diags_.error("E2101",
                                 "generic choice '" + decl.name + "' expects " +
                                     std::to_string(nParams) + " type argument(s), found " +
                                     std::to_string(typeArgs.size()),
                                 typeSpan);
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                for (size_t i = 0; i < nParams; ++i) {
                    const TypeId t =
                        typeArgs[i] ? resolveType(*typeArgs[i]) : TypeRegistry::kError;
                    if (program_.types.isError(t)) {
                        evalArgsOnError();
                        return makeErrorExpr(fullSpan);
                    }
                    inf[i] = t;
                }
            } else if (expected.has_value() && program_.types.isChoice(*expected)) {
                const ChoiceDef &cd =
                    program_.types.getChoice(program_.types.get(*expected).choiceId);
                if (cd.isGenericInstantiation && cd.genericOriginMod == gch.modId &&
                    cd.genericOriginName == decl.name && cd.genericTypeArgs.size() == nParams) {
                    for (size_t i = 0; i < nParams; ++i) inf[i] = cd.genericTypeArgs[i];
                }
            }
            bool allKnown = true;
            for (const auto &opt : inf) {
                if (!opt.has_value()) {
                    allKnown = false;
                    break;
                }
            }
            if (allKnown) {
                std::vector<TypeId> concreteArgs;
                concreteArgs.reserve(nParams);
                for (const auto &opt : inf) concreteArgs.push_back(*opt);
                const ChoiceId cid = instantiateChoice(gch, concreteArgs, typeSpan);
                if (cid == kInvalidChoiceId) {
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                return checkChoiceTupleLit(cid, memberName, memberSpan, args, fullSpan);
            }
            // Infer missing type parameters from tuple payload argument (checking it once).
            if (matchedVar->kind != VariantKind::Tuple) {
                std::string form = decl.name + "::" + matchedVar->name +
                                   (matchedVar->kind == VariantKind::Record ? " { ... }" : "");
                diags_.error("E2084",
                             "mismatched construction form for variant '" + decl.name + "::" +
                                 matchedVar->name + "'",
                             fullSpan, {DiagnosticNote{"variant declared here", matchedVar->span}},
                             {"construct this variant as '" + form + "'"});
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            if (args.size() != 1) {
                diags_.error("E2084",
                             "tuple variant '" + decl.name + "::" + matchedVar->name +
                                 "' expects exactly 1 payload argument, found " +
                                 std::to_string(args.size()),
                             fullSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            auto payloadVal = checkExpr(*args[0], std::nullopt);
            if (program_.types.isError(payloadVal->type)) return makeErrorExpr(fullSpan);
            if (matchedVar->tuplePayloadType) {
                (void)unifyTypePattern(*matchedVar->tuplePayloadType, payloadVal->type,
                                       decl.typeParams, gch.modId, inf, {});
            }
            std::vector<TypeId> concreteArgs;
            concreteArgs.reserve(nParams);
            for (size_t i = 0; i < nParams; ++i) {
                if (!inf[i].has_value() || program_.types.isError(*inf[i])) {
                    if (program_.types.isNever(payloadVal->type)) {
                        hir::BlockExpr blk;
                        const Span sp = payloadVal->span;
                        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(payloadVal)}, sp});
                        return std::make_unique<hir::Expr>(
                            hir::Expr{std::move(blk), TypeRegistry::kNever, fullSpan});
                    }
                    diags_.error("E2102",
                                 "cannot infer generic type parameter '" + decl.typeParams[i].name +
                                     "' for choice '" + decl.name + "'",
                                 typeSpan, {},
                                 {"specify explicit type arguments, e.g. '" + decl.name +
                                  "::<i64>::" + memberName + "(...)' or add a type annotation"});
                    return makeErrorExpr(fullSpan);
                }
                concreteArgs.push_back(*inf[i]);
            }
            const ChoiceId cid = instantiateChoice(gch, concreteArgs, typeSpan);
            if (cid == kInvalidChoiceId) return makeErrorExpr(fullSpan);
            const ChoiceDef chCopy = program_.types.getChoice(cid);
            const ChoiceVariantInfo &vInfo = chCopy.variants[matchedVarIdx];
            const bool diverges = program_.types.isNever(payloadVal->type);
            if (!diverges && !program_.types.isError(vInfo.tuplePayloadType) &&
                payloadVal->type != vInfo.tuplePayloadType) {
                diags_.error("E2020",
                             "mismatched payload type for '" + chCopy.name + "::" + vInfo.name +
                                 "': expected '" + program_.types.format(vInfo.tuplePayloadType) +
                                 "', found '" + program_.types.format(payloadVal->type) + "'",
                             payloadVal->span, {},
                             mismatchHelp(vInfo.tuplePayloadType, payloadVal->type));
                return makeErrorExpr(fullSpan);
            }
            hir::ChoiceLitExpr hirLit;
            hirLit.choiceId = cid;
            hirLit.variantIndex = matchedVarIdx;
            hirLit.tuplePayload = std::move(payloadVal);
            const TypeId resultTy = diverges ? TypeRegistry::kNever : chCopy.typeId;
            return std::make_unique<hir::Expr>(hir::Expr{std::move(hirLit), resultTy, fullSpan});
        }

        // Otherwise: associated function/method on the generic choice (`Option::<i64>::none()` or inferred).
        std::vector<std::optional<TypeId>> inf(nParams, std::nullopt);
        if (!typeArgs.empty()) {
            if (typeArgs.size() != nParams) {
                diags_.error("E2101",
                             "generic choice '" + decl.name + "' expects " +
                                 std::to_string(nParams) + " type argument(s), found " +
                                 std::to_string(typeArgs.size()),
                             typeSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            for (size_t i = 0; i < nParams; ++i) {
                const TypeId t = typeArgs[i] ? resolveType(*typeArgs[i]) : TypeRegistry::kError;
                if (program_.types.isError(t)) {
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                inf[i] = t;
            }
        } else {
            const ast::OnDecl *foundOn = nullptr;
            const ast::FnDecl *foundFn = nullptr;
            if (auto onIt = modules_[gch.modId].genericOnBlocks.find(decl.name);
                onIt != modules_[gch.modId].genericOnBlocks.end()) {
                for (const auto &onTpl : onIt->second) {
                    for (const auto &m : onTpl.decl->methods) {
                        if (m.name == memberName) {
                            foundOn = onTpl.decl;
                            foundFn = &m;
                            break;
                        }
                    }
                    if (foundFn) break;
                }
            }
            if (!foundFn) {
                diags_.error("E2083",
                             "choice '" + decl.name + "' has no variant or method named '" +
                                 memberName + "'",
                             memberSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            if (expected.has_value() && foundFn->returnType) {
                (void)unifyTypePattern(*foundFn->returnType, *expected, foundOn->typeParams,
                                       gch.modId, inf, {});
            }
            bool allKnown = true;
            for (const auto &opt : inf) {
                if (!opt.has_value()) {
                    allKnown = false;
                    break;
                }
            }
            if (!allKnown) {
                // Probe non-flexible arguments to infer owner type params.
                const size_t selfOff = (foundFn->selfKind != ast::SelfKind::None) ? 1U : 0U;
                std::vector<hir::ExprPtr> probed(args.size());
                if (selfOff == 1 && !args.empty()) {
                    probed[0] = checkExpr(*args[0], std::nullopt);
                    TypeId probeTy = probed[0]->type;
                    if (program_.types.isPointer(probeTy)) {
                        probeTy = program_.types.get(probeTy).ptrInfo.pointee;
                    }
                    if (program_.types.isChoice(probeTy)) {
                        const ChoiceDef &cd =
                            program_.types.getChoice(program_.types.get(probeTy).choiceId);
                        if (cd.isGenericInstantiation && cd.genericOriginMod == gch.modId &&
                            cd.genericOriginName == decl.name &&
                            cd.genericTypeArgs.size() == nParams) {
                            for (size_t i = 0; i < nParams; ++i) {
                                if (!inf[i].has_value()) inf[i] = cd.genericTypeArgs[i];
                            }
                        }
                    }
                }
                for (size_t i = 0; i < foundFn->params.size() && (i + selfOff) < args.size(); ++i) {
                    if (!foundFn->params[i].type) continue;
                    const ast::Expr *a = args[i + selfOff];
                    if (isUnsuffixedNumericTree(*a) ||
                        std::holds_alternative<ast::NullLitExpr>(a->node)) {
                        continue;
                    }
                    probed[i + selfOff] = checkExpr(*a, std::nullopt);
                    if (!program_.types.isError(probed[i + selfOff]->type)) {
                        (void)unifyTypePattern(*foundFn->params[i].type, probed[i + selfOff]->type,
                                               foundOn->typeParams, gch.modId, inf, {});
                    }
                }
                for (size_t i = 0; i < foundFn->params.size() && (i + selfOff) < args.size(); ++i) {
                    if (probed[i + selfOff] != nullptr || !foundFn->params[i].type) continue;
                    probed[i + selfOff] = checkExpr(*args[i + selfOff], std::nullopt);
                    if (!program_.types.isError(probed[i + selfOff]->type)) {
                        (void)unifyTypePattern(*foundFn->params[i].type, probed[i + selfOff]->type,
                                               foundOn->typeParams, gch.modId, inf, {});
                    }
                }
            }
        }
        std::vector<TypeId> concreteArgs;
        concreteArgs.reserve(nParams);
        for (size_t i = 0; i < nParams; ++i) {
            if (!inf[i].has_value() || program_.types.isError(*inf[i])) {
                diags_.error("E2102",
                             "cannot infer generic type parameter '" + decl.typeParams[i].name +
                                 "' for choice '" + decl.name + "'",
                             typeSpan, {},
                             {"specify explicit type arguments, e.g. '" + decl.name +
                              "::<i64>::" + memberName + "(...)'"});
                return makeErrorExpr(fullSpan);
            }
            concreteArgs.push_back(*inf[i]);
        }
        const ChoiceId cid = instantiateChoice(gch, concreteArgs, typeSpan);
        if (cid == kInvalidChoiceId) {
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        const TypeId ownerTy = program_.types.getChoice(cid).typeId;
        if (auto res = tryTypeAssocCall(ownerTy, memberName, memberTypeArgs, memberSpan)) {
            return std::move(*res);
        }
        diags_.error("E2083",
                     "choice '" + program_.types.format(ownerTy) +
                         "' has no variant or method named '" + memberName + "'",
                     memberSpan);
        evalArgsOnError();
        return makeErrorExpr(fullSpan);
    };

    auto callGenericRecordMember = [&](const GenericRecordTemplate &grec,
                                       const std::vector<ast::TypeExprPtr> &typeArgs,
                                       const std::string &memberName,
                                       const std::vector<ast::TypeExprPtr> &memberTypeArgs,
                                       Span typeSpan, Span memberSpan) -> hir::ExprPtr {
        const ast::RecordDecl &decl = *grec.decl;
        const size_t nParams = decl.typeParams.size();
        std::vector<std::optional<TypeId>> inf(nParams, std::nullopt);
        if (!typeArgs.empty()) {
            if (typeArgs.size() != nParams) {
                diags_.error("E2101",
                             "generic record '" + decl.name + "' expects " +
                                 std::to_string(nParams) + " type argument(s), found " +
                                 std::to_string(typeArgs.size()),
                             typeSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            for (size_t i = 0; i < nParams; ++i) {
                const TypeId t = typeArgs[i] ? resolveType(*typeArgs[i]) : TypeRegistry::kError;
                if (program_.types.isError(t)) {
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                inf[i] = t;
            }
        } else {
            const ast::OnDecl *foundOn = nullptr;
            const ast::FnDecl *foundFn = nullptr;
            if (auto onIt = modules_[grec.modId].genericOnBlocks.find(decl.name);
                onIt != modules_[grec.modId].genericOnBlocks.end()) {
                for (const auto &onTpl : onIt->second) {
                    for (const auto &m : onTpl.decl->methods) {
                        if (m.name == memberName) {
                            foundOn = onTpl.decl;
                            foundFn = &m;
                            break;
                        }
                    }
                    if (foundFn) break;
                }
            }
            if (!foundFn) {
                diags_.error("E2085",
                             "record '" + decl.name + "' has no associated function or method named '" +
                                 memberName + "'",
                             memberSpan);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            if (expected.has_value() && foundFn->returnType) {
                (void)unifyTypePattern(*foundFn->returnType, *expected, foundOn->typeParams,
                                       grec.modId, inf, {});
            }
            bool allKnown = true;
            for (const auto &opt : inf) {
                if (!opt.has_value()) {
                    allKnown = false;
                    break;
                }
            }
            if (!allKnown) {
                const size_t selfOff = (foundFn->selfKind != ast::SelfKind::None) ? 1U : 0U;
                std::vector<hir::ExprPtr> probed(args.size());
                if (selfOff == 1 && !args.empty()) {
                    probed[0] = checkExpr(*args[0], std::nullopt);
                    TypeId probeTy = probed[0]->type;
                    if (program_.types.isPointer(probeTy)) {
                        probeTy = program_.types.get(probeTy).ptrInfo.pointee;
                    }
                    if (program_.types.isRecord(probeTy)) {
                        const RecordDef &rd =
                            program_.types.getRecord(program_.types.get(probeTy).recordId);
                        if (rd.isGenericInstantiation && rd.genericOriginMod == grec.modId &&
                            rd.genericOriginName == decl.name &&
                            rd.genericTypeArgs.size() == nParams) {
                            for (size_t i = 0; i < nParams; ++i) {
                                if (!inf[i].has_value()) inf[i] = rd.genericTypeArgs[i];
                            }
                        }
                    }
                }
                for (size_t i = 0; i < foundFn->params.size() && (i + selfOff) < args.size(); ++i) {
                    if (!foundFn->params[i].type) continue;
                    const ast::Expr *a = args[i + selfOff];
                    if (isUnsuffixedNumericTree(*a) ||
                        std::holds_alternative<ast::NullLitExpr>(a->node)) {
                        continue;
                    }
                    probed[i + selfOff] = checkExpr(*a, std::nullopt);
                    if (!program_.types.isError(probed[i + selfOff]->type)) {
                        (void)unifyTypePattern(*foundFn->params[i].type, probed[i + selfOff]->type,
                                               foundOn->typeParams, grec.modId, inf, {});
                    }
                }
                for (size_t i = 0; i < foundFn->params.size() && (i + selfOff) < args.size(); ++i) {
                    if (probed[i + selfOff] != nullptr || !foundFn->params[i].type) continue;
                    probed[i + selfOff] = checkExpr(*args[i + selfOff], std::nullopt);
                    if (!program_.types.isError(probed[i + selfOff]->type)) {
                        (void)unifyTypePattern(*foundFn->params[i].type, probed[i + selfOff]->type,
                                               foundOn->typeParams, grec.modId, inf, {});
                    }
                }
            }
        }
        std::vector<TypeId> concreteArgs;
        concreteArgs.reserve(nParams);
        for (size_t i = 0; i < nParams; ++i) {
            if (!inf[i].has_value() || program_.types.isError(*inf[i])) {
                diags_.error("E2102",
                             "cannot infer generic type parameter '" + decl.typeParams[i].name +
                                 "' for record '" + decl.name + "'",
                             typeSpan, {},
                             {"specify explicit type arguments, e.g. '" + decl.name +
                              "::<i64>::" + memberName + "(...)'"});
                return makeErrorExpr(fullSpan);
            }
            concreteArgs.push_back(*inf[i]);
        }
        const RecordId rid = instantiateRecord(grec, concreteArgs, typeSpan);
        if (rid == kInvalidRecordId) {
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        const TypeId ownerTy = program_.types.getRecord(rid).typeId;
        if (auto res = tryTypeAssocCall(ownerTy, memberName, memberTypeArgs, memberSpan)) {
            return std::move(*res);
        }
        diags_.error("E2085",
                     "record '" + program_.types.format(ownerTy) +
                         "' has no associated function or method named '" + memberName + "'",
                     memberSpan);
        evalArgsOnError();
        return makeErrorExpr(fullSpan);
    };

    if (path.size() == 2) {
        // 0. Generic type parameter, `Self`, or primitive type associated call: `T::default()`, `Self::make(...)`, `i64::zero()`.
        if (auto tpIt = typeParamBindings_.find(path[0]); tpIt != typeParamBindings_.end()) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101",
                             "type parameter '" + path[0] + "' cannot take type arguments",
                             pathSpans[0]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            const TypeId concreteTy = tpIt->second;
            if (program_.types.isChoice(concreteTy)) {
                const ChoiceId cid = program_.types.get(concreteTy).choiceId;
                const ChoiceDef &ch = program_.types.getChoice(cid);
                for (const auto &v : ch.variants) {
                    if (v.name == path[1]) {
                        return checkChoiceTupleLit(cid, path[1], pathSpans[1], args, fullSpan);
                    }
                }
            }
            if (auto res = tryTypeAssocCall(concreteTy, path[1], segArgs(1), pathSpans[1])) {
                return std::move(*res);
            }
            diags_.error("E2085",
                         "type '" + program_.types.format(concreteTy) +
                             "' has no associated function or method named '" + path[1] + "'",
                         pathSpans[1]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto primTy = lookupPrimitiveType(path[0])) {
            if (auto res = tryTypeAssocCall(*primTy, path[1], segArgs(1), pathSpans[1])) {
                return std::move(*res);
            }
            diags_.error("E2085",
                         "type '" + path[0] + "' has no associated function or method named '" +
                             path[1] + "'",
                         pathSpans[1]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }

        // 1. Module-qualified function call: `mod::fn(args)` or `mod::gfn::<T>(args)`
        if (lookupModuleAlias(path[0]).has_value()) {
            const size_t errsBefore = diags_.errorCount();
            if (auto gid = lookupVisibleGlobal(path[0], path[1], pathSpans[1], false)) {
                if (!segArgs(1).empty()) {
                    diags_.error("E2101", "global variable '" + path[1] + "' is not generic",
                                 pathSpans[1]);
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                const TypeId gTy = program_.externGlobals[*gid].type;
                auto calleeExpr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::GlobalRef{*gid}, gTy, pathSpans[1]});
                return checkIndirectCall(std::move(calleeExpr), args, fullSpan);
            }
            auto fnIdOpt = lookupVisibleFn(path[0], path[1], pathSpans[1]);
            if (fnIdOpt.has_value()) {
                if (!segArgs(1).empty()) {
                    diags_.error("E2101",
                                 "function '" + path[1] +
                                     "' is not generic and takes no type arguments",
                                 pathSpans[1]);
                    evalArgsOnError();
                    return makeErrorExpr(fullSpan);
                }
                return checkDirectFnCall(*fnIdOpt, pathSpans[1], args, fullSpan, argNames,
                                         argNameSpans);
            }
            if (diags_.errorCount() == errsBefore) {
                if (auto gfn = lookupVisibleGenericFn(path[0], path[1], pathSpans[1])) {
                    return checkGenericFnCall(gfn->modId, *gfn->decl, {}, TypeRegistry::kError,
                                              nullptr, segArgs(1), args, expected, pathSpans[1],
                                              fullSpan, argNames, argNameSpans);
                }
            }
            if (diags_.errorCount() == errsBefore) {
                diags_.error("E2024",
                             "module '" + path[0] + "' has no function named '" + path[1] + "'",
                             pathSpans[1]);
            }
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }

        // 2. Choice variant tuple construction OR choice associated function/method.
        if (auto cid = lookupVisibleChoice(std::nullopt, path[0], pathSpans[0], false)) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101", "choice '" + path[0] + "' is not generic", pathSpans[0]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            const ChoiceDef &ch = program_.types.getChoice(*cid);
            bool isVariant = false;
            for (const auto &v : ch.variants) {
                if (v.name == path[1]) {
                    isVariant = true;
                    break;
                }
            }
            if (isVariant) {
                return checkChoiceTupleLit(*cid, path[1], pathSpans[1], args, fullSpan);
            }
            if (auto res = tryTypeAssocCall(ch.typeId, path[1], segArgs(1), pathSpans[1])) {
                return std::move(*res);
            }
            diags_.error("E2083",
                         "choice '" + path[0] + "' has no variant or method named '" + path[1] +
                             "'",
                         pathSpans[1]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto gch = lookupVisibleGenericChoice(std::nullopt, path[0], pathSpans[0], false)) {
            return callGenericChoiceMember(*gch, segArgs(0), path[1], segArgs(1), pathSpans[0],
                                           pathSpans[1]);
        }

        // 3. Record associated function/method: `Record::func(args)` or `Pair::<A, B>::make(...)`
        if (auto rid = lookupVisibleRecord(std::nullopt, path[0], pathSpans[0], false)) {
            if (!segArgs(0).empty()) {
                diags_.error("E2101", "record '" + path[0] + "' is not generic", pathSpans[0]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            const TypeId recTy = program_.types.getRecord(*rid).typeId;
            if (auto res = tryTypeAssocCall(recTy, path[1], segArgs(1), pathSpans[1])) {
                return std::move(*res);
            }
            diags_.error("E2085",
                         "record '" + path[0] + "' has no associated function or method named '" +
                             path[1] + "'",
                         pathSpans[1]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto grec = lookupVisibleGenericRecord(std::nullopt, path[0], pathSpans[0], false)) {
            return callGenericRecordMember(*grec, segArgs(0), path[1], segArgs(1), pathSpans[0],
                                           pathSpans[1]);
        }

        // 4. Explicit trait disambiguation call: `Trait::method(recv, args...)`
        if (auto tid = lookupVisibleTrait(std::nullopt, path[0], pathSpans[0], false)) {
            return tryExplicitTraitCall(*tid, path[1], segArgs(1), pathSpans[0], pathSpans[1]);
        }

        diags_.error("E2024", "unknown module, record, choice, or trait '" + path[0] + "'",
                     pathSpans[0]);
        evalArgsOnError();
        return makeErrorExpr(fullSpan);
    }

    if (path.size() == 3) {
        if (!lookupModuleAlias(path[0]).has_value()) {
            diags_.error("E2024", "unknown module alias '" + path[0] + "'", pathSpans[0]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        const size_t errsBefore = diags_.errorCount();
        if (auto cid = lookupVisibleChoice(path[0], path[1], pathSpans[1])) {
            if (!segArgs(1).empty()) {
                diags_.error("E2101", "choice '" + path[1] + "' is not generic", pathSpans[1]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            const ChoiceDef &ch = program_.types.getChoice(*cid);
            bool isVariant = false;
            for (const auto &v : ch.variants) {
                if (v.name == path[2]) {
                    isVariant = true;
                    break;
                }
            }
            if (isVariant) {
                return checkChoiceTupleLit(*cid, path[2], pathSpans[2], args, fullSpan);
            }
            if (auto res = tryTypeAssocCall(ch.typeId, path[2], segArgs(2), pathSpans[2])) {
                return std::move(*res);
            }
            diags_.error("E2083",
                         "choice '" + path[1] + "' has no variant or method named '" + path[2] +
                             "'",
                         pathSpans[2]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (diags_.errorCount() > errsBefore) {
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto gch = lookupVisibleGenericChoice(path[0], path[1], pathSpans[1])) {
            return callGenericChoiceMember(*gch, segArgs(1), path[2], segArgs(2), pathSpans[1],
                                           pathSpans[2]);
        }
        if (diags_.errorCount() > errsBefore) {
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto rid = lookupVisibleRecord(path[0], path[1], pathSpans[1])) {
            if (!segArgs(1).empty()) {
                diags_.error("E2101", "record '" + path[1] + "' is not generic", pathSpans[1]);
                evalArgsOnError();
                return makeErrorExpr(fullSpan);
            }
            const TypeId recTy = program_.types.getRecord(*rid).typeId;
            if (auto res = tryTypeAssocCall(recTy, path[2], segArgs(2), pathSpans[2])) {
                return std::move(*res);
            }
            diags_.error("E2085",
                         "record '" + path[1] + "' has no associated function or method named '" +
                             path[2] + "'",
                         pathSpans[2]);
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (diags_.errorCount() > errsBefore) {
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto grec = lookupVisibleGenericRecord(path[0], path[1], pathSpans[1])) {
            return callGenericRecordMember(*grec, segArgs(1), path[2], segArgs(2), pathSpans[1],
                                           pathSpans[2]);
        }
        if (diags_.errorCount() > errsBefore) {
            evalArgsOnError();
            return makeErrorExpr(fullSpan);
        }
        if (auto tid = lookupVisibleTrait(path[0], path[1], pathSpans[1])) {
            return tryExplicitTraitCall(*tid, path[2], segArgs(2), pathSpans[1], pathSpans[2]);
        }
        if (diags_.errorCount() == errsBefore) {
            diags_.error("E2024",
                         "module '" + path[0] + "' has no record, choice, or trait named '" +
                             path[1] + "'",
                         pathSpans[1]);
        }
        evalArgsOnError();
        return makeErrorExpr(fullSpan);
    }

    diags_.error("E2024", "invalid qualified call path", fullSpan);
    evalArgsOnError();
    return makeErrorExpr(fullSpan);
}

hir::ExprPtr SemanticAnalyzer::checkBlock(const ast::BlockExpr &block,
                                          std::optional<TypeId> expected) {
    pushScope();
    const uint32_t savedCleanupDepth = activeCleanupDepth_;
    if (block.isCritical) {
        ++inCriticalDepth_;
    }

    hir::BlockExpr hirBlock;
    hirBlock.isTrusted = block.isTrusted;
    hirBlock.isCritical = block.isCritical;
    std::optional<Span> divergeSpan;
    bool warnedUnreachable = false;

    for (const auto &stmt : block.stmts) {
        if (!stmt) continue;
        if (divergeSpan.has_value() && !warnedUnreachable && inCriticalDepth_ == 0) {
            warnedUnreachable = true;
            diags_.warning("W2004", "unreachable statement", stmt->span,
                           {DiagnosticNote{"any code following this diverging expression is unreachable",
                                           *divergeSpan}});
        }

        if (const auto *b = std::get_if<ast::BindingStmt>(&stmt->node)) {
            std::optional<TypeId> annType;
            if (b->typeAnn) {
                annType = resolveType(*b->typeAnn);
                if (program_.types.isNever(*annType)) {
                    diags_.error("E2027", "local binding cannot have explicit type 'never'",
                                 b->typeAnn->span);
                } else if (program_.types.isZone(*annType)) {
                    diags_.error("E4006", "local binding cannot have type 'zone'", b->typeAnn->span);
                } else {
                    (void)checkNotOpaqueByValue(*annType, b->typeAnn->span, "local binding");
                }
            }
            auto init = checkExpr(*b->init, annType);
            TypeId bindingType = init->type;
            if (annType.has_value()) {
                if (!program_.types.isError(*annType) && !program_.types.isError(init->type) &&
                    !program_.types.isNever(init->type) && init->type != *annType) {
                    if (canImplicitlyCoerce(init->type, *annType)) {
                        init = coerceExpr(std::move(init), *annType);
                    } else {
                        diags_.error("E2020",
                                     "mismatched type in binding '" + b->name + "': expected '" +
                                         program_.types.format(*annType) + "', found '" +
                                         program_.types.format(init->type) + "'",
                                     init->span, {}, mismatchHelp(*annType, init->type));
                    }
                }
                bindingType = *annType;
            } else if (program_.types.isNever(bindingType)) {
                bindingType = TypeRegistry::kUnit;
            }

            if (program_.types.isNever(init->type) && !divergeSpan.has_value()) {
                divergeSpan = init->span;
            }

            const hir::LocalId loc =
                declareLocal(b->name, bindingType, b->isMutable, false, 0, b->nameSpan);
            hirBlock.stmts.push_back(hir::Stmt{hir::BindingStmt{loc, std::move(init)}, stmt->span});
        } else if (const auto *td = std::get_if<ast::TupleDestructStmt>(&stmt->node)) {
            std::optional<TypeId> annType;
            if (td->typeAnn) {
                annType = resolveType(*td->typeAnn);
                if (!program_.types.isError(*annType) && !program_.types.isTuple(*annType)) {
                    diags_.error("E2020",
                                 "tuple destructuring type annotation must be a tuple type, found '" +
                                     program_.types.format(*annType) + "'",
                                 td->typeAnn->span);
                }
            }
            auto init = checkExpr(*td->init, annType);
            TypeId initTy = init->type;
            if (annType.has_value() && !program_.types.isError(*annType) &&
                !program_.types.isError(initTy) && !program_.types.isNever(initTy) &&
                initTy != *annType) {
                if (canImplicitlyCoerce(initTy, *annType)) {
                    init = coerceExpr(std::move(init), *annType);
                } else {
                    diags_.error("E2020",
                                 "mismatched type in tuple destructuring: expected '" +
                                     program_.types.format(*annType) + "', found '" +
                                     program_.types.format(initTy) + "'",
                                 init->span, {}, mismatchHelp(*annType, initTy));
                }
                initTy = *annType;
            }
            if (program_.types.isNever(init->type) && !divergeSpan.has_value()) {
                divergeSpan = init->span;
            }
            const hir::LocalId tmpLoc = declareLocal("$tup_" + std::to_string(curFn().locals.size()),
                                                     initTy, false, false, 0, stmt->span);
            localUsage_[tmpLoc].read = true;
            hirBlock.stmts.push_back(
                hir::Stmt{hir::BindingStmt{tmpLoc, std::move(init)}, stmt->span});
            if (!program_.types.isError(initTy) && !program_.types.isNever(initTy)) {
                lowerTupleDestruct(hirBlock, tmpLoc, initTy, td->items, stmt->span);
            }
        } else if (const auto *e = std::get_if<ast::ExprStmt>(&stmt->node)) {
            auto checked = checkExpr(*e->expr, std::nullopt);
            if (program_.types.isNever(checked->type) && !divergeSpan.has_value()) {
                divergeSpan = checked->span;
            }
            // Warn on silently discarded fallible Outcome[T, E] values (`W2009`)
            if (!program_.types.isError(checked->type) && program_.types.isChoice(checked->type) &&
                !std::holds_alternative<ast::AssignExpr>(e->expr->node)) {
                const ChoiceDef &ch =
                    program_.types.getChoice(program_.types.get(checked->type).choiceId);
                bool hasOk = false;
                bool hasErr = false;
                if (ch.variants.size() == 2) {
                    for (const auto &v : ch.variants) {
                        if (v.name == "Ok" && v.kind == VariantKind::Tuple) hasOk = true;
                        else if (v.name == "Err" && v.kind == VariantKind::Tuple) hasErr = true;
                    }
                }
                if (hasOk && hasErr) {
                    diags_.warning(
                        "W2009",
                        "unused '" + ch.name + "' result that must be handled",
                        stmt->span, {},
                        {"propagate with '?', handle with 'or |e| { ... }' or 'match', or "
                         "explicitly discard with '_ := ...'"});
                }
            }
            hirBlock.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(checked)}, stmt->span});
        } else if (const auto *ed = std::get_if<ast::ErrDeferStmt>(&stmt->node)) {
            const auto &tr = program_.types;
            const TypeId fnRetTy = curFn().returnType;
            bool retIsOutcome = false;
            bool retIsMaybe = false;
            TypeId errPayloadTy = TypeRegistry::kError;
            if (tr.isChoice(fnRetTy)) {
                const ChoiceDef &retCh = tr.getChoice(tr.get(fnRetTy).choiceId);
                bool hasOk = false, hasErr = false, hasSome = false, hasNone = false;
                for (const auto &v : retCh.variants) {
                    if (v.name == "Ok" && v.kind == VariantKind::Tuple) hasOk = true;
                    else if (v.name == "Err" && v.kind == VariantKind::Tuple) {
                        hasErr = true;
                        errPayloadTy = v.tuplePayloadType;
                    } else if (v.name == "Some" && v.kind == VariantKind::Tuple) hasSome = true;
                    else if (v.name == "None" && v.kind == VariantKind::Unit) hasNone = true;
                }
                retIsOutcome = (retCh.variants.size() == 2 && hasOk && hasErr);
                retIsMaybe = (retCh.variants.size() == 2 && hasSome && hasNone);
            }
            if (!retIsOutcome && !retIsMaybe) {
                diags_.error("E2087",
                             "'errdefer' is only valid inside a function returning an 'Outcome' "
                             "or 'Maybe' choice, found '" +
                                 tr.format(fnRetTy) + "'",
                             stmt->span, {},
                             {"use regular 'defer' in functions without fallible return types"});
                continue;
            }
            std::optional<hir::LocalId> errBindLoc;
            pushScope();
            if (ed->errBindName.has_value()) {
                if (!retIsOutcome) {
                    diags_.error("E2087",
                                 "'errdefer |" + *ed->errBindName +
                                     "|' requires a function returning 'Outcome[T, E]' (not 'Maybe')",
                                 ed->errBindSpan, {},
                                 {"remove '|" + *ed->errBindName + "|' when using 'errdefer' in a 'Maybe' function"});
                } else {
                    const TypeId bindTy = typeNeedsDrop(errPayloadTy)
                                              ? program_.types.getPointer(errPayloadTy, false)
                                              : errPayloadTy;
                    const hir::LocalId lid =
                        declareLocal(*ed->errBindName, bindTy, false, false, 0, ed->errBindSpan);
                    localUsage_[lid].read = true;
                    errBindLoc = lid;
                }
            }
            ++deferDepth_;
            auto body = checkExpr(*ed->body, TypeRegistry::kUnit);
            --deferDepth_;
            popScope();
            if (!tr.isError(body->type) && !tr.isUnit(body->type) && !tr.isNever(body->type)) {
                diags_.error("E2088",
                             "'errdefer' body must have type 'unit', found '" +
                                 tr.format(body->type) + "'",
                             body->span, {},
                             {"add ';' inside the 'errdefer' body to discard its value"});
            }
            ++activeCleanupDepth_;
            hirBlock.stmts.push_back(
                hir::Stmt{hir::DeferStmt{std::move(body), /*isErrDefer=*/true, errBindLoc},
                          stmt->span});
        } else if (const auto *sa = std::get_if<ast::StaticAssertStmt>(&stmt->node)) {
            auto cv = evalConstExpr(*sa->condition, TypeRegistry::kBool);
            if (!cv.has_value()) {
                diags_.error("E2080",
                             "'static_assert' condition must be a compile-time constant 'bool' "
                             "expression",
                             sa->condition->span);
            } else if (cv->kind != ConstKind::Bool) {
                diags_.error("E2080",
                             "'static_assert' condition must evaluate to 'bool'",
                             sa->condition->span);
            } else if (!cv->boolVal) {
                std::string msg = sa->message.empty()
                                      ? "static assertion failed"
                                      : ("static assertion failed: " + sa->message);
                diags_.error("E2080", std::move(msg), stmt->span);
            }
        } else if (const auto *d = std::get_if<ast::DeferStmt>(&stmt->node)) {
            ++deferDepth_;
            hir::ExprPtr hirAction;
            if (d->condition) {
                auto cond = checkExpr(*d->condition, TypeRegistry::kBool);
                if (!program_.types.isError(cond->type) && !program_.types.isNever(cond->type) &&
                    !program_.types.isBool(cond->type)) {
                    diags_.error("E2028",
                                 "'defer if' condition must have type 'bool', found '" +
                                     program_.types.format(cond->type) + "'",
                                 cond->span);
                }
                auto body = checkExpr(*d->body, TypeRegistry::kUnit);
                if (!program_.types.isError(body->type) && !program_.types.isUnit(body->type) &&
                    !program_.types.isNever(body->type)) {
                    diags_.error("E2088",
                                 "'defer' body must have type 'unit', found '" +
                                     program_.types.format(body->type) + "'",
                                 body->span, {},
                                 {"add ';' inside the 'defer' body to discard its value"});
                }
                const TypeId actTy = program_.types.isNever(cond->type) ? TypeRegistry::kNever
                                                                        : TypeRegistry::kUnit;
                hirAction = std::make_unique<hir::Expr>(
                    hir::Expr{hir::IfExpr{std::move(cond), std::move(body), nullptr, {}}, actTy,
                              stmt->span});
            } else {
                auto body = checkExpr(*d->body, TypeRegistry::kUnit);
                if (!program_.types.isError(body->type) && !program_.types.isUnit(body->type) &&
                    !program_.types.isNever(body->type)) {
                    diags_.error("E2088",
                                 "'defer' body must have type 'unit', found '" +
                                     program_.types.format(body->type) + "'",
                                 body->span, {},
                                 {"add ';' inside the 'defer' body to discard its value"});
                }
                hirAction = std::move(body);
            }
            --deferDepth_;
            ++activeCleanupDepth_;
            hirBlock.stmts.push_back(
                hir::Stmt{hir::DeferStmt{std::move(hirAction), false, hir::kInvalidLocalId}, stmt->span});
        }
    }

    TypeId blockType = TypeRegistry::kUnit;
    if (block.tail) {
        if (divergeSpan.has_value() && !warnedUnreachable && inCriticalDepth_ == 0) {
            warnedUnreachable = true;
            diags_.warning("W2004", "unreachable expression", block.tail->span,
                           {DiagnosticNote{"any code following this diverging expression is unreachable",
                                           *divergeSpan}});
        }
        hirBlock.tail = checkExpr(*block.tail, expected);
        if (program_.types.isError(hirBlock.tail->type)) {
            blockType = TypeRegistry::kError;
        } else if (divergeSpan.has_value()) {
            blockType = TypeRegistry::kNever;
        } else {
            blockType = hirBlock.tail->type;
        }
    } else if (divergeSpan.has_value()) {
        blockType = TypeRegistry::kNever;
    }

    if (block.isCritical && inCriticalDepth_ > 0) {
        --inCriticalDepth_;
    }
    activeCleanupDepth_ = savedCleanupDepth;
    popScope();
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirBlock), blockType, block.span});
}

bool SemanticAnalyzer::checkContractExprPure(const hir::Expr &expr, const char *attrName) {
    bool ok = true;
    auto walk = [&](const hir::Expr &cur, auto &&self) -> void {
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::AssignExpr> ||
                              std::is_same_v<T, hir::LoopExpr> ||
                              std::is_same_v<T, hir::BreakExpr> ||
                              std::is_same_v<T, hir::ContinueExpr> ||
                              std::is_same_v<T, hir::ReturnExpr> ||
                              std::is_same_v<T, hir::ZoneExpr> ||
                              std::is_same_v<T, hir::ZoneOpExpr> ||
                              std::is_same_v<T, hir::AsmExpr> ||
                              std::is_same_v<T, hir::DispatchExpr> ||
                              std::is_same_v<T, hir::JumpExpr> ||
                              std::is_same_v<T, hir::IndirectCallExpr>) {
                    diags_.error("E6009",
                                 std::string("contract '@") + attrName +
                                     "' expression must be pure and side-effect-free",
                                 cur.span);
                    ok = false;
                } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    diags_.error("E6009",
                                 std::string("contract '@") + attrName +
                                     "' cannot call functions; use pure arithmetic, logical, "
                                     "field, slice, or index expressions",
                                 cur.span);
                    ok = false;
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    if (n.kind == hir::IntrinsicKind::PtrWrite ||
                        n.kind == hir::IntrinsicKind::MemCopy ||
                        n.kind == hir::IntrinsicKind::MemMove ||
                        n.kind == hir::IntrinsicKind::MemSet ||
                        n.kind == hir::IntrinsicKind::DropInPlace ||
                        n.kind == hir::IntrinsicKind::Forget ||
                        n.kind == hir::IntrinsicKind::Trap) {
                        diags_.error("E6009",
                                     std::string("contract '@") + attrName +
                                         "' cannot invoke side-effecting intrinsic",
                                     cur.span);
                        ok = false;
                    }
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                     std::is_same_v<T, hir::AddrOfExpr> ||
                                     std::is_same_v<T, hir::DerefExpr>) {
                    if (n.operand) self(*n.operand, self);
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    if (n.lhs) self(*n.lhs, self);
                    if (n.rhs) self(*n.rhs, self);
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                     std::is_same_v<T, hir::TupleIndexExpr> ||
                                     std::is_same_v<T, hir::SlicePropExpr>) {
                    if (n.base) self(*n.base, self);
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.index) self(*n.index, self);
                } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.start) self(*n.start, self);
                    if (n.end) self(*n.end, self);
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    if (n.expr) self(*n.expr, self);
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    if (n.condition) self(*n.condition, self);
                    if (n.thenBranch) self(*n.thenBranch, self);
                    if (n.elseBranch) self(*n.elseBranch, self);
                } else if constexpr (std::is_same_v<T, hir::ContractPredExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::ForallExpr>) {
                    if (n.start) self(*n.start, self);
                    if (n.end) self(*n.end, self);
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr>) {
                    if (n.condition) self(*n.condition, self);
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    for (const auto &st : n.stmts) {
                        if (const auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                            if (bs->init) self(*bs->init, self);
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (es->expr) self(*es->expr, self);
                        } else {
                            diags_.error("E6009",
                                         std::string("contract '@") + attrName +
                                             "' cannot contain 'defer'",
                                         st.span);
                            ok = false;
                        }
                    }
                    if (n.tail) self(*n.tail, self);
                }
            },
            cur.node);
    };
    walk(expr, walk);
    return ok;
}

void SemanticAnalyzer::checkFnContracts(const ast::FnDecl &astFn, hir::Function &hirFn) {
    const auto savedUsage = localUsage_;
    const auto savedMoved = localMovedAt_;

    for (const auto &h : astFn.hints) {
        if (h.name == "requires") {
            if (!h.exprArg) continue;
            ++contractExprDepth_;
            auto e = checkExpr(*h.exprArg, TypeRegistry::kBool);
            --contractExprDepth_;
            if (!program_.types.isError(e->type) && !program_.types.isBool(e->type)) {
                diags_.error("E6009",
                             "'@requires(...)' condition must have type 'bool', found '" +
                                 program_.types.format(e->type) + "'",
                             e->span);
                continue;
            }
            if (checkContractExprPure(*e, "requires")) {
                hirFn.requiresContracts.push_back(std::move(e));
            }
        } else if (h.name == "ensures") {
            if (!h.exprArg) continue;
            pushScope();
            if (hirFn.ensuresResultLocal == hir::kInvalidLocalId) {
                hirFn.ensuresResultLocal =
                    declareLocal("result", hirFn.returnType, false, false, 0, h.span);
                localUsage_[hirFn.ensuresResultLocal].read = true;
            } else {
                scopes_.back()["result"] = hirFn.ensuresResultLocal;
            }
            ++contractExprDepth_;
            const bool prevEns = inEnsuresContract_;
            inEnsuresContract_ = true;
            auto e = checkExpr(*h.exprArg, TypeRegistry::kBool);
            inEnsuresContract_ = prevEns;
            --contractExprDepth_;
            popScope();
            if (!program_.types.isError(e->type) && !program_.types.isBool(e->type)) {
                diags_.error("E6009",
                             "'@ensures(...)' condition must have type 'bool', found '" +
                                 program_.types.format(e->type) + "'",
                             e->span);
                continue;
            }
            if (checkContractExprPure(*e, "ensures")) {
                hirFn.ensuresContracts.push_back(std::move(e));
            }
        }
    }

    // Restore usage/move state for original parameter locals so contracts don't alter move/unused
    // tracking on the function body.
    for (size_t i = 0; i < savedUsage.size() && i < localUsage_.size(); ++i) {
        localUsage_[i] = savedUsage[i];
    }
    for (size_t i = 0; i < savedMoved.size() && i < localMovedAt_.size(); ++i) {
        localMovedAt_[i] = savedMoved[i];
    }
    if (hirFn.ensuresResultLocal != hir::kInvalidLocalId &&
        hirFn.ensuresResultLocal < localUsage_.size()) {
        localUsage_[hirFn.ensuresResultLocal].read = true;
    }
}

void SemanticAnalyzer::checkLoopContracts(const std::vector<ast::HintAttr> &attrs,
                                          hir::LoopExpr &hirLoop) {
    if (attrs.empty()) return;
    const auto savedUsage = localUsage_;
    const auto savedMoved = localMovedAt_;
    for (const auto &h : attrs) {
        if (h.name == "invariant") {
            if (!h.exprArg) continue;
            ++contractExprDepth_;
            auto e = checkExpr(*h.exprArg, TypeRegistry::kBool);
            --contractExprDepth_;
            if (!program_.types.isError(e->type) && !program_.types.isBool(e->type)) {
                diags_.error("E6009",
                             "'@invariant(...)' condition must have type 'bool', found '" +
                                 program_.types.format(e->type) + "'",
                             e->span);
                continue;
            }
            if (checkContractExprPure(*e, "invariant")) {
                hirLoop.invariants.push_back(std::move(e));
            }
        } else if (h.name == "decreases") {
            if (!h.exprArg) continue;
            ++contractExprDepth_;
            auto e = checkExpr(*h.exprArg, TypeRegistry::kI64);
            --contractExprDepth_;
            if (!program_.types.isError(e->type) && !program_.types.isConcreteInt(e->type)) {
                diags_.error("E6009",
                             "'@decreases(...)' measure must have an integer type, found '" +
                                 program_.types.format(e->type) + "'",
                             e->span);
                continue;
            }
            if (checkContractExprPure(*e, "decreases")) {
                hirLoop.decreases.push_back(std::move(e));
            }
        }
    }
    for (size_t i = 0; i < savedUsage.size() && i < localUsage_.size(); ++i) {
        localUsage_[i] = savedUsage[i];
    }
    for (size_t i = 0; i < savedMoved.size() && i < localMovedAt_.size(); ++i) {
        localMovedAt_[i] = savedMoved[i];
    }
}

hir::ExprPtr SemanticAnalyzer::checkIf(const ast::IfExpr &ifExpr, Span span,
                                       std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    if (ifExpr.isConst) {
        auto cv = evalConstExpr(*ifExpr.condition, TypeRegistry::kBool);
        if (!cv.has_value()) {
            diags_.error("E2080",
                         "'if const' condition must be a compile-time constant 'bool' expression",
                         ifExpr.condition->span);
            return makeErrorExpr(span);
        }
        if (cv->kind != ConstKind::Bool) {
            diags_.error("E2028", "'if const' condition must evaluate to 'bool'",
                         ifExpr.condition->span);
            return makeErrorExpr(span);
        }
        if (cv->boolVal) {
            return checkBlock(*ifExpr.thenBranch, expected);
        }
        if (ifExpr.elseBranch) {
            return checkExpr(*ifExpr.elseBranch, expected);
        }
        return std::make_unique<hir::Expr>(hir::Expr{hir::UnitConst{}, TypeRegistry::kUnit, span});
    }
    auto cond = checkExpr(*ifExpr.condition, TypeRegistry::kBool);
    if (!tr.isError(cond->type) && !tr.isNever(cond->type) && !tr.isBool(cond->type)) {
        std::vector<std::string> helps;
        if (std::holds_alternative<ast::AssignExpr>(ifExpr.condition->node)) {
            helps.push_back("did you mean '==' for equality comparison?");
        } else if (tr.isConcreteInt(cond->type)) {
            helps.push_back("compare explicitly with '!= 0' or cast with 'as bool'");
        } else if (tr.isPointer(cond->type)) {
            helps.push_back("compare explicitly with '!= null' or cast with 'as bool'");
        }
        diags_.error("E2028",
                     "'if' condition must have type 'bool', found '" + tr.format(cond->type) + "'",
                     cond->span, {}, std::move(helps));
    }

    const auto movedBeforeBranches = localMovedAt_;
    const size_t nBefore = movedBeforeBranches.size();

    if (!ifExpr.elseBranch) {
        auto thenExpr = checkBlock(*ifExpr.thenBranch, TypeRegistry::kUnit);
        // If `then` diverges, post-if state is the `false` (unmoved) path; otherwise merge.
        if (tr.isNever(thenExpr->type)) {
            for (size_t i = 0; i < nBefore && i < localMovedAt_.size(); ++i) {
                localMovedAt_[i] = movedBeforeBranches[i];
            }
        }
        if (!tr.isError(thenExpr->type) && !tr.isUnit(thenExpr->type) &&
            !tr.isNever(thenExpr->type)) {
            diags_.error("E2010",
                         "'if' without 'else' must have type 'unit', found '" +
                             tr.format(thenExpr->type) + "'",
                         thenExpr->span, {},
                         {"add an 'else' branch or terminate the inner expression with ';'"});
            return makeErrorExpr(span);
        }
        const TypeId resTy = tr.isNever(cond->type) ? TypeRegistry::kNever : TypeRegistry::kUnit;
        hir::BranchHints bHints =
            ifExpr.hints.empty() ? hir::BranchHints{} : lowerBranchHints(ifExpr.hints, diags_);
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IfExpr{std::move(cond), std::move(thenExpr), nullptr, std::move(bHints)},
            resTy,
            span,
        });
    }

    hir::ExprPtr thenExpr;
    hir::ExprPtr elseExpr;
    std::vector<std::optional<Span>> movedAfterThen;
    std::vector<std::optional<Span>> movedAfterElse;

    const bool thenNeedsContext =
        ifExpr.thenBranch->stmts.empty() && ifExpr.thenBranch->tail &&
        (isUnsuffixedNumericTree(*ifExpr.thenBranch->tail) ||
         std::holds_alternative<ast::NullLitExpr>(ifExpr.thenBranch->tail->node));
    const bool elseNeedsContext =
        isUnsuffixedNumericTree(*ifExpr.elseBranch) ||
        std::holds_alternative<ast::NullLitExpr>(ifExpr.elseBranch->node);

    if (!expected.has_value() && thenNeedsContext && !elseNeedsContext) {
        elseExpr = checkExpr(*ifExpr.elseBranch, std::nullopt);
        movedAfterElse = localMovedAt_;
        for (size_t i = 0; i < nBefore && i < localMovedAt_.size(); ++i) {
            localMovedAt_[i] = movedBeforeBranches[i];
        }
        std::optional<TypeId> thenExp;
        if (!tr.isError(elseExpr->type) && !tr.isNever(elseExpr->type)) thenExp = elseExpr->type;
        thenExpr = checkBlock(*ifExpr.thenBranch, thenExp);
        movedAfterThen = localMovedAt_;
    } else {
        thenExpr = checkBlock(*ifExpr.thenBranch, expected);
        movedAfterThen = localMovedAt_;
        for (size_t i = 0; i < nBefore && i < localMovedAt_.size(); ++i) {
            localMovedAt_[i] = movedBeforeBranches[i];
        }
        std::optional<TypeId> elseExp = expected;
        if (!elseExp.has_value() && !tr.isError(thenExpr->type) && !tr.isNever(thenExpr->type)) {
            elseExp = thenExpr->type;
        }
        elseExpr = checkExpr(*ifExpr.elseBranch, elseExp);
        movedAfterElse = localMovedAt_;
    }

    const bool thenDiv = tr.isNever(thenExpr->type);
    const bool elseDiv = tr.isNever(elseExpr->type);
    for (size_t i = 0; i < nBefore && i < localMovedAt_.size(); ++i) {
        if (thenDiv && !elseDiv) {
            localMovedAt_[i] = (i < movedAfterElse.size()) ? movedAfterElse[i] : movedBeforeBranches[i];
        } else if (elseDiv && !thenDiv) {
            localMovedAt_[i] = (i < movedAfterThen.size()) ? movedAfterThen[i] : movedBeforeBranches[i];
        } else if (!thenDiv && !elseDiv) {
            const auto &t = (i < movedAfterThen.size()) ? movedAfterThen[i] : movedBeforeBranches[i];
            const auto &e = (i < movedAfterElse.size()) ? movedAfterElse[i] : movedBeforeBranches[i];
            localMovedAt_[i] = t.has_value() ? t : e;
        }
    }

    TypeId unified = unifyBranchTypes(thenExpr->type, elseExpr->type, span);
    if (!tr.isError(unified) && !tr.isNever(unified)) {
        thenExpr = coerceExpr(std::move(thenExpr), unified);
        elseExpr = coerceExpr(std::move(elseExpr), unified);
    }
    if (tr.isNever(cond->type) && !tr.isError(unified)) {
        unified = TypeRegistry::kNever;
    }

    hir::BranchHints bHints =
        ifExpr.hints.empty() ? hir::BranchHints{} : lowerBranchHints(ifExpr.hints, diags_);
    return std::make_unique<hir::Expr>(hir::Expr{
        hir::IfExpr{std::move(cond), std::move(thenExpr), std::move(elseExpr), std::move(bHints)},
        unified,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkWhen(const ast::WhenExpr &whenExpr, Span span,
                                         std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    bool hasElse = false;
    for (size_t i = 0; i < whenExpr.arms.size(); ++i) {
        if (whenExpr.arms[i].isElse) {
            if (hasElse) {
                diags_.error("E2035", "duplicate 'else' arm in 'match' expression",
                             whenExpr.arms[i].span);
            } else if (i + 1 != whenExpr.arms.size()) {
                diags_.error("E2036", "'else' arm must be the final arm of 'match' expression",
                             whenExpr.arms[i].span, {},
                             {"move the 'else:' arm to the end of the 'match' block"});
            }
            hasElse = true;
        }
    }

    std::optional<TypeId> armExpected =
        hasElse ? expected : std::optional<TypeId>(TypeRegistry::kUnit);
    hir::WhenExpr hirWhen;
    hirWhen.arms.reserve(whenExpr.arms.size());

    TypeId unifiedType = TypeRegistry::kNever;
    bool condDivergedBeforeAnyBranch = false;
    bool sawNonDivergingCond = false;
    bool hadError = false;

    for (const auto &arm : whenExpr.arms) {
        hir::ExprPtr hirCond;
        if (!arm.isElse) {
            hirCond = checkExpr(*arm.condition, TypeRegistry::kBool);
            if (!tr.isError(hirCond->type) && !tr.isNever(hirCond->type) &&
                !tr.isBool(hirCond->type)) {
                std::vector<std::string> helps;
                if (std::holds_alternative<ast::AssignExpr>(arm.condition->node)) {
                    helps.push_back("did you mean '==' for equality comparison?");
                }
                diags_.error("E2028",
                             "'match' arm condition must have type 'bool', found '" +
                                 tr.format(hirCond->type) + "'",
                             hirCond->span, {}, std::move(helps));
                hadError = true;
            }
            if (tr.isNever(hirCond->type) && !sawNonDivergingCond) {
                condDivergedBeforeAnyBranch = true;
            } else {
                sawNonDivergingCond = true;
            }
        } else {
            sawNonDivergingCond = true;
        }

        auto hirBody = checkExpr(*arm.body, armExpected);
        if (tr.isError(hirBody->type)) {
            hadError = true;
        } else if (!hasElse) {
            if (!tr.isUnit(hirBody->type) && !tr.isNever(hirBody->type)) {
                diags_.error("E2010",
                             "'match' arm without 'else' must have type 'unit', found '" +
                                 tr.format(hirBody->type) + "'",
                             hirBody->span, {},
                             {"add an 'else:' arm if this 'match' produces a value"});
                hadError = true;
            }
        } else {
            if (!armExpected.has_value() && !tr.isNever(hirBody->type)) {
                armExpected = hirBody->type;
            }
            unifiedType = unifyBranchTypes(unifiedType, hirBody->type, arm.span);
            if (tr.isError(unifiedType)) hadError = true;
        }

        hirWhen.arms.push_back(hir::WhenArm{
            arm.isElse,
            std::move(hirCond),
            std::move(hirBody),
            arm.span,
        });
    }

    if (hadError) return makeErrorExpr(span);

    TypeId resultTy = TypeRegistry::kUnit;
    if (condDivergedBeforeAnyBranch) resultTy = TypeRegistry::kNever;
    else if (hasElse) resultTy = unifiedType;
    else resultTy = TypeRegistry::kUnit;

    if (!tr.isError(resultTy) && !tr.isNever(resultTy) && !tr.isUnit(resultTy)) {
        for (auto &arm : hirWhen.arms) {
            if (arm.body) arm.body = coerceExpr(std::move(arm.body), resultTy);
        }
    }

    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirWhen), resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkWhenMatch(const ast::WhenMatchExpr &wm, Span span,
                                              std::optional<TypeId> expected) {
    const auto &tr = program_.types;

    // If no arm binds any choice payload variable (only inspects variant tags / wildcards),
    // we can borrow an addressable Drop-needing subject (such as `self.^`) without moving it.
    bool armsOnlyInspectTag = true;
    for (const auto &arm : wm.arms) {
        if (const auto *cp = std::get_if<ast::ChoicePattern>(&arm.pattern.node)) {
            if ((cp->hasTupleBind && cp->tupleBindName != "_") ||
                (cp->hasRecordFields && !cp->fields.empty())) {
                armsOnlyInspectTag = false;
                break;
            }
        }
    }

    hir::ExprPtr subject;
    bool borrowsSubject = false;
    bool subjectIsPtrChoice = false;
    bool subjectPtrMut = false;
    const bool subjIsDeref = std::holds_alternative<ast::DerefExpr>(wm.subject->node);
    if (armsOnlyInspectTag && subjIsDeref) {
        const bool prevPlace = inPlaceContext_;
        inPlaceContext_ = true;
        subject = checkExpr(*wm.subject, std::nullopt);
        inPlaceContext_ = prevPlace;
        if (tr.isChoice(subject->type) && typeNeedsDrop(subject->type) &&
            isAddressablePlace(*subject)) {
            borrowsSubject = true;
        }
    } else {
        subject = checkExpr(*wm.subject, std::nullopt);
    }
    TypeId subjTy = subject->type;
    if (tr.isPointer(subjTy) && tr.isChoice(tr.get(subjTy).ptrInfo.pointee)) {
        subjectIsPtrChoice = true;
        subjectPtrMut = tr.get(subjTy).ptrInfo.isMutable;
        subjTy = tr.get(subjTy).ptrInfo.pointee;
        borrowsSubject = true;
    }

    if (tr.isError(subjTy)) return makeErrorExpr(span);
    if (tr.isNever(subjTy)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(subject)}, span});
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }

    if (!tr.isChoice(subjTy) && !tr.isConcreteInt(subjTy) && !tr.isBool(subjTy) &&
        !tr.isStr(subjTy)) {
        diags_.error("E2082",
                     "cannot pattern-match on value of type '" + tr.format(subjTy) + "'",
                     subject->span, {},
                     {"subject 'match' supports choice, integer, bool, and str types"});
        return makeErrorExpr(span);
    }

    bool hasElse = false;
    for (size_t i = 0; i < wm.arms.size(); ++i) {
        if (std::holds_alternative<ast::ElsePattern>(wm.arms[i].pattern.node)) {
            if (hasElse) {
                diags_.error("E2035", "duplicate 'else' arm in 'match' expression",
                             wm.arms[i].pattern.span);
            } else if (i + 1 != wm.arms.size()) {
                diags_.error("E2036", "'else' arm must be the final arm of 'match'",
                             wm.arms[i].pattern.span);
            }
            hasElse = true;
        }
    }

    std::vector<bool> coveredVariants;
    ChoiceId subjChoiceId = kInvalidChoiceId;
    if (tr.isChoice(subjTy)) {
        subjChoiceId = tr.get(subjTy).choiceId;
        coveredVariants.assign(tr.getChoice(subjChoiceId).variants.size(), false);
    }
    bool seenTrue = false;
    bool seenFalse = false;
    std::unordered_set<uint64_t> seenInts;
    std::unordered_set<std::string> seenStrs;

    // Determine whether exhaustiveness can hold without `else` (for choice & bool).
    bool mightBeExhaustive = hasElse || tr.isChoice(subjTy) || tr.isBool(subjTy);
    std::optional<TypeId> armExpected =
        mightBeExhaustive ? expected : std::optional<TypeId>(TypeRegistry::kUnit);

    hir::WhenMatchExpr hirMatch;
    hirMatch.subject = std::move(subject);
    hirMatch.borrowsSubject = borrowsSubject;
    hirMatch.arms.reserve(wm.arms.size());

    TypeId unifiedType = TypeRegistry::kNever;
    bool hadError = false;

    const auto movedBeforeMatch = localMovedAt_;
    const size_t nBeforeMatch = movedBeforeMatch.size();
    auto mergedMovedMatch = movedBeforeMatch;

    for (const auto &arm : wm.arms) {
        for (size_t i = 0; i < nBeforeMatch && i < localMovedAt_.size(); ++i) {
            localMovedAt_[i] = movedBeforeMatch[i];
        }
        hir::MatchArm hArm;
        hArm.span = arm.span;

        pushScope();

        if (std::holds_alternative<ast::ElsePattern>(arm.pattern.node)) {
            hArm.kind = hir::MatchArmKind::Else;
            if (tr.isChoice(subjTy) &&
                std::all_of(coveredVariants.begin(), coveredVariants.end(),
                            [](bool c) { return c; })) {
                diags_.warning("W2008",
                               "unreachable 'else' arm: all variants of '" +
                                   tr.getChoice(subjChoiceId).name + "' are already covered",
                               arm.pattern.span);
            } else if (tr.isBool(subjTy) && seenTrue && seenFalse) {
                diags_.warning("W2008",
                               "unreachable 'else' arm: both 'true' and 'false' are already covered",
                               arm.pattern.span);
            }
        } else if (const auto *cp = std::get_if<ast::ChoicePattern>(&arm.pattern.node)) {
            // `mod.CONST` or `a.b.CONST` (no payload pattern or type args) is a module-qualified constant pattern.
            std::optional<std::string> constModPath;
            if (cp->typeArgs.empty() && !cp->hasTupleBind && !cp->hasRecordFields) {
                if (!cp->moduleAlias.has_value() && lookupModuleAlias(cp->choiceName).has_value()) {
                    constModPath = cp->choiceName;
                } else if (cp->moduleAlias.has_value()) {
                    std::string fullMod = *cp->moduleAlias + "." + cp->choiceName;
                    if (lookupModuleAlias(fullMod).has_value()) {
                        constModPath = std::move(fullMod);
                    }
                }
            }
            if (constModPath.has_value()) {
                auto ct = resolveConstTarget(*constModPath, cp->variantName, arm.pattern.span);
                auto cv = ct.has_value()
                              ? evaluateConstInModule(ct->first, ct->second, arm.pattern.span, true)
                              : std::nullopt;
                if (!cv.has_value()) {
                    if (!ct.has_value()) {
                        diags_.error("E2083",
                                     "unknown constant '" + *constModPath + "." + cp->variantName +
                                         "' in 'match' pattern",
                                     arm.pattern.span);
                    }
                    hadError = true;
                } else if (cv->type != subjTy) {
                    diags_.error("E2083",
                                 "constant '" + *constModPath + "." + cp->variantName +
                                     "' has type '" + tr.format(cv->type) + "', expected '" +
                                     tr.format(subjTy) + "'",
                                 arm.pattern.span);
                    hadError = true;
                } else if (tr.isConcreteInt(subjTy)) {
                    if (!seenInts.insert(cv->intBits).second) {
                        diags_.error("E2081", "duplicate constant pattern", arm.pattern.span);
                        hadError = true;
                    }
                    hArm.kind = hir::MatchArmKind::Int;
                    hArm.intBits = cv->intBits;
                } else if (tr.isBool(subjTy)) {
                    bool &slot = cv->boolVal ? seenTrue : seenFalse;
                    if (slot) {
                        diags_.error("E2081", "duplicate constant pattern", arm.pattern.span);
                        hadError = true;
                    }
                    slot = true;
                    hArm.kind = hir::MatchArmKind::Bool;
                    hArm.boolVal = cv->boolVal;
                } else if (tr.isStr(subjTy)) {
                    if (!seenStrs.insert(cv->strVal).second) {
                        diags_.error("E2081", "duplicate constant pattern", arm.pattern.span);
                        hadError = true;
                    }
                    hArm.kind = hir::MatchArmKind::Str;
                    hArm.strVal = cv->strVal;
                }
            } else if (!tr.isChoice(subjTy)) {
                diags_.error("E2083",
                             "choice pattern cannot match subject of type '" + tr.format(subjTy) +
                                 "'",
                             arm.pattern.span);
                hadError = true;
            } else {
                const ChoiceDef chCopy = tr.getChoice(subjChoiceId);
                bool choiceMatched = false;
                bool choiceErrored = false;
                std::optional<uint32_t> resolvedErrorUnionIdx;
                if (chCopy.isErrorUnion) {
                    // Match an error union member by type: `case IoErr(e): ...` or `case mod.IoErr(e): ...`
                    ast::NamedTypeExpr memTyAst;
                    if (cp->isErrorUnionPattern) {
                        memTyAst.moduleAlias = cp->moduleAlias;
                        memTyAst.name = cp->variantName;
                    } else {
                        // Parsed as `mod.TypeName(e)` (`choiceName = mod`, `variantName = TypeName`)
                        memTyAst.moduleAlias = cp->moduleAlias.has_value()
                                                   ? (*cp->moduleAlias + "." + cp->choiceName)
                                                   : cp->choiceName;
                        memTyAst.name = cp->variantName;
                    }
                    // Clone typeArgs via resolveType directly if present
                    TypeId memberTy = TypeRegistry::kError;
                    if (cp->typeArgs.empty()) {
                        ast::TypeExpr te{std::move(memTyAst), arm.pattern.span};
                        memberTy = resolveType(te);
                    } else {
                        // Resolve generic member type with explicit type arguments
                        std::vector<TypeId> rArgs;
                        bool argBad = false;
                        for (const auto &ta : cp->typeArgs) {
                            TypeId rt = ta ? resolveType(*ta) : TypeRegistry::kError;
                            if (tr.isError(rt)) { argBad = true; break; }
                            rArgs.push_back(rt);
                        }
                        if (!argBad) {
                            if (auto gr = lookupVisibleGenericRecord(memTyAst.moduleAlias, memTyAst.name,
                                                                     arm.pattern.span, false)) {
                                RecordId rid = instantiateRecord(*gr, rArgs, arm.pattern.span);
                                if (rid != kInvalidRecordId) memberTy = program_.types.getRecord(rid).typeId;
                            } else if (auto gc = lookupVisibleGenericChoice(memTyAst.moduleAlias, memTyAst.name,
                                                                            arm.pattern.span, false)) {
                                ChoiceId cid = instantiateChoice(*gc, rArgs, arm.pattern.span);
                                if (cid != kInvalidChoiceId) memberTy = program_.types.getChoice(cid).typeId;
                            }
                        }
                    }
                    if (tr.isError(memberTy)) {
                        choiceErrored = true;
                    } else if (auto idxOpt = tr.findErrorUnionMember(subjTy, memberTy)) {
                        choiceMatched = true;
                        resolvedErrorUnionIdx = *idxOpt;
                    } else {
                        diags_.error("E2083",
                                     "type '" + tr.format(memberTy) +
                                         "' is not a member of error union '" + chCopy.name + "'",
                                     arm.pattern.span);
                        choiceErrored = true;
                    }
                } else if (const auto patCid =
                               lookupVisibleChoice(cp->moduleAlias, cp->choiceName, cp->choiceSpan,
                                                   false);
                           patCid.has_value()) {
                    if (!cp->typeArgs.empty()) {
                        diags_.error("E2101",
                                     "choice '" + cp->choiceName + "' is not generic",
                                     cp->choiceSpan);
                        choiceErrored = true;
                    } else if (*patCid == subjChoiceId) {
                        choiceMatched = true;
                    }
                } else if (const auto gch = lookupVisibleGenericChoice(
                               cp->moduleAlias, cp->choiceName, cp->choiceSpan, false);
                           gch.has_value()) {
                    if (chCopy.isGenericInstantiation && chCopy.genericOriginMod == gch->modId &&
                        chCopy.genericOriginName == gch->decl->name) {
                        if (cp->typeArgs.empty()) {
                            choiceMatched = true;
                        } else if (cp->typeArgs.size() != gch->decl->typeParams.size()) {
                            diags_.error("E2101",
                                         "generic choice '" + cp->choiceName + "' expects " +
                                             std::to_string(gch->decl->typeParams.size()) +
                                             " type argument(s), found " +
                                             std::to_string(cp->typeArgs.size()),
                                         cp->choiceSpan);
                            choiceErrored = true;
                        } else {
                            bool allEq = true;
                            for (size_t i = 0; i < cp->typeArgs.size(); ++i) {
                                const TypeId t = cp->typeArgs[i] ? resolveType(*cp->typeArgs[i])
                                                                 : TypeRegistry::kError;
                                if (tr.isError(t)) {
                                    choiceErrored = true;
                                    allEq = false;
                                    break;
                                }
                                if (i >= chCopy.genericTypeArgs.size() ||
                                    t != chCopy.genericTypeArgs[i]) {
                                    allEq = false;
                                }
                            }
                            if (allEq) choiceMatched = true;
                        }
                    }
                }
                if (choiceErrored) {
                    hadError = true;
                } else if (!choiceMatched) {
                    const std::string patDisp =
                        cp->moduleAlias.has_value() ? (*cp->moduleAlias + "." + cp->choiceName)
                                                    : cp->choiceName;
                    diags_.error("E2083",
                                 "pattern choice '" + patDisp +
                                     "' does not match subject choice '" + chCopy.name + "'",
                                 cp->choiceSpan);
                    hadError = true;
                } else {
                    std::optional<uint32_t> vIdx = resolvedErrorUnionIdx;
                    std::vector<std::string> varNames;
                    if (!vIdx.has_value()) {
                        for (uint32_t i = 0; i < chCopy.variants.size(); ++i) {
                            if (chCopy.variants[i].name == cp->variantName) {
                                vIdx = i;
                                break;
                            }
                            varNames.push_back(chCopy.variants[i].name);
                        }
                    }
                    if (!vIdx.has_value()) {
                        std::vector<std::string> helps;
                        if (auto closest = findClosestMatch(cp->variantName, varNames)) {
                            helps.push_back("did you mean '" + chCopy.name + "." + *closest +
                                            "'?");
                        }
                        diags_.error("E2083",
                                     "choice '" + chCopy.name + "' has no variant named '" +
                                         cp->variantName + "'",
                                     cp->variantSpan, {}, std::move(helps));
                        hadError = true;
                    } else {
                        if (coveredVariants[*vIdx]) {
                            const std::string dupMsg =
                                chCopy.isErrorUnion
                                    ? ("duplicate match pattern for error union member '" +
                                       cp->variantName + "'")
                                    : ("duplicate match pattern for variant '" + chCopy.name + "." +
                                       cp->variantName + "'");
                            diags_.error("E2081", dupMsg, arm.pattern.span);
                            hadError = true;
                        }
                        coveredVariants[*vIdx] = true;

                        const ChoiceVariantInfo &vInfo = chCopy.variants[*vIdx];
                        hArm.kind = hir::MatchArmKind::ChoiceVariant;
                        hArm.choiceId = subjChoiceId;
                        hArm.variantIndex = *vIdx;

                        if (vInfo.kind == VariantKind::Unit) {
                            if (cp->hasTupleBind || cp->hasRecordFields) {
                                diags_.error("E2084",
                                             "unit variant '" + chCopy.name + "." + vInfo.name +
                                                 "' takes no payload pattern",
                                             arm.pattern.span);
                                hadError = true;
                            }
                        } else if (vInfo.kind == VariantKind::Tuple) {
                            if (!cp->hasTupleBind || cp->hasRecordFields) {
                                if (chCopy.isErrorUnion) {
                                    diags_.error("E2084",
                                                 "error union member '" + vInfo.name +
                                                     "' requires a payload binding pattern",
                                                 arm.pattern.span, {},
                                                 {"match as '" + vInfo.name + "(e)' or '" +
                                                  vInfo.name + "(_)'"});
                                } else {
                                    diags_.error("E2084",
                                                 "tuple variant '" + chCopy.name + "." +
                                                     vInfo.name +
                                                     "' requires a payload binding pattern",
                                                 arm.pattern.span, {},
                                                 {"match as '" + chCopy.name + "." + vInfo.name +
                                                  "(val)' or '" + chCopy.name + "." + vInfo.name +
                                                  "(_)'"});
                                }
                                hadError = true;
                            } else if (cp->tupleBindDeref) {
                                if (!subjectIsPtrChoice) {
                                    diags_.error(
                                        "E2084",
                                        "dereference binding '*" + cp->tupleBindName +
                                            "' can only be used when matching a pointer to a choice",
                                        cp->tupleBindSpan);
                                    hadError = true;
                                } else if (typeNeedsDrop(vInfo.tuplePayloadType)) {
                                    diags_.error(
                                        "E2133",
                                        "cannot dereference-copy payload of type '" +
                                            tr.format(vInfo.tuplePayloadType) +
                                            "' which requires Drop; bind by pointer without '*'",
                                        cp->tupleBindSpan);
                                    hadError = true;
                                } else {
                                    const hir::LocalId loc =
                                        declareLocal(cp->tupleBindName, vInfo.tuplePayloadType,
                                                     cp->tupleBindMutable, false, 0,
                                                     cp->tupleBindSpan);
                                    hArm.tupleBindLocal = loc;
                                    hArm.tupleBindDeref = true;
                                }
                            } else {
                                const TypeId bindTy =
                                    subjectIsPtrChoice
                                        ? program_.types.getPointer(vInfo.tuplePayloadType,
                                                                    subjectPtrMut)
                                        : vInfo.tuplePayloadType;
                                const hir::LocalId loc =
                                    declareLocal(cp->tupleBindName, bindTy, cp->tupleBindMutable,
                                                 false, 0, cp->tupleBindSpan);
                                hArm.tupleBindLocal = loc;
                            }
                        } else {
                            if (!cp->hasRecordFields || cp->hasTupleBind) {
                                diags_.error("E2084",
                                             "record variant '" + chCopy.name + "::" + vInfo.name +
                                                 "' requires a '{ field, ... }' pattern",
                                             arm.pattern.span);
                                hadError = true;
                            } else {
                                std::unordered_set<std::string> seenBinds;
                                std::vector<std::string> fNames;
                                for (const auto &fd : vInfo.fields) fNames.push_back(fd.name);

                                for (const auto &fb : cp->fields) {
                                    std::optional<uint32_t> fIdx;
                                    for (uint32_t fi = 0; fi < vInfo.fields.size(); ++fi) {
                                        if (vInfo.fields[fi].name == fb.fieldName) {
                                            fIdx = fi;
                                            break;
                                        }
                                    }
                                    if (!fIdx.has_value()) {
                                        std::vector<std::string> helps;
                                        if (auto cl = findClosestMatch(fb.fieldName, fNames)) {
                                            helps.push_back("did you mean field '" + *cl + "'?");
                                        }
                                        diags_.error("E2068",
                                                     "variant '" + chCopy.name + "::" +
                                                         vInfo.name + "' has no field '" +
                                                         fb.fieldName + "'",
                                                     fb.fieldSpan, {}, std::move(helps));
                                        hadError = true;
                                        continue;
                                    }
                                    if (!seenBinds.insert(fb.bindName).second &&
                                        fb.bindName != "_") {
                                        diags_.error("E2067",
                                                     "duplicate binding '" + fb.bindName +
                                                         "' in variant pattern",
                                                     fb.bindSpan);
                                        hadError = true;
                                        continue;
                                    }
                                    const TypeId fBindTy =
                                        subjectIsPtrChoice
                                            ? program_.types.getPointer(vInfo.fields[*fIdx].type,
                                                                        subjectPtrMut)
                                            : vInfo.fields[*fIdx].type;
                                    const hir::LocalId loc =
                                        declareLocal(fb.bindName, fBindTy, fb.isMutable, false, 0,
                                                     fb.bindSpan);
                                    hArm.recordFieldBinds.emplace_back(*fIdx, loc);
                                }
                            }
                        }
                    }
                }
            }
        } else if (const auto *ip = std::get_if<ast::IntPattern>(&arm.pattern.node)) {
            if (!tr.isConcreteInt(subjTy)) {
                diags_.error("E2083",
                             "integer pattern cannot match subject of type '" + tr.format(subjTy) +
                                 "'",
                             arm.pattern.span);
                hadError = true;
            } else {
                auto checkedLit = checkIntLiteral(ip->magnitude, ip->suffix, ip->isNegative,
                                                  arm.pattern.span, subjTy);
                if (tr.isError(checkedLit->type)) {
                    hadError = true;
                } else if (checkedLit->type != subjTy) {
                    diags_.error("E2083",
                                 "pattern type '" + tr.format(checkedLit->type) +
                                     "' does not match subject type '" + tr.format(subjTy) + "'",
                                 arm.pattern.span);
                    hadError = true;
                } else {
                    const uint64_t bits = std::get<hir::IntConst>(checkedLit->node).bits;
                    if (!seenInts.insert(bits).second) {
                        diags_.error("E2081", "duplicate integer pattern in 'match'",
                                     arm.pattern.span);
                        hadError = true;
                    }
                    hArm.kind = hir::MatchArmKind::Int;
                    hArm.intBits = bits;
                }
            }
        } else if (const auto *bp = std::get_if<ast::BoolPattern>(&arm.pattern.node)) {
            if (!tr.isBool(subjTy)) {
                diags_.error("E2083",
                             "boolean pattern cannot match subject of type '" + tr.format(subjTy) +
                                 "'",
                             arm.pattern.span);
                hadError = true;
            } else {
                bool &slot = bp->value ? seenTrue : seenFalse;
                if (slot) {
                    diags_.error("E2081",
                                 std::string("duplicate '") + (bp->value ? "true" : "false") +
                                     "' pattern in 'match'",
                                 arm.pattern.span);
                    hadError = true;
                }
                slot = true;
                hArm.kind = hir::MatchArmKind::Bool;
                hArm.boolVal = bp->value;
            }
        } else if (const auto *sp = std::get_if<ast::StrPattern>(&arm.pattern.node)) {
            if (!tr.isStr(subjTy)) {
                diags_.error("E2083",
                             "string pattern cannot match subject of type '" + tr.format(subjTy) +
                                 "'",
                             arm.pattern.span);
                hadError = true;
            } else {
                if (!seenStrs.insert(sp->value).second) {
                    diags_.error("E2081", "duplicate string pattern in 'match'",
                                 arm.pattern.span);
                    hadError = true;
                }
                hArm.kind = hir::MatchArmKind::Str;
                hArm.strVal = sp->value;
            }
        } else if (const auto *cst = std::get_if<ast::ConstPattern>(&arm.pattern.node)) {
            auto ct = resolveConstTarget(cst->moduleAlias, cst->name, arm.pattern.span);
            auto cvOpt = ct.has_value()
                             ? evaluateConstInModule(ct->first, ct->second, arm.pattern.span, true)
                             : std::nullopt;
            if (!cvOpt.has_value()) {
                if (!ct.has_value()) {
                    diags_.error("E2083",
                                 "unknown constant '" + cst->name + "' in 'match' pattern",
                                 arm.pattern.span);
                }
                hadError = true;
            } else {
                const ConstValue &cv = *cvOpt;
                if (cv.type != subjTy) {
                    diags_.error("E2083",
                                 "constant '" + cst->name + "' has type '" + tr.format(cv.type) +
                                     "', expected '" + tr.format(subjTy) + "'",
                                 arm.pattern.span);
                    hadError = true;
                } else if (tr.isConcreteInt(subjTy)) {
                    if (!seenInts.insert(cv.intBits).second) {
                        diags_.error("E2081", "duplicate constant pattern '" + cst->name + "'",
                                     arm.pattern.span);
                        hadError = true;
                    }
                    hArm.kind = hir::MatchArmKind::Int;
                    hArm.intBits = cv.intBits;
                } else if (tr.isBool(subjTy)) {
                    bool &slot = cv.boolVal ? seenTrue : seenFalse;
                    if (slot) {
                        diags_.error("E2081", "duplicate constant pattern '" + cst->name + "'",
                                     arm.pattern.span);
                        hadError = true;
                    }
                    slot = true;
                    hArm.kind = hir::MatchArmKind::Bool;
                    hArm.boolVal = cv.boolVal;
                } else if (tr.isStr(subjTy)) {
                    if (!seenStrs.insert(cv.strVal).second) {
                        diags_.error("E2081", "duplicate constant pattern '" + cst->name + "'",
                                     arm.pattern.span);
                        hadError = true;
                    }
                    hArm.kind = hir::MatchArmKind::Str;
                    hArm.strVal = cv.strVal;
                }
            }
        }

        auto hirBody = checkExpr(*arm.body, armExpected);
        popScope();

        if (!tr.isNever(hirBody->type)) {
            for (size_t i = 0; i < nBeforeMatch && i < localMovedAt_.size(); ++i) {
                if (localMovedAt_[i].has_value() && !mergedMovedMatch[i].has_value()) {
                    mergedMovedMatch[i] = localMovedAt_[i];
                }
            }
        }

        if (tr.isError(hirBody->type)) {
            hadError = true;
        } else {
            if (!armExpected.has_value() && !tr.isNever(hirBody->type)) {
                armExpected = hirBody->type;
            }
            unifiedType = unifyBranchTypes(unifiedType, hirBody->type, arm.span);
            if (tr.isError(unifiedType)) hadError = true;
        }

        hArm.body = std::move(hirBody);
        hirMatch.arms.push_back(std::move(hArm));
    }

    for (size_t i = 0; i < nBeforeMatch && i < localMovedAt_.size(); ++i) {
        localMovedAt_[i] = mergedMovedMatch[i];
    }

    // Exhaustiveness check.
    bool isExhaustive = hasElse;
    if (!hasElse) {
        if (tr.isChoice(subjTy)) {
            const ChoiceDef &ch = tr.getChoice(subjChoiceId);
            std::string missing;
            for (size_t i = 0; i < coveredVariants.size(); ++i) {
                if (!coveredVariants[i]) {
                    if (!missing.empty()) missing += ", ";
                    missing += ch.name + "::" + ch.variants[i].name;
                }
            }
            if (missing.empty()) {
                isExhaustive = true;
            } else {
                diags_.error("E2080",
                             "non-exhaustive 'match' on '" + ch.name +
                                 "': missing variant(s): " + missing,
                             span, {}, {"handle all variants or add an 'else:' arm"});
                hadError = true;
            }
        } else if (tr.isBool(subjTy)) {
            if (seenTrue && seenFalse) {
                isExhaustive = true;
            } else if (!tr.isUnit(unifiedType) && !tr.isNever(unifiedType) &&
                       !tr.isError(unifiedType)) {
                diags_.error("E2080",
                             "non-exhaustive 'match' on 'bool' returning '" +
                                 tr.format(unifiedType) + "'",
                             span, {}, {"cover both 'true' and 'false' or add an 'else:' arm"});
                hadError = true;
            }
        } else {
            // int / str without `else`: only valid as unit-typed statement match.
            if (!tr.isUnit(unifiedType) && !tr.isNever(unifiedType) && !tr.isError(unifiedType)) {
                diags_.error("E2080",
                             "non-exhaustive 'match' on '" + tr.format(subjTy) + "'", span, {},
                             {"add an 'else:' arm to return a non-unit value"});
                hadError = true;
            }
        }
    }

    if (hadError) return makeErrorExpr(span);

    const TypeId resultTy = isExhaustive ? unifiedType : TypeRegistry::kUnit;
    if (!tr.isError(resultTy) && !tr.isNever(resultTy) && !tr.isUnit(resultTy)) {
        for (auto &arm : hirMatch.arms) {
            if (arm.body) arm.body = coerceExpr(std::move(arm.body), resultTy);
        }
    }
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hirMatch), resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkLoop(const ast::LoopExpr &loopExpr, Span span,
                                         std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    if (loopExpr.label.has_value()) {
        for (const auto &active : loopStack_) {
            if (active.label.has_value() && *active.label == *loopExpr.label) {
                diags_.error("E2034",
                             "duplicate active loop label '@" + *loopExpr.label + "'",
                             loopExpr.labelSpan,
                             {DiagnosticNote{"previous active label here", active.labelSpan}},
                             {"use a distinct label name for the nested loop"});
                break;
            }
        }
    }

    const bool isWhile = (loopExpr.condition != nullptr);
    hir::ExprPtr hirCond;
    if (isWhile) {
        hirCond = checkExpr(*loopExpr.condition, TypeRegistry::kBool);
        if (!tr.isError(hirCond->type) && !tr.isNever(hirCond->type) &&
            !tr.isBool(hirCond->type)) {
            std::vector<std::string> helps;
            if (std::holds_alternative<ast::AssignExpr>(loopExpr.condition->node)) {
                helps.push_back("did you mean '==' for equality comparison?");
            }
            diags_.error("E2028",
                         "'loop while' condition must have type 'bool', found '" +
                             tr.format(hirCond->type) + "'",
                         hirCond->span, {}, std::move(helps));
        }
    }

    const hir::LoopId loopId = nextLoopId_++;
    LoopContext ctx;
    ctx.id = loopId;
    ctx.label = loopExpr.label;
    ctx.labelSpan = loopExpr.labelSpan;
    ctx.isWhileLoop = isWhile;
    ctx.deferDepth = deferDepth_;
    ctx.expectedBreakType = isWhile ? std::optional<TypeId>(TypeRegistry::kUnit) : expected;

    const auto movedBeforeLoop = localMovedAt_;
    const size_t nBeforeLoop = movedBeforeLoop.size();

    loopStack_.push_back(ctx);
    auto hirBody = checkBlock(*loopExpr.body, TypeRegistry::kUnit);
    LoopContext finalCtx = loopStack_.back();
    loopStack_.pop_back();

    // If an outer local was moved inside the loop on a path that can reach the next iteration, diagnose E2133.
    if (!tr.isNever(hirBody->type)) {
        for (size_t i = 0; i < nBeforeLoop && i < localMovedAt_.size(); ++i) {
            if (!movedBeforeLoop[i].has_value() && localMovedAt_[i].has_value()) {
                diags_.error("E2133",
                             "value '" + curFn().locals[i].name +
                                 "' moved inside loop on a path that can repeat",
                             *localMovedAt_[i], {},
                             {"borrow with '&' or re-initialize the 'var' variable before the next "
                              "iteration"});
            }
        }
    }

    if (!tr.isError(hirBody->type) && !tr.isUnit(hirBody->type) && !tr.isNever(hirBody->type)) {
        diags_.error("E2033",
                     "loop body must have type 'unit', found '" + tr.format(hirBody->type) + "'",
                     hirBody->span, {},
                     {"use 'break <value>;' to return a value from an infinite 'loop', or add ';'"});
    }

    TypeId resultTy = TypeRegistry::kUnit;
    if (isWhile) {
        resultTy = (hirCond && tr.isNever(hirCond->type)) ? TypeRegistry::kNever
                                                          : TypeRegistry::kUnit;
    } else {
        resultTy = !finalCtx.hasBreak ? TypeRegistry::kNever
                                      : finalCtx.resolvedBreakType.value_or(TypeRegistry::kUnit);
    }

    hir::LoopHints lHints =
        loopExpr.hints.empty() ? hir::LoopHints{} : lowerLoopHints(loopExpr.hints, diags_);
    hir::LoopExpr hirLoop{loopId, std::move(hirCond), std::move(hirBody),
                          hir::ParallelKind::Unknown, std::nullopt, std::move(lHints), {}, {}};
    if (!loopExpr.hints.empty()) {
        checkLoopContracts(loopExpr.hints, hirLoop);
    }
    return std::make_unique<hir::Expr>(hir::Expr{
        std::move(hirLoop),
        resultTy,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkBreak(const ast::BreakExpr &brk, Span span) {
    if (loopStack_.empty()) {
        diags_.error("E2030", "'break' cannot be used outside of a loop", span);
        if (brk.value) (void)checkExpr(*brk.value, std::nullopt);
        return makeErrorExpr(span);
    }

    std::optional<size_t> targetIdx;
    if (!brk.label.has_value()) {
        targetIdx = loopStack_.size() - 1;
    } else {
        for (size_t i = loopStack_.size(); i > 0; --i) {
            if (loopStack_[i - 1].label.has_value() && *loopStack_[i - 1].label == *brk.label) {
                targetIdx = i - 1;
                break;
            }
        }
        if (!targetIdx.has_value()) {
            std::vector<std::string> helps;
            if (auto closest = findClosestMatch(*brk.label, collectActiveLoopLabels())) {
                helps.push_back("did you mean '@" + *closest + "'?");
            }
            diags_.error("E2031", "undefined loop label '@" + *brk.label + "'", brk.labelSpan, {},
                         std::move(helps));
            if (brk.value) (void)checkExpr(*brk.value, std::nullopt);
            return makeErrorExpr(span);
        }
    }

    if (loopStack_[*targetIdx].deferDepth < deferDepth_) {
        diags_.error("E2087",
                     "'break' inside 'defer' cannot target an enclosing loop outside the 'defer'",
                     span);
        if (brk.value) (void)checkExpr(*brk.value, std::nullopt);
        return makeErrorExpr(span);
    }

    const std::optional<TypeId> expectedVal = loopStack_[*targetIdx].resolvedBreakType.has_value()
                                                  ? loopStack_[*targetIdx].resolvedBreakType
                                                  : loopStack_[*targetIdx].expectedBreakType;

    hir::ExprPtr hirVal;
    TypeId valType = TypeRegistry::kUnit;
    if (brk.value) {
        hirVal = checkExpr(*brk.value, expectedVal);
        valType = hirVal->type;
    }

    LoopContext &target = loopStack_[*targetIdx];
    const auto &tr = program_.types;
    if (target.isWhileLoop) {
        if (!tr.isError(valType) && !tr.isUnit(valType) && !tr.isNever(valType)) {
            diags_.error("E2032",
                         "cannot 'break' with a value from a 'loop while' loop",
                         brk.value ? brk.value->span : span, {},
                         {"use an unlabeled or labeled 'loop { ... }' to return a value via 'break'"});
            return makeErrorExpr(span);
        }
        if (!tr.isNever(valType)) {
            target.hasBreak = true;
            target.resolvedBreakType = TypeRegistry::kUnit;
        }
    } else if (!tr.isError(valType) && !tr.isNever(valType)) {
        target.hasBreak = true;
        if (!target.resolvedBreakType.has_value()) {
            target.resolvedBreakType = valType;
        } else {
            target.resolvedBreakType = unifyBranchTypes(*target.resolvedBreakType, valType, span);
        }
    }

    return std::make_unique<hir::Expr>(hir::Expr{
        hir::BreakExpr{target.id, std::move(hirVal)},
        TypeRegistry::kNever,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkContinue(const ast::ContinueExpr &cont, Span span) {
    if (loopStack_.empty()) {
        diags_.error("E2030", "'continue' cannot be used outside of a loop", span);
        return makeErrorExpr(span);
    }

    size_t targetIdx = loopStack_.size() - 1;
    if (cont.label.has_value()) {
        bool found = false;
        for (size_t i = loopStack_.size(); i > 0; --i) {
            if (loopStack_[i - 1].label.has_value() && *loopStack_[i - 1].label == *cont.label) {
                targetIdx = i - 1;
                found = true;
                break;
            }
        }
        if (!found) {
            std::vector<std::string> helps;
            if (auto closest = findClosestMatch(*cont.label, collectActiveLoopLabels())) {
                helps.push_back("did you mean '@" + *closest + "'?");
            }
            diags_.error("E2031", "undefined loop label '@" + *cont.label + "'", cont.labelSpan, {},
                         std::move(helps));
            return makeErrorExpr(span);
        }
    }

    if (loopStack_[targetIdx].deferDepth < deferDepth_) {
        diags_.error("E2087",
                     "'continue' inside 'defer' cannot target an enclosing loop outside the 'defer'",
                     span);
        return makeErrorExpr(span);
    }

    return std::make_unique<hir::Expr>(
        hir::Expr{hir::ContinueExpr{loopStack_[targetIdx].id}, TypeRegistry::kNever, span});
}

hir::ExprPtr SemanticAnalyzer::checkReturn(const ast::ReturnExpr &ret, Span span) {
    if (deferDepth_ > 0) {
        diags_.error("E2086", "'return' is not allowed inside a 'defer' body", span, {},
                     {"cleanup inside 'defer' must complete normally without returning"});
        if (ret.value) (void)checkExpr(*ret.value, std::nullopt);
        return makeErrorExpr(span);
    }

    const TypeId fnRet = curFn().returnType;
    hir::ExprPtr hirVal;
    TypeId valType = TypeRegistry::kUnit;
    if (ret.value) {
        hirVal = checkExpr(*ret.value, fnRet);
        valType = hirVal->type;
    }

    const auto &tr = program_.types;
    if (!tr.isError(valType) && tr.isRecord(valType)) {
        if (auto clIt = closureRecords_.find(tr.get(valType).recordId);
            clIt != closureRecords_.end() && clIt->second.capturesByRef) {
            diags_.error("E2142",
                         "closure capturing local variable by reference cannot escape its defining "
                         "function",
                         ret.value ? ret.value->span : span, {},
                         {"only closures capturing immutable values by copy can be returned"});
        }
    }
    if (!tr.isError(valType) && !tr.isNever(valType) && !tr.isError(fnRet) && valType != fnRet) {
        if (hirVal && canImplicitlyCoerce(valType, fnRet)) {
            hirVal = coerceExpr(std::move(hirVal), fnRet);
        } else {
            diags_.error("E2010",
                         "mismatched 'return' type: expected '" + tr.format(fnRet) + "', found '" +
                             tr.format(valType) + "'",
                         ret.value ? ret.value->span : span, {}, mismatchHelp(fnRet, valType));
        }
    }

    bool isMustTail = false;
    for (const auto &h : ret.hints) {
        if (h.name == "musttail") {
            if (h.intArg.has_value()) {
                diags_.error("E6003", "hint '@musttail' does not take an integer argument", h.span);
                continue;
            }
            if (requireLowLevel(h.span, "@musttail")) {
                isMustTail = true;
            }
        } else {
            reportUnknownHint(diags_, h);
        }
    }

    if (isMustTail && hirVal && !tr.isError(hirVal->type)) {
        const auto &caller = curFn();
        auto nonZstParams = [&](const std::vector<TypeId> &ps) {
            std::vector<TypeId> out;
            out.reserve(ps.size());
            for (TypeId t : ps) {
                if (!tr.isZeroSized(t)) out.push_back(t);
            }
            return out;
        };

        bool validTailCall = false;
        if (const auto *call = std::get_if<hir::CallExpr>(&hirVal->node)) {
            const hir::Function &callee = program_.functions[call->callee];
            if (callee.isVariadic || caller.isVariadic) {
                diags_.error("E7004", "'@musttail' cannot be used with variadic functions", span);
            } else if (callee.isExtern != caller.isExtern ||
                       callee.callingConv != caller.callingConv) {
                diags_.error("E7004",
                             "'@musttail' callee '" + callee.name +
                                 "' calling convention does not match enclosing function '" +
                                 caller.name + "'",
                             span);
            } else if (callee.returnType != caller.returnType) {
                diags_.error("E7004",
                             "'@musttail' callee return type '" + tr.format(callee.returnType) +
                                 "' does not match enclosing function return type '" +
                                 tr.format(caller.returnType) + "'",
                             span);
            } else if (nonZstParams(callee.paramTypes) != nonZstParams(caller.paramTypes)) {
                diags_.error("E7004",
                             "'@musttail' callee parameter ABI signature does not match enclosing "
                             "function '" +
                                 caller.name + "'",
                             span);
            } else {
                validTailCall = true;
            }
        } else if (const auto *icall = std::get_if<hir::IndirectCallExpr>(&hirVal->node)) {
            if (tr.isFnPtr(icall->callee->type)) {
                const auto &fi = tr.get(icall->callee->type).fnPtrInfo;
                if (caller.isExtern || caller.callingConv != CallingConv::Stag ||
                    caller.isVariadic) {
                    diags_.error("E7004",
                                 "'@musttail' indirect call requires a non-extern non-variadic "
                                 "enclosing function",
                                 span);
                } else if (fi.returnType != caller.returnType) {
                    diags_.error("E7004",
                                 "'@musttail' indirect callee return type '" +
                                     tr.format(fi.returnType) +
                                     "' does not match enclosing function return type '" +
                                     tr.format(caller.returnType) + "'",
                                 span);
                } else if (nonZstParams(fi.params) != nonZstParams(caller.paramTypes)) {
                    diags_.error("E7004",
                                 "'@musttail' indirect callee parameter ABI signature does not "
                                 "match enclosing function '" +
                                     caller.name + "'",
                                 span);
                } else {
                    validTailCall = true;
                }
            } else {
                diags_.error("E7004", "'@musttail' requires a direct or function-pointer call",
                             span);
            }
        } else {
            diags_.error("E7004",
                         "'@musttail return' requires a direct or indirect function call expression",
                         span);
        }

        if (validTailCall) {
            if (!caller.isExtern) {
                for (TypeId pt : caller.paramTypes) {
                    if (tr.isZeroSized(pt)) continue;
                    const TypeEntry &pe = tr.get(pt);
                    bool isIndirectAgg = false;
                    if (pe.kind == TypeKind::Array && pe.arrayInfo.length > 16) {
                        isIndirectAgg = true;
                    } else if (pe.kind == TypeKind::Record || pe.kind == TypeKind::Choice ||
                               pe.kind == TypeKind::Tuple || pe.kind == TypeKind::Array) {
                        const TypeLayout lay =
                            computeTypeLayout(program_.types, pt, *dataLayout_, layoutCtx_);
                        if (lay.size > 64ULL) {
                            isIndirectAgg = true;
                        }
                    }
                    if (isIndirectAgg) {
                        diags_.error("E7004",
                                     "'@musttail' cannot pass large aggregate parameter '" +
                                         tr.format(pt) +
                                         "' by value; indirect stack arguments do not survive "
                                         "tail-call frame reuse",
                                     span, {},
                                     {"pass a pointer to the aggregate instead of passing it by "
                                      "value"});
                        validTailCall = false;
                        break;
                    }
                }
            }
            if (validTailCall) {
                auto checkArgNoLocalAddr = [&](const hir::Expr &arg) -> bool {
                    const hir::Expr *cur = &arg;
                    while (cur != nullptr) {
                        if (const auto *ao = std::get_if<hir::AddrOfExpr>(&cur->node)) {
                            const hir::Expr *base = ao->operand.get();
                            while (base != nullptr) {
                                if (const auto *lr = std::get_if<hir::LocalRef>(&base->node)) {
                                    diags_.error(
                                        "E7004",
                                        "'@musttail' call argument cannot pass the address of "
                                        "caller local '" +
                                            curFn().locals[lr->local].name +
                                            "' across tail-call frame reuse",
                                        arg.span);
                                    return false;
                                }
                                if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&base->node)) {
                                    if (fa->autoDeref) break;
                                    base = fa->base.get();
                                } else if (const auto *ti =
                                               std::get_if<hir::TupleIndexExpr>(&base->node)) {
                                    if (ti->autoDeref) break;
                                    base = ti->base.get();
                                } else if (const auto *ix =
                                               std::get_if<hir::IndexExpr>(&base->node)) {
                                    if (ix->autoDeref || tr.isSlice(ix->containerType) ||
                                        tr.isStr(ix->containerType)) {
                                        break;
                                    }
                                    base = ix->base.get();
                                } else {
                                    break;
                                }
                            }
                            break;
                        }
                        if (const auto *ca = std::get_if<hir::CastExpr>(&cur->node)) {
                            cur = ca->expr.get();
                        } else if (const auto *po = std::get_if<hir::PtrOffsetExpr>(&cur->node)) {
                            cur = po->base.get();
                        } else {
                            break;
                        }
                    }
                    return true;
                };
                if (const auto *call = std::get_if<hir::CallExpr>(&hirVal->node)) {
                    for (const auto &a : call->args) {
                        if (a && !checkArgNoLocalAddr(*a)) {
                            validTailCall = false;
                            break;
                        }
                    }
                } else if (const auto *icall = std::get_if<hir::IndirectCallExpr>(&hirVal->node)) {
                    for (const auto &a : icall->args) {
                        if (a && !checkArgNoLocalAddr(*a)) {
                            validTailCall = false;
                            break;
                        }
                    }
                }
            }
        }

        if (validTailCall) {
            if (activeCleanupDepth_ > 0) {
                diags_.error("E7004",
                             "'@musttail return' is not allowed while 'defer' or 'zone' cleanups "
                             "are active",
                             span);
                validTailCall = false;
            } else {
                for (const auto &scope : scopes_) {
                    for (const auto &[locName, locId] : scope) {
                        if (locId < localMovedAt_.size() && localMovedAt_[locId].has_value()) {
                            continue;
                        }
                        if (typeNeedsDrop(curFn().locals[locId].type)) {
                            diags_.error("E7004",
                                         "'@musttail return' is not allowed while local '" +
                                             locName + "' requires Drop cleanup on exit",
                                         span);
                            validTailCall = false;
                            break;
                        }
                    }
                    if (!validTailCall) break;
                }
            }
        }
        isMustTail = validTailCall;
    } else if (isMustTail && !hirVal) {
        diags_.error("E7004", "'@musttail return' requires a tail-call expression", span);
        isMustTail = false;
    }

    return std::make_unique<hir::Expr>(
        hir::Expr{hir::ReturnExpr{std::move(hirVal), isMustTail}, TypeRegistry::kNever, span});
}

hir::ExprPtr SemanticAnalyzer::checkDispatch(const ast::DispatchExpr &disp, Span span,
                                             std::optional<TypeId> expected) {
    if (!requireLowLevel(span, "computed-goto 'dispatch'")) {
        return makeErrorExpr(span);
    }

    const auto &tr = program_.types;
    auto indexExpr = checkExpr(*disp.indexExpr, TypeRegistry::kI64);
    if (tr.isError(indexExpr->type)) {
        return makeErrorExpr(span);
    }
    if (!tr.isNever(indexExpr->type) && !tr.isConcreteInt(indexExpr->type)) {
        diags_.error("E7006",
                     "'dispatch' initial index must be a concrete integer type, found '" +
                         tr.format(indexExpr->type) + "'",
                     indexExpr->span);
        return makeErrorExpr(span);
    }

    if (disp.targets.empty()) {
        diags_.error("E7006", "'dispatch' jump table must declare at least one '@label' target",
                     span);
        return makeErrorExpr(span);
    }

    std::unordered_map<std::string, uint32_t> labelToIndex;
    for (uint32_t i = 0; i < disp.targets.size(); ++i) {
        if (!labelToIndex.emplace(disp.targets[i], i).second) {
            diags_.error("E7006",
                         "duplicate target label '@" + disp.targets[i] +
                             "' in 'dispatch' jump table",
                         disp.targetSpans[i]);
            return makeErrorExpr(span);
        }
    }

    std::unordered_map<std::string, const ast::DispatchArm *> armMap;
    for (const auto &arm : disp.arms) {
        if (labelToIndex.find(arm.label) == labelToIndex.end()) {
            diags_.error("E7006",
                         "'dispatch' arm '@" + arm.label +
                             "' is not listed in the dispatch jump table",
                         arm.labelSpan);
            return makeErrorExpr(span);
        }
        if (!armMap.emplace(arm.label, &arm).second) {
            diags_.error("E7006", "duplicate 'dispatch' arm '@" + arm.label + "'", arm.labelSpan);
            return makeErrorExpr(span);
        }
    }
    for (uint32_t i = 0; i < disp.targets.size(); ++i) {
        if (armMap.find(disp.targets[i]) == armMap.end()) {
            diags_.error("E7006",
                         "missing 'dispatch' arm implementation for target '@" +
                             disp.targets[i] + "'",
                         disp.targetSpans[i]);
            return makeErrorExpr(span);
        }
    }

    const hir::DispatchId dispId = nextDispatchId_++;
    const hir::LoopId breakLoopId = nextLoopId_++;

    LoopContext loopCtx;
    loopCtx.id = breakLoopId;
    loopCtx.isWhileLoop = false;
    loopCtx.deferDepth = deferDepth_;
    loopCtx.expectedBreakType = expected;

    DispatchContext dispCtx;
    dispCtx.id = dispId;
    dispCtx.breakLoopId = breakLoopId;
    dispCtx.deferDepth = deferDepth_;
    dispCtx.labelToIndex = labelToIndex;

    const auto movedBefore = localMovedAt_;
    const size_t nBefore = movedBefore.size();

    loopStack_.push_back(loopCtx);
    dispatchStack_.push_back(dispCtx);

    std::vector<hir::DispatchArm> hirArms;
    hirArms.reserve(disp.targets.size());
    bool anyArmFallsThrough = false;
    for (uint32_t i = 0; i < disp.targets.size(); ++i) {
        const auto *arm = armMap.at(disp.targets[i]);
        localMovedAt_ = movedBefore;
        auto bodyHir = checkBlock(*arm->body, TypeRegistry::kUnit);
        if (!tr.isError(bodyHir->type) && !tr.isNever(bodyHir->type) &&
            !tr.isUnit(bodyHir->type)) {
            diags_.error("E7006",
                         "'dispatch' arm '@" + arm->label +
                             "' must end with 'jump', 'break', 'return', or evaluate to 'unit', "
                             "found '" +
                             tr.format(bodyHir->type) + "'",
                         bodyHir->span);
        }
        if (!tr.isNever(bodyHir->type)) {
            anyArmFallsThrough = true;
        }
        for (size_t k = 0; k < nBefore && k < localMovedAt_.size(); ++k) {
            if (!movedBefore[k].has_value() && localMovedAt_[k].has_value()) {
                diags_.error("E2133",
                             "value '" + curFn().locals[k].name +
                                 "' moved inside 'dispatch' arm on a path that can re-enter",
                             *localMovedAt_[k]);
            }
        }
        hirArms.push_back(hir::DispatchArm{arm->label, std::move(bodyHir), arm->span});
    }
    localMovedAt_ = movedBefore;

    dispatchStack_.pop_back();
    LoopContext finalLoop = loopStack_.back();
    loopStack_.pop_back();

    TypeId resultTy = TypeRegistry::kNever;
    if (finalLoop.hasBreak) {
        resultTy = finalLoop.resolvedBreakType.value_or(TypeRegistry::kUnit);
        if (anyArmFallsThrough && !tr.isUnit(resultTy) && !tr.isError(resultTy) &&
            !tr.isNever(resultTy)) {
            diags_.error("E7006",
                         "'dispatch' arms that fall through implicitly exit with 'unit', which "
                         "conflicts with 'break' value type '" +
                             tr.format(resultTy) + "'",
                         span);
        }
    } else if (anyArmFallsThrough) {
        resultTy = TypeRegistry::kUnit;
    }

    return std::make_unique<hir::Expr>(hir::Expr{
        hir::DispatchExpr{dispId, breakLoopId, std::move(indexExpr), std::move(hirArms)},
        resultTy,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkJump(const ast::JumpExpr &jmp, Span span) {
    if (!requireLowLevel(span, jmp.isAddr ? "computed-goto 'jump_addr'" : "computed-goto 'jump'")) {
        return makeErrorExpr(span);
    }
    if (dispatchStack_.empty()) {
        diags_.error("E7006",
                     std::string("'") + (jmp.isAddr ? "jump_addr" : "jump") +
                         "' can only be used inside a 'dispatch' block",
                     span);
        if (jmp.target) (void)checkExpr(*jmp.target, std::nullopt);
        return makeErrorExpr(span);
    }
    const DispatchContext &ctx = dispatchStack_.back();
    if (ctx.deferDepth < deferDepth_) {
        diags_.error("E2087",
                     "'jump' inside 'defer' cannot transfer control inside an enclosing 'dispatch'",
                     span);
        if (jmp.target) (void)checkExpr(*jmp.target, std::nullopt);
        return makeErrorExpr(span);
    }

    const auto &tr = program_.types;
    std::optional<TypeId> exp =
        jmp.isAddr ? std::optional<TypeId>(program_.types.getPointer(TypeRegistry::kU8, false))
                   : std::optional<TypeId>(TypeRegistry::kI64);
    auto target = checkExpr(*jmp.target, exp);
    if (tr.isError(target->type)) return makeErrorExpr(span);
    if (tr.isNever(target->type)) {
        return target;
    }
    if (jmp.isAddr) {
        const TypeId u8Ptr = program_.types.getPointer(TypeRegistry::kU8, false);
        const TypeId u8MutPtr = program_.types.getPointer(TypeRegistry::kU8, true);
        if (target->type != u8Ptr && target->type != u8MutPtr) {
            diags_.error("E7006",
                         "'jump_addr' target must be '*u8' (obtained from 'dispatch_addr(@arm)'), "
                         "found '" +
                             tr.format(target->type) + "'",
                         target->span);
            return makeErrorExpr(span);
        }
    } else if (!tr.isConcreteInt(target->type)) {
        diags_.error("E7006",
                     "'jump' target index must be a concrete integer type, found '" +
                         tr.format(target->type) + "'",
                     target->span);
        return makeErrorExpr(span);
    }

    return std::make_unique<hir::Expr>(hir::Expr{
        hir::JumpExpr{ctx.id, std::move(target), jmp.isAddr},
        TypeRegistry::kNever,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkDispatchAddr(const ast::DispatchAddrExpr &da, Span span) {
    if (!requireLowLevel(span, "computed-goto 'dispatch_addr'")) {
        return makeErrorExpr(span);
    }
    if (dispatchStack_.empty()) {
        diags_.error("E7006", "'dispatch_addr' can only be used inside a 'dispatch' block", span);
        return makeErrorExpr(span);
    }
    const DispatchContext &ctx = dispatchStack_.back();
    auto it = ctx.labelToIndex.find(da.label);
    if (it == ctx.labelToIndex.end()) {
        diags_.error("E7006",
                     "unknown dispatch arm '@" + da.label + "' in enclosing 'dispatch' block",
                     da.labelSpan);
        return makeErrorExpr(span);
    }
    const TypeId u8Ptr = program_.types.getPointer(TypeRegistry::kU8, false);
    return std::make_unique<hir::Expr>(hir::Expr{
        hir::DispatchAddrExpr{ctx.id, it->second},
        u8Ptr,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkAsm(const ast::AsmExpr &asmExpr, Span span) {
    const auto &tr = program_.types;
    bool hadError = false;

    if (asmExpr.templates.empty()) {
        diags_.error("E2050", "'asm' block must contain at least one template string", span, {},
                     {"add an assembly instruction template string, e.g. \"nop\""});
        hadError = true;
    }

    if (asmExpr.outputs.size() > 1 && !allowUnsafeLowLevel_) {
        diags_.error("E2051", "'asm' block supports at most one 'out(...)' operand",
                     asmExpr.outputs[1].span,
                     {DiagnosticNote{"first output operand declared here", asmExpr.outputs[0].span}},
                     {"pass '--unsafe' to enable multi-output 'asm' blocks"});
        hadError = true;
    }

    if (!asmExpr.inouts.empty()) {
        if (!requireLowLevel(asmExpr.inouts[0].span, "'asm' inout operands")) {
            hadError = true;
        }
    }
    if (asmExpr.isPure) {
        if (!requireLowLevel(span, "'asm' pure modifier")) {
            hadError = true;
        }
    }
    bool hasAnyNamedOperand = false;
    for (const auto &o : asmExpr.outputs) {
        if (o.name.has_value()) hasAnyNamedOperand = true;
    }
    for (const auto &io : asmExpr.inouts) {
        if (io.name.has_value()) hasAnyNamedOperand = true;
    }
    for (const auto &in : asmExpr.inputs) {
        if (in.name.has_value()) hasAnyNamedOperand = true;
    }
    if (hasAnyNamedOperand) {
        if (!requireLowLevel(span, "'asm' named operands")) {
            hadError = true;
        }
    }

    if (asmExpr.hasIntel && asmExpr.hasAtt) {
        diags_.error("E2053", "conflicting 'intel' and 'att' dialect options in 'asm' block",
                     asmExpr.attSpan,
                     {DiagnosticNote{"'intel' dialect specified here", asmExpr.intelSpan}});
        hadError = true;
    }
    if (asmExpr.isPure && asmExpr.isVolatile) {
        diags_.error("E2053", "conflicting 'pure' and 'volatile' options in 'asm' block", span);
        hadError = true;
    }

    std::unordered_map<std::string, size_t> namedOperands;
    auto registerNamed = [&](const std::optional<std::string> &name, Span sp, size_t opIdx) {
        if (!name.has_value()) return;
        if (!namedOperands.emplace(*name, opIdx).second) {
            diags_.error("E2055", "duplicate 'asm' operand name '" + *name + "'", sp);
            hadError = true;
        }
    };

    std::vector<TypeId> outputTypes;
    std::vector<std::string> outConstraints;
    outputTypes.reserve(asmExpr.outputs.size() + asmExpr.inouts.size());
    outConstraints.reserve(asmExpr.outputs.size() + asmExpr.inouts.size());

    for (const auto &o : asmExpr.outputs) {
        const size_t opIdx = outputTypes.size();
        registerNamed(o.name, o.span, opIdx);
        const TypeId ty = o.type ? resolveType(*o.type) : TypeRegistry::kError;
        if (tr.isError(ty)) {
            hadError = true;
        } else if (!isValidAsmScalarType(tr, ty, allowUnsafeLowLevel_)) {
            std::vector<std::string> helps;
            if (tr.isBool(ty)) {
                helps.push_back("use 'u8' or 'i32' as the asm output type, then cast 'as bool'");
            }
            diags_.error("E2052", "unsupported 'asm' output type '" + tr.format(ty) + "'",
                         o.type ? o.type->span : o.span, {}, std::move(helps));
            hadError = true;
        }
        if (o.constraint.empty() || o.constraint[0] != '=' ||
            hasForbiddenConstraintChars(o.constraint) ||
            o.constraint.find('~') != std::string::npos) {
            diags_.error("E2054", "invalid 'asm' output constraint '" + o.constraint + "'",
                         o.constraintSpan, {},
                         {"output constraints must start with '=', e.g. \"=r\" or \"=&r\""});
            hadError = true;
        }
        outputTypes.push_back(ty);
        outConstraints.push_back(o.constraint);
    }

    std::vector<hir::ExprPtr> inoutExprs;
    std::vector<size_t> inoutTiedOutIndices;
    inoutExprs.reserve(asmExpr.inouts.size());
    inoutTiedOutIndices.reserve(asmExpr.inouts.size());
    bool anyInputDiverges = false;

    for (const auto &io : asmExpr.inouts) {
        const size_t outIdx = outputTypes.size();
        registerNamed(io.name, io.span, outIdx);
        if (io.constraint.size() < 2 || io.constraint[0] != '+' ||
            hasForbiddenConstraintChars(io.constraint) ||
            io.constraint.find('~') != std::string::npos) {
            diags_.error("E2054", "invalid 'asm' inout constraint '" + io.constraint + "'",
                         io.constraintSpan, {},
                         {"inout constraints must start with '+', e.g. \"+r\" or \"+x\""});
            hadError = true;
        }
        auto checkedVal = checkExpr(*io.value, std::nullopt);
        if (tr.isError(checkedVal->type)) {
            hadError = true;
        } else if (tr.isNever(checkedVal->type)) {
            anyInputDiverges = true;
        } else if (!isValidAsmScalarType(tr, checkedVal->type, allowUnsafeLowLevel_)) {
            diags_.error("E2052",
                         "unsupported 'asm' inout type '" + tr.format(checkedVal->type) + "'",
                         checkedVal->span);
            hadError = true;
        }
        outputTypes.push_back(checkedVal->type);
        std::string eqConstraint = "=";
        if (io.constraint.size() > 1) eqConstraint += io.constraint.substr(1);
        outConstraints.push_back(std::move(eqConstraint));
        inoutExprs.push_back(std::move(checkedVal));
        inoutTiedOutIndices.push_back(outIdx);
    }

    std::vector<hir::ExprPtr> hirInputs;
    std::vector<std::string> inConstraints;
    hirInputs.reserve(asmExpr.inputs.size() + inoutExprs.size());
    inConstraints.reserve(asmExpr.inputs.size() + inoutExprs.size());

    for (const auto &in : asmExpr.inputs) {
        const size_t opIdx = outputTypes.size() + hirInputs.size();
        registerNamed(in.name, in.span, opIdx);
        if (in.constraint.empty() || in.constraint[0] == '=' || in.constraint[0] == '~' ||
            in.constraint[0] == '+' || hasForbiddenConstraintChars(in.constraint)) {
            diags_.error("E2054", "invalid 'asm' input constraint '" + in.constraint + "'",
                         in.constraintSpan, {},
                         {"input constraints must not start with '=', '+', or '~', e.g. \"r\", "
                          "\"0\", or \"i\""});
            hadError = true;
        }

        auto checkedIn = checkExpr(*in.value, std::nullopt);
        if (tr.isError(checkedIn->type)) {
            hadError = true;
        } else if (tr.isNever(checkedIn->type)) {
            anyInputDiverges = true;
        } else if (!isValidAsmScalarType(tr, checkedIn->type, allowUnsafeLowLevel_)) {
            std::vector<std::string> helps;
            if (tr.isBool(checkedIn->type)) {
                helps.push_back("convert 'bool' to 'u8' or 'i32' with 'as' before passing to 'asm'");
            }
            diags_.error("E2052",
                         "unsupported 'asm' input type '" + tr.format(checkedIn->type) + "'",
                         checkedIn->span, {}, std::move(helps));
            hadError = true;
        }

        hirInputs.push_back(std::move(checkedIn));
        inConstraints.push_back(in.constraint);
    }

    for (size_t k = 0; k < inoutExprs.size(); ++k) {
        hirInputs.push_back(std::move(inoutExprs[k]));
        inConstraints.push_back(std::to_string(inoutTiedOutIndices[k]));
    }

    bool hasMemoryClobber = false;
    std::vector<std::string> clobberStrs;
    clobberStrs.reserve(asmExpr.clobbers.size());
    for (const auto &clob : asmExpr.clobbers) {
        if (!isValidClobberName(clob.name)) {
            diags_.error("E2054", "invalid 'asm' clobber name '" + clob.name + "'", clob.span, {},
                         {"use a plain register or clobber name such as \"cc\", \"memory\", or \"rax\""});
            hadError = true;
        } else {
            if (clob.name == "memory") hasMemoryClobber = true;
            clobberStrs.push_back("~{" + clob.name + "}");
        }
    }
    if (asmExpr.isPure && hasMemoryClobber) {
        diags_.error("E2053", "'asm' block marked 'pure' cannot declare a \"memory\" clobber",
                     span);
        hadError = true;
    }

    const size_t totalOperands = outputTypes.size() + hirInputs.size();
    std::string joinedTemplate;
    auto isIdentStart = [](char c) {
        return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
    };
    auto isIdentCont = [&](char c) { return isIdentStart(c) || (c >= '0' && c <= '9'); };

    for (size_t tIdx = 0; tIdx < asmExpr.templates.size(); ++tIdx) {
        const std::string &rawTpl = asmExpr.templates[tIdx];
        const Span tplSpan = asmExpr.templateSpans[tIdx];

        if (rawTpl.find('\0') != std::string::npos) {
            diags_.error("E2050", "'asm' template string cannot contain NUL byte '\\0'", tplSpan);
            hadError = true;
        }

        // Substitute named operand placeholders `{name}` -> `$N` and `${name:mod}` -> `${N:mod}`.
        std::string tpl;
        tpl.reserve(rawTpl.size());
        for (size_t i = 0; i < rawTpl.size(); ++i) {
            if (rawTpl[i] == '$' && i + 1 < rawTpl.size() && rawTpl[i + 1] == '$') {
                tpl.push_back('$');
                tpl.push_back('$');
                ++i;
                continue;
            }
            if (rawTpl[i] == '$' && i + 2 < rawTpl.size() && rawTpl[i + 1] == '{' &&
                isIdentStart(rawTpl[i + 2])) {
                size_t j = i + 2;
                while (j < rawTpl.size() && isIdentCont(rawTpl[j])) ++j;
                if (j < rawTpl.size() && (rawTpl[j] == ':' || rawTpl[j] == '}')) {
                    const std::string opName = rawTpl.substr(i + 2, j - (i + 2));
                    if (auto nit = namedOperands.find(opName); nit != namedOperands.end()) {
                        tpl += "${" + std::to_string(nit->second);
                        i = j - 1;
                        continue;
                    }
                    diags_.error("E2055",
                                 "'asm' template references unknown named operand '" + opName + "'",
                                 tplSpan);
                    hadError = true;
                }
            } else if (rawTpl[i] == '{' && i + 1 < rawTpl.size() && isIdentStart(rawTpl[i + 1]) &&
                       (i == 0 || rawTpl[i - 1] != '$')) {
                size_t j = i + 1;
                while (j < rawTpl.size() && isIdentCont(rawTpl[j])) ++j;
                if (j < rawTpl.size() && rawTpl[j] == '}') {
                    const std::string opName = rawTpl.substr(i + 1, j - (i + 1));
                    if (auto nit = namedOperands.find(opName); nit != namedOperands.end()) {
                        tpl += "$" + std::to_string(nit->second);
                        i = j;
                        continue;
                    }
                    if (!namedOperands.empty()) {
                        diags_.error("E2055",
                                     "'asm' template references unknown named operand '{" + opName +
                                         "}'",
                                     tplSpan);
                        hadError = true;
                    }
                }
            }
            tpl.push_back(rawTpl[i]);
        }

        for (size_t i = 0; i < tpl.size(); ++i) {
            if (tpl[i] != '$') continue;
            if (i + 1 >= tpl.size()) {
                diags_.error("E2055", "trailing unescaped '$' in 'asm' template", tplSpan, {},
                             {"use '$$' for a literal '$' character"});
                hadError = true;
                break;
            }
            if (tpl[i + 1] == '$') {
                ++i;
                continue;
            }
            size_t digitPos = i + 1;
            if (tpl[digitPos] == '{') {
                ++digitPos;
                if (digitPos < tpl.size() && tpl[digitPos] == ':') continue;
            }
            if (digitPos < tpl.size() && tpl[digitPos] >= '0' && tpl[digitPos] <= '9') {
                size_t opNum = 0;
                while (digitPos < tpl.size() && tpl[digitPos] >= '0' && tpl[digitPos] <= '9') {
                    if (opNum < 1000000) {
                        opNum = opNum * 10 + static_cast<size_t>(tpl[digitPos] - '0');
                    }
                    ++digitPos;
                }
                if (opNum >= totalOperands) {
                    diags_.error("E2055",
                                 "'asm' template references operand $" + std::to_string(opNum) +
                                     ", but only " + std::to_string(totalOperands) +
                                     " operand(s) were provided",
                                 tplSpan, {},
                                 {"operands are numbered starting at $0 (outputs, inouts, then "
                                  "inputs); use '$$' for a literal '$'"});
                    hadError = true;
                }
            }
        }

        if (tIdx > 0) joinedTemplate.push_back('\n');
        joinedTemplate += tpl;
    }

    if (hadError) return makeErrorExpr(span);

    std::string combinedConstraints;
    auto appendConstraint = [&](const std::string &part) {
        if (!combinedConstraints.empty()) combinedConstraints.push_back(',');
        combinedConstraints += part;
    };
    for (const auto &oc : outConstraints) appendConstraint(oc);
    for (const auto &ic : inConstraints) appendConstraint(ic);
    for (const auto &cl : clobberStrs) appendConstraint(cl);

    const bool hasOutput = !outputTypes.empty();
    if (!anyInputDiverges) {
        llvm::LLVMContext verifyCtx;
        llvm::Type *retTy = llvm::Type::getVoidTy(verifyCtx);
        if (outputTypes.size() == 1) {
            retTy = semaTypeToLlvmType(tr, outputTypes[0], verifyCtx);
        } else if (outputTypes.size() > 1) {
            std::vector<llvm::Type *> outLlvmTys;
            outLlvmTys.reserve(outputTypes.size());
            for (TypeId ot : outputTypes) {
                outLlvmTys.push_back(semaTypeToLlvmType(tr, ot, verifyCtx));
            }
            retTy = llvm::StructType::get(verifyCtx, outLlvmTys);
        }
        std::vector<llvm::Type *> argTys;
        argTys.reserve(hirInputs.size());
        for (const auto &inExpr : hirInputs) {
            argTys.push_back(semaTypeToLlvmType(tr, inExpr->type, verifyCtx));
        }
        llvm::FunctionType *fnTy = llvm::FunctionType::get(retTy, argTys, false);
        if (llvm::Error err = llvm::InlineAsm::verify(fnTy, combinedConstraints)) {
            diags_.error("E2056",
                         "invalid LLVM inline assembly constraints '" + combinedConstraints +
                             "': " + llvm::toString(std::move(err)),
                         span);
            return makeErrorExpr(span);
        }
    }

    const bool hasSideEffects =
        asmExpr.isPure ? false : (asmExpr.isVolatile || !hasOutput || hasMemoryClobber);
    TypeId resultTy = TypeRegistry::kUnit;
    if (anyInputDiverges) {
        resultTy = TypeRegistry::kNever;
    } else if (outputTypes.size() == 1) {
        resultTy = outputTypes[0];
    } else if (outputTypes.size() > 1) {
        resultTy = program_.types.getTuple(outputTypes);
    }

    return std::make_unique<hir::Expr>(hir::Expr{
        hir::AsmExpr{
            std::move(joinedTemplate),
            std::move(combinedConstraints),
            std::move(hirInputs),
            std::move(outputTypes),
            hasOutput,
            hasSideEffects,
            asmExpr.isAlignStack,
            asmExpr.hasIntel,
        },
        resultTy,
        span,
    });
}

TypeId SemanticAnalyzer::getOrCreateRangeType(TypeId elemTy, bool inclusive) {
    const uint64_t key = (static_cast<uint64_t>(elemTy) << 1) | (inclusive ? 1ULL : 0ULL);
    if (auto it = rangeRecordCache_.find(key); it != rangeRecordCache_.end()) {
        return program_.types.getRecord(it->second).typeId;
    }
    const std::string elemName = program_.types.format(elemTy);
    const std::string dispName =
        (inclusive ? "RangeInclusive<" : "Range<") + elemName + ">";
    const std::string irName =
        (inclusive ? "__stag_range_incl_" : "__stag_range_") + std::to_string(elemTy);
    const RecordId rid = program_.types.registerRecord(dispName, Span{}, irName);
    {
        RecordDef &rd = program_.types.getRecordMut(rid);
        rd.isRange = !inclusive;
        rd.isRangeInclusive = inclusive;
    }
    std::vector<RecordFieldInfo> fields;
    fields.push_back(RecordFieldInfo{"start", elemTy, Span{}});
    fields.push_back(RecordFieldInfo{"end", elemTy, Span{}});
    program_.types.setRecordFields(rid, std::move(fields));
    program_.types.computeAggregateLayoutFlags();
    rangeRecordCache_.emplace(key, rid);
    return program_.types.getRecord(rid).typeId;
}

hir::ExprPtr SemanticAnalyzer::checkRangeExpr(const ast::RangeExpr &r, Span span,
                                              std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    std::optional<TypeId> elemExpected;
    if (expected.has_value() && tr.isRecord(*expected)) {
        const RecordDef &rd = tr.getRecord(tr.get(*expected).recordId);
        if ((rd.isRange || rd.isRangeInclusive) && !rd.fields.empty()) {
            elemExpected = rd.fields[0].type;
        }
    }

    hir::ExprPtr startExpr;
    hir::ExprPtr endExpr;
    const bool startFlex = isUnsuffixedNumericTree(*r.start);
    const bool endFlex = isUnsuffixedNumericTree(*r.end);
    if (!elemExpected.has_value() && startFlex && !endFlex) {
        endExpr = checkExpr(*r.end, std::nullopt);
        if (!tr.isError(endExpr->type) && tr.isConcreteInt(endExpr->type)) {
            elemExpected = endExpr->type;
        }
        startExpr = checkExpr(*r.start, elemExpected);
    } else {
        startExpr = checkExpr(*r.start, elemExpected);
        if (!elemExpected.has_value() && !tr.isError(startExpr->type) &&
            tr.isConcreteInt(startExpr->type)) {
            elemExpected = startExpr->type;
        }
        endExpr = checkExpr(*r.end, elemExpected);
    }

    if (tr.isError(startExpr->type) || tr.isError(endExpr->type)) {
        return makeErrorExpr(span);
    }
    if (tr.isNever(startExpr->type) || tr.isNever(endExpr->type)) {
        hir::BlockExpr blk;
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(startExpr)}, span});
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(endExpr)}, span});
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }
    if (!tr.isConcreteInt(startExpr->type)) {
        diags_.error("E2138",
                     "range start must have integer type, found '" + tr.format(startExpr->type) +
                         "'",
                     startExpr->span);
        return makeErrorExpr(span);
    }
    if (endExpr->type != startExpr->type) {
        diags_.error("E2138",
                     "range bounds must have the same integer type: start is '" +
                         tr.format(startExpr->type) + "', end is '" + tr.format(endExpr->type) +
                         "'",
                     endExpr->span, {}, mismatchHelp(startExpr->type, endExpr->type));
        return makeErrorExpr(span);
    }

    const TypeId rangeTy = getOrCreateRangeType(startExpr->type, r.inclusive);
    const RecordId rid = program_.types.get(rangeTy).recordId;
    hir::RecordLitExpr lit;
    lit.recordId = rid;
    lit.fieldInits.emplace_back(0U, std::move(startExpr));
    lit.fieldInits.emplace_back(1U, std::move(endExpr));
    return std::make_unique<hir::Expr>(hir::Expr{std::move(lit), rangeTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkForExpr(const ast::ForExpr &fe, Span span) {
    const auto &tr = program_.types;
    if (fe.label.has_value()) {
        for (const auto &active : loopStack_) {
            if (active.label.has_value() && *active.label == *fe.label) {
                diags_.error("E2034",
                             "duplicate active loop label '@" + *fe.label + "'", fe.labelSpan,
                             {DiagnosticNote{"previous active label here", active.labelSpan}},
                             {"use a distinct label name for the nested loop"});
                break;
            }
        }
    }

    auto makeLocalRef = [&](hir::LocalId lid, TypeId ty, Span sp, bool isMove = false) {
        return std::make_unique<hir::Expr>(hir::Expr{hir::LocalRef{lid, isMove}, ty, sp});
    };

    auto checkForBodyWithVar = [&](hir::LoopId loopId, TypeId varTy, hir::ExprPtr varInitExpr,
                                   std::vector<hir::Stmt> preambleStmts) -> hir::ExprPtr {
        const auto movedBeforeLoop = localMovedAt_;
        const size_t nBeforeLoop = movedBeforeLoop.size();

        LoopContext ctx;
        ctx.id = loopId;
        ctx.label = fe.label;
        ctx.labelSpan = fe.labelSpan;
        ctx.isWhileLoop = true;
        ctx.deferDepth = deferDepth_;
        ctx.expectedBreakType = TypeRegistry::kUnit;

        pushScope();
        const hir::LocalId varLoc =
            declareLocal(fe.varName, varTy, fe.isMutable, false, 0, fe.varSpan);

        hir::BlockExpr loopBody;
        loopBody.stmts.push_back(
            hir::Stmt{hir::BindingStmt{varLoc, std::move(varInitExpr)}, fe.varSpan});
        for (auto &ps : preambleStmts) {
            loopBody.stmts.push_back(std::move(ps));
        }

        loopStack_.push_back(ctx);
        auto userBody = checkBlock(*fe.body, TypeRegistry::kUnit);
        loopStack_.pop_back();
        popScope();

        if (!tr.isError(userBody->type) && !tr.isUnit(userBody->type) &&
            !tr.isNever(userBody->type)) {
            diags_.error("E2033",
                         "'for' loop body must have type 'unit', found '" +
                             tr.format(userBody->type) + "'",
                         userBody->span, {},
                         {"add ';' to discard the final expression value"});
        }
        if (!tr.isNever(userBody->type)) {
            for (size_t i = 0; i < nBeforeLoop && i < localMovedAt_.size(); ++i) {
                if (!movedBeforeLoop[i].has_value() && localMovedAt_[i].has_value()) {
                    diags_.error("E2133",
                                 "value '" + curFn().locals[i].name +
                                     "' moved inside 'for' loop on a path that can repeat",
                                 *localMovedAt_[i], {},
                                 {"borrow with '&' or re-initialize the 'var' variable before the "
                                  "next iteration"});
                }
            }
        }
        loopBody.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(userBody)}, fe.body->span});
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(loopBody), TypeRegistry::kUnit, fe.body->span});
    };

    // Case 1: Direct range literal `for i in lo..hi` or `for i in lo..=hi`
    if (const auto *rng = std::get_if<ast::RangeExpr>(&fe.iterable->node)) {
        auto rngExpr = checkRangeExpr(*rng, fe.iterable->span, std::nullopt);
        if (tr.isError(rngExpr->type)) {
            pushScope();
            (void)declareLocal(fe.varName, TypeRegistry::kError, fe.isMutable, false, 0,
                               fe.varSpan);
            (void)checkBlock(*fe.body, TypeRegistry::kUnit);
            popScope();
            return makeErrorExpr(span);
        }
        if (tr.isNever(rngExpr->type)) {
            return rngExpr;
        }
        const RecordId rRecId = tr.get(rngExpr->type).recordId;
        const TypeId elemTy = tr.getRecord(rRecId).fields[0].type;
        auto *lit = std::get_if<hir::RecordLitExpr>(&rngExpr->node);
        hir::ExprPtr startInit = std::move(lit->fieldInits[0].second);
        hir::ExprPtr endInit = std::move(lit->fieldInits[1].second);

        pushScope();
        hir::BlockExpr outer;
        const hir::LocalId curLoc =
            declareLocal("_for_cur", elemTy, true, false, 0, fe.iterable->span);
        const hir::LocalId endLoc =
            declareLocal("_for_end", elemTy, false, false, 0, fe.iterable->span);
        outer.stmts.push_back(
            hir::Stmt{hir::BindingStmt{curLoc, std::move(startInit)}, fe.iterable->span});
        outer.stmts.push_back(
            hir::Stmt{hir::BindingStmt{endLoc, std::move(endInit)}, fe.iterable->span});

        const hir::LoopId loopId = nextLoopId_++;
        hir::ExprPtr condExpr;
        std::vector<hir::Stmt> stepStmts;

        if (!rng->inclusive) {
            condExpr = std::make_unique<hir::Expr>(hir::Expr{
                hir::BinaryExpr{ast::BinaryOp::Lt, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                makeLocalRef(endLoc, elemTy, fe.iterable->span)},
                TypeRegistry::kBool,
                fe.iterable->span,
            });
            auto one = std::make_unique<hir::Expr>(
                hir::Expr{hir::IntConst{1}, elemTy, fe.iterable->span});
            auto nextCur = std::make_unique<hir::Expr>(hir::Expr{
                hir::BinaryExpr{ast::BinaryOp::Add, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                std::move(one)},
                elemTy,
                fe.iterable->span,
            });
            auto incAssign = std::make_unique<hir::Expr>(hir::Expr{
                hir::AssignExpr{ast::AssignOp::Assign,
                                makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                std::move(nextCur)},
                TypeRegistry::kUnit,
                fe.iterable->span,
            });
            stepStmts.push_back(hir::Stmt{hir::ExprStmt{std::move(incAssign)}, fe.iterable->span});
        } else {
            // Overflow-safe inclusive range `lo..=hi` (handles hi == T::MAX without wrapping/trapping).
            const hir::LocalId doneLoc =
                declareLocal("_for_done", TypeRegistry::kBool, true, false, 0, fe.iterable->span);
            auto initDone = std::make_unique<hir::Expr>(hir::Expr{
                hir::BinaryExpr{ast::BinaryOp::Gt, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                makeLocalRef(endLoc, elemTy, fe.iterable->span)},
                TypeRegistry::kBool,
                fe.iterable->span,
            });
            outer.stmts.push_back(
                hir::Stmt{hir::BindingStmt{doneLoc, std::move(initDone)}, fe.iterable->span});
            condExpr = std::make_unique<hir::Expr>(hir::Expr{
                hir::UnaryExpr{ast::UnaryOp::Not,
                               makeLocalRef(doneLoc, TypeRegistry::kBool, fe.iterable->span)},
                TypeRegistry::kBool,
                fe.iterable->span,
            });
            auto atEnd = std::make_unique<hir::Expr>(hir::Expr{
                hir::BinaryExpr{ast::BinaryOp::Eq, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                makeLocalRef(endLoc, elemTy, fe.iterable->span)},
                TypeRegistry::kBool,
                fe.iterable->span,
            });
            auto setDone = std::make_unique<hir::Expr>(hir::Expr{
                hir::AssignExpr{ast::AssignOp::Assign,
                                makeLocalRef(doneLoc, TypeRegistry::kBool, fe.iterable->span),
                                std::make_unique<hir::Expr>(hir::Expr{
                                    hir::BoolConst{true}, TypeRegistry::kBool, fe.iterable->span})},
                TypeRegistry::kUnit,
                fe.iterable->span,
            });
            auto one = std::make_unique<hir::Expr>(
                hir::Expr{hir::IntConst{1}, elemTy, fe.iterable->span});
            auto nextCur = std::make_unique<hir::Expr>(hir::Expr{
                hir::BinaryExpr{ast::BinaryOp::Add, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                std::move(one)},
                elemTy,
                fe.iterable->span,
            });
            auto incAssign = std::make_unique<hir::Expr>(hir::Expr{
                hir::AssignExpr{ast::AssignOp::Assign,
                                makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                std::move(nextCur)},
                TypeRegistry::kUnit,
                fe.iterable->span,
            });
            auto stepIf = std::make_unique<hir::Expr>(hir::Expr{
                hir::IfExpr{std::move(atEnd), std::move(setDone), std::move(incAssign), {}},
                TypeRegistry::kUnit,
                fe.iterable->span,
            });
            stepStmts.push_back(hir::Stmt{hir::ExprStmt{std::move(stepIf)}, fe.iterable->span});
        }

        auto bodyExpr = checkForBodyWithVar(loopId, elemTy,
                                            makeLocalRef(curLoc, elemTy, fe.varSpan),
                                            std::move(stepStmts));
        hir::LoopHints lHints =
            fe.hints.empty() ? hir::LoopHints{} : lowerLoopHints(fe.hints, diags_);
        hir::LoopExpr hirLoop{loopId, std::move(condExpr), std::move(bodyExpr),
                              hir::ParallelKind::Unknown, std::nullopt, std::move(lHints), {}, {}};
        if (!fe.hints.empty()) {
            checkLoopContracts(fe.hints, hirLoop);
        }
        auto loopNode = std::make_unique<hir::Expr>(hir::Expr{
            std::move(hirLoop),
            TypeRegistry::kUnit,
            span,
        });
        outer.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(loopNode)}, span});
        popScope();
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(outer), TypeRegistry::kUnit, span});
    }

    // Evaluate general iterable expression.
    auto iterExpr = checkExpr(*fe.iterable, std::nullopt);
    const TypeId iterTy = iterExpr->type;
    if (tr.isError(iterTy)) {
        pushScope();
        (void)declareLocal(fe.varName, TypeRegistry::kError, fe.isMutable, false, 0, fe.varSpan);
        (void)checkBlock(*fe.body, TypeRegistry::kUnit);
        popScope();
        return makeErrorExpr(span);
    }
    if (tr.isNever(iterTy)) {
        return iterExpr;
    }

    // Case 2: Range<T> / RangeInclusive<T> value variable
    if (tr.isRecord(iterTy)) {
        const RecordId rRecId = tr.get(iterTy).recordId;
        const RecordDef &rd = tr.getRecord(rRecId);
        if (rd.isRange || rd.isRangeInclusive) {
            const TypeId elemTy = rd.fields[0].type;
            const bool inclusive = rd.isRangeInclusive;
            pushScope();
            hir::BlockExpr outer;
            const hir::LocalId rLoc =
                declareLocal("_for_rng", iterTy, false, false, 0, fe.iterable->span);
            outer.stmts.push_back(
                hir::Stmt{hir::BindingStmt{rLoc, std::move(iterExpr)}, fe.iterable->span});
            const hir::LocalId curLoc =
                declareLocal("_for_cur", elemTy, true, false, 0, fe.iterable->span);
            const hir::LocalId endLoc =
                declareLocal("_for_end", elemTy, false, false, 0, fe.iterable->span);
            auto startField = std::make_unique<hir::Expr>(hir::Expr{
                hir::FieldAccessExpr{makeLocalRef(rLoc, iterTy, fe.iterable->span), rRecId, 0,
                                     false},
                elemTy,
                fe.iterable->span,
            });
            auto endField = std::make_unique<hir::Expr>(hir::Expr{
                hir::FieldAccessExpr{makeLocalRef(rLoc, iterTy, fe.iterable->span), rRecId, 1,
                                     false},
                elemTy,
                fe.iterable->span,
            });
            outer.stmts.push_back(
                hir::Stmt{hir::BindingStmt{curLoc, std::move(startField)}, fe.iterable->span});
            outer.stmts.push_back(
                hir::Stmt{hir::BindingStmt{endLoc, std::move(endField)}, fe.iterable->span});

            const hir::LoopId loopId = nextLoopId_++;
            hir::ExprPtr condExpr;
            std::vector<hir::Stmt> stepStmts;
            if (!inclusive) {
                condExpr = std::make_unique<hir::Expr>(hir::Expr{
                    hir::BinaryExpr{ast::BinaryOp::Lt,
                                    makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                    makeLocalRef(endLoc, elemTy, fe.iterable->span)},
                    TypeRegistry::kBool,
                    fe.iterable->span,
                });
                auto incAssign = std::make_unique<hir::Expr>(hir::Expr{
                    hir::AssignExpr{
                        ast::AssignOp::Assign, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                        std::make_unique<hir::Expr>(hir::Expr{
                            hir::BinaryExpr{
                                ast::BinaryOp::Add,
                                makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                std::make_unique<hir::Expr>(hir::Expr{
                                    hir::IntConst{1}, elemTy, fe.iterable->span})},
                            elemTy,
                            fe.iterable->span})},
                    TypeRegistry::kUnit,
                    fe.iterable->span,
                });
                stepStmts.push_back(
                    hir::Stmt{hir::ExprStmt{std::move(incAssign)}, fe.iterable->span});
            } else {
                const hir::LocalId doneLoc = declareLocal("_for_done", TypeRegistry::kBool, true,
                                                          false, 0, fe.iterable->span);
                auto initDone = std::make_unique<hir::Expr>(hir::Expr{
                    hir::BinaryExpr{ast::BinaryOp::Gt,
                                    makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                    makeLocalRef(endLoc, elemTy, fe.iterable->span)},
                    TypeRegistry::kBool,
                    fe.iterable->span,
                });
                outer.stmts.push_back(
                    hir::Stmt{hir::BindingStmt{doneLoc, std::move(initDone)}, fe.iterable->span});
                condExpr = std::make_unique<hir::Expr>(hir::Expr{
                    hir::UnaryExpr{ast::UnaryOp::Not,
                                   makeLocalRef(doneLoc, TypeRegistry::kBool, fe.iterable->span)},
                    TypeRegistry::kBool,
                    fe.iterable->span,
                });
                auto atEnd = std::make_unique<hir::Expr>(hir::Expr{
                    hir::BinaryExpr{ast::BinaryOp::Eq,
                                    makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                    makeLocalRef(endLoc, elemTy, fe.iterable->span)},
                    TypeRegistry::kBool,
                    fe.iterable->span,
                });
                auto setDone = std::make_unique<hir::Expr>(hir::Expr{
                    hir::AssignExpr{
                        ast::AssignOp::Assign,
                        makeLocalRef(doneLoc, TypeRegistry::kBool, fe.iterable->span),
                        std::make_unique<hir::Expr>(hir::Expr{
                            hir::BoolConst{true}, TypeRegistry::kBool, fe.iterable->span})},
                    TypeRegistry::kUnit,
                    fe.iterable->span,
                });
                auto incAssign = std::make_unique<hir::Expr>(hir::Expr{
                    hir::AssignExpr{
                        ast::AssignOp::Assign, makeLocalRef(curLoc, elemTy, fe.iterable->span),
                        std::make_unique<hir::Expr>(hir::Expr{
                            hir::BinaryExpr{
                                ast::BinaryOp::Add,
                                makeLocalRef(curLoc, elemTy, fe.iterable->span),
                                std::make_unique<hir::Expr>(hir::Expr{
                                    hir::IntConst{1}, elemTy, fe.iterable->span})},
                            elemTy,
                            fe.iterable->span})},
                    TypeRegistry::kUnit,
                    fe.iterable->span,
                });
                auto stepIf = std::make_unique<hir::Expr>(hir::Expr{
                    hir::IfExpr{std::move(atEnd), std::move(setDone), std::move(incAssign), {}},
                    TypeRegistry::kUnit,
                    fe.iterable->span,
                });
                stepStmts.push_back(hir::Stmt{hir::ExprStmt{std::move(stepIf)}, fe.iterable->span});
            }

            auto bodyExpr = checkForBodyWithVar(loopId, elemTy,
                                                makeLocalRef(curLoc, elemTy, fe.varSpan),
                                                std::move(stepStmts));
            hir::LoopHints lHints =
                fe.hints.empty() ? hir::LoopHints{} : lowerLoopHints(fe.hints, diags_);
            hir::LoopExpr hirLoop{loopId, std::move(condExpr), std::move(bodyExpr),
                                  hir::ParallelKind::Unknown, std::nullopt, std::move(lHints), {}, {}};
            if (!fe.hints.empty()) {
                checkLoopContracts(fe.hints, hirLoop);
            }
            auto loopNode = std::make_unique<hir::Expr>(hir::Expr{
                std::move(hirLoop),
                TypeRegistry::kUnit,
                span,
            });
            outer.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(loopNode)}, span});
            popScope();
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(outer), TypeRegistry::kUnit, span});
        }
    }

    // Case 3: Arrays, Slices, `str`, and pointers to Arrays/Slices (`&arr`, `&mut arr`, `&slice`, `&mut slice`).
    bool byRef = false;
    bool refMut = false;
    TypeId containerTy = iterTy;
    if (tr.isPointer(iterTy)) {
        const auto pi = tr.get(iterTy).ptrInfo;
        if (tr.isArray(pi.pointee) || tr.isSlice(pi.pointee) || tr.isStr(pi.pointee)) {
            byRef = true;
            refMut = pi.isMutable;
            containerTy = pi.pointee;
        }
    }

    if (tr.isArray(containerTy) || tr.isSlice(containerTy) || tr.isStr(containerTy)) {
        TypeId elemTy = TypeRegistry::kU8;
        if (tr.isArray(containerTy)) {
            elemTy = tr.get(containerTy).arrayInfo.element;
        } else if (tr.isSlice(containerTy)) {
            elemTy = tr.get(containerTy).sliceInfo.element;
        }

        if (!byRef && typeNeedsDrop(elemTy)) {
            diags_.error("E2134",
                         "cannot iterate by value over Drop element type '" + tr.format(elemTy) +
                             "'",
                         fe.iterable->span, {},
                         {"iterate by pointer instead: 'for p in &container { ... }'"});
            return makeErrorExpr(span);
        }
        if (byRef && refMut && tr.isSlice(containerTy) && !tr.get(containerTy).sliceInfo.isMutable) {
            refMut = false;
        }
        if (byRef && refMut && tr.isStr(containerTy)) {
            refMut = false;
        }
        const TypeId varTy = byRef ? program_.types.getPointer(elemTy, refMut) : elemTy;

        pushScope();
        hir::BlockExpr outer;
        const hir::LocalId contLoc =
            declareLocal("_for_src", iterTy, false, false, 0, fe.iterable->span);
        outer.stmts.push_back(
            hir::Stmt{hir::BindingStmt{contLoc, std::move(iterExpr)}, fe.iterable->span});

        hir::ExprPtr lenInit;
        if (tr.isArray(containerTy)) {
            lenInit = std::make_unique<hir::Expr>(hir::Expr{
                hir::IntConst{tr.get(containerTy).arrayInfo.length}, TypeRegistry::kI64,
                fe.iterable->span});
        } else {
            lenInit = std::make_unique<hir::Expr>(hir::Expr{
                hir::SlicePropExpr{makeLocalRef(contLoc, iterTy, fe.iterable->span), false, byRef},
                TypeRegistry::kI64,
                fe.iterable->span});
        }
        const hir::LocalId lenLoc =
            declareLocal("_for_len", TypeRegistry::kI64, false, false, 0, fe.iterable->span);
        const hir::LocalId idxLoc =
            declareLocal("_for_idx", TypeRegistry::kI64, true, false, 0, fe.iterable->span);
        outer.stmts.push_back(
            hir::Stmt{hir::BindingStmt{lenLoc, std::move(lenInit)}, fe.iterable->span});
        outer.stmts.push_back(hir::Stmt{
            hir::BindingStmt{idxLoc,
                             std::make_unique<hir::Expr>(hir::Expr{
                                 hir::IntConst{0}, TypeRegistry::kI64, fe.iterable->span})},
            fe.iterable->span});

        auto condExpr = std::make_unique<hir::Expr>(hir::Expr{
            hir::BinaryExpr{ast::BinaryOp::Lt,
                            makeLocalRef(idxLoc, TypeRegistry::kI64, fe.iterable->span),
                            makeLocalRef(lenLoc, TypeRegistry::kI64, fe.iterable->span)},
            TypeRegistry::kBool,
            fe.iterable->span,
        });

        auto elemAccess = std::make_unique<hir::Expr>(hir::Expr{
            hir::IndexExpr{makeLocalRef(contLoc, iterTy, fe.varSpan),
                           makeLocalRef(idxLoc, TypeRegistry::kI64, fe.varSpan), containerTy,
                           byRef},
            elemTy,
            fe.varSpan,
        });
        hir::ExprPtr varInit;
        if (byRef) {
            varInit = std::make_unique<hir::Expr>(
                hir::Expr{hir::AddrOfExpr{std::move(elemAccess), false}, varTy, fe.varSpan});
        } else {
            varInit = std::move(elemAccess);
        }

        std::vector<hir::Stmt> stepStmts;
        auto incAssign = std::make_unique<hir::Expr>(hir::Expr{
            hir::AssignExpr{
                ast::AssignOp::Assign, makeLocalRef(idxLoc, TypeRegistry::kI64, fe.iterable->span),
                std::make_unique<hir::Expr>(hir::Expr{
                    hir::BinaryExpr{
                        ast::BinaryOp::Add,
                        makeLocalRef(idxLoc, TypeRegistry::kI64, fe.iterable->span),
                        std::make_unique<hir::Expr>(hir::Expr{
                            hir::IntConst{1}, TypeRegistry::kI64, fe.iterable->span})},
                    TypeRegistry::kI64,
                    fe.iterable->span})},
            TypeRegistry::kUnit,
            fe.iterable->span,
        });
        stepStmts.push_back(hir::Stmt{hir::ExprStmt{std::move(incAssign)}, fe.iterable->span});

        const hir::LoopId loopId = nextLoopId_++;
        auto bodyExpr = checkForBodyWithVar(loopId, varTy, std::move(varInit), std::move(stepStmts));
        hir::LoopHints lHints =
            fe.hints.empty() ? hir::LoopHints{} : lowerLoopHints(fe.hints, diags_);
        hir::LoopExpr hirLoop{loopId, std::move(condExpr), std::move(bodyExpr),
                              hir::ParallelKind::Unknown, std::nullopt, std::move(lHints), {}, {}};
        if (!fe.hints.empty()) {
            checkLoopContracts(fe.hints, hirLoop);
        }
        auto loopNode = std::make_unique<hir::Expr>(hir::Expr{
            std::move(hirLoop),
            TypeRegistry::kUnit,
            span,
        });
        outer.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(loopNode)}, span});
        popScope();
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(outer), TypeRegistry::kUnit, span});
    }

    // Case 4: Custom Iterator Protocol — type with `next(&mut self) -> Choice { Some(T), None }`
    bool iterIsMutPtr = false;
    TypeId iterBaseTy = iterTy;
    if (tr.isPointer(iterTy) && tr.get(iterTy).ptrInfo.isMutable) {
        iterIsMutPtr = true;
        iterBaseTy = tr.get(iterTy).ptrInfo.pointee;
    }

    std::optional<MethodInfo> nextMethod;
    if (auto tIt = typeMethods_.find(iterBaseTy); tIt != typeMethods_.end()) {
        if (auto mIt = tIt->second.find("next"); mIt != tIt->second.end()) {
            nextMethod = mIt->second;
        }
    }
    if (!nextMethod.has_value()) {
        ensureAllGenericTraitImplsFor(iterBaseTy);
        if (auto tiIt = typeImplementedTraits_.find(iterBaseTy);
            tiIt != typeImplementedTraits_.end()) {
            for (TraitId tid : tiIt->second) {
                auto implIt = traitImpls_.find(makeTraitImplKey(iterBaseTy, tid));
                if (implIt == traitImpls_.end()) continue;
                if (auto mIt = implIt->second.methods.find("next");
                    mIt != implIt->second.methods.end()) {
                    nextMethod = mIt->second;
                    break;
                }
            }
        }
    }

    if (nextMethod.has_value() && nextMethod->selfKind == ast::SelfKind::MutRef &&
        program_.functions[nextMethod->fnId].paramTypes.size() == 1) {
        const TypeId retTy = program_.functions[nextMethod->fnId].returnType;
        if (tr.isChoice(retTy)) {
            const ChoiceId retCid = tr.get(retTy).choiceId;
            const ChoiceDef &retCh = tr.getChoice(retCid);
            std::optional<uint32_t> someIdx;
            std::optional<uint32_t> noneIdx;
            for (uint32_t i = 0; i < retCh.variants.size(); ++i) {
                if (retCh.variants[i].name == "Some" &&
                    retCh.variants[i].kind == VariantKind::Tuple) {
                    someIdx = i;
                } else if (retCh.variants[i].name == "None" &&
                           retCh.variants[i].kind == VariantKind::Unit) {
                    noneIdx = i;
                }
            }
            if (someIdx.has_value() && noneIdx.has_value() && retCh.variants.size() == 2) {
                const TypeId elemTy = retCh.variants[*someIdx].tuplePayloadType;
                const hir::FnId nextFnId = nextMethod->fnId;
                const TypeId selfPtrTy = program_.types.getPointer(iterBaseTy, true);

                pushScope();
                hir::BlockExpr outer;
                const hir::LocalId itLoc =
                    declareLocal("_for_it", iterTy, !iterIsMutPtr, false, 0, fe.iterable->span);
                outer.stmts.push_back(
                    hir::Stmt{hir::BindingStmt{itLoc, std::move(iterExpr)}, fe.iterable->span});

                const hir::LoopId loopId = nextLoopId_++;
                hir::ExprPtr selfArg;
                if (iterIsMutPtr) {
                    selfArg = makeLocalRef(itLoc, iterTy, fe.iterable->span);
                } else {
                    selfArg = std::make_unique<hir::Expr>(hir::Expr{
                        hir::AddrOfExpr{makeLocalRef(itLoc, iterTy, fe.iterable->span), false},
                        selfPtrTy,
                        fe.iterable->span,
                    });
                }
                std::vector<hir::ExprPtr> nextArgs;
                nextArgs.push_back(std::move(selfArg));
                auto nextCall = std::make_unique<hir::Expr>(hir::Expr{
                    hir::CallExpr{nextFnId, std::move(nextArgs)},
                    retTy,
                    fe.iterable->span,
                });

                const auto movedBeforeLoop = localMovedAt_;
                const size_t nBeforeLoop = movedBeforeLoop.size();

                LoopContext ctx;
                ctx.id = loopId;
                ctx.label = fe.label;
                ctx.labelSpan = fe.labelSpan;
                ctx.isWhileLoop = true;
                ctx.deferDepth = deferDepth_;
                ctx.expectedBreakType = TypeRegistry::kUnit;

                pushScope();
                const hir::LocalId varLoc =
                    declareLocal(fe.varName, elemTy, fe.isMutable, false, 0, fe.varSpan);
                loopStack_.push_back(ctx);
                auto userBody = checkBlock(*fe.body, TypeRegistry::kUnit);
                loopStack_.pop_back();
                popScope();

                if (!tr.isError(userBody->type) && !tr.isUnit(userBody->type) &&
                    !tr.isNever(userBody->type)) {
                    diags_.error("E2033",
                                 "'for' loop body must have type 'unit', found '" +
                                     tr.format(userBody->type) + "'",
                                 userBody->span);
                }
                if (!tr.isNever(userBody->type)) {
                    for (size_t i = 0; i < nBeforeLoop && i < localMovedAt_.size(); ++i) {
                        if (!movedBeforeLoop[i].has_value() && localMovedAt_[i].has_value()) {
                            diags_.error("E2133",
                                         "value '" + curFn().locals[i].name +
                                             "' moved inside 'for' loop on a path that can repeat",
                                         *localMovedAt_[i]);
                        }
                    }
                }

                hir::MatchArm someArm;
                someArm.kind = hir::MatchArmKind::ChoiceVariant;
                someArm.choiceId = retCid;
                someArm.variantIndex = *someIdx;
                someArm.tupleBindLocal = varLoc;
                someArm.body = std::move(userBody);
                someArm.span = fe.body->span;

                hir::MatchArm noneArm;
                noneArm.kind = hir::MatchArmKind::ChoiceVariant;
                noneArm.choiceId = retCid;
                noneArm.variantIndex = *noneIdx;
                noneArm.body = std::make_unique<hir::Expr>(
                    hir::Expr{hir::BreakExpr{loopId, nullptr}, TypeRegistry::kNever, span});
                noneArm.span = span;

                hir::WhenMatchExpr wm;
                wm.subject = std::move(nextCall);
                wm.arms.push_back(std::move(someArm));
                wm.arms.push_back(std::move(noneArm));

                auto matchExpr = std::make_unique<hir::Expr>(
                    hir::Expr{std::move(wm), TypeRegistry::kUnit, span});
                hir::LoopHints lHints =
                    fe.hints.empty() ? hir::LoopHints{} : lowerLoopHints(fe.hints, diags_);
                hir::LoopExpr hirLoop{loopId, nullptr, std::move(matchExpr),
                                      hir::ParallelKind::Unknown, std::nullopt, std::move(lHints), {}, {}};
                if (!fe.hints.empty()) {
                    checkLoopContracts(fe.hints, hirLoop);
                }
                auto loopNode = std::make_unique<hir::Expr>(hir::Expr{
                    std::move(hirLoop),
                    TypeRegistry::kUnit,
                    span,
                });
                outer.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(loopNode)}, span});
                popScope();
                return std::make_unique<hir::Expr>(
                    hir::Expr{std::move(outer), TypeRegistry::kUnit, span});
            }
        }
    }

    diags_.error("E2139",
                 "type '" + tr.format(iterTy) + "' is not iterable in 'for' loop",
                 fe.iterable->span, {},
                 {"'for' supports ranges ('0..n', '0..=n'), arrays, slices, 'str', pointers to "
                  "arrays/slices, and types with 'func next(mut self) -> Maybe[T]'"});
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkZoneExpr(const ast::ZoneExpr &ze, Span span,
                                             std::optional<TypeId> expected) {
    const hir::ZoneId zid = nextZoneId_++;
    pushScope();
    const hir::LocalId handleLocal =
        declareLocal(ze.name, TypeRegistry::kZone, false, false, 0, ze.nameSpan);
    curFn().locals[handleLocal].boundZoneId = zid;
    // Mark zone handle as read so empty/diagnostic zones don't emit spurious unused-var warnings.
    localUsage_[handleLocal].read = true;
    ++activeCleanupDepth_;
    hir::ExprPtr bodyHir = checkBlock(*ze.body, expected);
    --activeCleanupDepth_;
    popScope();

    const TypeId resultTy = bodyHir ? bodyHir->type : TypeRegistry::kUnit;
    if (program_.types.isZone(resultTy)) {
        diags_.error("E4006", "lexical zone handle cannot be returned from a 'zone' block",
                     bodyHir ? bodyHir->span : span);
        return makeErrorExpr(span);
    }

    hir::ZoneExpr hz;
    hz.id = zid;
    hz.handleLocal = handleLocal;
    hz.name = ze.name;
    hz.body = std::move(bodyHir);
    return std::make_unique<hir::Expr>(hir::Expr{std::move(hz), resultTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkZoneMethodCall(
    hir::LocalId handleLocal, hir::ZoneId zoneId, const std::string &method, Span methodSpan,
    const std::vector<ast::TypeExprPtr> &typeArgs, const std::vector<const ast::Expr *> &args,
    Span span, std::optional<TypeId> /*expected*/) {
    const auto &tr = program_.types;
    const std::string &m = method;

    if (m == "new") {
        if (args.size() != 1) {
            diags_.error("E4006", "zone method 'new' expects exactly 1 argument", span);
            for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        std::optional<TypeId> explicitTy;
        if (typeArgs.size() > 1) {
            diags_.error("E4006", "zone method 'new' takes at most 1 type argument", methodSpan);
            return makeErrorExpr(span);
        }
        if (typeArgs.size() == 1) {
            const TypeId t = resolveType(*typeArgs[0]);
            if (tr.isError(t)) return makeErrorExpr(span);
            explicitTy = t;
        }
        auto val = checkExpr(*args[0], explicitTy);
        if (tr.isError(val->type)) return makeErrorExpr(span);
        if (tr.isNever(val->type)) {
            hir::BlockExpr blk;
            blk.tail = std::move(val);
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, span});
        }
        const TypeId elemTy = explicitTy.value_or(val->type);
        if (explicitTy.has_value() && elemTy != val->type) {
            if (canImplicitlyCoerce(val->type, elemTy)) {
                val = coerceExpr(std::move(val), elemTy);
            } else {
                diags_.error("E2004",
                             "type mismatch in 'zone.new': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(val->type) + "'",
                             val->span);
                return makeErrorExpr(span);
            }
        }
        if (tr.isOpaqueRecord(elemTy) || tr.isZone(elemTy)) {
            diags_.error("E4005",
                         "cannot allocate type '" + tr.format(elemTy) + "' inside a lexical zone",
                         span);
            return makeErrorExpr(span);
        }
        const TypeId ptrTy = program_.types.getPointer(elemTy, true);
        hir::ZoneOpExpr op;
        op.zoneId = zoneId;
        op.handleLocal = handleLocal;
        op.kind = hir::ZoneOpKind::New;
        op.elemType = elemTy;
        op.arg0 = std::move(val);
        return std::make_unique<hir::Expr>(hir::Expr{std::move(op), ptrTy, span});
    }

    if (m == "alloc") {
        if (typeArgs.size() != 1) {
            diags_.error("E4006",
                         "zone method 'alloc' requires 1 type argument, e.g. 'z.alloc[i64](n)'",
                         methodSpan);
            for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        if (args.size() != 1) {
            diags_.error("E4006", "zone method 'alloc' expects 1 count argument", span);
            for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        const TypeId elemTy = resolveType(*typeArgs[0]);
        auto cnt = checkExpr(*args[0], TypeRegistry::kI64);
        if (tr.isError(elemTy) || tr.isError(cnt->type)) return makeErrorExpr(span);
        if (tr.isNever(cnt->type)) {
            hir::BlockExpr blk;
            blk.tail = std::move(cnt);
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, span});
        }
        if (cnt->type != TypeRegistry::kI64) {
            diags_.error("E2004",
                         "'zone.alloc' count must have type 'i64', found '" +
                             tr.format(cnt->type) + "'",
                         cnt->span);
            return makeErrorExpr(span);
        }
        if (tr.isOpaqueRecord(elemTy) || tr.isZone(elemTy)) {
            diags_.error("E4005",
                         "cannot allocate slice of '" + tr.format(elemTy) +
                             "' inside a lexical zone",
                         span);
            return makeErrorExpr(span);
        }
        if (typeNeedsDrop(elemTy)) {
            diags_.error("E4005",
                         "cannot zero-initialize Drop-needing type '" + tr.format(elemTy) +
                             "' with 'zone.alloc[T](n)'",
                         span, {},
                         {"use 'z.new(val)' for individual Drop-needing values inside a zone"});
            return makeErrorExpr(span);
        }
        const TypeId sliceTy = program_.types.getSlice(elemTy, true);
        hir::ZoneOpExpr op;
        op.zoneId = zoneId;
        op.handleLocal = handleLocal;
        op.kind = hir::ZoneOpKind::AllocZeroed;
        op.elemType = elemTy;
        op.arg0 = std::move(cnt);
        return std::make_unique<hir::Expr>(hir::Expr{std::move(op), sliceTy, span});
    }

    if (m == "fill") {
        if (args.size() != 2) {
            diags_.error("E4006", "zone method 'fill' expects 2 arguments: '(count, value)'", span);
            for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        std::optional<TypeId> explicitTy;
        if (typeArgs.size() > 1) {
            diags_.error("E4006", "zone method 'fill' takes at most 1 type argument", methodSpan);
            return makeErrorExpr(span);
        }
        if (typeArgs.size() == 1) {
            const TypeId t = resolveType(*typeArgs[0]);
            if (tr.isError(t)) return makeErrorExpr(span);
            explicitTy = t;
        }
        auto cnt = checkExpr(*args[0], TypeRegistry::kI64);
        auto val = checkExpr(*args[1], explicitTy);
        if (tr.isError(cnt->type) || tr.isError(val->type)) return makeErrorExpr(span);
        if (tr.isNever(cnt->type) || tr.isNever(val->type)) {
            hir::BlockExpr blk;
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(cnt)}, span});
            blk.tail = std::move(val);
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, span});
        }
        if (cnt->type != TypeRegistry::kI64) {
            diags_.error("E2004",
                         "'zone.fill' count must have type 'i64', found '" + tr.format(cnt->type) +
                             "'",
                         cnt->span);
            return makeErrorExpr(span);
        }
        const TypeId elemTy = explicitTy.value_or(val->type);
        if (explicitTy.has_value() && elemTy != val->type) {
            if (canImplicitlyCoerce(val->type, elemTy)) {
                val = coerceExpr(std::move(val), elemTy);
            } else {
                diags_.error("E2004",
                             "type mismatch in 'zone.fill': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(val->type) + "'",
                             val->span);
                return makeErrorExpr(span);
            }
        }
        if (tr.isOpaqueRecord(elemTy) || tr.isZone(elemTy) || typeNeedsDrop(elemTy)) {
            diags_.error("E4005",
                         "'zone.fill' requires a copyable (non-Drop) element type, found '" +
                             tr.format(elemTy) + "'",
                         span);
            return makeErrorExpr(span);
        }
        const TypeId sliceTy = program_.types.getSlice(elemTy, true);
        hir::ZoneOpExpr op;
        op.zoneId = zoneId;
        op.handleLocal = handleLocal;
        op.kind = hir::ZoneOpKind::Fill;
        op.elemType = elemTy;
        op.arg0 = std::move(cnt);
        op.arg1 = std::move(val);
        return std::make_unique<hir::Expr>(hir::Expr{std::move(op), sliceTy, span});
    }

    if (m == "copy_slice") {
        if (!typeArgs.empty() || args.size() != 1) {
            diags_.error("E4006", "zone method 'copy_slice' expects 1 slice/array/str argument",
                         span);
            for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        auto src = checkExpr(*args[0], std::nullopt);
        if (tr.isError(src->type)) return makeErrorExpr(span);
        if (tr.isNever(src->type)) {
            hir::BlockExpr blk;
            blk.tail = std::move(src);
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, span});
        }
        TypeId elemTy = TypeRegistry::kError;
        if (tr.isSlice(src->type)) {
            elemTy = tr.get(src->type).sliceInfo.element;
        } else if (tr.isStr(src->type)) {
            elemTy = TypeRegistry::kU8;
        } else if (tr.isArray(src->type)) {
            const TypeId arrTy = src->type;
            elemTy = tr.get(arrTy).arrayInfo.element;
            const TypeId roSliceTy = program_.types.getSlice(elemTy, false);
            if (!isAddressablePlace(*src)) {
                diags_.error("E4006", "'zone.copy_slice' requires an addressable array or slice",
                             src->span);
                return makeErrorExpr(span);
            }
            const Span srcSp = src->span;
            src = std::make_unique<hir::Expr>(hir::Expr{
                hir::SliceExpr{std::move(src), nullptr, nullptr, arrTy, false, false},
                roSliceTy,
                srcSp,
            });
        } else {
            diags_.error("E4006",
                         "'zone.copy_slice' expects a slice, array, or 'str', found '" +
                             tr.format(src->type) + "'",
                         src->span);
            return makeErrorExpr(span);
        }
        if (typeNeedsDrop(elemTy)) {
            diags_.error("E4005",
                         "'zone.copy_slice' requires a copyable (non-Drop) element type, found '" +
                             tr.format(elemTy) + "'",
                         span);
            return makeErrorExpr(span);
        }
        const TypeId sliceTy = program_.types.getSlice(elemTy, true);
        hir::ZoneOpExpr op;
        op.zoneId = zoneId;
        op.handleLocal = handleLocal;
        op.kind = hir::ZoneOpKind::CopySlice;
        op.elemType = elemTy;
        op.arg0 = std::move(src);
        return std::make_unique<hir::Expr>(hir::Expr{std::move(op), sliceTy, span});
    }

    if (m == "used") {
        if (!typeArgs.empty() || !args.empty()) {
            diags_.error("E4006", "zone method 'used' takes no arguments", span);
            for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
            return makeErrorExpr(span);
        }
        hir::ZoneOpExpr op;
        op.zoneId = zoneId;
        op.handleLocal = handleLocal;
        op.kind = hir::ZoneOpKind::Used;
        op.elemType = TypeRegistry::kI64;
        return std::make_unique<hir::Expr>(hir::Expr{std::move(op), TypeRegistry::kI64, span});
    }

    diags_.error("E4006",
                 "unknown method '" + m + "' on lexical zone handle", methodSpan, {},
                 {"available zone methods: new(val), alloc[T](n), fill(n, val), copy_slice(s), "
                  "used()"});
    for (const auto *a : args) (void)checkExpr(*a, std::nullopt);
    return makeErrorExpr(span);
}

hir::ExprPtr SemanticAnalyzer::checkClosureExpr(const ast::ClosureExpr &cl, Span span,
                                                std::optional<TypeId> expected) {
    const auto &tr = program_.types;

    // 1. Collect free variables referenced in the closure body.
    struct FreeVarUse {
        std::string name;
        Span span;
        bool isMutated = false;
        bool isMethodRecv = false;
    };
    std::vector<FreeVarUse> freeVars;
    std::unordered_map<std::string, size_t> freeVarIndex;

    auto recordFree = [&](const std::string &name, Span sp, bool mutated, bool methodRecv) {
        if (auto it = freeVarIndex.find(name); it != freeVarIndex.end()) {
            freeVars[it->second].isMutated |= mutated;
            freeVars[it->second].isMethodRecv |= methodRecv;
        } else {
            freeVarIndex[name] = freeVars.size();
            freeVars.push_back(FreeVarUse{name, sp, mutated, methodRecv});
        }
    };

    auto walkExpr = [&](const ast::Expr &e, std::unordered_set<std::string> &bound,
                        auto &self) -> void {
        auto walkBlock = [&](const ast::BlockExpr &blk) {
            std::unordered_set<std::string> innerBound = bound;
            for (const auto &st : blk.stmts) {
                if (!st) continue;
                if (const auto *b = std::get_if<ast::BindingStmt>(&st->node)) {
                    if (b->init) self(*b->init, innerBound, self);
                    innerBound.insert(b->name);
                } else if (const auto *es = std::get_if<ast::ExprStmt>(&st->node)) {
                    if (es->expr) self(*es->expr, innerBound, self);
                } else if (const auto *df = std::get_if<ast::DeferStmt>(&st->node)) {
                    if (df->condition) self(*df->condition, innerBound, self);
                    if (df->body) self(*df->body, innerBound, self);
                } else if (const auto *ed = std::get_if<ast::ErrDeferStmt>(&st->node)) {
                    std::unordered_set<std::string> edBound = innerBound;
                    if (ed->errBindName.has_value()) edBound.insert(*ed->errBindName);
                    if (ed->body) self(*ed->body, edBound, self);
                } else if (const auto *sa = std::get_if<ast::StaticAssertStmt>(&st->node)) {
                    if (sa->condition) self(*sa->condition, innerBound, self);
                }
            }
            if (blk.tail) self(*blk.tail, innerBound, self);
        };

        auto markTargetPlace = [&](const ast::Expr &t, bool mut) {
            const ast::Expr *cur = &t;
            while (cur != nullptr) {
                if (const auto *id = std::get_if<ast::IdentExpr>(&cur->node)) {
                    if (!bound.count(id->name)) recordFree(id->name, cur->span, mut, false);
                    return;
                }
                if (const auto *fa = std::get_if<ast::FieldAccessExpr>(&cur->node)) {
                    cur = fa->base.get();
                } else if (const auto *rf = std::get_if<ast::ReflectFieldExpr>(&cur->node)) {
                    cur = rf->base.get();
                } else if (const auto *ix = std::get_if<ast::IndexExpr>(&cur->node)) {
                    if (ix->index) self(*ix->index, bound, self);
                    cur = ix->base.get();
                } else {
                    self(*cur, bound, self);
                    return;
                }
            }
        };

        std::visit(
            [&](const auto &n) {
                using N = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<N, ast::IdentExpr>) {
                    if (!bound.count(n.name)) {
                        recordFree(n.name, e.span, false, false);
                    }
                } else if constexpr (std::is_same_v<N, ast::UnaryExpr>) {
                    if (n.operand) self(*n.operand, bound, self);
                } else if constexpr (std::is_same_v<N, ast::AddrOfExpr>) {
                    if (n.operand) {
                        if (n.isMutable) markTargetPlace(*n.operand, true);
                        else self(*n.operand, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::DerefExpr>) {
                    if (n.operand) self(*n.operand, bound, self);
                } else if constexpr (std::is_same_v<N, ast::TryExpr>) {
                    if (n.operand) self(*n.operand, bound, self);
                } else if constexpr (std::is_same_v<N, ast::CoalesceExpr>) {
                    if (n.lhs) self(*n.lhs, bound, self);
                    if (n.rhs) self(*n.rhs, bound, self);
                } else if constexpr (std::is_same_v<N, ast::OrElseExpr>) {
                    if (n.lhs) self(*n.lhs, bound, self);
                    if (n.handler) {
                        std::unordered_set<std::string> hBound = bound;
                        if (n.errBindName.has_value()) hBound.insert(*n.errBindName);
                        self(*n.handler, hBound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::ReflectFieldExpr>) {
                    if (n.base) self(*n.base, bound, self);
                } else if constexpr (std::is_same_v<N, ast::ConstForExpr>) {
                    if (n.body) {
                        std::unordered_set<std::string> cfBound = bound;
                        cfBound.insert(n.varName);
                        std::unordered_set<std::string> saved = std::move(bound);
                        bound = std::move(cfBound);
                        walkBlock(*n.body);
                        bound = std::move(saved);
                    }
                } else if constexpr (std::is_same_v<N, ast::FStringExpr>) {
                    for (const auto &p : n.parts) {
                        if (p.isExpr && p.expr) self(*p.expr, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::FieldAccessExpr>) {
                    if (n.base) self(*n.base, bound, self);
                } else if constexpr (std::is_same_v<N, ast::MethodCallExpr>) {
                    if (n.receiver) {
                        if (const auto *id = std::get_if<ast::IdentExpr>(&n.receiver->node)) {
                            if (!bound.count(id->name)) {
                                recordFree(id->name, n.receiver->span, false, true);
                            }
                        } else {
                            self(*n.receiver, bound, self);
                        }
                    }
                    for (const auto &a : n.args) {
                        if (a) self(*a, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::IndexExpr>) {
                    if (n.base) self(*n.base, bound, self);
                    if (n.index) self(*n.index, bound, self);
                } else if constexpr (std::is_same_v<N, ast::SliceExpr>) {
                    if (n.base) self(*n.base, bound, self);
                    if (n.start) self(*n.start, bound, self);
                    if (n.end) self(*n.end, bound, self);
                } else if constexpr (std::is_same_v<N, ast::RangeExpr>) {
                    if (n.start) self(*n.start, bound, self);
                    if (n.end) self(*n.end, bound, self);
                } else if constexpr (std::is_same_v<N, ast::ClosureExpr>) {
                    std::unordered_set<std::string> innerBound = bound;
                    for (const auto &p : n.params) innerBound.insert(p.name);
                    if (n.body) self(*n.body, innerBound, self);
                } else if constexpr (std::is_same_v<N, ast::RecordLitExpr>) {
                    for (const auto &f : n.fields) {
                        if (f.value) self(*f.value, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::ArrayLitExpr>) {
                    for (const auto &el : n.elements) {
                        if (el) self(*el, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::ArrayRepeatExpr>) {
                    if (n.value) self(*n.value, bound, self);
                    if (n.countExpr) self(*n.countExpr, bound, self);
                } else if constexpr (std::is_same_v<N, ast::BinaryExpr>) {
                    if (n.lhs) self(*n.lhs, bound, self);
                    if (n.rhs) self(*n.rhs, bound, self);
                } else if constexpr (std::is_same_v<N, ast::AssignExpr>) {
                    if (n.target) markTargetPlace(*n.target, true);
                    if (n.value) self(*n.value, bound, self);
                } else if constexpr (std::is_same_v<N, ast::PipeExpr>) {
                    if (n.lhs) self(*n.lhs, bound, self);
                    if (n.rhs) self(*n.rhs, bound, self);
                } else if constexpr (std::is_same_v<N, ast::CastExpr>) {
                    if (n.expr) self(*n.expr, bound, self);
                } else if constexpr (std::is_same_v<N, ast::CallExpr>) {
                    if (n.path.size() == 1 && !bound.count(n.path[0])) {
                        recordFree(n.path[0], n.pathSpans[0], false, false);
                    }
                    for (const auto &a : n.args) {
                        if (a) self(*a, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::IndirectCallExpr>) {
                    if (n.callee) self(*n.callee, bound, self);
                    for (const auto &a : n.args) {
                        if (a) self(*a, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, std::unique_ptr<ast::BlockExpr>>) {
                    if (n) walkBlock(*n);
                } else if constexpr (std::is_same_v<N, ast::IfExpr>) {
                    if (n.condition) self(*n.condition, bound, self);
                    if (n.thenBranch) walkBlock(*n.thenBranch);
                    if (n.elseBranch) self(*n.elseBranch, bound, self);
                } else if constexpr (std::is_same_v<N, ast::WhenExpr>) {
                    for (const auto &arm : n.arms) {
                        if (arm.condition) self(*arm.condition, bound, self);
                        if (arm.body) self(*arm.body, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::WhenMatchExpr>) {
                    if (n.subject) self(*n.subject, bound, self);
                    for (const auto &arm : n.arms) {
                        std::unordered_set<std::string> armBound = bound;
                        if (const auto *cp = std::get_if<ast::ChoicePattern>(&arm.pattern.node)) {
                            if (cp->hasTupleBind) armBound.insert(cp->tupleBindName);
                            for (const auto &fb : cp->fields) armBound.insert(fb.bindName);
                        }
                        if (arm.body) self(*arm.body, armBound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::LoopExpr>) {
                    if (n.condition) self(*n.condition, bound, self);
                    if (n.body) walkBlock(*n.body);
                } else if constexpr (std::is_same_v<N, ast::ForExpr>) {
                    if (n.iterable) self(*n.iterable, bound, self);
                    std::unordered_set<std::string> innerBound = bound;
                    innerBound.insert(n.varName);
                    if (n.body) {
                        std::unordered_set<std::string> bCopy = innerBound;
                        for (const auto &st : n.body->stmts) {
                            if (!st) continue;
                            if (const auto *b = std::get_if<ast::BindingStmt>(&st->node)) {
                                if (b->init) self(*b->init, bCopy, self);
                                bCopy.insert(b->name);
                            } else if (const auto *es = std::get_if<ast::ExprStmt>(&st->node)) {
                                if (es->expr) self(*es->expr, bCopy, self);
                            } else if (const auto *df = std::get_if<ast::DeferStmt>(&st->node)) {
                                if (df->condition) self(*df->condition, bCopy, self);
                                if (df->body) self(*df->body, bCopy, self);
                            }
                        }
                        if (n.body->tail) self(*n.body->tail, bCopy, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::ZoneExpr>) {
                    std::unordered_set<std::string> innerBound = bound;
                    innerBound.insert(n.name);
                    if (n.body) {
                        std::unordered_set<std::string> bCopy = innerBound;
                        for (const auto &st : n.body->stmts) {
                            if (!st) continue;
                            if (const auto *b = std::get_if<ast::BindingStmt>(&st->node)) {
                                if (b->init) self(*b->init, bCopy, self);
                                bCopy.insert(b->name);
                            } else if (const auto *es = std::get_if<ast::ExprStmt>(&st->node)) {
                                if (es->expr) self(*es->expr, bCopy, self);
                            } else if (const auto *df = std::get_if<ast::DeferStmt>(&st->node)) {
                                if (df->condition) self(*df->condition, bCopy, self);
                                if (df->body) self(*df->body, bCopy, self);
                            }
                        }
                        if (n.body->tail) self(*n.body->tail, bCopy, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::BreakExpr>) {
                    if (n.value) self(*n.value, bound, self);
                } else if constexpr (std::is_same_v<N, ast::ReturnExpr>) {
                    if (n.value) self(*n.value, bound, self);
                } else if constexpr (std::is_same_v<N, ast::DispatchExpr>) {
                    if (n.indexExpr) self(*n.indexExpr, bound, self);
                    for (const auto &arm : n.arms) {
                        if (arm.body) walkBlock(*arm.body);
                    }
                } else if constexpr (std::is_same_v<N, ast::JumpExpr>) {
                    if (n.target) self(*n.target, bound, self);
                } else if constexpr (std::is_same_v<N, ast::AsmExpr>) {
                    for (const auto &in : n.inputs) {
                        if (in.value) self(*in.value, bound, self);
                    }
                    for (const auto &io : n.inouts) {
                        if (io.value) self(*io.value, bound, self);
                    }
                } else if constexpr (std::is_same_v<N, ast::ProofAssertExpr>) {
                    if (n.condition) self(*n.condition, bound, self);
                } else if constexpr (std::is_same_v<N, ast::ForallExpr>) {
                    if (n.start) self(*n.start, bound, self);
                    if (n.end) self(*n.end, bound, self);
                    auto inner = bound;
                    inner.insert(n.varName);
                    if (n.body) self(*n.body, inner, self);
                }
            },
            e.node);
    };

    std::unordered_set<std::string> initialBound;
    for (const auto &p : cl.params) {
        if (!initialBound.insert(p.name).second) {
            diags_.error("E2001", "duplicate closure parameter '" + p.name + "'", p.nameSpan);
        }
    }
    if (cl.body) {
        walkExpr(*cl.body, initialBound, walkExpr);
    }

    // 2. Resolve which free variables are actual outer locals (or outer closure captures).
    struct ResolvedCapture {
        std::string name;
        Span useSpan;
        bool fromOuterCapture = false;
        hir::LocalId outerLocal = hir::kInvalidLocalId;
        std::tuple<hir::LocalId, RecordId, uint32_t, bool> outerCapInfo{};
        TypeId fieldType = TypeRegistry::kError;
        bool isByRef = false;
        bool isMutRef = false;
    };
    std::vector<ResolvedCapture> captures;
    bool anyCaptureByRef = false;
    bool hadCaptureErr = false;

    for (const auto &fv : freeVars) {
        if (auto locOpt = lookupLocal(fv.name)) {
            const hir::LocalId locId = *locOpt;
            const hir::LocalDecl &locDecl = curFn().locals[locId];
            if (program_.types.isZone(locDecl.type)) {
                diags_.error("E4006",
                             "closure cannot capture lexical zone handle '" + fv.name + "'",
                             fv.span,
                             {DiagnosticNote{"zone declared here", locDecl.span}},
                             {"perform zone allocations directly inside the 'zone' block"});
                hadCaptureErr = true;
                continue;
            }
            if (locId < localMovedAt_.size() && localMovedAt_[locId].has_value()) {
                diags_.error("E2133", "closure captures moved value '" + fv.name + "'", fv.span,
                             {DiagnosticNote{"value moved here", *localMovedAt_[locId]}});
                hadCaptureErr = true;
                continue;
            }
            const bool isMutPtrVal =
                tr.isPointer(locDecl.type) && tr.get(locDecl.type).ptrInfo.isMutable;
            const bool needsMutRef =
                (fv.isMutated && !isMutPtrVal) || (fv.isMethodRecv && locDecl.isMutable);
            if (fv.isMutated && !locDecl.isMutable && !isMutPtrVal) {
                diags_.error("E2143",
                             "closure cannot mutate immutable variable '" + fv.name + "'", fv.span,
                             {DiagnosticNote{"'" + fv.name + "' declared immutable here",
                                             locDecl.span}},
                             {"declare '" + fv.name + "' with 'var' to mutate it from a closure"});
                hadCaptureErr = true;
                continue;
            }
            const bool isDropTy = typeNeedsDrop(locDecl.type);
            const bool byRef = needsMutRef || isDropTy;
            localUsage_[locId].read = true;
            if (needsMutRef) {
                localUsage_[locId].mutated = true;
            }
            const TypeId fieldTy =
                byRef ? program_.types.getPointer(locDecl.type, needsMutRef) : locDecl.type;
            anyCaptureByRef |= byRef;
            captures.push_back(ResolvedCapture{
                fv.name, fv.span, false, locId, {}, fieldTy, byRef, needsMutRef});
        } else if (auto capIt = activeClosureCaptures_.find(fv.name);
                   capIt != activeClosureCaptures_.end()) {
            const auto &[selfLoc, recId, fIdx, outerByRef] = capIt->second;
            const TypeId outerFieldTy = program_.types.getRecord(recId).fields[fIdx].type;
            const bool outerMutPtr =
                outerByRef && tr.isPointer(outerFieldTy) && tr.get(outerFieldTy).ptrInfo.isMutable;
            if (fv.isMutated && !outerMutPtr) {
                diags_.error("E2143",
                             "nested closure cannot mutate immutable captured variable '" +
                                 fv.name + "'",
                             fv.span);
                hadCaptureErr = true;
                continue;
            }
            anyCaptureByRef |= outerByRef;
            captures.push_back(ResolvedCapture{
                fv.name, fv.span, true, hir::kInvalidLocalId, capIt->second, outerFieldTy,
                outerByRef, outerMutPtr});
        }
    }

    // 3. Resolve parameter types and optional return type (with bidirectional inference from `expected`).
    std::optional<FnPtrTypeInfo> expectedFnInfo;
    if (expected.has_value() && tr.isFnPtr(*expected)) {
        expectedFnInfo = tr.get(*expected).fnPtrInfo;
    }

    std::vector<TypeId> paramTypes;
    paramTypes.reserve(cl.params.size());
    bool hadParamErr = hadCaptureErr;
    for (size_t i = 0; i < cl.params.size(); ++i) {
        const auto &p = cl.params[i];
        TypeId pTy = TypeRegistry::kError;
        if (p.type) {
            pTy = resolveType(*p.type);
        } else if (expectedFnInfo.has_value() && i < expectedFnInfo->params.size()) {
            pTy = expectedFnInfo->params[i];
        } else {
            diags_.error("E2140",
                         "closure parameter '" + p.name + "' requires an explicit type annotation",
                         p.nameSpan, {},
                         {"annotate the parameter type, e.g. '|" + p.name + ": i64| ...'"});
            hadParamErr = true;
        }
        if (tr.isNever(pTy)) {
            diags_.error("E2004", "closure parameter cannot have type 'never'", p.span);
            hadParamErr = true;
        } else if (!tr.isError(pTy)) {
            (void)checkNotOpaqueByValue(pTy, p.span, "closure parameter");
        }
        paramTypes.push_back(pTy);
    }

    std::optional<TypeId> explicitRet;
    if (cl.returnType) {
        explicitRet = resolveType(*cl.returnType);
    } else if (expectedFnInfo.has_value()) {
        explicitRet = expectedFnInfo->returnType;
    }

    if (hadParamErr) {
        return makeErrorExpr(span);
    }

    // 4. Reject coercing a capturing closure to a bare function pointer type.
    if (!captures.empty() && expectedFnInfo.has_value()) {
        diags_.error("E2141",
                     "capturing closure cannot coerce to function pointer type '" +
                         tr.format(*expected) + "'",
                     span, {},
                     {"only non-capturing closures coerce to 'fn(...)' pointers; use a generic "
                      "parameter 'fn f<F>(cb: F)' for capturing closures"});
        return makeErrorExpr(span);
    }

    const uint32_t cid = nextClosureId_++;
    const ModuleId activeMod = currentModId_;
    const auto activeTypeBinds = typeParamBindings_;
    const auto activeReflectBinds = reflectBindings_;
    const bool outerIsConst = (syntheticFn_ != nullptr || currentFnId_ != hir::kInvalidFnId) &&
                              curFn().isConst;

    // Case A: Stateless (non-capturing) closure -> direct function pointer `fn(...)` or `extern fn(...)`.
    if (captures.empty()) {
        const bool isExt = expectedFnInfo.has_value() && expectedFnInfo->isExtern;
        const CallingConv cc =
            expectedFnInfo.has_value() ? expectedFnInfo->callingConv : CallingConv::Stag;
        if (isExt) {
            if (!checkCAbiTargetSupported(cc, span)) {
                return makeErrorExpr(span);
            }
            for (size_t i = 0; i < paramTypes.size(); ++i) {
                std::string reason, help;
                if (!isValidCAbiType(paramTypes[i], false, false, reason, help)) {
                    diags_.error("E2095",
                                 "extern closure parameter " + std::to_string(i + 1) +
                                     " is not C ABI compatible: " + reason,
                                 cl.params[i].span);
                    return makeErrorExpr(span);
                }
            }
        }

        hir::Function fn;
        fn.id = static_cast<hir::FnId>(program_.functions.size());
        fn.isExtern = isExt;
        fn.isConst = outerIsConst && !isExt;
        fn.hasBody = true;
        fn.isInternal = true;
        fn.callingConv = cc;
        fn.name = "__closure_" + std::to_string(cid);
        fn.irName = "__stag_closure_" + std::to_string(cid);
        fn.paramTypes = paramTypes;
        fn.returnType = explicitRet.value_or(TypeRegistry::kUnit);
        fn.span = span;
        const hir::FnId fnId = fn.id;
        program_.functions.push_back(std::move(fn));
        if (fnBodyState_.size() < program_.functions.size()) {
            fnBodyState_.resize(program_.functions.size(), 0);
        }
        fnBodyState_[fnId] = 2;

        auto saved = saveSemaState();
        currentModId_ = activeMod;
        typeParamBindings_ = activeTypeBinds;
        reflectBindings_ = activeReflectBinds;
        currentFnId_ = fnId;
        pushScope();
        for (uint32_t i = 0; i < cl.params.size(); ++i) {
            declareLocal(cl.params[i].name, paramTypes[i], cl.params[i].isMutable, true, i,
                         cl.params[i].nameSpan);
        }
        hir::ExprPtr bodyExpr = checkExpr(*cl.body, explicitRet);
        TypeId resolvedRet = explicitRet.value_or(
            tr.isNever(bodyExpr->type) ? TypeRegistry::kUnit : bodyExpr->type);
        if (explicitRet.has_value() && !tr.isError(bodyExpr->type) &&
            !tr.isNever(bodyExpr->type) && !tr.isError(*explicitRet) &&
            bodyExpr->type != *explicitRet) {
            diags_.error("E2010",
                         "mismatched return type in closure: expected '" +
                             tr.format(*explicitRet) + "', found '" + tr.format(bodyExpr->type) +
                             "'",
                         bodyExpr->span, {}, mismatchHelp(*explicitRet, bodyExpr->type));
        }
        if (isExt && !tr.isError(resolvedRet)) {
            std::string reason, help;
            if (!isValidCAbiType(resolvedRet, false, true, reason, help)) {
                diags_.error("E2095",
                             "extern closure return type is not C ABI compatible: " + reason,
                             cl.body->span);
            }
        }
        curFn().returnType = resolvedRet;
        curFn().body = std::move(bodyExpr);
        popScope();
        restoreSemaState(std::move(saved));

        const TypeId fnPtrTy = fnIdToFnPtrType(fnId);
        return std::make_unique<hir::Expr>(hir::Expr{hir::FnRef{fnId}, fnPtrTy, span});
    }

    // Case B: Capturing closure -> synthesize anonymous record `__closure_<N>` + direct `$call` fn.
    const std::string recName = "__closure_" + std::to_string(cid);
    const std::string recIrName = "__stag_closure_env_" + std::to_string(cid);
    const RecordId recId = program_.types.registerRecord(recName, span, recIrName);
    program_.types.getRecordMut(recId).isClosure = true;

    std::vector<RecordFieldInfo> capFields;
    capFields.reserve(captures.size());
    for (const auto &c : captures) {
        capFields.push_back(RecordFieldInfo{c.name, c.fieldType, c.useSpan});
    }
    program_.types.setRecordFields(recId, std::move(capFields));
    program_.types.computeAggregateLayoutFlags();

    const TypeId closureTy = program_.types.getRecord(recId).typeId;
    const TypeId selfPtrTy = program_.types.getPointer(closureTy, true);

    std::vector<TypeId> callParamTypes;
    callParamTypes.reserve(1 + paramTypes.size());
    callParamTypes.push_back(selfPtrTy);
    for (TypeId pt : paramTypes) callParamTypes.push_back(pt);

    hir::Function callFn;
    callFn.id = static_cast<hir::FnId>(program_.functions.size());
    callFn.isExtern = false;
    callFn.isConst = outerIsConst && !anyCaptureByRef;
    callFn.hasBody = true;
    callFn.isInternal = true;
    callFn.callingConv = CallingConv::Stag;
    callFn.name = recName + "::call";
    callFn.irName = "__stag_closure_call_" + std::to_string(cid);
    callFn.paramTypes = callParamTypes;
    callFn.returnType = explicitRet.value_or(TypeRegistry::kUnit);
    callFn.span = span;
    const hir::FnId callFnId = callFn.id;
    program_.functions.push_back(std::move(callFn));
    if (fnBodyState_.size() < program_.functions.size()) {
        fnBodyState_.resize(program_.functions.size(), 0);
    }
    fnBodyState_[callFnId] = 2;

    TypeId resolvedRet = TypeRegistry::kUnit;
    {
        auto saved = saveSemaState();
        currentModId_ = activeMod;
        typeParamBindings_ = activeTypeBinds;
        reflectBindings_ = activeReflectBinds;
        currentFnId_ = callFnId;
        pushScope();
        const hir::LocalId selfLoc = declareLocal("_closure_self", selfPtrTy, false, true, 0, span);
        localUsage_[selfLoc].read = true;
        for (uint32_t i = 0; i < cl.params.size(); ++i) {
            declareLocal(cl.params[i].name, paramTypes[i], cl.params[i].isMutable, true, i + 1,
                         cl.params[i].nameSpan);
        }
        for (uint32_t fIdx = 0; fIdx < captures.size(); ++fIdx) {
            activeClosureCaptures_[captures[fIdx].name] =
                std::make_tuple(selfLoc, recId, fIdx, captures[fIdx].isByRef);
        }

        hir::ExprPtr bodyExpr = checkExpr(*cl.body, explicitRet);
        resolvedRet = explicitRet.value_or(
            tr.isNever(bodyExpr->type) ? TypeRegistry::kUnit : bodyExpr->type);
        if (explicitRet.has_value() && !tr.isError(bodyExpr->type) &&
            !tr.isNever(bodyExpr->type) && !tr.isError(*explicitRet) &&
            bodyExpr->type != *explicitRet) {
            diags_.error("E2010",
                         "mismatched return type in closure: expected '" +
                             tr.format(*explicitRet) + "', found '" + tr.format(bodyExpr->type) +
                             "'",
                         bodyExpr->span, {}, mismatchHelp(*explicitRet, bodyExpr->type));
        }
        curFn().returnType = resolvedRet;
        curFn().body = std::move(bodyExpr);
        popScope();
        restoreSemaState(std::move(saved));
    }

    closureRecords_[recId] = ClosureInfo{callFnId, paramTypes, resolvedRet, anyCaptureByRef};

    hir::RecordLitExpr envLit;
    envLit.recordId = recId;
    for (uint32_t i = 0; i < captures.size(); ++i) {
        const auto &c = captures[i];
        hir::ExprPtr initVal;
        if (!c.fromOuterCapture) {
            const TypeId origTy = curFn().locals[c.outerLocal].type;
            auto lref = std::make_unique<hir::Expr>(
                hir::Expr{hir::LocalRef{c.outerLocal, false}, origTy, c.useSpan});
            if (c.isByRef) {
                initVal = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(lref), false}, c.fieldType, c.useSpan});
            } else {
                initVal = std::move(lref);
            }
        } else {
            const auto &[outerSelfLoc, outerRecId, outerFieldIdx, _outerRef] = c.outerCapInfo;
            const TypeId outerSelfTy = curFn().locals[outerSelfLoc].type;
            auto outerSelf = std::make_unique<hir::Expr>(
                hir::Expr{hir::LocalRef{outerSelfLoc, false}, outerSelfTy, c.useSpan});
            initVal = std::make_unique<hir::Expr>(hir::Expr{
                hir::FieldAccessExpr{std::move(outerSelf), outerRecId, outerFieldIdx, true},
                c.fieldType,
                c.useSpan,
            });
        }
        envLit.fieldInits.emplace_back(i, std::move(initVal));
    }

    return std::make_unique<hir::Expr>(hir::Expr{std::move(envLit), closureTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkFStringExpr(const ast::FStringExpr &fs, Span span) {
    const auto &tr = program_.types;
    if (curFn().isConst) {
        diags_.error("E2078",
                     "formatted string 'f\"...\"' allocates a heap 'Text' and cannot be used in "
                     "'const fn'",
                     span);
        for (const auto &p : fs.parts) {
            if (p.isExpr && p.expr) (void)checkExpr(*p.expr, std::nullopt);
        }
        return makeErrorExpr(span);
    }

    // Locate `kit::text::Text` and optional `kit::scribe::Show`.
    TypeId textTy = TypeRegistry::kError;
    std::optional<TraitId> showTraitId;
    for (const auto &m : modules_) {
        if (m.name == "kit::text") {
            if (auto it = m.records.find("Text"); it != m.records.end()) {
                textTy = program_.types.getRecord(it->second).typeId;
            }
        } else if (m.name == "kit::scribe") {
            if (auto it = m.traits.find("Show"); it != m.traits.end()) {
                showTraitId = it->second;
            }
        }
    }

    if (tr.isError(textTy)) {
        diags_.error("E2161",
                     "formatted string 'f\"...\"' dynamically allocates a 'kit.text.Text' buffer "
                     "and is unavailable in freestanding '--no-kit' mode",
                     span, {},
                     {"remove '--no-kit', provide 'kit.text' via '--kit-path', or use fixed-buffer "
                      "formatting in freestanding builds"});
        for (const auto &p : fs.parts) {
            if (p.isExpr && p.expr) (void)checkExpr(*p.expr, std::nullopt);
        }
        return makeErrorExpr(span);
    }

    auto findTextMethod = [&](const char *name) -> std::optional<hir::FnId> {
        if (auto tit = typeMethods_.find(textTy); tit != typeMethods_.end()) {
            if (auto mit = tit->second.find(name); mit != tit->second.end()) {
                return mit->second.fnId;
            }
        }
        return std::nullopt;
    };

    const auto fnNew = findTextMethod("new");
    const auto fnPushStr = findTextMethod("push_str");
    const auto fnPushI64 = findTextMethod("push_i64");
    const auto fnPushU64 = findTextMethod("push_u64");
    const auto fnPushF64 = findTextMethod("push_f64");
    const auto fnAsStr = findTextMethod("as_str");
    if (!fnNew.has_value() || !fnPushStr.has_value() || !fnPushI64.has_value() ||
        !fnPushU64.has_value() || !fnAsStr.has_value()) {
        diags_.error("E2161",
                     "formatted string 'f\"...\"' requires standard methods on 'kit::text::Text'",
                     span);
        return makeErrorExpr(span);
    }

    const TypeId textMutPtrTy = program_.types.getPointer(textTy, true);
    const TypeId textPtrTy = program_.types.getPointer(textTy, false);

    pushScope();
    const hir::LocalId outLoc = declareLocal("_fstr_out", textTy, true, false, 0, span);

    hir::BlockExpr blk;
    // `stag _fstr_out: Text = Text::new()`
    {
        auto initCall = std::make_unique<hir::Expr>(
            hir::Expr{hir::CallExpr{*fnNew, {}}, textTy, span});
        blk.stmts.push_back(hir::Stmt{hir::BindingStmt{outLoc, std::move(initCall)}, span});
    }

    auto makeOutMutRef = [&](Span s) -> hir::ExprPtr {
        auto ref = std::make_unique<hir::Expr>(hir::Expr{hir::LocalRef{outLoc, false}, textTy, s});
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::AddrOfExpr{std::move(ref), false}, textMutPtrTy, s});
    };

    auto pushLitStr = [&](const std::string &lit, Span s) {
        std::vector<hir::ExprPtr> args;
        args.push_back(makeOutMutRef(s));
        args.push_back(
            std::make_unique<hir::Expr>(hir::Expr{hir::StrConst{lit}, TypeRegistry::kStr, s}));
        auto call = std::make_unique<hir::Expr>(
            hir::Expr{hir::CallExpr{*fnPushStr, std::move(args)}, TypeRegistry::kUnit, s});
        blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, s});
    };

    bool hadError = false;
    bool diverged = false;

    for (const auto &part : fs.parts) {
        if (!part.isExpr) {
            if (!part.literal.empty()) {
                pushLitStr(part.literal, part.span);
            }
            continue;
        }
        if (!part.expr) {
            hadError = true;
            continue;
        }
        // Check in place context so addressable `Drop` values (like `Text` or `Show` records)
        // are borrowed rather than moved out of the caller's variable.
        const bool prevPlace = inPlaceContext_;
        inPlaceContext_ = true;
        auto valExpr = checkExpr(*part.expr, std::nullopt);
        inPlaceContext_ = prevPlace;

        const TypeId vTy = valExpr->type;
        if (tr.isError(vTy)) {
            hadError = true;
            continue;
        }
        if (tr.isNever(vTy)) {
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(valExpr)}, part.span});
            diverged = true;
            continue;
        }

        if (tr.isStr(vTy)) {
            std::vector<hir::ExprPtr> args;
            args.push_back(makeOutMutRef(part.span));
            args.push_back(std::move(valExpr));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnPushStr, std::move(args)}, TypeRegistry::kUnit,
                          part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else if (tr.isSignedInt(vTy)) {
            if (vTy != TypeRegistry::kI64) {
                valExpr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::CastExpr{std::move(valExpr), TypeRegistry::kI64},
                              TypeRegistry::kI64, part.span});
            }
            std::vector<hir::ExprPtr> args;
            args.push_back(makeOutMutRef(part.span));
            args.push_back(std::move(valExpr));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnPushI64, std::move(args)}, TypeRegistry::kUnit,
                          part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else if (tr.isUnsignedInt(vTy)) {
            if (vTy != TypeRegistry::kU64) {
                valExpr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::CastExpr{std::move(valExpr), TypeRegistry::kU64},
                              TypeRegistry::kU64, part.span});
            }
            std::vector<hir::ExprPtr> args;
            args.push_back(makeOutMutRef(part.span));
            args.push_back(std::move(valExpr));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnPushU64, std::move(args)}, TypeRegistry::kUnit,
                          part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else if (tr.isConcreteFloat(vTy) && fnPushF64.has_value()) {
            if (vTy != TypeRegistry::kF64) {
                valExpr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::CastExpr{std::move(valExpr), TypeRegistry::kF64},
                              TypeRegistry::kF64, part.span});
            }
            std::vector<hir::ExprPtr> args;
            args.push_back(makeOutMutRef(part.span));
            args.push_back(std::move(valExpr));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnPushF64, std::move(args)}, TypeRegistry::kUnit,
                          part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else if (tr.isBool(vTy)) {
            auto trueStr = std::make_unique<hir::Expr>(
                hir::Expr{hir::StrConst{"true"}, TypeRegistry::kStr, part.span});
            auto falseStr = std::make_unique<hir::Expr>(
                hir::Expr{hir::StrConst{"false"}, TypeRegistry::kStr, part.span});
            auto sel = std::make_unique<hir::Expr>(
                hir::Expr{hir::IfExpr{std::move(valExpr), std::move(trueStr), std::move(falseStr), {}},
                          TypeRegistry::kStr, part.span});
            std::vector<hir::ExprPtr> args;
            args.push_back(makeOutMutRef(part.span));
            args.push_back(std::move(sel));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnPushStr, std::move(args)}, TypeRegistry::kUnit,
                          part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else if (vTy == textTy) {
            // Borrow `valExpr`; if it is a temporary `Text`, bind it to a block local so it drops!
            hir::ExprPtr textRef;
            if (isAddressablePlace(*valExpr)) {
                textRef = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(valExpr), false}, textPtrTy, part.span});
            } else {
                const hir::LocalId tmpLoc =
                    declareLocal("_fstr_tmp", textTy, false, false, 0, part.span);
                blk.stmts.push_back(
                    hir::Stmt{hir::BindingStmt{tmpLoc, std::move(valExpr)}, part.span});
                auto locRef = std::make_unique<hir::Expr>(
                    hir::Expr{hir::LocalRef{tmpLoc, false}, textTy, part.span});
                textRef = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(locRef), false}, textPtrTy, part.span});
            }
            std::vector<hir::ExprPtr> asStrArgs;
            asStrArgs.push_back(std::move(textRef));
            auto strView = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnAsStr, std::move(asStrArgs)}, TypeRegistry::kStr,
                          part.span});
            std::vector<hir::ExprPtr> pushArgs;
            pushArgs.push_back(makeOutMutRef(part.span));
            pushArgs.push_back(std::move(strView));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{*fnPushStr, std::move(pushArgs)}, TypeRegistry::kUnit,
                          part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else if (showTraitId.has_value() &&
                   ensureTypeSatisfiesTrait(vTy, *showTraitId, part.span, false)) {
            const auto &impl = traitImpls_.at(makeTraitImplKey(vTy, *showTraitId));
            auto mit = impl.methods.find("show");
            if (mit == impl.methods.end()) {
                hadError = true;
                continue;
            }
            const TypeId valPtrTy = program_.types.getPointer(vTy, false);
            hir::ExprPtr valPtr;
            if (isAddressablePlace(*valExpr)) {
                valPtr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(valExpr), false}, valPtrTy, part.span});
            } else if (typeNeedsDrop(vTy)) {
                const hir::LocalId tmpLoc =
                    declareLocal("_fstr_tmp", vTy, false, false, 0, part.span);
                blk.stmts.push_back(
                    hir::Stmt{hir::BindingStmt{tmpLoc, std::move(valExpr)}, part.span});
                auto locRef = std::make_unique<hir::Expr>(
                    hir::Expr{hir::LocalRef{tmpLoc, false}, vTy, part.span});
                valPtr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(locRef), false}, valPtrTy, part.span});
            } else {
                valPtr = std::make_unique<hir::Expr>(
                    hir::Expr{hir::AddrOfExpr{std::move(valExpr), true}, valPtrTy, part.span});
            }
            std::vector<hir::ExprPtr> showArgs;
            showArgs.push_back(std::move(valPtr));
            showArgs.push_back(makeOutMutRef(part.span));
            auto call = std::make_unique<hir::Expr>(
                hir::Expr{hir::CallExpr{mit->second.fnId, std::move(showArgs)},
                          TypeRegistry::kUnit, part.span});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(call)}, part.span});
        } else {
            diags_.error("E2160",
                         "type '" + tr.format(vTy) + "' cannot be formatted inside 'f\"...\"'",
                         part.span, {},
                         {"implement 'kit::scribe::Show' for '" + tr.format(vTy) + "'"});
            hadError = true;
        }
    }

    popScope();
    if (hadError) {
        return makeErrorExpr(span);
    }

    if (diverged) {
        return std::make_unique<hir::Expr>(
            hir::Expr{std::move(blk), TypeRegistry::kNever, span});
    }

    blk.tail = std::make_unique<hir::Expr>(
        hir::Expr{hir::LocalRef{outLoc, /*isMove=*/true}, textTy, span});
    return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), textTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkTryExpr(const ast::TryExpr &t, Span span) {
    const auto &tr = program_.types;
    if (deferDepth_ > 0) {
        diags_.error("E2086", "'?' operator cannot be used inside a 'defer' body", span, {},
                     {"'?' may trigger an early return, which is forbidden inside 'defer'"});
        (void)checkExpr(*t.operand, std::nullopt);
        return makeErrorExpr(span);
    }

    auto op = checkExpr(*t.operand, std::nullopt);
    const TypeId opTy = op->type;
    if (tr.isError(opTy)) return makeErrorExpr(span);
    if (tr.isNever(opTy)) return op;

    if (!tr.isChoice(opTy)) {
        diags_.error("E2156",
                     "'?' operator requires an Option ('Some'/'None') or Result ('Ok'/'Err') "
                     "choice type, found '" +
                         tr.format(opTy) + "'",
                     t.operand->span, {},
                     {"only 2-variant choices with 'Some(T)'/'None' or 'Ok(T)'/'Err(E)' support '?'"});
        return makeErrorExpr(span);
    }

    const ChoiceId opCid = tr.get(opTy).choiceId;
    const ChoiceDef &opCh = tr.getChoice(opCid);
    std::optional<uint32_t> okIdx, errIdx, someIdx, noneIdx;
    for (uint32_t i = 0; i < opCh.variants.size(); ++i) {
        const auto &v = opCh.variants[i];
        if (v.name == "Ok" && v.kind == VariantKind::Tuple) okIdx = i;
        else if (v.name == "Err" && v.kind == VariantKind::Tuple) errIdx = i;
        else if (v.name == "Some" && v.kind == VariantKind::Tuple) someIdx = i;
        else if (v.name == "None" && v.kind == VariantKind::Unit) noneIdx = i;
    }

    const bool isResultLike = (opCh.variants.size() == 2 && okIdx.has_value() && errIdx.has_value());
    const bool isOptionLike = (opCh.variants.size() == 2 && someIdx.has_value() && noneIdx.has_value());

    if (!isResultLike && !isOptionLike) {
        diags_.error("E2156",
                     "choice '" + opCh.name + "' cannot be used with '?' operator",
                     t.operand->span, {DiagnosticNote{"choice declared here", opCh.span}},
                     {"'?' requires variants 'Some(T), None' or 'Ok(T), Err(E)'"});
        return makeErrorExpr(span);
    }

    const TypeId fnRetTy = curFn().returnType;
    if (tr.isError(fnRetTy)) return makeErrorExpr(span);
    if (!tr.isChoice(fnRetTy)) {
        diags_.error("E2155",
                     "cannot use '?' in function '" + curFn().name + "' returning '" +
                         tr.format(fnRetTy) + "'",
                     span, {DiagnosticNote{"function signature declared here", curFn().span}},
                     {isOptionLike ? "change the function return type to an Option choice with 'None'"
                                   : "change the function return type to a Result choice with matching 'Err(...)'"});
        return makeErrorExpr(span);
    }

    const ChoiceId retCid = tr.get(fnRetTy).choiceId;
    const ChoiceDef &retCh = tr.getChoice(retCid);

    if (isOptionLike) {
        std::optional<uint32_t> retNoneIdx;
        for (uint32_t i = 0; i < retCh.variants.size(); ++i) {
            if (retCh.variants[i].name == "None" && retCh.variants[i].kind == VariantKind::Unit) {
                retNoneIdx = i;
                break;
            }
        }
        if (!retNoneIdx.has_value()) {
            diags_.error("E2155",
                         "cannot use '?' on Option '" + opCh.name + "' in function returning '" +
                             retCh.name + "' (no 'None' variant)",
                         span, {DiagnosticNote{"function declared here", curFn().span}});
            return makeErrorExpr(span);
        }

        const TypeId okValTy = opCh.variants[*someIdx].tuplePayloadType;
        pushScope();
        const hir::LocalId valLoc = declareLocal("_try_val", okValTy, false, false, 0, span);
        popScope();

        hir::MatchArm someArm;
        someArm.kind = hir::MatchArmKind::ChoiceVariant;
        someArm.choiceId = opCid;
        someArm.variantIndex = *someIdx;
        someArm.tupleBindLocal = valLoc;
        someArm.body = std::make_unique<hir::Expr>(
            hir::Expr{hir::LocalRef{valLoc, typeNeedsDrop(okValTy)}, okValTy, span});
        someArm.span = span;

        hir::ChoiceLitExpr retNoneLit;
        retNoneLit.choiceId = retCid;
        retNoneLit.variantIndex = *retNoneIdx;
        hir::BlockExpr coldNoneBlk;
        coldNoneBlk.stmts.push_back(hir::Stmt{
            hir::ExprStmt{std::make_unique<hir::Expr>(hir::Expr{
                hir::IntrinsicExpr{hir::IntrinsicKind::ErrorTracePush, TypeRegistry::kUnit, {}},
                TypeRegistry::kUnit, span})},
            span});
        coldNoneBlk.tail = std::make_unique<hir::Expr>(hir::Expr{
            hir::ReturnExpr{std::make_unique<hir::Expr>(
                hir::Expr{std::move(retNoneLit), fnRetTy, span})},
            TypeRegistry::kNever,
            span,
        });
        auto retNoneExpr = std::make_unique<hir::Expr>(
            hir::Expr{std::move(coldNoneBlk), TypeRegistry::kNever, span});

        hir::MatchArm noneArm;
        noneArm.kind = hir::MatchArmKind::ChoiceVariant;
        noneArm.choiceId = opCid;
        noneArm.variantIndex = *noneIdx;
        noneArm.body = std::move(retNoneExpr);
        noneArm.span = span;

        hir::WhenMatchExpr wm;
        wm.subject = std::move(op);
        wm.isTryColdErr = true;
        wm.arms.push_back(std::move(someArm));
        wm.arms.push_back(std::move(noneArm));
        return std::make_unique<hir::Expr>(hir::Expr{std::move(wm), okValTy, span});
    }

    // Result-like: `Ok(T)` / `Err(E)`
    std::optional<uint32_t> retErrIdx;
    for (uint32_t i = 0; i < retCh.variants.size(); ++i) {
        if (retCh.variants[i].name == "Err" && retCh.variants[i].kind == VariantKind::Tuple) {
            retErrIdx = i;
            break;
        }
    }
    if (!retErrIdx.has_value()) {
        diags_.error("E2155",
                     "cannot use '?' on Result '" + opCh.name + "' in function returning '" +
                         retCh.name + "' (no 'Err(E)' variant)",
                     span, {DiagnosticNote{"function declared here", curFn().span}});
        return makeErrorExpr(span);
    }

    const TypeId okValTy = opCh.variants[*okIdx].tuplePayloadType;
    const TypeId srcErrTy = opCh.variants[*errIdx].tuplePayloadType;
    const TypeId dstErrTy = retCh.variants[*retErrIdx].tuplePayloadType;
    std::optional<hir::FnId> fromConvFn;
    TypeId fromConvDstTy = dstErrTy;
    if (!canImplicitlyCoerce(srcErrTy, dstErrTy)) {
        fromConvFn = findFromConversionMethod(dstErrTy, srcErrTy);
        if (!fromConvFn.has_value() && tr.isErrorUnion(dstErrTy)) {
            // Search each member of the destination error union for a unique `From` conversion.
            const ChoiceDef &euCh = tr.getChoice(tr.get(dstErrTy).choiceId);
            std::vector<std::pair<TypeId, hir::FnId>> matches;
            for (const auto &v : euCh.variants) {
                if (v.kind != VariantKind::Tuple) continue;
                if (auto conv = findFromConversionMethod(v.tuplePayloadType, srcErrTy)) {
                    matches.emplace_back(v.tuplePayloadType, *conv);
                }
            }
            if (matches.size() == 1) {
                fromConvDstTy = matches[0].first;
                fromConvFn = matches[0].second;
            } else if (matches.size() > 1) {
                std::string candList;
                for (size_t i = 0; i < matches.size(); ++i) {
                    if (i > 0) candList += ", ";
                    candList += "'" + tr.format(matches[i].first) + "'";
                }
                diags_.error("E2155",
                             "ambiguous 'From' conversion for '?' from '" + tr.format(srcErrTy) +
                                 "' into error union '" + tr.format(dstErrTy) +
                                 "': multiple union members implement 'from' (" + candList + ")",
                             span, {DiagnosticNote{"function declared here", curFn().span}},
                             {"convert explicitly with 'or |e| { return Outcome.Err(TargetErr.from(e)) }'"});
                return makeErrorExpr(span);
            }
        }
        if (!fromConvFn.has_value()) {
            std::vector<std::string> helps = mismatchHelp(dstErrTy, srcErrTy);
            helps.push_back("use an error union return type '" + tr.format(dstErrTy) + " | " +
                            tr.format(srcErrTy) + "', implement 'func from(e: " +
                            tr.format(srcErrTy) + ") -> " + tr.format(dstErrTy) + "' on '" +
                            tr.format(dstErrTy) + "', or handle inline with 'or |e| { ... }'");
            diags_.error("E2155",
                         "incompatible error type for '?': operand has error '" +
                             tr.format(srcErrTy) + "', but function returns error '" +
                             tr.format(dstErrTy) + "'",
                         span, {DiagnosticNote{"function declared here", curFn().span}},
                         std::move(helps));
            return makeErrorExpr(span);
        }
    }

    pushScope();
    const hir::LocalId valLoc = declareLocal("_try_ok", okValTy, false, false, 0, span);
    const hir::LocalId errLoc = declareLocal("_try_err", srcErrTy, false, false, 0, span);
    popScope();

    hir::MatchArm okArm;
    okArm.kind = hir::MatchArmKind::ChoiceVariant;
    okArm.choiceId = opCid;
    okArm.variantIndex = *okIdx;
    okArm.tupleBindLocal = valLoc;
    okArm.body = std::make_unique<hir::Expr>(
        hir::Expr{hir::LocalRef{valLoc, typeNeedsDrop(okValTy)}, okValTy, span});
    okArm.span = span;

    hir::ExprPtr errRef = std::make_unique<hir::Expr>(
        hir::Expr{hir::LocalRef{errLoc, typeNeedsDrop(srcErrTy)}, srcErrTy, span});
    if (fromConvFn.has_value()) {
        std::vector<hir::ExprPtr> convArgs;
        convArgs.push_back(std::move(errRef));
        errRef = std::make_unique<hir::Expr>(
            hir::Expr{hir::CallExpr{*fromConvFn, std::move(convArgs)}, fromConvDstTy, span});
        if (fromConvDstTy != dstErrTy) {
            errRef = coerceExpr(std::move(errRef), dstErrTy);
        }
    } else {
        errRef = coerceExpr(std::move(errRef), dstErrTy);
    }

    hir::ChoiceLitExpr retErrLit;
    retErrLit.choiceId = retCid;
    retErrLit.variantIndex = *retErrIdx;
    retErrLit.tuplePayload = std::move(errRef);

    hir::BlockExpr coldErrBlk;
    coldErrBlk.stmts.push_back(hir::Stmt{
        hir::ExprStmt{std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::ErrorTracePush, TypeRegistry::kUnit, {}},
            TypeRegistry::kUnit, span})},
        span});
    coldErrBlk.tail = std::make_unique<hir::Expr>(hir::Expr{
        hir::ReturnExpr{
            std::make_unique<hir::Expr>(hir::Expr{std::move(retErrLit), fnRetTy, span})},
        TypeRegistry::kNever,
        span,
    });

    hir::MatchArm errArm;
    errArm.kind = hir::MatchArmKind::ChoiceVariant;
    errArm.choiceId = opCid;
    errArm.variantIndex = *errIdx;
    errArm.tupleBindLocal = errLoc;
    errArm.body = std::make_unique<hir::Expr>(
        hir::Expr{std::move(coldErrBlk), TypeRegistry::kNever, span});
    errArm.span = span;

    hir::WhenMatchExpr wm;
    wm.subject = std::move(op);
    wm.isTryColdErr = true;
    wm.arms.push_back(std::move(okArm));
    wm.arms.push_back(std::move(errArm));
    return std::make_unique<hir::Expr>(hir::Expr{std::move(wm), okValTy, span});
}

std::optional<hir::FnId> SemanticAnalyzer::findFromConversionMethod(TypeId dstTy, TypeId srcTy) {
    const auto &tr = program_.types;
    if (tr.isError(dstTy) || tr.isError(srcTy)) return std::nullopt;
    auto checkFn = [&](hir::FnId fid) -> bool {
        if (fid >= program_.functions.size()) return false;
        const auto &fn = program_.functions[fid];
        return fn.paramTypes.size() == 1 && fn.paramTypes[0] == srcTy && fn.returnType == dstTy;
    };
    // 1. Inherent `attach DstErr { func from(e: SrcErr) -> DstErr }`
    if (auto tIt = typeMethods_.find(dstTy); tIt != typeMethods_.end()) {
        if (auto mIt = tIt->second.find("from"); mIt != tIt->second.end()) {
            if (checkFn(mIt->second.fnId)) {
                return mIt->second.fnId;
            }
        }
    }
    // 2. Trait impl `attach DstErr : From[SrcErr] { func from(e: SrcErr) -> DstErr }`
    ensureAllGenericTraitImplsFor(dstTy);
    if (auto tiIt = typeImplementedTraits_.find(dstTy); tiIt != typeImplementedTraits_.end()) {
        for (TraitId tid : tiIt->second) {
            auto implIt = traitImpls_.find(makeTraitImplKey(dstTy, tid));
            if (implIt == traitImpls_.end()) continue;
            if (auto mIt = implIt->second.methods.find("from");
                mIt != implIt->second.methods.end()) {
                if (checkFn(mIt->second.fnId)) {
                    return mIt->second.fnId;
                }
            }
        }
    }
    return std::nullopt;
}

hir::ExprPtr SemanticAnalyzer::checkCoalesceExpr(const ast::CoalesceExpr &c, Span span,
                                                 std::optional<TypeId> expected) {
    const auto &tr = program_.types;
    auto lhs = checkExpr(*c.lhs, std::nullopt);
    const TypeId lhsTy = lhs->type;
    if (tr.isError(lhsTy)) return makeErrorExpr(span);
    if (tr.isNever(lhsTy)) return lhs;

    if (!tr.isChoice(lhsTy)) {
        diags_.error("E2156",
                     "'?\?' operator requires a 'Maybe[T]' or 'Outcome[T, E]' operand, found '" +
                         tr.format(lhsTy) + "'",
                     c.lhs->span);
        (void)checkExpr(*c.rhs, expected);
        return makeErrorExpr(span);
    }

    const ChoiceId cid = tr.get(lhsTy).choiceId;
    const ChoiceDef &ch = tr.getChoice(cid);
    std::optional<uint32_t> valIdx, emptyIdx;
    bool emptyHasPayload = false;
    for (uint32_t i = 0; i < ch.variants.size(); ++i) {
        const auto &v = ch.variants[i];
        if (v.name == "Ok" && v.kind == VariantKind::Tuple) valIdx = i;
        else if (v.name == "Err" && v.kind == VariantKind::Tuple) {
            emptyIdx = i;
            emptyHasPayload = true;
        } else if (v.name == "Some" && v.kind == VariantKind::Tuple) valIdx = i;
        else if (v.name == "None" && v.kind == VariantKind::Unit) {
            emptyIdx = i;
            emptyHasPayload = false;
        }
    }
    if (ch.variants.size() != 2 || !valIdx.has_value() || !emptyIdx.has_value()) {
        diags_.error("E2156",
                     "choice '" + ch.name + "' cannot be used with '?\?' operator",
                     c.lhs->span, {},
                     {"'?\?' requires variants 'Some(T), None' or 'Ok(T), Err(E)'"});
        (void)checkExpr(*c.rhs, expected);
        return makeErrorExpr(span);
    }

    const TypeId okValTy = ch.variants[*valIdx].tuplePayloadType;
    auto rhs = checkExpr(*c.rhs, okValTy);
    if (!tr.isError(rhs->type) && !tr.isNever(rhs->type)) {
        if (canImplicitlyCoerce(rhs->type, okValTy)) {
            rhs = coerceExpr(std::move(rhs), okValTy);
        } else {
            diags_.error("E2020",
                         "mismatched fallback type for '?\?': expected '" + tr.format(okValTy) +
                             "', found '" + tr.format(rhs->type) + "'",
                         rhs->span, {}, mismatchHelp(okValTy, rhs->type));
            return makeErrorExpr(span);
        }
    }

    pushScope();
    const hir::LocalId valLoc = declareLocal("_coal_ok", okValTy, false, false, 0, span);
    std::optional<hir::LocalId> dropErrLoc;
    if (emptyHasPayload) {
        const TypeId errTy = ch.variants[*emptyIdx].tuplePayloadType;
        dropErrLoc = declareLocal("_coal_err", errTy, false, false, 0, span);
        localUsage_[*dropErrLoc].read = true;
    }
    popScope();

    hir::MatchArm okArm;
    okArm.kind = hir::MatchArmKind::ChoiceVariant;
    okArm.choiceId = cid;
    okArm.variantIndex = *valIdx;
    okArm.tupleBindLocal = valLoc;
    okArm.body = std::make_unique<hir::Expr>(
        hir::Expr{hir::LocalRef{valLoc, typeNeedsDrop(okValTy)}, okValTy, span});
    okArm.span = span;

    hir::MatchArm emptyArm;
    emptyArm.kind = hir::MatchArmKind::ChoiceVariant;
    emptyArm.choiceId = cid;
    emptyArm.variantIndex = *emptyIdx;
    emptyArm.tupleBindLocal = dropErrLoc;
    emptyArm.body = std::move(rhs);
    emptyArm.span = c.rhs->span;

    hir::WhenMatchExpr wm;
    wm.subject = std::move(lhs);
    wm.isTryColdErr = true;
    wm.arms.push_back(std::move(okArm));
    wm.arms.push_back(std::move(emptyArm));
    return std::make_unique<hir::Expr>(hir::Expr{std::move(wm), okValTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkOrElseExpr(const ast::OrElseExpr &oe, Span span,
                                               std::optional<TypeId> /*expected*/) {
    const auto &tr = program_.types;
    auto lhs = checkExpr(*oe.lhs, std::nullopt);
    const TypeId lhsTy = lhs->type;
    if (tr.isError(lhsTy)) return makeErrorExpr(span);
    if (tr.isNever(lhsTy)) return lhs;

    if (!tr.isChoice(lhsTy)) {
        diags_.error("E2156",
                     "'or' handler requires a 'Maybe[T]' or 'Outcome[T, E]' operand, found '" +
                         tr.format(lhsTy) + "'",
                     oe.lhs->span);
        return makeErrorExpr(span);
    }

    const ChoiceId cid = tr.get(lhsTy).choiceId;
    const ChoiceDef &ch = tr.getChoice(cid);
    std::optional<uint32_t> valIdx, emptyIdx;
    bool isOutcome = false;
    for (uint32_t i = 0; i < ch.variants.size(); ++i) {
        const auto &v = ch.variants[i];
        if (v.name == "Ok" && v.kind == VariantKind::Tuple) valIdx = i;
        else if (v.name == "Err" && v.kind == VariantKind::Tuple) {
            emptyIdx = i;
            isOutcome = true;
        } else if (v.name == "Some" && v.kind == VariantKind::Tuple) valIdx = i;
        else if (v.name == "None" && v.kind == VariantKind::Unit) {
            emptyIdx = i;
            isOutcome = false;
        }
    }
    if (ch.variants.size() != 2 || !valIdx.has_value() || !emptyIdx.has_value()) {
        diags_.error("E2156",
                     "choice '" + ch.name + "' cannot be used with 'or' error handler",
                     oe.lhs->span, {},
                     {"'or' requires variants 'Some(T), None' or 'Ok(T), Err(E)'"});
        return makeErrorExpr(span);
    }

    const TypeId okValTy = ch.variants[*valIdx].tuplePayloadType;
    if (oe.errBindName.has_value() && !isOutcome) {
        diags_.error("E2157",
                     "'or |" + *oe.errBindName +
                         "|' cannot bind an error payload on 'Maybe' (use 'or { ... }' instead)",
                     oe.errBindSpan);
        return makeErrorExpr(span);
    }

    pushScope();
    const hir::LocalId valLoc = declareLocal("_or_ok", okValTy, false, false, 0, span);
    popScope();

    pushScope();
    std::optional<hir::LocalId> errLoc;
    if (isOutcome) {
        const TypeId errTy = ch.variants[*emptyIdx].tuplePayloadType;
        const std::string bindName = oe.errBindName.value_or("_or_err");
        const Span bindSpan = oe.errBindName.has_value() ? oe.errBindSpan : span;
        errLoc = declareLocal(bindName, errTy, false, false, 0, bindSpan);
        if (!oe.errBindName.has_value()) {
            localUsage_[*errLoc].read = true;
        }
    }
    auto handlerExpr = checkExpr(*oe.handler, okValTy);
    popScope();

    if (!tr.isError(handlerExpr->type) && !tr.isNever(handlerExpr->type)) {
        if (canImplicitlyCoerce(handlerExpr->type, okValTy)) {
            handlerExpr = coerceExpr(std::move(handlerExpr), okValTy);
        } else {
            diags_.error("E2020",
                         "mismatched type in 'or' handler: expected '" + tr.format(okValTy) +
                             "' (or diverging control flow), found '" +
                             tr.format(handlerExpr->type) + "'",
                         handlerExpr->span, {}, mismatchHelp(okValTy, handlerExpr->type));
            return makeErrorExpr(span);
        }
    }

    hir::MatchArm okArm;
    okArm.kind = hir::MatchArmKind::ChoiceVariant;
    okArm.choiceId = cid;
    okArm.variantIndex = *valIdx;
    okArm.tupleBindLocal = valLoc;
    okArm.body = std::make_unique<hir::Expr>(
        hir::Expr{hir::LocalRef{valLoc, typeNeedsDrop(okValTy)}, okValTy, span});
    okArm.span = span;

    hir::MatchArm emptyArm;
    emptyArm.kind = hir::MatchArmKind::ChoiceVariant;
    emptyArm.choiceId = cid;
    emptyArm.variantIndex = *emptyIdx;
    emptyArm.tupleBindLocal = errLoc;
    emptyArm.body = std::move(handlerExpr);
    emptyArm.span = oe.handler->span;

    hir::WhenMatchExpr wm;
    wm.subject = std::move(lhs);
    wm.isTryColdErr = true;
    wm.arms.push_back(std::move(okArm));
    wm.arms.push_back(std::move(emptyArm));
    return std::make_unique<hir::Expr>(hir::Expr{std::move(wm), okValTy, span});
}

hir::ExprPtr SemanticAnalyzer::checkReflectField(const ast::ReflectFieldExpr &rf, Span span) {
    const auto &tr = program_.types;
    auto rIt = reflectBindings_.find(rf.fieldVarName);
    if (rIt == reflectBindings_.end() || rIt->second.kind != ast::ReflectKind::FieldsOf) {
        diags_.error("E2082",
                     "'" + rf.fieldVarName +
                         "' is not an active field reflection variable from 'const for ... in fields_of[T]'",
                     rf.fieldVarSpan);
        return makeErrorExpr(span);
    }
    const ReflectVarBinding rb = rIt->second;

    auto base = checkPlaceExpr(*rf.base);
    const TypeId origTy = base->type;
    if (tr.isError(origTy)) return makeErrorExpr(span);
    if (tr.isNever(origTy)) return base;

    bool autoDeref = false;
    TypeId effectiveTy = origTy;
    if (tr.isPointer(origTy)) {
        autoDeref = true;
        effectiveTy = tr.get(origTy).ptrInfo.pointee;
    }
    if (!tr.isRecord(effectiveTy) || tr.get(effectiveTy).recordId != rb.ownerRecordId) {
        const RecordDef &ownerRec = tr.getRecord(rb.ownerRecordId);
        diags_.error("E2082",
                     "reflective field access '.(" + rf.fieldVarName + ")' belongs to record '" +
                         ownerRec.name + "', but receiver has type '" + tr.format(effectiveTy) + "'",
                     span);
        return makeErrorExpr(span);
    }
    return std::make_unique<hir::Expr>(hir::Expr{
        hir::FieldAccessExpr{std::move(base), rb.ownerRecordId, static_cast<uint32_t>(rb.index),
                             autoDeref},
        rb.type,
        span,
    });
}

hir::ExprPtr SemanticAnalyzer::checkConstFor(const ast::ConstForExpr &cf, Span span) {
    const auto &tr = program_.types;
    const TypeId targetTy = cf.targetType ? resolveType(*cf.targetType) : TypeRegistry::kError;
    if (tr.isError(targetTy)) {
        return makeErrorExpr(span);
    }

    hir::BlockExpr unrolled;
    std::optional<ReflectVarBinding> prevBinding;
    if (auto it = reflectBindings_.find(cf.varName); it != reflectBindings_.end()) {
        prevBinding = it->second;
    }

    if (cf.kind == ast::ReflectKind::FieldsOf) {
        if (!tr.isRecord(targetTy)) {
            std::vector<std::string> helps;
            if (tr.isPointer(targetTy) && tr.isRecord(tr.get(targetTy).ptrInfo.pointee)) {
                helps.push_back("pass the record type '" +
                                tr.format(tr.get(targetTy).ptrInfo.pointee) +
                                "' directly to 'fields_of[...]' rather than pointer '" +
                                tr.format(targetTy) + "'");
            }
            diags_.error("E2082",
                         "'fields_of[T]' requires a record or union type, found '" +
                             tr.format(targetTy) + "'",
                         cf.targetType->span, {}, std::move(helps));
            return makeErrorExpr(span);
        }
        const RecordId rid = tr.get(targetTy).recordId;
        const RecordDef recCopy = tr.getRecord(rid);
        for (size_t i = 0; i < recCopy.fields.size(); ++i) {
            const auto &fld = recCopy.fields[i];
            ReflectVarBinding rb;
            rb.kind = ast::ReflectKind::FieldsOf;
            rb.name = fld.name;
            rb.index = static_cast<int64_t>(i);
            rb.type = fld.type;
            rb.isBitfield = fld.isBitfield;
            rb.ownerRecordId = rid;
            reflectBindings_[cf.varName] = std::move(rb);
            auto iterBlk = checkBlock(*cf.body, TypeRegistry::kUnit);
            unrolled.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(iterBlk)}, cf.body->span});
        }
    } else {
        if (!tr.isChoice(targetTy)) {
            diags_.error("E2082",
                         "'variants_of[T]' requires a choice or error union type, found '" +
                             tr.format(targetTy) + "'",
                         cf.targetType->span);
            return makeErrorExpr(span);
        }
        const ChoiceId cid = tr.get(targetTy).choiceId;
        const ChoiceDef chCopy = tr.getChoice(cid);
        for (size_t i = 0; i < chCopy.variants.size(); ++i) {
            const auto &v = chCopy.variants[i];
            ReflectVarBinding rb;
            rb.kind = ast::ReflectKind::VariantsOf;
            rb.name = v.name;
            rb.index = static_cast<int64_t>(i);
            rb.hasPayload = (v.kind != VariantKind::Unit);
            if (v.kind == VariantKind::Tuple) {
                rb.type = v.tuplePayloadType;
            } else if (v.kind == VariantKind::Record) {
                std::vector<TypeId> fieldTys;
                fieldTys.reserve(v.fields.size());
                for (const auto &pf : v.fields) {
                    fieldTys.push_back(pf.type);
                }
                rb.type = program_.types.getTuple(std::move(fieldTys));
            } else {
                rb.type = TypeRegistry::kUnit;
            }
            rb.ownerChoiceId = cid;
            reflectBindings_[cf.varName] = std::move(rb);
            auto iterBlk = checkBlock(*cf.body, TypeRegistry::kUnit);
            unrolled.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(iterBlk)}, cf.body->span});
        }
    }

    if (prevBinding.has_value()) {
        reflectBindings_[cf.varName] = std::move(*prevBinding);
    } else {
        reflectBindings_.erase(cf.varName);
    }
    return std::make_unique<hir::Expr>(hir::Expr{std::move(unrolled), TypeRegistry::kUnit, span});
}

void SemanticAnalyzer::evaluateAllStaticAsserts() {
    for (ModuleId mid = 0; mid < modules_.size(); ++mid) {
        if (!modules_[mid].ast) continue;
        currentModId_ = mid;
        for (const auto &sa : modules_[mid].ast->staticAsserts) {
            if (!sa.condition) continue;
            auto cv = evalConstExpr(*sa.condition, TypeRegistry::kBool);
            if (!cv.has_value()) {
                diags_.error("E2080",
                             "'static_assert' condition must be a compile-time constant 'bool' "
                             "expression",
                             sa.condition->span);
            } else if (cv->kind != ConstKind::Bool) {
                diags_.error("E2080",
                             "'static_assert' condition must evaluate to 'bool'",
                             sa.condition->span);
            } else if (!cv->boolVal) {
                std::string msg = sa.message.empty()
                                      ? "static assertion failed"
                                      : ("static assertion failed: " + sa.message);
                diags_.error("E2080", std::move(msg), sa.span);
            }
        }
    }
}

std::optional<hir::ExprPtr> SemanticAnalyzer::tryCheckBuiltinIntrinsic(
    const std::string &name, Span calleeSpan, const std::vector<const ast::Expr *> &args,
    Span fullSpan, const std::vector<ast::TypeExprPtr> *typeArgs) {
    const auto &tr = program_.types;

    auto evalAllOnErr = [&]() {
        for (const auto *a : args) {
            if (a) (void)checkExpr(*a, std::nullopt);
        }
    };
    auto checkArity = [&](size_t expected) -> bool {
        if (args.size() != expected) {
            diags_.error("E2025",
                         "intrinsic '" + name + "' expects " + std::to_string(expected) +
                             " argument(s), found " + std::to_string(args.size()),
                         fullSpan);
            evalAllOnErr();
            return false;
        }
        return true;
    };
    auto checkNoTypeArgs = [&]() -> bool {
        if (typeArgs != nullptr && !typeArgs->empty()) {
            diags_.error("E2101", "intrinsic '" + name + "' takes no type arguments", calleeSpan);
            evalAllOnErr();
            return false;
        }
        return true;
    };
    auto requireSingleTypeArg = [&]() -> std::optional<TypeId> {
        if (typeArgs == nullptr || typeArgs->size() != 1) {
            diags_.error("E2101",
                         "intrinsic '" + name + "' expects exactly 1 type argument", calleeSpan);
            evalAllOnErr();
            return std::nullopt;
        }
        const TypeId t = resolveType(*(*typeArgs)[0]);
        if (tr.isError(t)) {
            evalAllOnErr();
            return std::nullopt;
        }
        return t;
    };

    // ---- Compile-time Typed Structural Reflection & Type Introspection (Method 2) ----
    if (name == "type_name") {
        if (!checkArity(0)) return makeErrorExpr(fullSpan);
        auto tOpt = requireSingleTypeArg();
        if (!tOpt) return makeErrorExpr(fullSpan);
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::StrConst{tr.format(*tOpt)}, TypeRegistry::kStr, fullSpan});
    }
    if (name == "field_count") {
        if (!checkArity(0)) return makeErrorExpr(fullSpan);
        auto tOpt = requireSingleTypeArg();
        if (!tOpt) return makeErrorExpr(fullSpan);
        const uint64_t cnt = tr.isRecord(*tOpt)
                                 ? static_cast<uint64_t>(tr.getRecord(tr.get(*tOpt).recordId).fields.size())
                                 : 0ULL;
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::IntConst{cnt}, TypeRegistry::kI64, fullSpan});
    }
    if (name == "variant_count") {
        if (!checkArity(0)) return makeErrorExpr(fullSpan);
        auto tOpt = requireSingleTypeArg();
        if (!tOpt) return makeErrorExpr(fullSpan);
        const uint64_t cnt = tr.isChoice(*tOpt)
                                 ? static_cast<uint64_t>(tr.getChoice(tr.get(*tOpt).choiceId).variants.size())
                                 : 0ULL;
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::IntConst{cnt}, TypeRegistry::kI64, fullSpan});
    }
    if (name == "is_int" || name == "is_signed" || name == "is_unsigned" ||
        name == "is_float" || name == "is_bool" || name == "is_ptr" ||
        name == "is_slice" || name == "is_array" || name == "is_record" ||
        name == "is_choice" || name == "is_str" || name == "is_tuple") {
        if (!checkArity(0)) return makeErrorExpr(fullSpan);
        auto tOpt = requireSingleTypeArg();
        if (!tOpt) return makeErrorExpr(fullSpan);
        const TypeId t = *tOpt;
        bool val = false;
        if (name == "is_int") val = tr.isConcreteInt(t);
        else if (name == "is_signed") val = tr.isSignedInt(t);
        else if (name == "is_unsigned") val = tr.isUnsignedInt(t);
        else if (name == "is_float") val = tr.isConcreteFloat(t);
        else if (name == "is_bool") val = tr.isBool(t);
        else if (name == "is_ptr") val = tr.isPointer(t);
        else if (name == "is_slice") val = tr.isSlice(t);
        else if (name == "is_array") val = tr.isArray(t);
        else if (name == "is_record") val = tr.isRecord(t);
        else if (name == "is_choice") val = tr.isChoice(t);
        else if (name == "is_str") val = tr.isStr(t);
        else if (name == "is_tuple") val = tr.isTuple(t);
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::BoolConst{val}, TypeRegistry::kBool, fullSpan});
    }
    if (name == "has_field") {
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        auto tOpt = requireSingleTypeArg();
        if (!tOpt) return makeErrorExpr(fullSpan);
        auto nameCv = evalConstExpr(*args[0], TypeRegistry::kStr);
        if (!nameCv.has_value() || nameCv->kind != ConstKind::Str) {
            diags_.error("E2082", "'has_field[T](name)' requires a compile-time string argument",
                         args[0]->span);
            return makeErrorExpr(fullSpan);
        }
        bool found = false;
        if (tr.isRecord(*tOpt)) {
            const auto &rec = tr.getRecord(tr.get(*tOpt).recordId);
            for (const auto &f : rec.fields) {
                if (f.name == nameCv->strVal) {
                    found = true;
                    break;
                }
            }
        }
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::BoolConst{found}, TypeRegistry::kBool, fullSpan});
    }
    if (name == "has_method") {
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        auto tOpt = requireSingleTypeArg();
        if (!tOpt) return makeErrorExpr(fullSpan);
        auto nameCv = evalConstExpr(*args[0], TypeRegistry::kStr);
        if (!nameCv.has_value() || nameCv->kind != ConstKind::Str) {
            diags_.error("E2082", "'has_method[T](name)' requires a compile-time string argument",
                         args[0]->span);
            return makeErrorExpr(fullSpan);
        }
        bool found = false;
        if (auto tIt = typeMethods_.find(*tOpt); tIt != typeMethods_.end()) {
            found = (tIt->second.count(nameCv->strVal) > 0);
        }
        if (!found) {
            if (auto gIt = typeGenericMethods_.find(*tOpt); gIt != typeGenericMethods_.end()) {
                found = (gIt->second.count(nameCv->strVal) > 0);
            }
        }
        if (!found) {
            ensureAllGenericTraitImplsFor(*tOpt);
            if (auto tiIt = typeImplementedTraits_.find(*tOpt);
                tiIt != typeImplementedTraits_.end()) {
                for (TraitId tid : tiIt->second) {
                    auto implIt = traitImpls_.find(makeTraitImplKey(*tOpt, tid));
                    if (implIt != traitImpls_.end() &&
                        implIt->second.methods.count(nameCv->strVal) > 0) {
                        found = true;
                        break;
                    }
                }
            }
        }
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::BoolConst{found}, TypeRegistry::kBool, fullSpan});
    }

    // ---- Zero-Cost Error Return Trace Intrinsics (backed by 16-slot thread-local ring buffer) ----
    if (name == "__stag_err_trace_depth") {
        if (!checkNoTypeArgs() || !checkArity(0)) return makeErrorExpr(fullSpan);
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::ErrorTraceDepth, TypeRegistry::kI64, {}},
            TypeRegistry::kI64, fullSpan});
    }
    if (name == "__stag_err_trace_clear") {
        if (!checkNoTypeArgs() || !checkArity(0)) return makeErrorExpr(fullSpan);
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::ErrorTraceClear, TypeRegistry::kUnit, {}},
            TypeRegistry::kUnit, fullSpan});
    }
    if (name == "__stag_err_trace_file" || name == "__stag_err_trace_line" ||
        name == "__stag_err_trace_func") {
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto idx = checkExpr(*args[0], TypeRegistry::kI64);
        if (!tr.isError(idx->type) && !tr.isConcreteInt(idx->type)) {
            diags_.error("E2026", "'" + name + "' requires an integer frame index", idx->span);
            return makeErrorExpr(fullSpan);
        }
        idx = coerceExpr(std::move(idx), TypeRegistry::kI64);
        std::vector<hir::ExprPtr> hargs;
        hargs.push_back(std::move(idx));
        const hir::IntrinsicKind k = (name == "__stag_err_trace_file")
                                         ? hir::IntrinsicKind::ErrorTraceFile
                                         : (name == "__stag_err_trace_line"
                                                ? hir::IntrinsicKind::ErrorTraceLine
                                                : hir::IntrinsicKind::ErrorTraceFunc);
        const TypeId retTy =
            (k == hir::IntrinsicKind::ErrorTraceLine) ? TypeRegistry::kI64 : TypeRegistry::kStr;
        return std::make_unique<hir::Expr>(
            hir::Expr{hir::IntrinsicExpr{k, retTy, std::move(hargs)}, retTy, fullSpan});
    }
    auto isAtomicScalar = [&](TypeId t) -> bool {
        return tr.isConcreteInt(t) || tr.isBool(t) || tr.isPointer(t);
    };
    auto evalConstInt = [&](const ast::Expr &e, Span sp, const char *desc) -> std::optional<int64_t> {
        auto cv = evalConstExpr(e, TypeRegistry::kI64);
        if (!cv.has_value() || cv->kind != ConstKind::Int) {
            diags_.error("E7005",
                         std::string("'") + name + "' " + desc +
                             " must be a compile-time integer constant",
                         sp);
            return std::nullopt;
        }
        return static_cast<int64_t>(cv->intBits);
    };
    auto wrapNever = [&](std::vector<hir::ExprPtr> &hArgs) -> hir::ExprPtr {
        hir::BlockExpr blk;
        for (auto &a : hArgs) {
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(a)}, fullSpan});
        }
        return std::make_unique<hir::Expr>(hir::Expr{std::move(blk), TypeRegistry::kNever, fullSpan});
    };

    if (name == "trap") {
        if (!checkArity(0)) return makeErrorExpr(fullSpan);
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::Trap, TypeRegistry::kUnit, {}},
            TypeRegistry::kNever,
            fullSpan,
        });
    }

    if (name == "ptr_offset") {
        if (!checkArity(2)) return makeErrorExpr(fullSpan);
        auto ptrExpr = checkExpr(*args[0], std::nullopt);
        auto offExpr = checkExpr(*args[1], TypeRegistry::kI64);
        if (tr.isError(ptrExpr->type) || tr.isError(offExpr->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(ptrExpr->type) || tr.isNever(offExpr->type)) {
            hir::BlockExpr blk;
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(ptrExpr)}, fullSpan});
            blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(offExpr)}, fullSpan});
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, fullSpan});
        }
        if (!tr.isPointer(ptrExpr->type)) {
            diags_.error("E2026",
                         "argument 1 of 'ptr_offset' must be a pointer '*T' or '*mut T', found '" +
                             tr.format(ptrExpr->type) + "'",
                         ptrExpr->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(ptrExpr->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, "pointer arithmetic")) {
            return makeErrorExpr(fullSpan);
        }
        if (offExpr->type != TypeRegistry::kI64 && offExpr->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 2 of 'ptr_offset' must have type 'i64' or 'u64', found '" +
                             tr.format(offExpr->type) + "'",
                         offExpr->span);
            return makeErrorExpr(fullSpan);
        }
        if (offExpr->type == TypeRegistry::kU64) {
            const Span os = offExpr->span;
            offExpr = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(offExpr), TypeRegistry::kI64},
                          TypeRegistry::kI64, os});
        }
        const TypeId ptrResTy = ptrExpr->type;
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::PtrOffsetExpr{std::move(ptrExpr), std::move(offExpr), elemTy},
            ptrResTy,
            fullSpan,
        });
    }

    if (name == "slice_from_raw") {
        if (!checkArity(2)) return makeErrorExpr(fullSpan);
        auto ptrArg = checkExpr(*args[0], std::nullopt);
        auto lenArg = checkExpr(*args[1], TypeRegistry::kI64);
        if (tr.isError(ptrArg->type) || tr.isError(lenArg->type)) return makeErrorExpr(fullSpan);
        if (!tr.isPointer(ptrArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'slice_from_raw' must be a pointer '*T' or '*mut T', "
                         "found '" +
                             tr.format(ptrArg->type) + "'",
                         ptrArg->span);
            return makeErrorExpr(fullSpan);
        }
        const auto pi = tr.get(ptrArg->type).ptrInfo;
        if (!checkNotOpaqueByValue(pi.pointee, calleeSpan, "slice_from_raw")) {
            return makeErrorExpr(fullSpan);
        }
        if (lenArg->type != TypeRegistry::kI64 && lenArg->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 2 of 'slice_from_raw' must have type 'i64' or 'u64', found '" +
                             tr.format(lenArg->type) + "'",
                         lenArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (lenArg->type == TypeRegistry::kU64) {
            const Span ls = lenArg->span;
            lenArg = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(lenArg), TypeRegistry::kI64},
                          TypeRegistry::kI64, ls});
        }
        const TypeId sliceTy = program_.types.getSlice(pi.pointee, pi.isMutable);
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(ptrArg));
        hArgs.push_back(std::move(lenArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SliceFromRaw, pi.pointee, std::move(hArgs)},
            sliceTy,
            fullSpan,
        });
    }

    if (name == "str_from_raw") {
        if (!checkArity(2)) return makeErrorExpr(fullSpan);
        const TypeId u8PtrTy = program_.types.getPointer(TypeRegistry::kU8, false);
        auto ptrArg = checkExpr(*args[0], u8PtrTy);
        auto lenArg = checkExpr(*args[1], TypeRegistry::kI64);
        if (tr.isError(ptrArg->type) || tr.isError(lenArg->type)) return makeErrorExpr(fullSpan);
        if (!canImplicitlyCoerce(ptrArg->type, u8PtrTy)) {
            diags_.error("E2026",
                         "argument 1 of 'str_from_raw' must be '*u8' or '*mut u8', found '" +
                             tr.format(ptrArg->type) + "'",
                         ptrArg->span, {}, mismatchHelp(u8PtrTy, ptrArg->type));
            return makeErrorExpr(fullSpan);
        }
        ptrArg = coerceExpr(std::move(ptrArg), u8PtrTy);
        if (lenArg->type != TypeRegistry::kI64 && lenArg->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 2 of 'str_from_raw' must have type 'i64' or 'u64', found '" +
                             tr.format(lenArg->type) + "'",
                         lenArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (lenArg->type == TypeRegistry::kU64) {
            const Span ls = lenArg->span;
            lenArg = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(lenArg), TypeRegistry::kI64},
                          TypeRegistry::kI64, ls});
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(ptrArg));
        hArgs.push_back(std::move(lenArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::StrFromRaw, TypeRegistry::kU8, std::move(hArgs)},
            TypeRegistry::kStr,
            fullSpan,
        });
    }

    if (name == "ptr_read") {
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        auto srcArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(srcArg->type)) return makeErrorExpr(fullSpan);
        if (!tr.isPointer(srcArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'ptr_read' must be a pointer '*T' or '*mut T', found '" +
                             tr.format(srcArg->type) + "'",
                         srcArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(srcArg->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, "ptr_read")) {
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(srcArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::PtrRead, elemTy, std::move(hArgs)},
            elemTy,
            fullSpan,
        });
    }

    if (name == "ptr_write") {
        if (!checkArity(2)) return makeErrorExpr(fullSpan);
        auto dstArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(dstArg->type)) {
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isPointer(dstArg->type) || !tr.get(dstArg->type).ptrInfo.isMutable) {
            diags_.error("E2026",
                         "argument 1 of 'ptr_write' must be a mutable pointer '*mut T', found '" +
                             tr.format(dstArg->type) + "'",
                         dstArg->span);
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(dstArg->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, "ptr_write")) {
            (void)checkExpr(*args[1], elemTy);
            return makeErrorExpr(fullSpan);
        }
        auto valArg = checkExpr(*args[1], elemTy);
        if (tr.isError(valArg->type)) return makeErrorExpr(fullSpan);
        if (!tr.isNever(valArg->type) && !canImplicitlyCoerce(valArg->type, elemTy)) {
            diags_.error("E2026",
                         "argument 2 of 'ptr_write': expected '" + tr.format(elemTy) +
                             "', found '" + tr.format(valArg->type) + "'",
                         valArg->span, {}, mismatchHelp(elemTy, valArg->type));
            return makeErrorExpr(fullSpan);
        }
        valArg = coerceExpr(std::move(valArg), elemTy);
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(dstArg));
        hArgs.push_back(std::move(valArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::PtrWrite, elemTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "drop_in_place") {
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        auto ptrArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(ptrArg->type)) return makeErrorExpr(fullSpan);
        if (!tr.isPointer(ptrArg->type) || !tr.get(ptrArg->type).ptrInfo.isMutable) {
            diags_.error("E2026",
                         "argument 1 of 'drop_in_place' must be a mutable pointer '*mut T', found '" +
                             tr.format(ptrArg->type) + "'",
                         ptrArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(ptrArg->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, "drop_in_place")) {
            return makeErrorExpr(fullSpan);
        }
        (void)typeNeedsDrop(elemTy);
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(ptrArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::DropInPlace, elemTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "forget") {
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        auto valArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(valArg->type)) return makeErrorExpr(fullSpan);
        const TypeId valTy = valArg->type;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(valArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::Forget, valTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "mem_copy" || name == "mem_move") {
        if (!checkArity(3)) return makeErrorExpr(fullSpan);
        auto dstArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(dstArg->type)) {
            (void)checkExpr(*args[1], std::nullopt);
            (void)checkExpr(*args[2], TypeRegistry::kI64);
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isPointer(dstArg->type) || !tr.get(dstArg->type).ptrInfo.isMutable) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a mutable pointer '*mut T', found '" +
                             tr.format(dstArg->type) + "'",
                         dstArg->span);
            (void)checkExpr(*args[1], std::nullopt);
            (void)checkExpr(*args[2], TypeRegistry::kI64);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(dstArg->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, name.c_str())) {
            (void)checkExpr(*args[1], std::nullopt);
            (void)checkExpr(*args[2], TypeRegistry::kI64);
            return makeErrorExpr(fullSpan);
        }
        const TypeId srcPtrTy = program_.types.getPointer(elemTy, false);
        auto srcArg = checkExpr(*args[1], srcPtrTy);
        auto cntArg = checkExpr(*args[2], TypeRegistry::kI64);
        if (tr.isError(srcArg->type) || tr.isError(cntArg->type)) return makeErrorExpr(fullSpan);
        if (!canImplicitlyCoerce(srcArg->type, srcPtrTy)) {
            diags_.error("E2026",
                         "argument 2 of '" + name + "': expected '" + tr.format(srcPtrTy) +
                             "', found '" + tr.format(srcArg->type) + "'",
                         srcArg->span, {}, mismatchHelp(srcPtrTy, srcArg->type));
            return makeErrorExpr(fullSpan);
        }
        srcArg = coerceExpr(std::move(srcArg), srcPtrTy);
        if (cntArg->type != TypeRegistry::kI64 && cntArg->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 3 of '" + name + "' must have type 'i64' or 'u64', found '" +
                             tr.format(cntArg->type) + "'",
                         cntArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (cntArg->type == TypeRegistry::kU64) {
            const Span cs = cntArg->span;
            cntArg = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(cntArg), TypeRegistry::kI64},
                          TypeRegistry::kI64, cs});
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(dstArg));
        hArgs.push_back(std::move(srcArg));
        hArgs.push_back(std::move(cntArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{
                (name == "mem_copy") ? hir::IntrinsicKind::MemCopy : hir::IntrinsicKind::MemMove,
                elemTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "mem_set") {
        if (!checkArity(3)) return makeErrorExpr(fullSpan);
        const TypeId u8MutPtrTy = program_.types.getPointer(TypeRegistry::kU8, true);
        auto dstArg = checkExpr(*args[0], u8MutPtrTy);
        auto valArg = checkExpr(*args[1], TypeRegistry::kU8);
        auto cntArg = checkExpr(*args[2], TypeRegistry::kI64);
        if (tr.isError(dstArg->type) || tr.isError(valArg->type) || tr.isError(cntArg->type)) {
            return makeErrorExpr(fullSpan);
        }
        if (dstArg->type != u8MutPtrTy) {
            diags_.error("E2026",
                         "argument 1 of 'mem_set' must be '*mut u8', found '" +
                             tr.format(dstArg->type) + "'",
                         dstArg->span, {}, mismatchHelp(u8MutPtrTy, dstArg->type));
            return makeErrorExpr(fullSpan);
        }
        if (valArg->type != TypeRegistry::kU8) {
            diags_.error("E2026",
                         "argument 2 of 'mem_set' must be 'u8', found '" + tr.format(valArg->type) +
                             "'",
                         valArg->span, {}, mismatchHelp(TypeRegistry::kU8, valArg->type));
            return makeErrorExpr(fullSpan);
        }
        if (cntArg->type != TypeRegistry::kI64 && cntArg->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 3 of 'mem_set' must be 'i64' or 'u64', found '" +
                             tr.format(cntArg->type) + "'",
                         cntArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (cntArg->type == TypeRegistry::kU64) {
            const Span cs = cntArg->span;
            cntArg = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(cntArg), TypeRegistry::kI64},
                          TypeRegistry::kI64, cs});
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(dstArg));
        hArgs.push_back(std::move(valArg));
        hArgs.push_back(std::move(cntArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::MemSet, TypeRegistry::kU8, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    // Native pure hardware math intrinsics (lowered directly to LLVM llvm.* intrinsics)
    auto checkFloatMath = [&](hir::IntrinsicKind kind, TypeId expectedTy,
                              size_t arity) -> hir::ExprPtr {
        if (!checkArity(arity)) return makeErrorExpr(fullSpan);
        std::vector<hir::ExprPtr> hArgs;
        hArgs.reserve(arity);
        bool sawNever = false;
        for (size_t i = 0; i < arity; ++i) {
            auto a = checkExpr(*args[i], expectedTy);
            if (tr.isError(a->type)) return makeErrorExpr(fullSpan);
            if (tr.isNever(a->type)) {
                sawNever = true;
            } else if (a->type != expectedTy) {
                diags_.error("E2026",
                             "argument " + std::to_string(i + 1) + " of '" + name + "' must be '" +
                                 tr.format(expectedTy) + "', found '" + tr.format(a->type) + "'",
                             a->span, {}, mismatchHelp(expectedTy, a->type));
                return makeErrorExpr(fullSpan);
            }
            hArgs.push_back(std::move(a));
        }
        if (sawNever) {
            hir::BlockExpr blk;
            for (auto &a : hArgs) {
                blk.stmts.push_back(hir::Stmt{hir::ExprStmt{std::move(a)}, fullSpan});
            }
            return std::make_unique<hir::Expr>(
                hir::Expr{std::move(blk), TypeRegistry::kNever, fullSpan});
        }
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, expectedTy, std::move(hArgs)},
            expectedTy,
            fullSpan,
        });
    };

    if (name == "__stag_sqrt_f64") return checkFloatMath(hir::IntrinsicKind::MathSqrt, TypeRegistry::kF64, 1);
    if (name == "__stag_sqrt_f32") return checkFloatMath(hir::IntrinsicKind::MathSqrt, TypeRegistry::kF32, 1);
    if (name == "__stag_fabs_f64") return checkFloatMath(hir::IntrinsicKind::MathAbs, TypeRegistry::kF64, 1);
    if (name == "__stag_fabs_f32") return checkFloatMath(hir::IntrinsicKind::MathAbs, TypeRegistry::kF32, 1);
    if (name == "__stag_floor_f64") return checkFloatMath(hir::IntrinsicKind::MathFloor, TypeRegistry::kF64, 1);
    if (name == "__stag_floor_f32") return checkFloatMath(hir::IntrinsicKind::MathFloor, TypeRegistry::kF32, 1);
    if (name == "__stag_ceil_f64") return checkFloatMath(hir::IntrinsicKind::MathCeil, TypeRegistry::kF64, 1);
    if (name == "__stag_ceil_f32") return checkFloatMath(hir::IntrinsicKind::MathCeil, TypeRegistry::kF32, 1);
    if (name == "__stag_round_f64") return checkFloatMath(hir::IntrinsicKind::MathRound, TypeRegistry::kF64, 1);
    if (name == "__stag_round_f32") return checkFloatMath(hir::IntrinsicKind::MathRound, TypeRegistry::kF32, 1);
    if (name == "__stag_trunc_f64") return checkFloatMath(hir::IntrinsicKind::MathTrunc, TypeRegistry::kF64, 1);
    if (name == "__stag_trunc_f32") return checkFloatMath(hir::IntrinsicKind::MathTrunc, TypeRegistry::kF32, 1);
    if (name == "__stag_fma_f64") return checkFloatMath(hir::IntrinsicKind::MathFma, TypeRegistry::kF64, 3);
    if (name == "__stag_fma_f32") return checkFloatMath(hir::IntrinsicKind::MathFma, TypeRegistry::kF32, 3);
    if (name == "__stag_minnum_f64") return checkFloatMath(hir::IntrinsicKind::MathMin, TypeRegistry::kF64, 2);
    if (name == "__stag_minnum_f32") return checkFloatMath(hir::IntrinsicKind::MathMin, TypeRegistry::kF32, 2);
    if (name == "__stag_maxnum_f64") return checkFloatMath(hir::IntrinsicKind::MathMax, TypeRegistry::kF64, 2);
    if (name == "__stag_maxnum_f32") return checkFloatMath(hir::IntrinsicKind::MathMax, TypeRegistry::kF32, 2);
    if (name == "__stag_sin_f64") return checkFloatMath(hir::IntrinsicKind::MathSin, TypeRegistry::kF64, 1);
    if (name == "__stag_cos_f64") return checkFloatMath(hir::IntrinsicKind::MathCos, TypeRegistry::kF64, 1);
    if (name == "__stag_exp_f64") return checkFloatMath(hir::IntrinsicKind::MathExp, TypeRegistry::kF64, 1);
    if (name == "__stag_log_f64") return checkFloatMath(hir::IntrinsicKind::MathLog, TypeRegistry::kF64, 1);
    if (name == "__stag_log10_f64") return checkFloatMath(hir::IntrinsicKind::MathLog10, TypeRegistry::kF64, 1);
    if (name == "__stag_pow_f64") return checkFloatMath(hir::IntrinsicKind::MathPow, TypeRegistry::kF64, 2);

    // =========================================================================
    // Low-level opt-in hardware & systems intrinsics (--unsafe)
    // =========================================================================

    // 1. Raw unaligned / volatile / non-temporal memory access
    if (name == "ptr_read_unaligned" || name == "ptr_read_volatile" ||
        name == "ptr_read_nontemporal") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(pArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            return wrapNever(hArgs);
        }
        if (!tr.isPointer(pArg->type)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a pointer '*T' or '*mut T', found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(pArg->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, name.c_str())) {
            return makeErrorExpr(fullSpan);
        }
        const hir::IntrinsicKind kind =
            (name == "ptr_read_unaligned") ? hir::IntrinsicKind::PtrReadUnaligned
            : (name == "ptr_read_volatile") ? hir::IntrinsicKind::PtrReadVolatile
                                            : hir::IntrinsicKind::PtrReadNonTemporal;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, elemTy, std::move(hArgs)},
            elemTy,
            fullSpan,
        });
    }

    if (name == "ptr_write_unaligned" || name == "ptr_write_volatile" ||
        name == "ptr_write_nontemporal") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) {
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isPointer(pArg->type) || !tr.get(pArg->type).ptrInfo.isMutable) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a mutable pointer '*mut T', found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(pArg->type).ptrInfo.pointee;
        if (!checkNotOpaqueByValue(elemTy, calleeSpan, name.c_str())) {
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        auto vArg = checkExpr(*args[1], elemTy);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (vArg->type != elemTy) {
            if (canImplicitlyCoerce(vArg->type, elemTy)) {
                vArg = coerceExpr(std::move(vArg), elemTy);
            } else {
                diags_.error("E2026",
                             "argument 2 of '" + name + "': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(vArg->type) + "'",
                             vArg->span, {}, mismatchHelp(elemTy, vArg->type));
                return makeErrorExpr(fullSpan);
            }
        }
        const hir::IntrinsicKind kind =
            (name == "ptr_write_unaligned") ? hir::IntrinsicKind::PtrWriteUnaligned
            : (name == "ptr_write_volatile") ? hir::IntrinsicKind::PtrWriteVolatile
                                             : hir::IntrinsicKind::PtrWriteNonTemporal;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, elemTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "mem_zero_secure") {
        if (!requireLowLevel(calleeSpan, "mem_zero_secure")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        const TypeId u8MutPtrTy = program_.types.getPointer(TypeRegistry::kU8, true);
        auto dstArg = checkExpr(*args[0], u8MutPtrTy);
        auto cntArg = checkExpr(*args[1], TypeRegistry::kI64);
        if (tr.isError(dstArg->type) || tr.isError(cntArg->type)) return makeErrorExpr(fullSpan);
        if (dstArg->type != u8MutPtrTy) {
            diags_.error("E2026",
                         "argument 1 of 'mem_zero_secure' must be '*mut u8', found '" +
                             tr.format(dstArg->type) + "'",
                         dstArg->span, {}, mismatchHelp(u8MutPtrTy, dstArg->type));
            return makeErrorExpr(fullSpan);
        }
        if (cntArg->type != TypeRegistry::kI64 && cntArg->type != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 2 of 'mem_zero_secure' must be 'i64' or 'u64', found '" +
                             tr.format(cntArg->type) + "'",
                         cntArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (cntArg->type == TypeRegistry::kU64) {
            const Span cs = cntArg->span;
            cntArg = std::make_unique<hir::Expr>(
                hir::Expr{hir::CastExpr{std::move(cntArg), TypeRegistry::kI64}, TypeRegistry::kI64,
                          cs});
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(dstArg));
        hArgs.push_back(std::move(cntArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::MemZeroSecure, TypeRegistry::kU8,
                               std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    // 2. Hardware hints, optimizer assertions, and barriers
    if (name == "prefetch_read" || name == "prefetch_write") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        auto locOpt = evalConstInt(*args[1], args[1]->span, "locality");
        if (tr.isError(pArg->type) || !locOpt.has_value()) return makeErrorExpr(fullSpan);
        if (!tr.isPointer(pArg->type)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a pointer '*T' or '*mut T', found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (*locOpt < 0 || *locOpt > 3) {
            diags_.error("E7005",
                         "'" + name + "' locality must be an integer constant in [0, 3], found " +
                             std::to_string(*locOpt),
                         args[1]->span);
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        const hir::IntrinsicKind kind = (name == "prefetch_read") ? hir::IntrinsicKind::PrefetchRead
                                                                  : hir::IntrinsicKind::PrefetchWrite;
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, TypeRegistry::kUnit, std::move(hArgs), {*locOpt}},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "assume") {
        if (!requireLowLevel(calleeSpan, "assume")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto cArg = checkExpr(*args[0], TypeRegistry::kBool);
        if (tr.isError(cArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(cArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(cArg));
            return wrapNever(hArgs);
        }
        if (!tr.isBool(cArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'assume' must have type 'bool', found '" +
                             tr.format(cArg->type) + "'",
                         cArg->span);
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(cArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::Assume, TypeRegistry::kBool, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "assume_aligned") {
        if (!requireLowLevel(calleeSpan, "assume_aligned")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        auto alignOpt = evalConstInt(*args[1], args[1]->span, "alignment");
        if (tr.isError(pArg->type) || !alignOpt.has_value()) return makeErrorExpr(fullSpan);
        if (!tr.isPointer(pArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'assume_aligned' must be a pointer '*T' or '*mut T', "
                         "found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            return makeErrorExpr(fullSpan);
        }
        const int64_t al = *alignOpt;
        const bool isPow2 = (al >= 1 && al <= 4096 && (al & (al - 1)) == 0);
        if (!isPow2) {
            diags_.error("E7005",
                         "'assume_aligned' alignment must be a power of two in [1, 4096], found " +
                             std::to_string(al),
                         args[1]->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId retTy = pArg->type;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::AssumeAligned, retTy, std::move(hArgs), {al}},
            retTy,
            fullSpan,
        });
    }

    if (name == "assume_range") {
        if (!requireLowLevel(calleeSpan, "assume_range")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(3)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        auto loOpt = evalConstInt(*args[1], args[1]->span, "lower bound");
        auto hiOpt = evalConstInt(*args[2], args[2]->span, "upper bound");
        if (tr.isError(vArg->type) || !loOpt.has_value() || !hiOpt.has_value()) {
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isConcreteInt(vArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'assume_range' must be a concrete integer, found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (*loOpt > *hiOpt) {
            diags_.error("E7005", "'assume_range' lower bound exceeds upper bound", fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vTy = vArg->type;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::AssumeRange, vTy, std::move(hArgs),
                               {*loOpt, *hiOpt}},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "unreachable_unchecked") {
        if (!requireLowLevel(calleeSpan, "unreachable_unchecked")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(0)) return makeErrorExpr(fullSpan);
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::UnreachableUnchecked, TypeRegistry::kUnit, {}},
            TypeRegistry::kNever,
            fullSpan,
        });
    }

    if (name == "likely" || name == "unlikely") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto cArg = checkExpr(*args[0], TypeRegistry::kBool);
        if (tr.isError(cArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(cArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(cArg));
            return wrapNever(hArgs);
        }
        if (!tr.isBool(cArg->type)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must have type 'bool', found '" +
                             tr.format(cArg->type) + "'",
                         cArg->span);
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(cArg));
        const hir::IntrinsicKind kind =
            (name == "likely") ? hir::IntrinsicKind::ExpectLikely : hir::IntrinsicKind::ExpectUnlikely;
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, TypeRegistry::kBool, std::move(hArgs)},
            TypeRegistry::kBool,
            fullSpan,
        });
    }

    if (name == "cpu_pause" || name == "compiler_fence" || name == "memory_fence") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(0)) return makeErrorExpr(fullSpan);
        const hir::IntrinsicKind kind = (name == "cpu_pause") ? hir::IntrinsicKind::CpuPause
                                        : (name == "compiler_fence")
                                            ? hir::IntrinsicKind::CompilerFence
                                            : hir::IntrinsicKind::MemoryFence;
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, TypeRegistry::kUnit, {}},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "black_box") {
        if (!requireLowLevel(calleeSpan, "black_box")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        const TypeId vTy = vArg->type;
        if (!checkNotOpaqueByValue(vTy, vArg->span, "black_box")) return makeErrorExpr(fullSpan);
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::BlackBox, vTy, std::move(hArgs)},
            vTy,
            fullSpan,
        });
    }

    if (name == "select_branchless" || name == "ct_select") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(3)) return makeErrorExpr(fullSpan);
        auto condArg = checkExpr(*args[0], TypeRegistry::kBool);
        auto tArg = checkExpr(*args[1], std::nullopt);
        std::optional<TypeId> fExp;
        if (!tr.isError(tArg->type) && !tr.isNever(tArg->type)) fExp = tArg->type;
        auto fArg = checkExpr(*args[2], fExp);
        if (tr.isError(condArg->type) || tr.isError(tArg->type) || tr.isError(fArg->type)) {
            return makeErrorExpr(fullSpan);
        }
        if (tr.isNever(condArg->type) || tr.isNever(tArg->type) || tr.isNever(fArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(condArg));
            hArgs.push_back(std::move(tArg));
            hArgs.push_back(std::move(fArg));
            return wrapNever(hArgs);
        }
        if (!tr.isBool(condArg->type)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must have type 'bool', found '" +
                             tr.format(condArg->type) + "'",
                         condArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId valTy = tArg->type;
        if (fArg->type != valTy) {
            if (canImplicitlyCoerce(fArg->type, valTy)) {
                fArg = coerceExpr(std::move(fArg), valTy);
            } else {
                diags_.error("E2026",
                             "arguments 2 and 3 of '" + name + "' must have the same type: '" +
                                 tr.format(valTy) + "' vs '" + tr.format(fArg->type) + "'",
                             fArg->span);
                return makeErrorExpr(fullSpan);
            }
        }
        if (name == "ct_select") {
            if (!tr.isConcreteInt(valTy) && !tr.isBool(valTy) && !tr.isPointer(valTy)) {
                diags_.error("E7005",
                             "'ct_select' requires an integer, 'bool', or pointer value type, "
                             "found '" +
                                 tr.format(valTy) + "'",
                             tArg->span);
                return makeErrorExpr(fullSpan);
            }
        } else {
            if (!tr.isNumeric(valTy) && !tr.isBool(valTy) && !tr.isPointer(valTy) &&
                !tr.isVector(valTy)) {
                diags_.error("E7005",
                             "'select_branchless' requires a numeric, 'bool', pointer, or vector "
                             "type, found '" +
                                 tr.format(valTy) + "'",
                             tArg->span);
                return makeErrorExpr(fullSpan);
            }
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(condArg));
        hArgs.push_back(std::move(tArg));
        hArgs.push_back(std::move(fArg));
        const hir::IntrinsicKind kind = (name == "select_branchless")
                                            ? hir::IntrinsicKind::SelectBranchless
                                            : hir::IntrinsicKind::CtSelect;
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, valTy, std::move(hArgs)},
            valTy,
            fullSpan,
        });
    }

    // 3. Bit-manipulation & zero-cost bit reinterpretation
    if (name == "bit_clz" || name == "bit_ctz" || name == "bit_popcnt" || name == "bit_bswap" ||
        name == "bit_reverse") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        const TypeId vTy = vArg->type;
        const bool isIntVec = tr.isVector(vTy) && tr.isConcreteInt(tr.get(vTy).vecInfo.element);
        if (!tr.isConcreteInt(vTy) && !isIntVec) {
            diags_.error("E2026",
                         "argument 1 of '" + name +
                             "' must be a fixed-width integer or integer vector, found '" +
                             tr.format(vTy) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId scalarEl = tr.isVector(vTy) ? tr.get(vTy).vecInfo.element : vTy;
        if (name == "bit_bswap" && tr.bitWidth(scalarEl) < 16) {
            diags_.error("E7005",
                         "'bit_bswap' requires an integer width of at least 16 bits, found '" +
                             tr.format(vTy) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const hir::IntrinsicKind kind = (name == "bit_clz")       ? hir::IntrinsicKind::BitClz
                                        : (name == "bit_ctz")     ? hir::IntrinsicKind::BitCtz
                                        : (name == "bit_popcnt")  ? hir::IntrinsicKind::BitPopcnt
                                        : (name == "bit_bswap")   ? hir::IntrinsicKind::BitBswap
                                                                  : hir::IntrinsicKind::BitReverse;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vTy, std::move(hArgs)},
            vTy,
            fullSpan,
        });
    }

    if (name == "bit_rotl" || name == "bit_rotr") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        auto sArg = checkExpr(*args[1], TypeRegistry::kU32);
        if (tr.isError(vArg->type) || tr.isError(sArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type) || tr.isNever(sArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            hArgs.push_back(std::move(sArg));
            return wrapNever(hArgs);
        }
        const TypeId vTy = vArg->type;
        if (!tr.isConcreteInt(vTy)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a fixed-width integer, found '" +
                             tr.format(vTy) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isConcreteInt(sArg->type)) {
            diags_.error("E2026",
                         "argument 2 of '" + name + "' must be an integer shift amount, found '" +
                             tr.format(sArg->type) + "'",
                         sArg->span);
            return makeErrorExpr(fullSpan);
        }
        const hir::IntrinsicKind kind =
            (name == "bit_rotl") ? hir::IntrinsicKind::BitRotl : hir::IntrinsicKind::BitRotr;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        hArgs.push_back(std::move(sArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vTy, std::move(hArgs)},
            vTy,
            fullSpan,
        });
    }

    if (name == "bit_pdep" || name == "bit_pext") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        std::optional<TypeId> mExp;
        if (vArg->type == TypeRegistry::kU32 || vArg->type == TypeRegistry::kU64) mExp = vArg->type;
        auto mArg = checkExpr(*args[1], mExp);
        if (tr.isError(vArg->type) || tr.isError(mArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type) || tr.isNever(mArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            hArgs.push_back(std::move(mArg));
            return wrapNever(hArgs);
        }
        const TypeId vTy = vArg->type;
        if (vTy != TypeRegistry::kU32 && vTy != TypeRegistry::kU64) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must have type 'u32' or 'u64', found '" +
                             tr.format(vTy) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (mArg->type != vTy) {
            diags_.error("E2026",
                         "argument 2 of '" + name + "' must match argument 1 type '" +
                             tr.format(vTy) + "', found '" + tr.format(mArg->type) + "'",
                         mArg->span);
            return makeErrorExpr(fullSpan);
        }
        const hir::IntrinsicKind kind =
            (name == "bit_pdep") ? hir::IntrinsicKind::BitPdep : hir::IntrinsicKind::BitPext;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        hArgs.push_back(std::move(mArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vTy, std::move(hArgs)},
            vTy,
            fullSpan,
        });
    }

    if (name == "bit_cast") {
        if (!requireLowLevel(calleeSpan, "bit_cast")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        auto dstOpt = requireSingleTypeArg();
        if (!dstOpt.has_value()) return makeErrorExpr(fullSpan);
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        const TypeId dstTy = *dstOpt;
        auto srcArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(srcArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(srcArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(srcArg));
            return wrapNever(hArgs);
        }
        const TypeId srcTy = srcArg->type;
        if (!checkNotOpaqueByValue(srcTy, srcArg->span, "bit_cast source") ||
            !checkNotOpaqueByValue(dstTy, calleeSpan, "bit_cast target")) {
            return makeErrorExpr(fullSpan);
        }
        if (tr.isZone(srcTy) || tr.isZone(dstTy) || tr.isNever(dstTy)) {
            diags_.error("E7005", "cannot 'bit_cast' to or from 'zone' or 'never'", fullSpan);
            return makeErrorExpr(fullSpan);
        }
        if (typeNeedsDrop(srcTy) || typeNeedsDrop(dstTy)) {
            diags_.error("E7005", "cannot 'bit_cast' types that implement 'Drop'", fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const uint64_t srcSize =
            computeTypeLayout(program_.types, srcTy, *dataLayout_, layoutCtx_).size;
        const uint64_t dstSize =
            computeTypeLayout(program_.types, dstTy, *dataLayout_, layoutCtx_).size;
        if (srcSize != dstSize) {
            diags_.error("E7005",
                         "'bit_cast' size mismatch: '" + tr.format(srcTy) + "' is " +
                             std::to_string(srcSize) + " bytes, but '" + tr.format(dstTy) +
                             "' is " + std::to_string(dstSize) + " bytes",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(srcArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::BitCast, dstTy, std::move(hArgs)},
            dstTy,
            fullSpan,
        });
    }

    // 4. Native SIMD vector operations
    if (name == "simd_splat") {
        if (!requireLowLevel(calleeSpan, "simd_splat")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        auto vecOpt = requireSingleTypeArg();
        if (!vecOpt.has_value()) return makeErrorExpr(fullSpan);
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        const TypeId vecTy = *vecOpt;
        if (!tr.isVector(vecTy)) {
            diags_.error("E7005",
                         "'simd_splat' type argument must be a vector type 'vec[N]T', found '" +
                             tr.format(vecTy) + "'",
                         calleeSpan);
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(vecTy).vecInfo.element;
        auto valArg = checkExpr(*args[0], elemTy);
        if (tr.isError(valArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(valArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(valArg));
            return wrapNever(hArgs);
        }
        if (valArg->type != elemTy) {
            if (canImplicitlyCoerce(valArg->type, elemTy)) {
                valArg = coerceExpr(std::move(valArg), elemTy);
            } else {
                diags_.error("E2026",
                             "argument 1 of 'simd_splat': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(valArg->type) + "'",
                             valArg->span, {}, mismatchHelp(elemTy, valArg->type));
                return makeErrorExpr(fullSpan);
            }
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(valArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdSplat, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_from_array") {
        if (!requireLowLevel(calleeSpan, "simd_from_array")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto arrArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(arrArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(arrArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(arrArg));
            return wrapNever(hArgs);
        }
        if (!tr.isArray(arrArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'simd_from_array' must be a fixed-size array '[N]T', "
                         "found '" +
                             tr.format(arrArg->type) + "'",
                         arrArg->span);
            return makeErrorExpr(fullSpan);
        }
        const auto arrInfo = tr.get(arrArg->type).arrayInfo;
        const bool validLanes = (arrInfo.length == 2 || arrInfo.length == 4 || arrInfo.length == 8 ||
                                 arrInfo.length == 16 || arrInfo.length == 32 ||
                                 arrInfo.length == 64);
        if (!validLanes || !program_.types.isValidVectorElement(arrInfo.element)) {
            diags_.error("E7005",
                         "array type '" + tr.format(arrArg->type) +
                             "' cannot be converted to a SIMD vector (requires power-of-two "
                             "length in {2..64} and numeric/bool element)",
                         arrArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy =
            program_.types.getVector(arrInfo.element, static_cast<uint32_t>(arrInfo.length));
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(arrArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdFromArray, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_to_array") {
        if (!requireLowLevel(calleeSpan, "simd_to_array")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(vArg->type)) {
            diags_.error("E2026",
                         "argument 1 of 'simd_to_array' must be a vector 'vec[N]T', found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const auto vi = tr.get(vArg->type).vecInfo;
        const TypeId arrTy = program_.types.getArray(vi.element, vi.lanes);
        const TypeId vTy = vArg->type;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdToArray, vTy, std::move(hArgs)},
            arrTy,
            fullSpan,
        });
    }

    if (name == "simd_load" || name == "simd_load_unaligned") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        auto vecOpt = requireSingleTypeArg();
        if (!vecOpt.has_value()) return makeErrorExpr(fullSpan);
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        const TypeId vecTy = *vecOpt;
        if (!tr.isVector(vecTy)) {
            diags_.error("E7005",
                         "'" + name + "' type argument must be a vector 'vec[N]T', found '" +
                             tr.format(vecTy) + "'",
                         calleeSpan);
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(vecTy).vecInfo.element;
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(pArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            return wrapNever(hArgs);
        }
        const bool okPtr =
            tr.isPointer(pArg->type) && (tr.get(pArg->type).ptrInfo.pointee == elemTy ||
                                         tr.get(pArg->type).ptrInfo.pointee == vecTy);
        if (!okPtr) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a pointer to '" +
                             tr.format(elemTy) + "' or '" + tr.format(vecTy) + "', found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            return makeErrorExpr(fullSpan);
        }
        const hir::IntrinsicKind kind = (name == "simd_load")
                                            ? hir::IntrinsicKind::SimdLoad
                                            : hir::IntrinsicKind::SimdLoadUnaligned;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_store" || name == "simd_store_unaligned" ||
        name == "simd_store_nontemporal") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        auto vArg = checkExpr(*args[1], std::nullopt);
        if (tr.isError(pArg->type) || tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(pArg->type) || tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(vArg->type)) {
            diags_.error("E2026",
                         "argument 2 of '" + name + "' must be a vector 'vec[N]T', found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = vArg->type;
        const TypeId elemTy = tr.get(vecTy).vecInfo.element;
        const bool okPtr =
            tr.isPointer(pArg->type) && tr.get(pArg->type).ptrInfo.isMutable &&
            (tr.get(pArg->type).ptrInfo.pointee == elemTy ||
             tr.get(pArg->type).ptrInfo.pointee == vecTy);
        if (!okPtr) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be '*mut " + tr.format(elemTy) +
                             "' or '*mut " + tr.format(vecTy) + "', found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            return makeErrorExpr(fullSpan);
        }
        const hir::IntrinsicKind kind = (name == "simd_store")
                                            ? hir::IntrinsicKind::SimdStore
                                            : (name == "simd_store_unaligned")
                                                  ? hir::IntrinsicKind::SimdStoreUnaligned
                                                  : hir::IntrinsicKind::SimdStoreNonTemporal;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vecTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "simd_eq" || name == "simd_ne" || name == "simd_lt" || name == "simd_le" ||
        name == "simd_gt" || name == "simd_ge") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto aArg = checkExpr(*args[0], std::nullopt);
        std::optional<TypeId> bExp;
        if (tr.isVector(aArg->type)) bExp = aArg->type;
        auto bArg = checkExpr(*args[1], bExp);
        if (tr.isError(aArg->type) || tr.isError(bArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(aArg->type) || tr.isNever(bArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(aArg));
            hArgs.push_back(std::move(bArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(aArg->type) || bArg->type != aArg->type) {
            diags_.error("E2026",
                         "'" + name + "' requires two vectors of identical type, found '" +
                             tr.format(aArg->type) + "' and '" + tr.format(bArg->type) + "'",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const auto vi = tr.get(aArg->type).vecInfo;
        const bool isOrdering =
            (name == "simd_lt" || name == "simd_le" || name == "simd_gt" || name == "simd_ge");
        if (isOrdering && !tr.isNumeric(vi.element)) {
            diags_.error("E7005",
                         "'" + name + "' requires numeric vector elements, found '" +
                             tr.format(aArg->type) + "'",
                         aArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId maskTy = program_.types.getVector(TypeRegistry::kBool, vi.lanes);
        const TypeId vecTy = aArg->type;
        const hir::IntrinsicKind kind = (name == "simd_eq")   ? hir::IntrinsicKind::SimdEq
                                        : (name == "simd_ne") ? hir::IntrinsicKind::SimdNe
                                        : (name == "simd_lt") ? hir::IntrinsicKind::SimdLt
                                        : (name == "simd_le") ? hir::IntrinsicKind::SimdLe
                                        : (name == "simd_gt") ? hir::IntrinsicKind::SimdGt
                                                              : hir::IntrinsicKind::SimdGe;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(aArg));
        hArgs.push_back(std::move(bArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vecTy, std::move(hArgs)},
            maskTy,
            fullSpan,
        });
    }

    if (name == "simd_select") {
        if (!requireLowLevel(calleeSpan, "simd_select")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(3)) return makeErrorExpr(fullSpan);
        auto mArg = checkExpr(*args[0], std::nullopt);
        auto aArg = checkExpr(*args[1], std::nullopt);
        std::optional<TypeId> bExp;
        if (tr.isVector(aArg->type)) bExp = aArg->type;
        auto bArg = checkExpr(*args[2], bExp);
        if (tr.isError(mArg->type) || tr.isError(aArg->type) || tr.isError(bArg->type)) {
            return makeErrorExpr(fullSpan);
        }
        if (tr.isNever(mArg->type) || tr.isNever(aArg->type) || tr.isNever(bArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(mArg));
            hArgs.push_back(std::move(aArg));
            hArgs.push_back(std::move(bArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(aArg->type) || bArg->type != aArg->type) {
            diags_.error("E2026",
                         "'simd_select' value arguments must have identical vector type, found '" +
                             tr.format(aArg->type) + "' and '" + tr.format(bArg->type) + "'",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const auto vi = tr.get(aArg->type).vecInfo;
        const TypeId expectedMask = program_.types.getVector(TypeRegistry::kBool, vi.lanes);
        if (mArg->type != expectedMask) {
            diags_.error("E2026",
                         "argument 1 of 'simd_select' must have mask type '" +
                             tr.format(expectedMask) + "', found '" + tr.format(mArg->type) + "'",
                         mArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = aArg->type;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(mArg));
        hArgs.push_back(std::move(aArg));
        hArgs.push_back(std::move(bArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdSelect, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_bitmask" || name == "simd_any" || name == "simd_all") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto mArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(mArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(mArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(mArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(mArg->type) || !tr.isBool(tr.get(mArg->type).vecInfo.element)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a boolean vector 'vec[N]bool', "
                         "found '" +
                             tr.format(mArg->type) + "'",
                         mArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId maskTy = mArg->type;
        const hir::IntrinsicKind kind = (name == "simd_bitmask") ? hir::IntrinsicKind::SimdBitmask
                                        : (name == "simd_any")   ? hir::IntrinsicKind::SimdAny
                                                                 : hir::IntrinsicKind::SimdAll;
        const TypeId retTy = (name == "simd_bitmask") ? TypeRegistry::kU64 : TypeRegistry::kBool;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(mArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, maskTy, std::move(hArgs)},
            retTy,
            fullSpan,
        });
    }

    if (name == "simd_fma") {
        if (!requireLowLevel(calleeSpan, "simd_fma")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(3)) return makeErrorExpr(fullSpan);
        auto aArg = checkExpr(*args[0], std::nullopt);
        std::optional<TypeId> exp;
        if (tr.isVector(aArg->type)) exp = aArg->type;
        auto bArg = checkExpr(*args[1], exp);
        auto cArg = checkExpr(*args[2], exp);
        if (tr.isError(aArg->type) || tr.isError(bArg->type) || tr.isError(cArg->type)) {
            return makeErrorExpr(fullSpan);
        }
        if (tr.isNever(aArg->type) || tr.isNever(bArg->type) || tr.isNever(cArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(aArg));
            hArgs.push_back(std::move(bArg));
            hArgs.push_back(std::move(cArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(aArg->type) || !tr.isConcreteFloat(tr.get(aArg->type).vecInfo.element) ||
            bArg->type != aArg->type || cArg->type != aArg->type) {
            diags_.error("E2026",
                         "'simd_fma' requires three floating-point vectors of identical type",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = aArg->type;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(aArg));
        hArgs.push_back(std::move(bArg));
        hArgs.push_back(std::move(cArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdFma, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_sqrt" || name == "simd_floor" || name == "simd_ceil" || name == "simd_abs") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(vArg->type)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a vector 'vec[N]T', found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId el = tr.get(vArg->type).vecInfo.element;
        if (name == "simd_abs") {
            if (!tr.isSignedInt(el) && !tr.isConcreteFloat(el)) {
                diags_.error("E7005",
                             "'simd_abs' requires signed integer or floating-point vector, found '" +
                                 tr.format(vArg->type) + "'",
                             vArg->span);
                return makeErrorExpr(fullSpan);
            }
        } else if (!tr.isConcreteFloat(el)) {
            diags_.error("E7005",
                         "'" + name + "' requires a floating-point vector, found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = vArg->type;
        const hir::IntrinsicKind kind = (name == "simd_sqrt")    ? hir::IntrinsicKind::SimdSqrt
                                        : (name == "simd_floor") ? hir::IntrinsicKind::SimdFloor
                                        : (name == "simd_ceil")  ? hir::IntrinsicKind::SimdCeil
                                                                 : hir::IntrinsicKind::SimdAbs;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_min" || name == "simd_max" || name == "simd_add_sat" ||
        name == "simd_sub_sat") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto aArg = checkExpr(*args[0], std::nullopt);
        std::optional<TypeId> exp;
        if (tr.isVector(aArg->type)) exp = aArg->type;
        auto bArg = checkExpr(*args[1], exp);
        if (tr.isError(aArg->type) || tr.isError(bArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(aArg->type) || tr.isNever(bArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(aArg));
            hArgs.push_back(std::move(bArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(aArg->type) || bArg->type != aArg->type) {
            diags_.error("E2026",
                         "'" + name + "' requires two vectors of identical type, found '" +
                             tr.format(aArg->type) + "' and '" + tr.format(bArg->type) + "'",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const TypeId el = tr.get(aArg->type).vecInfo.element;
        const bool isSat = (name == "simd_add_sat" || name == "simd_sub_sat");
        if (isSat && !tr.isConcreteInt(el)) {
            diags_.error("E7005",
                         "'" + name + "' requires an integer vector, found '" +
                             tr.format(aArg->type) + "'",
                         aArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (!isSat && !tr.isNumeric(el)) {
            diags_.error("E7005",
                         "'" + name + "' requires a numeric vector, found '" +
                             tr.format(aArg->type) + "'",
                         aArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = aArg->type;
        const hir::IntrinsicKind kind =
            (name == "simd_min")       ? hir::IntrinsicKind::SimdMin
            : (name == "simd_max")     ? hir::IntrinsicKind::SimdMax
            : (name == "simd_add_sat") ? hir::IntrinsicKind::SimdAddSat
                                       : hir::IntrinsicKind::SimdSubSat;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(aArg));
        hArgs.push_back(std::move(bArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vecTy, std::move(hArgs)},
            vecTy,
            fullSpan,
        });
    }

    if (name == "simd_reduce_add" || name == "simd_reduce_mul" || name == "simd_reduce_min" ||
        name == "simd_reduce_max" || name == "simd_reduce_and" || name == "simd_reduce_or" ||
        name == "simd_reduce_xor") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto vArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(vArg->type)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a vector 'vec[N]T', found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId el = tr.get(vArg->type).vecInfo.element;
        const bool isBitwise =
            (name == "simd_reduce_and" || name == "simd_reduce_or" || name == "simd_reduce_xor");
        if (isBitwise && !tr.isConcreteInt(el) && !tr.isBool(el)) {
            diags_.error("E7005",
                         "'" + name + "' requires an integer or boolean vector, found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        if (!isBitwise && !tr.isNumeric(el)) {
            diags_.error("E7005",
                         "'" + name + "' requires a numeric vector, found '" +
                             tr.format(vArg->type) + "'",
                         vArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = vArg->type;
        const hir::IntrinsicKind kind =
            (name == "simd_reduce_add")   ? hir::IntrinsicKind::SimdReduceAdd
            : (name == "simd_reduce_mul") ? hir::IntrinsicKind::SimdReduceMul
            : (name == "simd_reduce_min") ? hir::IntrinsicKind::SimdReduceMin
            : (name == "simd_reduce_max") ? hir::IntrinsicKind::SimdReduceMax
            : (name == "simd_reduce_and") ? hir::IntrinsicKind::SimdReduceAnd
            : (name == "simd_reduce_or")  ? hir::IntrinsicKind::SimdReduceOr
                                          : hir::IntrinsicKind::SimdReduceXor;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, vecTy, std::move(hArgs)},
            el,
            fullSpan,
        });
    }

    if (name == "simd_shuffle") {
        if (!requireLowLevel(calleeSpan, "simd_shuffle")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(3)) return makeErrorExpr(fullSpan);
        auto aArg = checkExpr(*args[0], std::nullopt);
        std::optional<TypeId> exp;
        if (tr.isVector(aArg->type)) exp = aArg->type;
        auto bArg = checkExpr(*args[1], exp);
        if (tr.isError(aArg->type) || tr.isError(bArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(aArg->type) || tr.isNever(bArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(aArg));
            hArgs.push_back(std::move(bArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(aArg->type) || bArg->type != aArg->type) {
            diags_.error("E2026",
                         "'simd_shuffle' first two arguments must have identical vector type",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const auto *arrLit = std::get_if<ast::ArrayLitExpr>(&args[2]->node);
        if (!arrLit) {
            diags_.error("E7005",
                         "argument 3 of 'simd_shuffle' must be a compile-time array literal of "
                         "lane indices '[i0, i1, ...]'",
                         args[2]->span);
            return makeErrorExpr(fullSpan);
        }
        const size_t outLanes = arrLit->elements.size();
        const bool validOutLanes = (outLanes == 2 || outLanes == 4 || outLanes == 8 ||
                                    outLanes == 16 || outLanes == 32 || outLanes == 64);
        if (!validOutLanes) {
            diags_.error("E7005",
                         "'simd_shuffle' index mask length must be a power of two in {2..64}, "
                         "found " +
                             std::to_string(outLanes),
                         args[2]->span);
            return makeErrorExpr(fullSpan);
        }
        const auto vi = tr.get(aArg->type).vecInfo;
        const int64_t maxIdx = static_cast<int64_t>(vi.lanes * 2) - 1;
        std::vector<int64_t> mask;
        mask.reserve(outLanes);
        for (const auto &elExpr : arrLit->elements) {
            auto idxOpt = evalConstInt(*elExpr, elExpr->span, "shuffle index");
            if (!idxOpt.has_value()) return makeErrorExpr(fullSpan);
            if (*idxOpt < -1 || *idxOpt > maxIdx) {
                diags_.error("E7005",
                             "'simd_shuffle' lane index " + std::to_string(*idxOpt) +
                                 " is out of range [-1, " + std::to_string(maxIdx) + "]",
                             elExpr->span);
                return makeErrorExpr(fullSpan);
            }
            mask.push_back(*idxOpt);
        }
        const TypeId outVecTy =
            program_.types.getVector(vi.element, static_cast<uint32_t>(outLanes));
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(aArg));
        hArgs.push_back(std::move(bArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdShuffle, outVecTy, std::move(hArgs),
                               std::move(mask)},
            outVecTy,
            fullSpan,
        });
    }

    if (name == "simd_bitcast") {
        if (!requireLowLevel(calleeSpan, "simd_bitcast")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        auto dstOpt = requireSingleTypeArg();
        if (!dstOpt.has_value()) return makeErrorExpr(fullSpan);
        if (!checkArity(1)) return makeErrorExpr(fullSpan);
        const TypeId dstTy = *dstOpt;
        auto srcArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(srcArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(srcArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(srcArg));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(srcArg->type) || !tr.isVector(dstTy)) {
            diags_.error("E7005",
                         "'simd_bitcast' requires vector source and target types, found '" +
                             tr.format(srcArg->type) + "' -> '" + tr.format(dstTy) + "'",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        const uint64_t srcSize =
            computeTypeLayout(program_.types, srcArg->type, *dataLayout_, layoutCtx_).size;
        const uint64_t dstSize =
            computeTypeLayout(program_.types, dstTy, *dataLayout_, layoutCtx_).size;
        if (srcSize != dstSize) {
            diags_.error("E7005",
                         "'simd_bitcast' size mismatch: '" + tr.format(srcArg->type) + "' is " +
                             std::to_string(srcSize) + " bytes, but '" + tr.format(dstTy) +
                             "' is " + std::to_string(dstSize) + " bytes",
                         fullSpan);
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(srcArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::SimdBitcast, dstTy, std::move(hArgs)},
            dstTy,
            fullSpan,
        });
    }

    if (name == "simd_gather" || name == "simd_scatter") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(4)) return makeErrorExpr(fullSpan);
        auto basePtr = checkExpr(*args[0], std::nullopt);
        auto idxVec = checkExpr(*args[1], std::nullopt);
        auto maskVec = checkExpr(*args[2], std::nullopt);
        auto valVec = checkExpr(*args[3], std::nullopt);
        if (tr.isError(basePtr->type) || tr.isError(idxVec->type) || tr.isError(maskVec->type) ||
            tr.isError(valVec->type)) {
            return makeErrorExpr(fullSpan);
        }
        if (tr.isNever(basePtr->type) || tr.isNever(idxVec->type) || tr.isNever(maskVec->type) ||
            tr.isNever(valVec->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(basePtr));
            hArgs.push_back(std::move(idxVec));
            hArgs.push_back(std::move(maskVec));
            hArgs.push_back(std::move(valVec));
            return wrapNever(hArgs);
        }
        if (!tr.isVector(valVec->type)) {
            diags_.error("E2026",
                         "argument 4 of '" + name + "' must be a vector 'vec[N]T', found '" +
                             tr.format(valVec->type) + "'",
                         valVec->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId vecTy = valVec->type;
        const auto vi = tr.get(vecTy).vecInfo;
        const bool isScatter = (name == "simd_scatter");
        if (!tr.isPointer(basePtr->type) || tr.get(basePtr->type).ptrInfo.pointee != vi.element ||
            (isScatter && !tr.get(basePtr->type).ptrInfo.isMutable)) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be " +
                             std::string(isScatter ? "'*mut " : "'*") + tr.format(vi.element) +
                             "', found '" + tr.format(basePtr->type) + "'",
                         basePtr->span);
            return makeErrorExpr(fullSpan);
        }
        const bool validIdx =
            tr.isVector(idxVec->type) && tr.get(idxVec->type).vecInfo.lanes == vi.lanes &&
            (tr.get(idxVec->type).vecInfo.element == TypeRegistry::kI32 ||
             tr.get(idxVec->type).vecInfo.element == TypeRegistry::kI64);
        if (!validIdx) {
            diags_.error("E2026",
                         "argument 2 of '" + name + "' must be 'vec[" + std::to_string(vi.lanes) +
                             "]i32' or 'vec[" + std::to_string(vi.lanes) + "]i64', found '" +
                             tr.format(idxVec->type) + "'",
                         idxVec->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId expectedMask = program_.types.getVector(TypeRegistry::kBool, vi.lanes);
        if (maskVec->type != expectedMask) {
            diags_.error("E2026",
                         "argument 3 of '" + name + "' must have type '" + tr.format(expectedMask) +
                             "', found '" + tr.format(maskVec->type) + "'",
                         maskVec->span);
            return makeErrorExpr(fullSpan);
        }
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(basePtr));
        hArgs.push_back(std::move(idxVec));
        hArgs.push_back(std::move(maskVec));
        hArgs.push_back(std::move(valVec));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{isScatter ? hir::IntrinsicKind::SimdScatter
                                         : hir::IntrinsicKind::SimdGather,
                               vecTy, std::move(hArgs)},
            isScatter ? TypeRegistry::kUnit : vecTy,
            fullSpan,
        });
    }

    // 5. Lock-free hardware atomics
    if (name == "atomic_load" || name == "atomic_load_acquire" || name == "atomic_load_relaxed") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(1)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(pArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            return wrapNever(hArgs);
        }
        if (!tr.isPointer(pArg->type) || !isAtomicScalar(tr.get(pArg->type).ptrInfo.pointee)) {
            diags_.error("E2026",
                         "argument 1 of '" + name +
                             "' must be a pointer to an integer, 'bool', or pointer, found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(pArg->type).ptrInfo.pointee;
        const hir::IntrinsicKind kind = (name == "atomic_load")
                                            ? hir::IntrinsicKind::AtomicLoadSeqCst
                                            : (name == "atomic_load_acquire")
                                                  ? hir::IntrinsicKind::AtomicLoadAcquire
                                                  : hir::IntrinsicKind::AtomicLoadRelaxed;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, elemTy, std::move(hArgs)},
            elemTy,
            fullSpan,
        });
    }

    if (name == "atomic_store" || name == "atomic_store_release" || name == "atomic_store_relaxed") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) {
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isPointer(pArg->type) || !tr.get(pArg->type).ptrInfo.isMutable ||
            !isAtomicScalar(tr.get(pArg->type).ptrInfo.pointee)) {
            diags_.error("E2026",
                         "argument 1 of '" + name +
                             "' must be a mutable pointer '*mut T' to an integer, 'bool', or "
                             "pointer, found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(pArg->type).ptrInfo.pointee;
        auto vArg = checkExpr(*args[1], elemTy);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (vArg->type != elemTy) {
            if (canImplicitlyCoerce(vArg->type, elemTy)) {
                vArg = coerceExpr(std::move(vArg), elemTy);
            } else {
                diags_.error("E2026",
                             "argument 2 of '" + name + "': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(vArg->type) + "'",
                             vArg->span, {}, mismatchHelp(elemTy, vArg->type));
                return makeErrorExpr(fullSpan);
            }
        }
        const hir::IntrinsicKind kind = (name == "atomic_store")
                                            ? hir::IntrinsicKind::AtomicStoreSeqCst
                                            : (name == "atomic_store_release")
                                                  ? hir::IntrinsicKind::AtomicStoreRelease
                                                  : hir::IntrinsicKind::AtomicStoreRelaxed;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, elemTy, std::move(hArgs)},
            TypeRegistry::kUnit,
            fullSpan,
        });
    }

    if (name == "atomic_cas") {
        if (!requireLowLevel(calleeSpan, "atomic_cas")) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(3)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) {
            (void)checkExpr(*args[1], std::nullopt);
            (void)checkExpr(*args[2], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        if (!tr.isPointer(pArg->type) || !tr.get(pArg->type).ptrInfo.isMutable ||
            !isAtomicScalar(tr.get(pArg->type).ptrInfo.pointee)) {
            diags_.error("E2026",
                         "argument 1 of 'atomic_cas' must be a mutable pointer '*mut T' to an "
                         "integer, 'bool', or pointer, found '" +
                             tr.format(pArg->type) + "'",
                         pArg->span);
            (void)checkExpr(*args[1], std::nullopt);
            (void)checkExpr(*args[2], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(pArg->type).ptrInfo.pointee;
        auto expArg = checkExpr(*args[1], elemTy);
        auto desArg = checkExpr(*args[2], elemTy);
        if (tr.isError(expArg->type) || tr.isError(desArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(expArg->type) || tr.isNever(desArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            hArgs.push_back(std::move(expArg));
            hArgs.push_back(std::move(desArg));
            return wrapNever(hArgs);
        }
        if (expArg->type != elemTy) {
            if (canImplicitlyCoerce(expArg->type, elemTy)) {
                expArg = coerceExpr(std::move(expArg), elemTy);
            } else {
                diags_.error("E2026",
                             "argument 2 of 'atomic_cas': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(expArg->type) + "'",
                             expArg->span);
                return makeErrorExpr(fullSpan);
            }
        }
        if (desArg->type != elemTy) {
            if (canImplicitlyCoerce(desArg->type, elemTy)) {
                desArg = coerceExpr(std::move(desArg), elemTy);
            } else {
                diags_.error("E2026",
                             "argument 3 of 'atomic_cas': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(desArg->type) + "'",
                             desArg->span);
                return makeErrorExpr(fullSpan);
            }
        }
        const TypeId resTupleTy = program_.types.getTuple({elemTy, TypeRegistry::kBool});
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        hArgs.push_back(std::move(expArg));
        hArgs.push_back(std::move(desArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{hir::IntrinsicKind::AtomicCasSeqCst, elemTy, std::move(hArgs)},
            resTupleTy,
            fullSpan,
        });
    }

    if (name == "atomic_xchg" || name == "atomic_fetch_add" || name == "atomic_fetch_sub" ||
        name == "atomic_fetch_and" || name == "atomic_fetch_or" || name == "atomic_fetch_xor") {
        if (!requireLowLevel(calleeSpan, name.c_str())) {
            evalAllOnErr();
            return makeErrorExpr(fullSpan);
        }
        if (!checkNoTypeArgs() || !checkArity(2)) return makeErrorExpr(fullSpan);
        auto pArg = checkExpr(*args[0], std::nullopt);
        if (tr.isError(pArg->type)) {
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const bool isXchg = (name == "atomic_xchg");
        const bool okPtr =
            tr.isPointer(pArg->type) && tr.get(pArg->type).ptrInfo.isMutable &&
            (isXchg ? isAtomicScalar(tr.get(pArg->type).ptrInfo.pointee)
                    : tr.isConcreteInt(tr.get(pArg->type).ptrInfo.pointee));
        if (!okPtr) {
            diags_.error("E2026",
                         "argument 1 of '" + name + "' must be a mutable pointer to " +
                             std::string(isXchg ? "an integer, 'bool', or pointer"
                                                : "a fixed-width integer") +
                             ", found '" + tr.format(pArg->type) + "'",
                         pArg->span);
            (void)checkExpr(*args[1], std::nullopt);
            return makeErrorExpr(fullSpan);
        }
        const TypeId elemTy = tr.get(pArg->type).ptrInfo.pointee;
        auto vArg = checkExpr(*args[1], elemTy);
        if (tr.isError(vArg->type)) return makeErrorExpr(fullSpan);
        if (tr.isNever(vArg->type)) {
            std::vector<hir::ExprPtr> hArgs;
            hArgs.push_back(std::move(pArg));
            hArgs.push_back(std::move(vArg));
            return wrapNever(hArgs);
        }
        if (vArg->type != elemTy) {
            if (canImplicitlyCoerce(vArg->type, elemTy)) {
                vArg = coerceExpr(std::move(vArg), elemTy);
            } else {
                diags_.error("E2026",
                             "argument 2 of '" + name + "': expected '" + tr.format(elemTy) +
                                 "', found '" + tr.format(vArg->type) + "'",
                             vArg->span);
                return makeErrorExpr(fullSpan);
            }
        }
        const hir::IntrinsicKind kind =
            (name == "atomic_xchg")        ? hir::IntrinsicKind::AtomicXchgSeqCst
            : (name == "atomic_fetch_add") ? hir::IntrinsicKind::AtomicFetchAdd
            : (name == "atomic_fetch_sub") ? hir::IntrinsicKind::AtomicFetchSub
            : (name == "atomic_fetch_and") ? hir::IntrinsicKind::AtomicFetchAnd
            : (name == "atomic_fetch_or")  ? hir::IntrinsicKind::AtomicFetchOr
                                           : hir::IntrinsicKind::AtomicFetchXor;
        std::vector<hir::ExprPtr> hArgs;
        hArgs.push_back(std::move(pArg));
        hArgs.push_back(std::move(vArg));
        return std::make_unique<hir::Expr>(hir::Expr{
            hir::IntrinsicExpr{kind, elemTy, std::move(hArgs)},
            elemTy,
            fullSpan,
        });
    }

    return std::nullopt;
}

} // namespace stag
