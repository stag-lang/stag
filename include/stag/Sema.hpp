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

#include "stag/Ast.hpp"
#include "stag/ConstValue.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Hir.hpp"
#include "stag/ModuleLoader.hpp"

#include <llvm/IR/DataLayout.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/TargetParser/Triple.h>

#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace stag {

class SemanticAnalyzer {
public:
    static constexpr uint32_t kMaxInstantiationDepth = 64;
    static constexpr uint32_t kMaxSemaDepth = 256;

    explicit SemanticAnalyzer(DiagnosticEngine &diags, bool allowUnsafeLowLevel = false) noexcept
        : diags_(diags), allowUnsafeLowLevel_(allowUnsafeLowLevel) {}

    [[nodiscard]] hir::Program analyze(const ast::Program &astProgram,
                                       const std::string &targetTriple = "");
    [[nodiscard]] hir::Program analyze(const ModuleGraph &graph,
                                       const std::string &targetTriple = "");

private:
    struct ConstEntry {
        const ast::ConstDecl *decl = nullptr;
        uint8_t state = 0; // 0 = unevaluated, 1 = evaluating, 2 = evaluated
        bool valid = false;
        ConstValue value;
    };

    struct StaticEntry {
        const ast::StaticDecl *decl = nullptr;
        hir::GlobalId globalId = hir::kInvalidGlobalId;
        uint8_t state = 0; // 0 = unevaluated, 1 = evaluating, 2 = evaluated
    };

    struct GenericRecordTemplate {
        ModuleId modId = kRootModuleId;
        const ast::RecordDecl *decl = nullptr;
        bool isPub = false;
    };

    struct GenericChoiceTemplate {
        ModuleId modId = kRootModuleId;
        const ast::ChoiceDecl *decl = nullptr;
        bool isPub = false;
    };

    struct GenericFnTemplate {
        ModuleId modId = kRootModuleId;
        const ast::FnDecl *decl = nullptr;
        bool isPub = false;
    };

    struct GenericOnTemplate {
        ModuleId modId = kRootModuleId;
        const ast::OnDecl *decl = nullptr;
    };

    struct GenericMethodTemplate {
        ModuleId ownerModId = kRootModuleId;
        TypeId ownerType = TypeRegistry::kError;
        const ast::FnDecl *decl = nullptr;
        std::unordered_map<std::string, TypeId> ownerBindings;
        bool isPub = false;
    };

    using TraitId = uint32_t;
    static constexpr TraitId kInvalidTraitId = UINT32_MAX;

    struct MethodInfo {
        hir::FnId fnId = hir::kInvalidFnId;
        ast::SelfKind selfKind = ast::SelfKind::None;
        bool isPub = false;
        ModuleId ownerModule = kRootModuleId;
        Span span;
    };

    struct TraitInfo {
        TraitId id = kInvalidTraitId;
        ModuleId modId = kRootModuleId;
        bool isPub = false;
        std::string name;
        const ast::TraitDecl *decl = nullptr;
        std::vector<TraitId> supertraits;
    };

    struct TraitImplInfo {
        TraitId traitId = kInvalidTraitId;
        TypeId targetType = TypeRegistry::kError;
        ModuleId implModId = kRootModuleId;
        Span span;
        std::unordered_map<std::string, TypeId> assocTypes;
        std::unordered_map<std::string, MethodInfo> methods;
        std::unordered_map<std::string, GenericMethodTemplate> genericMethods;
    };

    struct GenericTraitImplTemplate {
        ModuleId implModId = kRootModuleId;
        TraitId traitId = kInvalidTraitId;
        const ast::OnDecl *decl = nullptr;
    };

    struct ModuleScope {
        ModuleId id = kRootModuleId;
        std::string name;
        std::string manglePrefix;
        const ast::Program *ast = nullptr;
        std::shared_ptr<CImportedModule> cModule;

        std::unordered_map<std::string, ConstEntry> consts;
        std::vector<std::string> constOrder;
        std::unordered_map<std::string, StaticEntry> statics;
        std::vector<std::string> staticOrder;
        std::unordered_map<std::string, hir::GlobalId> globals;
        std::unordered_map<std::string, bool> globalIsPub;
        std::unordered_map<std::string, RecordId> records;
        std::unordered_map<std::string, TypeId> cTypeAliases;
        std::unordered_map<std::string, ChoiceId> choices;
        std::unordered_map<std::string, TraitId> traits;
        std::unordered_map<std::string, hir::FnId> functions;
        std::unordered_map<std::string, bool> recordIsPub;
        std::unordered_map<std::string, bool> choiceIsPub;
        std::unordered_map<std::string, bool> traitIsPub;
        std::unordered_map<std::string, bool> fnIsPub;

        std::unordered_map<std::string, GenericRecordTemplate> genericRecords;
        std::unordered_map<std::string, GenericChoiceTemplate> genericChoices;
        std::unordered_map<std::string, GenericFnTemplate> genericFns;
        std::unordered_map<std::string, std::vector<GenericOnTemplate>> genericOnBlocks;

        std::unordered_map<std::string, ModuleId> aliasToModule;
        std::unordered_map<std::string, ModuleId> fullPathToModule;
        std::unordered_map<std::string, std::pair<ModuleId, std::string>> selectiveImports;
    };

    struct LoopContext {
        hir::LoopId id = hir::kInvalidLoopId;
        std::optional<std::string> label;
        Span labelSpan;
        bool isWhileLoop = false;
        uint32_t deferDepth = 0;
        std::optional<TypeId> expectedBreakType;
        std::optional<TypeId> resolvedBreakType;
        bool hasBreak = false;
    };

    struct LocalUsage {
        bool read = false;
        bool mutated = false;
    };

    struct BodyCheckTask {
        ModuleId moduleId = kRootModuleId;
        const ast::FnDecl *astFn = nullptr;
        hir::FnId hirFnId = hir::kInvalidFnId;
        TypeId selfOwnerType = TypeRegistry::kError;
        std::unordered_map<std::string, TypeId> typeParamBindings;
        uint32_t instDepth = 0;
        const ast::TestDecl *astTest = nullptr;
    };

    struct DispatchContext {
        hir::DispatchId id = hir::kInvalidDispatchId;
        hir::LoopId breakLoopId = hir::kInvalidLoopId;
        uint32_t deferDepth = 0;
        std::unordered_map<std::string, uint32_t> labelToIndex;
    };

    struct ReflectVarBinding {
        ast::ReflectKind kind = ast::ReflectKind::FieldsOf;
        std::string name;
        int64_t index = 0;
        TypeId type = TypeRegistry::kError;
        bool isBitfield = false;
        bool hasPayload = false;
        RecordId ownerRecordId = kInvalidRecordId;
        ChoiceId ownerChoiceId = kInvalidChoiceId;
    };

    struct SavedSemaState {
        ModuleId modId = kRootModuleId;
        hir::FnId currentFnId = hir::kInvalidFnId;
        hir::Function *syntheticFn = nullptr;
        std::vector<LocalUsage> localUsage;
        std::vector<bool> localInCritical;
        std::vector<std::optional<Span>> localMovedAt;
        std::vector<std::unordered_map<std::string, hir::LocalId>> scopes;
        std::vector<LoopContext> loopStack;
        std::vector<DispatchContext> dispatchStack;
        uint32_t deferDepth = 0;
        uint32_t activeCleanupDepth = 0;
        uint32_t inCriticalDepth = 0;
        uint32_t currentTaskInstDepth = 0;
        std::unordered_map<std::string, TypeId> typeParamBindings;
        std::unordered_map<std::string, ReflectVarBinding> reflectBindings;
        bool inPlaceContext = false;
        std::unordered_map<std::string, std::tuple<hir::LocalId, RecordId, uint32_t, bool>>
            activeClosureCaptures;
    };

    struct ClosureInfo {
        hir::FnId callFnId = hir::kInvalidFnId;
        std::vector<TypeId> paramTypes;
        TypeId returnType = TypeRegistry::kUnit;
        bool capturesByRef = false;
    };

    struct FnParamMeta {
        ModuleId defMod = kRootModuleId;
        const ast::FnDecl *astFn = nullptr;
        std::unordered_map<std::string, TypeId> typeParamBindings;
    };

    struct SemaDepthGuard {
        SemanticAnalyzer &sema;
        bool ok = true;
        SemaDepthGuard(SemanticAnalyzer &s, Span span);
        ~SemaDepthGuard();
    };

    [[nodiscard]] ModuleScope &curMod() noexcept { return modules_[currentModId_]; }
    [[nodiscard]] const ModuleScope &curMod() const noexcept { return modules_[currentModId_]; }
    [[nodiscard]] hir::Function &curFn() noexcept {
        return syntheticFn_ ? *syntheticFn_ : program_.functions[currentFnId_];
    }
    [[nodiscard]] const hir::Function &curFn() const noexcept {
        return syntheticFn_ ? *syntheticFn_ : program_.functions[currentFnId_];
    }

    SavedSemaState saveSemaState();
    void restoreSemaState(SavedSemaState &&saved);

    void initTargetDataLayout(const std::string &targetTriple);
    void registerBuiltinTraits();
    void registerModuleDeclarations(const ModuleGraph &graph);
    void registerCModuleDeclarations(ModuleId mid, const CImportedModule &cMod);
    void collectReferencedCInlineUnits();
    void collectRootExports();
    void resolveSelectiveImports(const ModuleGraph &graph);
    void resolveAllTraitSupertraits();
    void registerAllTraitImpls();
    void flushDeferredBoundChecks();
    void validateDropTypes();
    void registerAllFunctionAndMethodSignatures(bool onlyConstFns);
    void resolveAllRecordAndChoiceBodies();
    void checkAggregateCycles();
    void evaluateAllConstants();
    void registerAllExternGlobals();
    void registerAllStatics();
    void evaluateAllStatics();
    void evaluateAllStaticAsserts();
    void drainBodyWorklist();
    bool ensureFnBodyChecked(hir::FnId fnId);

    std::optional<ConstValue> evaluateConstInModule(ModuleId modId, const std::string &name,
                                                    Span useSpan, bool checkVisibility);
    std::optional<ConstValue> evalConstExpr(const ast::Expr &expr, std::optional<TypeId> expected);
    std::optional<uint64_t> resolveArrayLengthExpr(const ast::Expr &lenExpr, Span lenSpan);
    void checkFunctionBody(const ast::FnDecl &astFn, hir::FnId fnId, TypeId selfOwnerType);
    void checkTestBody(const ast::TestDecl &astTest, hir::FnId fnId);
    void emitLocalUsageWarnings(const hir::Function &hirFn);

    // Trait & generic bound helpers
    [[nodiscard]] static uint64_t makeTraitImplKey(TypeId targetTy, TraitId traitId) noexcept {
        return (static_cast<uint64_t>(targetTy) << 32) | static_cast<uint64_t>(traitId);
    }
    std::optional<TraitId> lookupVisibleTrait(const std::optional<std::string> &modAlias,
                                              const std::string &name, Span useSpan,
                                              bool emitVisibilityError = true);
    bool registerConcreteTraitImpl(ModuleId implModId, const ast::OnDecl &onBlk, TraitId traitId,
                                   TypeId targetTy,
                                   const std::unordered_map<std::string, TypeId> &paramBindings,
                                   bool emitDupError);
    bool ensureTypeSatisfiesTrait(TypeId concreteTy, TraitId traitId, Span useSpan,
                                  bool emitError = true);
    void ensureAllGenericTraitImplsFor(TypeId concreteTy);
    bool checkGenericBounds(ModuleId defMod, const std::vector<ast::GenericParam> &params,
                            const std::vector<TypeId> &concreteArgs, Span useSpan,
                            bool emitError = true);

    // Generic instantiation & type inference helpers
    [[nodiscard]] std::string makeInstKey(ModuleId modId, const std::string &name,
                                          const std::vector<TypeId> &args,
                                          TypeId ownerTy = TypeRegistry::kError,
                                          TraitId traitId = kInvalidTraitId) const;
    [[nodiscard]] std::string formatGenericDisplayName(const std::string &baseName,
                                                       const std::vector<TypeId> &args) const;
    [[nodiscard]] std::string makeMangledInstName(ModuleId modId, const std::string &baseName,
                                                  const std::vector<TypeId> &args,
                                                  TypeId ownerTy = TypeRegistry::kError);
    std::optional<GenericRecordTemplate>
    lookupVisibleGenericRecord(const std::optional<std::string> &modAlias, const std::string &name,
                               Span useSpan, bool emitVisibilityError = true);
    std::optional<GenericChoiceTemplate>
    lookupVisibleGenericChoice(const std::optional<std::string> &modAlias, const std::string &name,
                               Span useSpan, bool emitVisibilityError = true);
    std::optional<GenericFnTemplate>
    lookupVisibleGenericFn(const std::optional<std::string> &modAlias, const std::string &name,
                           Span useSpan, bool emitVisibilityError = true);
    RecordId instantiateRecord(const GenericRecordTemplate &tpl,
                               const std::vector<TypeId> &typeArgs, Span useSpan);
    ChoiceId instantiateChoice(const GenericChoiceTemplate &tpl,
                               const std::vector<TypeId> &typeArgs, Span useSpan);
    void attachGenericOnMethods(ModuleId originMod, const std::string &originName,
                                TypeId concreteOwnerTy,
                                const std::vector<TypeId> &ownerTypeArgs);
    hir::FnId instantiateFn(ModuleId defMod, const ast::FnDecl &astFn,
                            const std::unordered_map<std::string, TypeId> &bindings,
                            const std::vector<TypeId> &fnTypeArgs, TypeId selfOwnerType,
                            Span useSpan, TraitId traitId = kInvalidTraitId);
    bool unifyTypePattern(const ast::TypeExpr &pattern, TypeId concrete,
                          const std::vector<ast::GenericParam> &params, ModuleId patternMod,
                          std::vector<std::optional<TypeId>> &inferred,
                          const std::unordered_map<std::string, TypeId> &fixedBindings) const;
    hir::ExprPtr checkGenericFnCall(ModuleId defMod, const ast::FnDecl &astFn,
                                    const std::unordered_map<std::string, TypeId> &outerBindings,
                                    TypeId selfOwnerType, hir::ExprPtr selfArg,
                                    const std::vector<ast::TypeExprPtr> &explicitTypeArgs,
                                    const std::vector<const ast::Expr *> &args,
                                    std::optional<TypeId> expectedRet, Span calleeSpan,
                                    Span fullSpan,
                                    const std::vector<std::optional<std::string>> *argNames = nullptr,
                                    const std::vector<Span> *argNameSpans = nullptr);

    [[nodiscard]] TypeId fnIdToFnPtrType(hir::FnId fnId);
    [[nodiscard]] bool isValidCAbiType(TypeId tid, bool allowArray, bool allowUnit,
                                       std::string &reason, std::string &help) const;
    [[nodiscard]] bool checkNotOpaqueByValue(TypeId tid, Span span, const char *context);
    [[nodiscard]] bool checkTypeLayoutReady(TypeId tid, Span span, bool isAlignof);
    [[nodiscard]] bool checkCAbiTargetSupported(CallingConv cc, Span span);
    std::optional<hir::GlobalId> lookupVisibleGlobal(const std::optional<std::string> &modAlias,
                                                     const std::string &name, Span useSpan,
                                                     bool emitVisibilityError = true);

    TypeId resolveType(const ast::TypeExpr &tyExpr);
    std::optional<ModuleId> lookupModuleAlias(const std::string &alias) const;
    std::optional<std::pair<ModuleId, std::string>> resolveConstTarget(
        const std::optional<std::string> &modAlias, const std::string &name, Span useSpan);
    std::optional<RecordId> lookupVisibleRecord(const std::optional<std::string> &modAlias,
                                                const std::string &name, Span useSpan,
                                                bool emitVisibilityError = true);
    std::optional<TypeId> lookupVisibleCTypeAlias(const std::optional<std::string> &modAlias,
                                                  const std::string &name);
    std::optional<ChoiceId> lookupVisibleChoice(const std::optional<std::string> &modAlias,
                                                const std::string &name, Span useSpan,
                                                bool emitVisibilityError = true);
    std::optional<hir::FnId> lookupVisibleFn(const std::optional<std::string> &modAlias,
                                             const std::string &name, Span useSpan,
                                             bool emitVisibilityError = true);
    std::vector<std::string> collectTypeNames() const;

    void pushScope();
    void popScope();
    hir::LocalId declareLocal(const std::string &name, TypeId type, bool isMutable, bool isParam,
                              uint32_t paramIndex, Span span);
    std::optional<hir::LocalId> lookupLocal(const std::string &name) const;
    [[nodiscard]] std::vector<std::string> collectVisibleValueNames() const;
    [[nodiscard]] std::vector<std::string> collectFunctionNames() const;
    [[nodiscard]] std::vector<std::string> collectActiveLoopLabels() const;

    hir::ExprPtr constValueToHir(const ConstValue &cv, Span span) const;
    hir::ExprPtr checkExpr(const ast::Expr &expr, std::optional<TypeId> expected);
    hir::ExprPtr checkPlaceExpr(const ast::Expr &expr);
    [[nodiscard]] bool checkContractExprPure(const hir::Expr &expr, const char *attrName);
    void checkFnContracts(const ast::FnDecl &astFn, hir::Function &hirFn);
    void checkLoopContracts(const std::vector<ast::HintAttr> &attrs, hir::LoopExpr &hirLoop);
    bool typeNeedsDrop(TypeId tid);
    void consumePlaceAsValue(hir::Expr &expr, Span useSpan);
    TypeId getOrCreateRangeType(TypeId elemTy, bool inclusive);
    hir::ExprPtr checkRangeExpr(const ast::RangeExpr &r, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkForExpr(const ast::ForExpr &fe, Span span);
    hir::ExprPtr checkClosureExpr(const ast::ClosureExpr &cl, Span span,
                                  std::optional<TypeId> expected);
    hir::ExprPtr checkTryExpr(const ast::TryExpr &t, Span span);
    hir::ExprPtr checkFStringExpr(const ast::FStringExpr &fs, Span span);
    [[nodiscard]] bool requireLowLevel(Span span, const char *featureName);
    std::optional<hir::ExprPtr> tryCheckBuiltinIntrinsic(
        const std::string &name, Span calleeSpan, const std::vector<const ast::Expr *> &args,
        Span fullSpan, const std::vector<ast::TypeExprPtr> *typeArgs = nullptr);
    std::optional<TypeId> resolveAssociatedType(TypeId baseTy, const std::string &assocName,
                                                Span useSpan, bool emitError = true);
    [[nodiscard]] bool isSafeWidening(TypeId from, TypeId to) const noexcept;
    [[nodiscard]] std::optional<TypeId> findKitTextType() const noexcept;
    [[nodiscard]] std::optional<hir::FnId> findKitTextAsStrFn(TypeId textTy) const noexcept;
    [[nodiscard]] bool isKitTextType(TypeId ty) const noexcept;
    [[nodiscard]] bool canImplicitlyCoerce(TypeId from, TypeId to) const noexcept;
    [[nodiscard]] hir::ExprPtr coerceExpr(hir::ExprPtr expr, TypeId targetTy);
    [[nodiscard]] bool resolveCallArgs(const std::string &calleeName, Span declSpan, Span fullSpan,
                                       const std::vector<ast::Param> &params, bool isVariadic,
                                       const std::vector<const ast::Expr *> &rawArgs,
                                       const std::vector<std::optional<std::string>> *argNames,
                                       const std::vector<Span> *argNameSpans,
                                       std::vector<const ast::Expr *> &orderedArgs,
                                       std::vector<bool> &fromDefault);
    hir::ExprPtr checkDefaultArgExpr(const ast::Expr &expr, std::optional<TypeId> expected,
                                     ModuleId defMod,
                                     const std::unordered_map<std::string, TypeId> &bindings);
    hir::ExprPtr checkTupleLit(const ast::TupleLitExpr &tup, Span span,
                               std::optional<TypeId> expected);
    hir::ExprPtr checkTupleIndex(const ast::TupleIndexExpr &ti, Span span);
    void lowerTupleDestruct(hir::BlockExpr &hirBlock, hir::LocalId srcLocal, TypeId srcTy,
                            const std::vector<ast::DestructItem> &items, Span stmtSpan);
    [[nodiscard]] std::optional<TraitId> lookupBuiltinOpTrait(const std::string &name) const noexcept;
    hir::ExprPtr checkIntLiteral(uint64_t magnitude, LiteralSuffix suffix, bool isNegative,
                                 Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkFloatLiteral(double value, LiteralSuffix suffix, Span span,
                                   std::optional<TypeId> expected);
    hir::ExprPtr checkNullLiteral(Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkPathExpr(const ast::PathExpr &p, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkUnary(const ast::UnaryExpr &u, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkAddrOf(const ast::AddrOfExpr &a, Span span);
    hir::ExprPtr checkDeref(const ast::DerefExpr &d, Span span);
    hir::ExprPtr checkCoalesceExpr(const ast::CoalesceExpr &c, Span span,
                                   std::optional<TypeId> expected);
    hir::ExprPtr checkOrElseExpr(const ast::OrElseExpr &oe, Span span,
                                 std::optional<TypeId> expected);
    hir::ExprPtr checkReflectField(const ast::ReflectFieldExpr &rf, Span span);
    hir::ExprPtr checkConstFor(const ast::ConstForExpr &cf, Span span);
    std::optional<hir::FnId> findFromConversionMethod(TypeId dstTy, TypeId srcTy);
    hir::ExprPtr checkFieldAccess(const ast::FieldAccessExpr &f, Span span,
                                  std::optional<TypeId> expected);
    hir::ExprPtr checkMethodCall(const ast::MethodCallExpr &mc, Span span,
                                 std::optional<TypeId> expected);
    bool tryExtractStaticDotPath(const ast::Expr &baseExpr, const std::string &lastName,
                                 Span lastSpan, std::vector<std::string> &outSegs,
                                 std::vector<Span> &outSpans) const;
    ast::TypeExprPtr tryExprToTypeExpr(const ast::Expr &expr) const;
    bool tryExtractStaticBracketHead(const ast::Expr &baseExpr, std::vector<std::string> &outSegs,
                                     std::vector<Span> &outSpans, bool allowGenericFn) const;
    hir::ExprPtr checkIndex(const ast::IndexExpr &idx, Span span);
    hir::ExprPtr checkSlice(const ast::SliceExpr &sl, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkRecordOrVariantLit(const ast::RecordLitExpr &r, Span span,
                                         std::optional<TypeId> expected);
    hir::ExprPtr checkRecordLitById(RecordId rid, const std::vector<ast::RecordFieldInit> &fields,
                                    Span span);
    hir::ExprPtr checkChoiceUnitLit(ChoiceId cid, const std::string &variantName, Span variantSpan,
                                    Span fullSpan);
    hir::ExprPtr checkChoiceTupleLit(ChoiceId cid, const std::string &variantName, Span variantSpan,
                                     const std::vector<const ast::Expr *> &args, Span fullSpan);
    hir::ExprPtr checkChoiceRecordLit(ChoiceId cid, const std::string &variantName,
                                      Span variantSpan,
                                      const std::vector<ast::RecordFieldInit> &fields,
                                      Span fullSpan);
    hir::ExprPtr checkArrayLit(const ast::ArrayLitExpr &arr, Span span,
                               std::optional<TypeId> expected);
    hir::ExprPtr checkArrayRepeat(const ast::ArrayRepeatExpr &rep, Span span,
                                  std::optional<TypeId> expected);
    hir::ExprPtr checkBinary(const ast::BinaryExpr &b, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkAssign(const ast::AssignExpr &a, Span span);
    hir::ExprPtr checkPipe(const ast::PipeExpr &p, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkCast(const ast::CastExpr &c, Span span);
    hir::ExprPtr checkPathCall(const std::vector<std::string> &path,
                               const std::vector<Span> &pathSpans,
                               const std::vector<std::vector<ast::TypeExprPtr>> &pathTypeArgs,
                               const std::vector<const ast::Expr *> &args, Span fullSpan,
                               std::optional<TypeId> expected,
                               const std::vector<ast::TypeExprPtr> *lastSegTypeArgs = nullptr,
                               const std::vector<std::optional<std::string>> *argNames = nullptr,
                               const std::vector<Span> *argNameSpans = nullptr);
    hir::ExprPtr checkDirectFnCall(hir::FnId fnId, Span calleeSpan,
                                   const std::vector<const ast::Expr *> &args, Span fullSpan,
                                   const std::vector<std::optional<std::string>> *argNames = nullptr,
                                   const std::vector<Span> *argNameSpans = nullptr);
    hir::ExprPtr checkIndirectCall(hir::ExprPtr callee,
                                   const std::vector<const ast::Expr *> &args, Span fullSpan);
    hir::ExprPtr checkSizeofExpr(const ast::SizeofExpr &sz, Span span);
    hir::ExprPtr checkBlock(const ast::BlockExpr &block, std::optional<TypeId> expected);
    hir::ExprPtr checkIf(const ast::IfExpr &ifExpr, Span span, std::optional<TypeId> expected);
    hir::ExprPtr checkWhen(const ast::WhenExpr &whenExpr, Span span,
                           std::optional<TypeId> expected);
    hir::ExprPtr checkWhenMatch(const ast::WhenMatchExpr &wm, Span span,
                                std::optional<TypeId> expected);
    hir::ExprPtr checkLoop(const ast::LoopExpr &loopExpr, Span span,
                           std::optional<TypeId> expected);
    hir::ExprPtr checkZoneExpr(const ast::ZoneExpr &ze, Span span,
                               std::optional<TypeId> expected);
    hir::ExprPtr checkZoneMethodCall(hir::LocalId handleLocal, hir::ZoneId zoneId,
                                     const std::string &method, Span methodSpan,
                                     const std::vector<ast::TypeExprPtr> &typeArgs,
                                     const std::vector<const ast::Expr *> &args, Span span,
                                     std::optional<TypeId> expected);
    hir::ExprPtr checkBreak(const ast::BreakExpr &brk, Span span);
    hir::ExprPtr checkContinue(const ast::ContinueExpr &cont, Span span);
    hir::ExprPtr checkReturn(const ast::ReturnExpr &ret, Span span);
    hir::ExprPtr checkDispatch(const ast::DispatchExpr &disp, Span span,
                               std::optional<TypeId> expected);
    hir::ExprPtr checkJump(const ast::JumpExpr &jmp, Span span);
    hir::ExprPtr checkDispatchAddr(const ast::DispatchAddrExpr &da, Span span);
    hir::ExprPtr checkAsm(const ast::AsmExpr &asmExpr, Span span);

    [[nodiscard]] bool isAddressablePlace(const hir::Expr &e) const noexcept;
    [[nodiscard]] bool isMutablePlace(const hir::Expr &e) const noexcept;
    void markPlaceMutated(const hir::Expr &e) noexcept;
    void diagnoseImmutablePlace(const hir::Expr &place, Span span, const char *action);

    [[nodiscard]] bool isUnsuffixedNumericTree(const ast::Expr &expr) const noexcept;
    [[nodiscard]] TypeId unifyBranchTypes(TypeId a, TypeId b, Span span);
    [[nodiscard]] bool isCastAllowed(TypeId from, TypeId to) const noexcept;
    [[nodiscard]] bool isBinaryOpValid(ast::BinaryOp op, TypeId operandType,
                                       TypeId &resultType) const noexcept;
    [[nodiscard]] std::vector<std::string> mismatchHelp(TypeId expected, TypeId found) const;
    void checkShiftAmountWarning(ast::BinaryOp op, TypeId lhsType, const hir::Expr &rhsExpr);
    void checkDivByZeroWarning(ast::BinaryOp op, TypeId lhsType, const hir::Expr &rhsExpr);

    struct ExternFnSymInfo {
        hir::FnId fnId = hir::kInvalidFnId;
        bool hasBody = false;
        Span span;
    };

    struct ExternGlobalSymInfo {
        hir::GlobalId globalId = hir::kInvalidGlobalId;
        TypeId type = TypeRegistry::kError;
        Span span;
    };

    DiagnosticEngine &diags_;
    bool allowUnsafeLowLevel_ = false;
    llvm::LLVMContext layoutCtx_;
    llvm::Triple targetTriple_;
    std::unique_ptr<llvm::DataLayout> dataLayout_;
    hir::Program program_;
    std::vector<ModuleScope> modules_;
    ModuleId currentModId_ = kRootModuleId;
    std::unordered_map<TypeId, std::unordered_map<std::string, MethodInfo>> typeMethods_;
    std::unordered_map<TypeId, std::unordered_map<std::string, GenericMethodTemplate>>
        typeGenericMethods_;
    std::vector<TraitInfo> traits_;
    TraitId dropTraitId_ = kInvalidTraitId;
    std::unique_ptr<ast::TraitDecl> builtinDropTraitDecl_;
    std::vector<std::unique_ptr<ast::TraitDecl>> builtinOpTraitDecls_;
    std::unordered_map<std::string, TraitId> builtinOpTraits_;
    std::unordered_map<uint64_t, TraitImplInfo> traitImpls_;
    std::unordered_map<TypeId, std::vector<TraitId>> typeImplementedTraits_;
    std::unordered_map<std::string, std::vector<GenericTraitImplTemplate>> genericTraitImpls_;
    struct DeferredBoundCheck {
        ModuleId defMod = kRootModuleId;
        const std::vector<ast::GenericParam> *params = nullptr;
        std::vector<TypeId> concreteArgs;
        Span useSpan;
    };

    bool deferGenericBoundChecks_ = false;
    std::vector<DeferredBoundCheck> deferredBoundChecks_;
    std::unordered_set<uint64_t> activeTraitChecks_;
    std::unordered_map<uint64_t, RecordId> rangeRecordCache_;
    std::unordered_map<RecordId, ClosureInfo> closureRecords_;
    uint32_t nextClosureId_ = 0;
    std::unordered_map<std::string, ExternFnSymInfo> externFnSymbols_;
    std::unordered_map<std::string, ExternGlobalSymInfo> externGlobalSymbols_;
    // Canonical C record deduplication across multiple `use c` headers (e.g. shared FILE/structs)
    std::unordered_map<std::string, RecordId> canonicalCRecords_;
    // Maps FnId of an imported C `static inline` function -> (cModuleId, index in cMod.functions)
    std::unordered_map<hir::FnId, std::pair<ModuleId, size_t>> cStaticInlineSpecs_;

    // Generic instantiation caches & worklist state
    static constexpr uint32_t kMaxTotalInstantiations = 4096;
    uint32_t instantiationDepth_ = 0;
    uint32_t currentTaskInstDepth_ = 0;
    uint32_t totalInstantiations_ = 0;
    uint32_t nextInstMangleId_ = 0;
    std::unordered_map<std::string, TypeId> typeParamBindings_;
    std::unordered_map<std::string, ReflectVarBinding> reflectBindings_;
    std::unordered_map<std::string, RecordId> recordInstCache_;
    std::unordered_map<std::string, ChoiceId> choiceInstCache_;
    std::unordered_map<std::string, hir::FnId> fnInstCache_;
    std::vector<BodyCheckTask> bodyTasks_;
    std::unordered_map<hir::FnId, size_t> fnIdToTaskIdx_;
    std::unordered_map<hir::FnId, FnParamMeta> fnParamMeta_;
    std::vector<uint8_t> fnBodyState_; // 0 = unchecked, 1 = checking, 2 = checked
    uint32_t semaDepth_ = 0;
    bool semaDepthReported_ = false;

    hir::FnId currentFnId_ = hir::kInvalidFnId;
    hir::Function *syntheticFn_ = nullptr;
    std::vector<LocalUsage> localUsage_;
    std::vector<bool> localInCritical_;
    std::vector<std::optional<Span>> localMovedAt_;
    std::vector<std::unordered_map<std::string, hir::LocalId>> scopes_;
    std::vector<LoopContext> loopStack_;
    std::vector<DispatchContext> dispatchStack_;
    hir::LoopId nextLoopId_ = 0;
    hir::ZoneId nextZoneId_ = 0;
    hir::DispatchId nextDispatchId_ = 0;
    uint32_t deferDepth_ = 0;
    uint32_t activeCleanupDepth_ = 0;
    uint32_t inCriticalDepth_ = 0;
    uint32_t contractExprDepth_ = 0;
    bool inEnsuresContract_ = false;
    bool inPlaceContext_ = false;
    bool inMutPlaceContext_ = false;
    // Active closure capture substitution: varName -> (selfLocalId, closureRecId, fieldIdx, isByRef)
    std::unordered_map<std::string, std::tuple<hir::LocalId, RecordId, uint32_t, bool>>
        activeClosureCaptures_;
};

} // namespace stag
