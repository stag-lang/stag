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

#include "stag/CAbi.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Hir.hpp"
#include "stag/SourceManager.hpp"

#include <llvm/IR/DIBuilder.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>

#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace stag {

struct CodeGenOptions {
    bool debugInfo = false;
    bool allowUnsafeLowLevel = false;
    bool runtimeChecks = true;
    bool testMode = false;
    bool wholeProgramExecutable = false;
    hir::ParMode parMode = hir::ParMode::Off;
    int32_t parThreads = 0; // 0 = auto
};

class CodeGen {
public:
    CodeGen(llvm::LLVMContext &ctx, DiagnosticEngine &diags) noexcept;

    [[nodiscard]] std::unique_ptr<llvm::Module>
    emitModule(const hir::Program &program, const std::string &moduleName,
               const std::string &targetTriple = "", const CodeGenOptions &options = {},
               const SourceManager *sources = nullptr);

private:
    struct LoopTarget {
        hir::LoopId id = hir::kInvalidLoopId;
        llvm::BasicBlock *continueBB = nullptr;
        llvm::BasicBlock *breakBB = nullptr;
        TypeId resultType = TypeRegistry::kUnit;
        size_t deferStackDepth = 0;
        std::vector<std::pair<llvm::Value *, llvm::BasicBlock *>> breakIncomings;
        llvm::Value *breakDstPtr = nullptr;
        uint64_t breakDstAlign = 0;
        bool hasBreakToDst = false;
    };

    struct DispatchTarget {
        hir::DispatchId id = hir::kInvalidDispatchId;
        llvm::GlobalVariable *tableGlobal = nullptr;
        llvm::ArrayType *tableType = nullptr;
        std::vector<llvm::BasicBlock *> armBlocks;
        size_t deferStackDepth = 0;
    };

    struct CleanupAction {
        const hir::Expr *deferExpr = nullptr;
        hir::LocalId dropLocal = hir::kInvalidLocalId;
        hir::LocalId zoneLocal = hir::kInvalidLocalId;
        llvm::AllocaInst *tempDropPtr = nullptr;
        llvm::AllocaInst *tempDropFlag = nullptr;
        TypeId tempDropType = TypeRegistry::kError;
        bool isErrDefer = false;
        hir::LocalId errBindLocal = hir::kInvalidLocalId;
    };

    struct DeferScope {
        std::vector<CleanupAction> actions;
    };

    llvm::Function *getOrEmitDropGlue(TypeId tid);
    void emitDropLocal(hir::LocalId lid);
    void emitDropValue(llvm::Value *val, TypeId ty);
    void emitCleanupAction(const CleanupAction &act);
    [[nodiscard]] bool hasPendingErrDefers(size_t targetDepth) const noexcept;
    void emitDefersDownTo(size_t targetDepth, llvm::Value *retValForErr = nullptr,
                          llvm::Value *sretPtrForErr = nullptr);
    void ensureErrorTraceGlobals();

    [[nodiscard]] const TypeRegistry &types() const noexcept { return hirProgram_->types; }
    [[nodiscard]] llvm::Type *toLlvmType(TypeId type) const;
    [[nodiscard]] bool isLargeAggregate(TypeId type) const;
    [[nodiscard]] uint64_t typeAlignment(TypeId type) const;
    [[nodiscard]] bool usesInternalSRet(TypeId retType) const;
    [[nodiscard]] bool usesInternalIndirectParam(TypeId paramType) const;
    [[nodiscard]] llvm::FunctionType *toInternalLlvmFnType(const std::vector<TypeId> &paramTypes,
                                                           TypeId returnType) const;
    [[nodiscard]] llvm::FunctionType *toLlvmFnType(const hir::Function &fn) const;
    void emitZeroInit(llvm::Value *dstPtr, TypeId type, uint64_t dstAlign = 0);
    void emitCopyValue(llvm::Value *dstPtr, llvm::Value *srcPtr, TypeId type,
                       uint64_t dstAlign = 0, uint64_t srcAlign = 0);
    void emitExprInto(const hir::Expr &expr, llvm::Value *dstPtr, uint64_t dstAlign = 0);
    [[nodiscard]] llvm::AllocaInst *createEntryAlloca(llvm::Function *fn, llvm::Type *ty,
                                                      const std::string &name);
    [[nodiscard]] bool isTerminated() const noexcept;
    [[nodiscard]] bool isAddressable(const hir::Expr &e) const noexcept;
    [[nodiscard]] uint64_t computePlaceAlignment(const hir::Expr &place) const noexcept;
    [[nodiscard]] uint32_t tuplePhysicalIndex(TypeId tupTy, uint32_t logicalIdx) const noexcept;

    void declareTypes(const hir::Program &program);
    void finalizeType(TypeId tid);
    void finalizeRecord(RecordId rid);
    void finalizeChoice(ChoiceId cid);
    void declareExternGlobals(const hir::Program &program);
    void declareFunctions(const hir::Program &program);
    void emitFunctionBody(const hir::Program &program, const hir::Function &hirFn);
    void emitFunctionReturn(llvm::Value *val);
    void emitMainWrapper(llvm::Function *stagMainFn, TypeId stagMainRetType, bool passArgsSlice,
                         bool storeRtArgs);
    void emitTestRunnerMain(const hir::Program &program, bool storeRtArgs);

    void applyCAbiAttrs(llvm::AttributeList &attrs, const CAbiSignature &sig, bool isCallSite);
    std::vector<llvm::Value *> emitCAbiPackToCoerced(llvm::Value *origVal,
                                                     const CAbiArgInfo &argInfo);
    llvm::Value *emitCAbiUnpackFromCoerced(const std::vector<llvm::Value *> &coercedVals,
                                           const CAbiArgInfo &argInfo);
    llvm::Value *emitCAbiCall(llvm::Value *calleePtr, const CAbiSignature &sig,
                              const std::vector<llvm::Value *> &argVals, TypeId resultType,
                              llvm::Value *sretDstPtr = nullptr, uint64_t sretDstAlign = 0);

    void emitTrapIf(llvm::Value *cond, const char *label);

    // Debug info (DWARF / CodeView via llvm::DIBuilder)
    void initDebugInfo(const std::string &moduleName);
    llvm::DIFile *getOrCreateDIFile(FileId fid);
    llvm::DIType *getOrCreateDIType(TypeId tid);
    llvm::DISubroutineType *createDISubroutineType(const std::vector<TypeId> &params, TypeId ret);
    void setDebugLoc(Span span);
    void emitDebugLocalDeclare(const hir::LocalDecl &loc, llvm::Value *slot,
                               uint32_t argNo = 0);

    llvm::Value *emitAddress(const hir::Expr &place);
    llvm::Value *emitExpr(const hir::Expr &expr);
    llvm::Constant *emitStrConstConstant(const std::string &value);
    llvm::Constant *buildPackedStructConstant(llvm::StructType *layoutTy,
                                              const std::vector<llvm::Constant *> &fieldConsts);
    llvm::Constant *constValueToLlvm(const ConstValue &cv, TypeId expectedType);
    llvm::Value *emitStrConst(const std::string &value);
    llvm::Value *emitStrEq(llvm::Value *lhs, llvm::Value *rhs, bool negate);
    llvm::Value *emitUnary(const hir::UnaryExpr &u, TypeId resultType);
    llvm::Value *emitFieldAccess(const hir::Expr &expr, const hir::FieldAccessExpr &fa);
    llvm::Value *emitCFieldPtr(llvm::Value *basePtr, const RecordDef &rec, uint32_t fieldIndex);
    llvm::Value *emitBitfieldLoad(llvm::Value *basePtr, const RecordFieldInfo &field);
    void emitBitfieldStore(llvm::Value *basePtr, const RecordFieldInfo &field, llvm::Value *val);
    llvm::Value *emitTupleLit(const hir::TupleLitExpr &lit, TypeId resultType);
    llvm::Value *emitTupleIndex(const hir::Expr &expr, const hir::TupleIndexExpr &ti);
    llvm::Value *emitSliceProp(const hir::SlicePropExpr &sp);
    llvm::Value *emitIndex(const hir::Expr &expr, const hir::IndexExpr &ix);
    llvm::Value *emitSlice(const hir::SliceExpr &sl, TypeId resultType);
    llvm::Value *emitRecordLit(const hir::RecordLitExpr &lit, TypeId resultType);
    llvm::Value *emitChoiceLit(const hir::ChoiceLitExpr &lit, TypeId resultType);
    llvm::Value *emitArrayLit(const hir::ArrayLitExpr &lit, TypeId resultType);
    llvm::Value *emitArrayRepeat(const hir::ArrayRepeatExpr &rep, TypeId resultType);
    llvm::Value *emitBinary(const hir::BinaryExpr &b, TypeId resultType);
    llvm::Value *emitShortCircuit(const hir::BinaryExpr &b);
    llvm::Value *emitBinaryOpValues(ast::BinaryOp op, TypeId operandType, llvm::Value *lhs,
                                    llvm::Value *rhs);
    llvm::Value *emitAssign(const hir::AssignExpr &a);
    llvm::Value *emitCast(const hir::CastExpr &c);
    llvm::Value *emitCall(const hir::CallExpr &c, TypeId resultType,
                          llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitIndirectCall(const hir::IndirectCallExpr &ic, TypeId resultType,
                                  llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitBlock(const hir::BlockExpr &b, Span blockSpan = Span{},
                           llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitCriticalBlockOutlined(const hir::BlockExpr &b, Span blockSpan,
                                           llvm::Value *dstPtr, uint64_t dstAlign);
    llvm::Value *emitIf(const hir::IfExpr &ifExpr, TypeId resultType,
                        llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitWhen(const hir::WhenExpr &whenExpr, TypeId resultType,
                          llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitWhenMatch(const hir::WhenMatchExpr &wm, TypeId resultType,
                               llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitLoop(const hir::LoopExpr &loopExpr, TypeId resultType,
                          llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    bool emitParallelLoop(const hir::LoopExpr &loopExpr);
    llvm::Function *getOrDeclareParForFn();
    llvm::Value *emitBreak(const hir::BreakExpr &brk);
    llvm::Value *emitContinue(const hir::ContinueExpr &cont);
    llvm::Value *emitReturn(const hir::ReturnExpr &ret);
    llvm::Value *emitDispatch(const hir::DispatchExpr &disp, TypeId resultType,
                              llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitJump(const hir::JumpExpr &jmp);
    llvm::Value *emitDispatchAddr(const hir::DispatchAddrExpr &da);
    llvm::Value *emitAsm(const hir::AsmExpr &asmExpr, TypeId resultType);
    llvm::Value *emitPtrOffset(const hir::PtrOffsetExpr &po);
    llvm::Value *emitIntrinsic(const hir::IntrinsicExpr &intr, TypeId resultType,
                               Span intrSpan = Span{});
    llvm::Value *emitZone(const hir::ZoneExpr &ze, TypeId resultType,
                          llvm::Value *dstPtr = nullptr, uint64_t dstAlign = 0);
    llvm::Value *emitZoneOp(const hir::ZoneOpExpr &zo, TypeId resultType);

    llvm::Function *getOrEmitZoneAllocFn();
    llvm::Function *getOrEmitZoneSpillAllocFn();
    llvm::Function *getOrEmitZoneDestroyFn();
    void emitDestroyZoneLocal(hir::LocalId lid);

    llvm::LLVMContext &ctx_;
    DiagnosticEngine &diags_;
    llvm::IRBuilder<> builder_;
    std::unique_ptr<llvm::Module> module_;
    CodeGenOptions options_{};
    const SourceManager *sources_ = nullptr;

    std::unique_ptr<llvm::DIBuilder> dib_;
    llvm::DICompileUnit *diCU_ = nullptr;
    llvm::DIFile *diDefaultFile_ = nullptr;
    llvm::DIScope *currentDIScope_ = nullptr;
    std::unordered_map<FileId, llvm::DIFile *> diFiles_;
    std::unordered_map<TypeId, llvm::DIType *> diTypes_;

    const hir::Program *hirProgram_ = nullptr;
    const hir::Function *currentHirFn_ = nullptr;
    llvm::Function *currentLlvmFn_ = nullptr;

    llvm::StructType *sliceStructTy_ = nullptr;
    llvm::StructType *zoneStructTy_ = nullptr;
    llvm::StructType *zoneDtorNodeTy_ = nullptr;
    llvm::Function *zoneAllocFn_ = nullptr;
    llvm::Function *zoneSpillAllocFn_ = nullptr;
    llvm::Function *zoneDestroyFn_ = nullptr;
    llvm::StructType *errTraceFrameTy_ = nullptr;
    llvm::GlobalVariable *errTraceBufGlobal_ = nullptr;
    llvm::GlobalVariable *errTraceLenGlobal_ = nullptr;
    std::vector<llvm::StructType *> llvmRecordTypes_;
    std::vector<bool> recordFinalized_;
    std::vector<std::vector<uint32_t>> recordFieldToLlvmIdx_;

    std::vector<llvm::StructType *> llvmChoiceTypes_;
    std::vector<bool> choiceFinalized_;
    std::vector<std::vector<llvm::Type *>> choiceVariantPayloadTypes_;
    std::vector<std::vector<std::vector<uint32_t>>> choiceVariantFieldToLlvmIdx_;

    std::unordered_map<std::string, llvm::GlobalVariable *> stringGlobals_;
    uint32_t nextStrGlobalId_ = 0;

    std::vector<llvm::GlobalVariable *> llvmExternGlobals_;
    std::vector<llvm::Function *> llvmFunctions_;
    std::vector<bool> reachableFns_;
    std::vector<std::optional<CAbiSignature>> fnCAbiSigs_;
    llvm::Value *currentSRetPtr_ = nullptr;
    std::vector<llvm::Value *> localAllocas_;
    std::vector<llvm::AllocaInst *> localDropFlags_;
    bool inParallelWorker_ = false;
    bool inCriticalCodeGen_ = false;
    uint32_t nextParWorkerId_ = 0;
    uint32_t nextCriticalBlockId_ = 0;
    llvm::Function *parForFn_ = nullptr;
    std::unordered_map<TypeId, llvm::Function *> dropGlueFns_;
    std::vector<LoopTarget> loopTargets_;
    std::vector<DispatchTarget> dispatchTargets_;
    uint32_t nextDispatchTableId_ = 0;
    std::vector<DeferScope> deferStack_;
};

} // namespace stag
