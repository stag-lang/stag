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

#include "stag/CodeGen.hpp"

#include "stag/Backend.hpp"
#include "stag/BuildCache.hpp"

#include <llvm/BinaryFormat/Dwarf.h>
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DataLayout.h>
#include <llvm/IR/InlineAsm.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/MDBuilder.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/raw_ostream.h>

#include <algorithm>
#include <cassert>
#include <filesystem>
#include <limits>
#include <unordered_set>

namespace stag {

namespace {

constexpr uint32_t kZeroSizedFieldIdx = std::numeric_limits<uint32_t>::max();

} // namespace

CodeGen::CodeGen(llvm::LLVMContext &ctx, DiagnosticEngine &diags) noexcept
    : ctx_(ctx), diags_(diags), builder_(ctx) {}

llvm::Type *CodeGen::toLlvmType(TypeId type) const {
    const TypeEntry &e = types().get(type);
    switch (e.kind) {
    case TypeKind::I8:
    case TypeKind::U8:
        return llvm::Type::getInt8Ty(ctx_);
    case TypeKind::I16:
    case TypeKind::U16:
        return llvm::Type::getInt16Ty(ctx_);
    case TypeKind::I32:
    case TypeKind::U32:
        return llvm::Type::getInt32Ty(ctx_);
    case TypeKind::I64:
    case TypeKind::U64:
        return llvm::Type::getInt64Ty(ctx_);
    case TypeKind::F32:
        return llvm::Type::getFloatTy(ctx_);
    case TypeKind::F64:
        return llvm::Type::getDoubleTy(ctx_);
    case TypeKind::Bool:
        return llvm::Type::getInt1Ty(ctx_);
    case TypeKind::Pointer:
    case TypeKind::FnPtr:
        return llvm::PointerType::getUnqual(ctx_);
    case TypeKind::Str:
    case TypeKind::Slice:
        return sliceStructTy_;
    case TypeKind::Zone:
        return zoneStructTy_;
    case TypeKind::Array:
        if (types().isZeroSized(type)) {
            return llvm::Type::getVoidTy(ctx_);
        }
        return llvm::ArrayType::get(toLlvmType(e.arrayInfo.element), e.arrayInfo.length);
    case TypeKind::Vector:
        return llvm::FixedVectorType::get(toLlvmType(e.vecInfo.element), e.vecInfo.lanes);
    case TypeKind::Record: {
        const RecordDef &rec = types().getRecord(e.recordId);
        if (!rec.isOpaque && types().isZeroSized(type)) {
            return llvm::Type::getVoidTy(ctx_);
        }
        return llvmRecordTypes_[e.recordId];
    }
    case TypeKind::Choice: {
        if (types().isZeroSized(type)) {
            return llvm::Type::getVoidTy(ctx_);
        }
        const ChoiceDef &ch = types().getChoice(e.choiceId);
        if (ch.isTagOnly) {
            return llvm::Type::getInt32Ty(ctx_);
        }
        return llvmChoiceTypes_[e.choiceId];
    }
    case TypeKind::Tuple: {
        if (types().isZeroSized(type)) {
            return llvm::Type::getVoidTy(ctx_);
        }
        std::vector<llvm::Type *> fieldTys;
        for (TypeId elTy : e.tupleInfo.elements) {
            if (!types().isZeroSized(elTy)) {
                fieldTys.push_back(toLlvmType(elTy));
            }
        }
        return llvm::StructType::get(ctx_, fieldTys, /*isPacked=*/false);
    }
    case TypeKind::Unit:
    case TypeKind::Never:
    default:
        return llvm::Type::getVoidTy(ctx_);
    }
}

bool CodeGen::isLargeAggregate(TypeId type) const {
    if (types().isZeroSized(type)) {
        return false;
    }
    const TypeEntry &e = types().get(type);
    switch (e.kind) {
    case TypeKind::Record: {
        const RecordDef &rec = types().getRecord(e.recordId);
        if (rec.isOpaque) {
            return false;
        }
        break;
    }
    case TypeKind::Choice: {
        const ChoiceDef &ch = types().getChoice(e.choiceId);
        if (ch.isTagOnly) {
            return false;
        }
        break;
    }
    case TypeKind::Array:
        if (e.arrayInfo.length > 16) {
            return true;
        }
        break;
    case TypeKind::Tuple:
        break;
    default:
        return false;
    }

    llvm::Type *lty = toLlvmType(type);
    if (!lty || lty->isVoidTy()) {
        return false;
    }
    const uint64_t allocSz = module_->getDataLayout().getTypeAllocSize(lty).getFixedValue();
    return allocSz > 64ULL;
}

uint64_t CodeGen::typeAlignment(TypeId type) const {
    if (types().isZeroSized(type)) {
        return 1ULL;
    }
    if (types().isRecord(type)) {
        const RecordDef &rec = types().getRecord(types().get(type).recordId);
        if (rec.hasExplicitCLayout && rec.cAlignBytes > 0) {
            return rec.cAlignBytes;
        }
    }
    if (types().isPackedRecord(type)) {
        return 1ULL;
    }
    llvm::Type *lty = toLlvmType(type);
    if (!lty || lty->isVoidTy()) {
        return 1ULL;
    }
    return std::max<uint64_t>(1ULL, module_->getDataLayout().getABITypeAlign(lty).value());
}

bool CodeGen::usesInternalSRet(TypeId retType) const {
    return isLargeAggregate(retType);
}

bool CodeGen::usesInternalIndirectParam(TypeId paramType) const {
    return isLargeAggregate(paramType);
}

llvm::FunctionType *CodeGen::toInternalLlvmFnType(const std::vector<TypeId> &paramTypes,
                                                  TypeId returnType) const {
    std::vector<llvm::Type *> llvmParams;
    llvmParams.reserve(paramTypes.size() + 1);
    const bool hasSRet = usesInternalSRet(returnType);
    if (hasSRet) {
        llvmParams.push_back(llvm::PointerType::getUnqual(ctx_));
    }
    for (TypeId pTy : paramTypes) {
        if (types().isZeroSized(pTy)) {
            continue;
        }
        if (types().isZone(pTy) || usesInternalIndirectParam(pTy)) {
            llvmParams.push_back(llvm::PointerType::getUnqual(ctx_));
        } else {
            llvmParams.push_back(toLlvmType(pTy));
        }
    }
    llvm::Type *retTy = hasSRet ? llvm::Type::getVoidTy(ctx_) : toLlvmType(returnType);
    return llvm::FunctionType::get(retTy, llvmParams, false);
}

llvm::FunctionType *CodeGen::toLlvmFnType(const hir::Function &fn) const {
    return toInternalLlvmFnType(fn.paramTypes, fn.returnType);
}

void CodeGen::emitZeroInit(llvm::Value *dstPtr, TypeId type, uint64_t dstAlign) {
    if (isTerminated() || !dstPtr || types().isZeroSized(type)) {
        return;
    }
    llvm::Type *lty = toLlvmType(type);
    const uint64_t sz = module_->getDataLayout().getTypeAllocSize(lty).getFixedValue();
    const uint64_t al = dstAlign ? dstAlign : typeAlignment(type);
    if (sz > 64ULL || isLargeAggregate(type)) {
        builder_.CreateMemSet(dstPtr, llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0),
                              llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), sz),
                              llvm::MaybeAlign(al));
    } else {
        llvm::StoreInst *st = builder_.CreateStore(llvm::Constant::getNullValue(lty), dstPtr);
        st->setAlignment(llvm::Align(al));
    }
}

void CodeGen::emitCopyValue(llvm::Value *dstPtr, llvm::Value *srcPtr, TypeId type,
                            uint64_t dstAlign, uint64_t srcAlign) {
    if (isTerminated() || !dstPtr || !srcPtr || types().isZeroSized(type)) {
        return;
    }
    llvm::Type *lty = toLlvmType(type);
    const uint64_t dAl = dstAlign ? dstAlign : typeAlignment(type);
    const uint64_t sAl = srcAlign ? srcAlign : typeAlignment(type);
    if (isLargeAggregate(type)) {
        const uint64_t sz = module_->getDataLayout().getTypeAllocSize(lty).getFixedValue();
        builder_.CreateMemCpy(dstPtr, llvm::MaybeAlign(dAl), srcPtr, llvm::MaybeAlign(sAl),
                              llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), sz));
    } else {
        llvm::LoadInst *ld = builder_.CreateLoad(lty, srcPtr, "cp.val");
        ld->setAlignment(llvm::Align(sAl));
        llvm::StoreInst *st = builder_.CreateStore(ld, dstPtr);
        st->setAlignment(llvm::Align(dAl));
    }
}

uint32_t CodeGen::tuplePhysicalIndex(TypeId tupTy, uint32_t logicalIdx) const noexcept {
    const auto &elems = types().get(tupTy).tupleInfo.elements;
    if (logicalIdx >= elems.size() || types().isZeroSized(elems[logicalIdx])) {
        return kZeroSizedFieldIdx;
    }
    uint32_t phys = 0;
    for (uint32_t i = 0; i < logicalIdx; ++i) {
        if (!types().isZeroSized(elems[i])) {
            ++phys;
        }
    }
    return phys;
}

llvm::AllocaInst *CodeGen::createEntryAlloca(llvm::Function *fn, llvm::Type *ty,
                                             const std::string &name) {
    llvm::BasicBlock &entry = fn->getEntryBlock();
    llvm::IRBuilder<> tmp(&entry, entry.begin());
    return tmp.CreateAlloca(ty, nullptr, name);
}

bool CodeGen::isTerminated() const noexcept {
    llvm::BasicBlock *bb = builder_.GetInsertBlock();
    return bb == nullptr || (!bb->empty() && bb->back().isTerminator());
}

bool CodeGen::isAddressable(const hir::Expr &e) const noexcept {
    if (std::holds_alternative<hir::LocalRef>(e.node) ||
        std::holds_alternative<hir::GlobalRef>(e.node)) {
        return true;
    }
    if (std::holds_alternative<hir::DerefExpr>(e.node)) {
        return true;
    }
    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&e.node)) {
        return fa->autoDeref || (fa->base && isAddressable(*fa->base));
    }
    if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&e.node)) {
        return ti->autoDeref || (ti->base && isAddressable(*ti->base));
    }
    if (const auto *ix = std::get_if<hir::IndexExpr>(&e.node)) {
        if (types().isSlice(ix->containerType) || types().isStr(ix->containerType)) {
            return true;
        }
        return ix->autoDeref || (ix->base && isAddressable(*ix->base));
    }
    return false;
}

uint64_t CodeGen::computePlaceAlignment(const hir::Expr &place) const noexcept {
    const hir::Expr *cur = &place;
    while (cur != nullptr) {
        if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
            if (types().getRecord(fa->recordId).isPacked) {
                return 1;
            }
            if (fa->autoDeref) break;
            cur = fa->base.get();
        } else if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
            if (ti->autoDeref) break;
            cur = ti->base.get();
        } else if (const auto *ix = std::get_if<hir::IndexExpr>(&cur->node)) {
            if (ix->autoDeref || types().isSlice(ix->containerType) ||
                types().isStr(ix->containerType)) {
                break;
            }
            cur = ix->base.get();
        } else if (types().isPackedRecord(cur->type)) {
            return 1;
        } else {
            break;
        }
    }
    return 0;
}

void CodeGen::declareTypes(const hir::Program &program) {
    sliceStructTy_ = llvm::StructType::get(
        ctx_, {llvm::PointerType::getUnqual(ctx_), llvm::Type::getInt64Ty(ctx_)},
        /*isPacked=*/false);
    // %stag.zone = { ptr cur, ptr end, ptr spill_head, ptr dtor_head, i64 used, [4096 x i8] inline_buf }
    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);
    zoneStructTy_ = llvm::StructType::create(
        ctx_, {ptrTy, ptrTy, ptrTy, ptrTy, i64Ty, llvm::ArrayType::get(i8Ty, 4096)}, "stag.zone");
    // %stag.zone.dtor = { ptr next, ptr dtor_fn, ptr obj }
    zoneDtorNodeTy_ = llvm::StructType::create(ctx_, {ptrTy, ptrTy, ptrTy}, "stag.zone.dtor");

    const auto &recs = program.types.records();
    llvmRecordTypes_.assign(recs.size(), nullptr);
    recordFinalized_.assign(recs.size(), false);
    recordFieldToLlvmIdx_.assign(recs.size(), {});

    const auto &choices = program.types.choices();
    llvmChoiceTypes_.assign(choices.size(), nullptr);
    choiceFinalized_.assign(choices.size(), false);
    choiceVariantPayloadTypes_.assign(choices.size(), {});
    choiceVariantFieldToLlvmIdx_.assign(choices.size(), {});

    // Pass 1: create opaque named struct types so pointer-based mutual/self recursion resolves.
    for (const auto &rec : recs) {
        if (rec.isOpaque || !rec.isZeroSized) {
            llvmRecordTypes_[rec.id] =
                llvm::StructType::create(ctx_, rec.irName.empty() ? rec.name : rec.irName);
        }
    }
    for (const auto &ch : choices) {
        if (!ch.variants.empty() && !ch.isTagOnly) {
            llvmChoiceTypes_[ch.id] =
                llvm::StructType::create(ctx_, ch.irName.empty() ? ch.name : ch.irName);
        }
    }

    // Pass 2: finalize bodies in topological order so DataLayout sizes are always exact.
    for (const auto &rec : recs) {
        finalizeRecord(rec.id);
    }
    for (const auto &ch : choices) {
        finalizeChoice(ch.id);
    }
}

void CodeGen::finalizeType(TypeId tid) {
    const TypeEntry &e = types().get(tid);
    if (e.kind == TypeKind::Record) {
        finalizeRecord(e.recordId);
    } else if (e.kind == TypeKind::Choice) {
        finalizeChoice(e.choiceId);
    } else if (e.kind == TypeKind::Array) {
        finalizeType(e.arrayInfo.element);
    }
}

void CodeGen::finalizeRecord(RecordId rid) {
    if (rid >= recordFinalized_.size() || recordFinalized_[rid]) {
        return;
    }
    recordFinalized_[rid] = true;

    const RecordDef &rec = types().getRecord(rid);
    recordFieldToLlvmIdx_[rid].assign(rec.fields.size(), kZeroSizedFieldIdx);
    if (rec.isOpaque || rec.isZeroSized) {
        return;
    }

    if (rec.hasExplicitCLayout && rec.cSizeBytes > 0) {
        for (const auto &f : rec.fields) {
            if (!types().isZeroSized(f.type)) {
                finalizeType(f.type);
            }
        }
        const llvm::DataLayout &dl = module_->getDataLayout();
        const uint64_t al = std::max<uint64_t>(1ULL, rec.cAlignBytes);
        llvm::Type *slotElemTy = llvm::Type::getInt8Ty(ctx_);
        uint64_t slotBytes = 1;
        if (al >= 16 && (rec.cSizeBytes % 16ULL) == 0 &&
            dl.getABITypeAlign(llvm::Type::getInt128Ty(ctx_)).value() == 16) {
            slotElemTy = llvm::Type::getInt128Ty(ctx_);
            slotBytes = 16;
        } else if (al >= 8 && (rec.cSizeBytes % 8ULL) == 0 &&
                   dl.getABITypeAlign(llvm::Type::getInt64Ty(ctx_)).value() == 8) {
            slotElemTy = llvm::Type::getInt64Ty(ctx_);
            slotBytes = 8;
        } else if (al >= 4 && (rec.cSizeBytes % 4ULL) == 0 &&
                   dl.getABITypeAlign(llvm::Type::getInt32Ty(ctx_)).value() == 4) {
            slotElemTy = llvm::Type::getInt32Ty(ctx_);
            slotBytes = 4;
        } else if (al >= 2 && (rec.cSizeBytes % 2ULL) == 0 &&
                   dl.getABITypeAlign(llvm::Type::getInt16Ty(ctx_)).value() == 2) {
            slotElemTy = llvm::Type::getInt16Ty(ctx_);
            slotBytes = 2;
        }
        const uint64_t count = std::max<uint64_t>(1ULL, rec.cSizeBytes / slotBytes);
        llvmRecordTypes_[rid]->setBody({llvm::ArrayType::get(slotElemTy, count)},
                                       /*isPacked=*/(al == 1ULL));
        return;
    }

    if (rec.isUnion) {
        for (const auto &f : rec.fields) {
            if (!types().isZeroSized(f.type)) {
                finalizeType(f.type);
            }
        }
        const llvm::DataLayout &dl = module_->getDataLayout();
        const TypeLayout lay = computeTypeLayout(types(), rec.typeId, dl, ctx_);
        const uint64_t al = std::max<uint64_t>(1ULL, lay.align);
        llvm::Type *slotElemTy = llvm::Type::getInt8Ty(ctx_);
        uint64_t slotBytes = 1;
        if (al >= 16 && dl.getABITypeAlign(llvm::Type::getInt128Ty(ctx_)).value() == 16) {
            slotElemTy = llvm::Type::getInt128Ty(ctx_);
            slotBytes = 16;
        } else if (al >= 8 && dl.getABITypeAlign(llvm::Type::getInt64Ty(ctx_)).value() == 8) {
            slotElemTy = llvm::Type::getInt64Ty(ctx_);
            slotBytes = 8;
        } else if (al >= 4 && dl.getABITypeAlign(llvm::Type::getInt32Ty(ctx_)).value() == 4) {
            slotElemTy = llvm::Type::getInt32Ty(ctx_);
            slotBytes = 4;
        } else if (al >= 2 && dl.getABITypeAlign(llvm::Type::getInt16Ty(ctx_)).value() == 2) {
            slotElemTy = llvm::Type::getInt16Ty(ctx_);
            slotBytes = 2;
        }
        const uint64_t count = std::max<uint64_t>(1ULL, (lay.size + slotBytes - 1ULL) / slotBytes);
        llvmRecordTypes_[rid]->setBody({llvm::ArrayType::get(slotElemTy, count)},
                                       /*isPacked=*/rec.isPacked);
        return;
    }

    std::vector<llvm::Type *> llvmFields;
    llvmFields.reserve(rec.fields.size());
    for (size_t i = 0; i < rec.fields.size(); ++i) {
        if (!types().isZeroSized(rec.fields[i].type)) {
            finalizeType(rec.fields[i].type);
            recordFieldToLlvmIdx_[rid][i] = static_cast<uint32_t>(llvmFields.size());
            llvmFields.push_back(toLlvmType(rec.fields[i].type));
        }
    }
    llvmRecordTypes_[rid]->setBody(llvmFields, /*isPacked=*/rec.isPacked);
}

void CodeGen::finalizeChoice(ChoiceId cid) {
    if (cid >= choiceFinalized_.size() || choiceFinalized_[cid]) {
        return;
    }
    choiceFinalized_[cid] = true;

    const ChoiceDef &ch = types().getChoice(cid);
    choiceVariantPayloadTypes_[cid].assign(ch.variants.size(), nullptr);
    choiceVariantFieldToLlvmIdx_[cid].assign(ch.variants.size(), {});
    if (ch.variants.empty() || ch.isTagOnly) {
        return;
    }

    const llvm::DataLayout &dl = module_->getDataLayout();
    uint64_t maxPayloadBytes = 0;
    uint64_t maxAlign = 1;

    for (size_t vIdx = 0; vIdx < ch.variants.size(); ++vIdx) {
        const ChoiceVariantInfo &v = ch.variants[vIdx];
        if (v.payloadZeroSized) {
            continue;
        }
        llvm::Type *payloadTy = nullptr;
        if (v.kind == VariantKind::Tuple) {
            finalizeType(v.tuplePayloadType);
            payloadTy = toLlvmType(v.tuplePayloadType);
        } else if (v.kind == VariantKind::Record) {
            choiceVariantFieldToLlvmIdx_[cid][vIdx].assign(v.fields.size(), kZeroSizedFieldIdx);
            std::vector<llvm::Type *> fieldTys;
            fieldTys.reserve(v.fields.size());
            for (size_t fIdx = 0; fIdx < v.fields.size(); ++fIdx) {
                if (!types().isZeroSized(v.fields[fIdx].type)) {
                    finalizeType(v.fields[fIdx].type);
                    choiceVariantFieldToLlvmIdx_[cid][vIdx][fIdx] =
                        static_cast<uint32_t>(fieldTys.size());
                    fieldTys.push_back(toLlvmType(v.fields[fIdx].type));
                }
            }
            payloadTy = llvm::StructType::get(ctx_, fieldTys, /*isPacked=*/false);
        }

        if (payloadTy != nullptr) {
            choiceVariantPayloadTypes_[cid][vIdx] = payloadTy;
            const uint64_t sz = dl.getTypeAllocSize(payloadTy).getFixedValue();
            const uint64_t al = dl.getABITypeAlign(payloadTy).value();
            maxPayloadBytes = std::max(maxPayloadBytes, sz);
            maxAlign = std::max(maxAlign, al);
        }
    }

    const uint64_t slotBytes = (maxAlign >= 16ULL) ? 16ULL : 8ULL;
    llvm::Type *slotElemTy = (slotBytes == 16ULL) ? llvm::Type::getInt128Ty(ctx_)
                                                  : llvm::Type::getInt64Ty(ctx_);
    const uint64_t slotCount =
        std::max<uint64_t>(1ULL, (maxPayloadBytes + slotBytes - 1ULL) / slotBytes);
    llvm::Type *payloadArrayTy = llvm::ArrayType::get(slotElemTy, slotCount);
    llvmChoiceTypes_[cid]->setBody({llvm::Type::getInt32Ty(ctx_), payloadArrayTy},
                                   /*isPacked=*/false);
}

void CodeGen::emitTrapIf(llvm::Value *cond, const char *label) {
    if (!cond || isTerminated()) {
        return;
    }
    if (auto *ci = llvm::dyn_cast<llvm::ConstantInt>(cond)) {
        if (ci->isZero()) {
            return;
        }
    }
    llvm::BasicBlock *trapBB =
        llvm::BasicBlock::Create(ctx_, std::string(label) + ".trap", currentLlvmFn_);
    llvm::BasicBlock *okBB =
        llvm::BasicBlock::Create(ctx_, std::string(label) + ".ok", currentLlvmFn_);
    builder_.CreateCondBr(cond, trapBB, okBB);

    builder_.SetInsertPoint(trapBB);
    llvm::Function *trapFn =
        llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::trap);
    builder_.CreateCall(trapFn);
    builder_.CreateUnreachable();

    builder_.SetInsertPoint(okBB);
}

void CodeGen::initDebugInfo(const std::string &moduleName) {
    dib_.reset();
    diCU_ = nullptr;
    diDefaultFile_ = nullptr;
    currentDIScope_ = nullptr;
    diFiles_.clear();
    diTypes_.clear();

    if (!options_.debugInfo) {
        return;
    }

    const llvm::Triple triple(module_->getTargetTriple());
    if (triple.isOSWindows() && triple.isKnownWindowsMSVCEnvironment()) {
        module_->addModuleFlag(llvm::Module::Warning, "CodeView", 1);
    } else {
        module_->addModuleFlag(llvm::Module::Warning, "Dwarf Version", 4);
    }
    module_->addModuleFlag(llvm::Module::Warning, "Debug Info Version",
                           llvm::DEBUG_METADATA_VERSION);

    dib_ = std::make_unique<llvm::DIBuilder>(*module_);
    namespace fs = std::filesystem;
    fs::path p(moduleName);
    std::string fname = p.filename().string();
    std::string dir = p.parent_path().string();
    if (fname.empty()) fname = moduleName.empty() ? "module.stag" : moduleName;
    if (dir.empty()) dir = ".";
    diDefaultFile_ = dib_->createFile(fname, dir);
    diCU_ = dib_->createCompileUnit(llvm::dwarf::DW_LANG_C99, diDefaultFile_,
                                    "stagc " STAG_VERSION_STRING,
                                    /*isOptimized=*/false, "", 0);
}

llvm::DIFile *CodeGen::getOrCreateDIFile(FileId fid) {
    if (!dib_) return nullptr;
    if (auto it = diFiles_.find(fid); it != diFiles_.end()) {
        return it->second;
    }
    if (sources_ != nullptr) {
        if (const SourceFile *sf = sources_->getFile(fid)) {
            namespace fs = std::filesystem;
            fs::path p(sf->path);
            std::string fname = p.filename().string();
            std::string dir = p.parent_path().string();
            if (fname.empty()) fname = sf->path;
            if (dir.empty()) dir = ".";
            llvm::DIFile *df = dib_->createFile(fname, dir);
            diFiles_.emplace(fid, df);
            return df;
        }
    }
    diFiles_.emplace(fid, diDefaultFile_);
    return diDefaultFile_;
}

llvm::DIType *CodeGen::getOrCreateDIType(TypeId tid) {
    if (!dib_) return nullptr;
    if (auto it = diTypes_.find(tid); it != diTypes_.end()) {
        return it->second;
    }
    const auto &tr = types();
    if (tr.isError(tid) || tr.isUnit(tid) || tr.isNever(tid)) {
        return nullptr;
    }
    const llvm::DataLayout &dl = module_->getDataLayout();
    const TypeEntry &e = tr.get(tid);
    llvm::DIType *res = nullptr;

    switch (e.kind) {
    case TypeKind::I8:
        res = dib_->createBasicType("i8", 8, llvm::dwarf::DW_ATE_signed);
        break;
    case TypeKind::I16:
        res = dib_->createBasicType("i16", 16, llvm::dwarf::DW_ATE_signed);
        break;
    case TypeKind::I32:
        res = dib_->createBasicType("i32", 32, llvm::dwarf::DW_ATE_signed);
        break;
    case TypeKind::I64:
        res = dib_->createBasicType("i64", 64, llvm::dwarf::DW_ATE_signed);
        break;
    case TypeKind::U8:
        res = dib_->createBasicType("u8", 8, llvm::dwarf::DW_ATE_unsigned);
        break;
    case TypeKind::U16:
        res = dib_->createBasicType("u16", 16, llvm::dwarf::DW_ATE_unsigned);
        break;
    case TypeKind::U32:
        res = dib_->createBasicType("u32", 32, llvm::dwarf::DW_ATE_unsigned);
        break;
    case TypeKind::U64:
        res = dib_->createBasicType("u64", 64, llvm::dwarf::DW_ATE_unsigned);
        break;
    case TypeKind::F32:
        res = dib_->createBasicType("f32", 32, llvm::dwarf::DW_ATE_float);
        break;
    case TypeKind::F64:
        res = dib_->createBasicType("f64", 64, llvm::dwarf::DW_ATE_float);
        break;
    case TypeKind::Bool:
        res = dib_->createBasicType("bool", 8, llvm::dwarf::DW_ATE_boolean);
        break;
    case TypeKind::Pointer: {
        const uint64_t ptrBits = dl.getPointerSizeInBits(0);
        llvm::DIType *pointee = getOrCreateDIType(e.ptrInfo.pointee);
        res = dib_->createPointerType(pointee, ptrBits);
        break;
    }
    case TypeKind::FnPtr: {
        const uint64_t ptrBits = dl.getPointerSizeInBits(0);
        llvm::DISubroutineType *sub =
            createDISubroutineType(e.fnPtrInfo.params, e.fnPtrInfo.returnType);
        res = dib_->createPointerType(sub, ptrBits);
        break;
    }
    case TypeKind::Str:
    case TypeKind::Slice: {
        const uint64_t ptrBits = dl.getPointerSizeInBits(0);
        const uint64_t szBits = dl.getTypeAllocSizeInBits(sliceStructTy_).getFixedValue();
        const uint32_t alignBits =
            static_cast<uint32_t>(dl.getABITypeAlign(sliceStructTy_).value() * 8ULL);
        llvm::DIType *elemDI = (e.kind == TypeKind::Str)
                                   ? getOrCreateDIType(TypeRegistry::kU8)
                                   : getOrCreateDIType(e.sliceInfo.element);
        llvm::DIType *ptrFieldTy = dib_->createPointerType(elemDI, ptrBits);
        llvm::DIType *lenFieldTy = getOrCreateDIType(TypeRegistry::kI64);
        const llvm::StructLayout *sl = dl.getStructLayout(sliceStructTy_);
        llvm::Metadata *elems[2] = {
            dib_->createMemberType(diCU_, "ptr", diDefaultFile_, 0, ptrBits,
                                   static_cast<uint32_t>(ptrBits), sl->getElementOffsetInBits(0),
                                   llvm::DINode::FlagZero, ptrFieldTy),
            dib_->createMemberType(diCU_, "len", diDefaultFile_, 0, 64, 64,
                                   sl->getElementOffsetInBits(1), llvm::DINode::FlagZero,
                                   lenFieldTy),
        };
        res = dib_->createStructType(diCU_, tr.format(tid), diDefaultFile_, 0, szBits, alignBits,
                                     llvm::DINode::FlagZero, nullptr, dib_->getOrCreateArray(elems));
        break;
    }
    case TypeKind::Array: {
        if (tr.isZeroSized(tid)) {
            res = dib_->createBasicType(tr.format(tid), 8, llvm::dwarf::DW_ATE_unsigned);
            break;
        }
        llvm::Type *arrTy = toLlvmType(tid);
        const uint64_t szBits = dl.getTypeAllocSizeInBits(arrTy).getFixedValue();
        const uint32_t alignBits =
            static_cast<uint32_t>(dl.getABITypeAlign(arrTy).value() * 8ULL);
        llvm::DIType *elemDI = getOrCreateDIType(e.arrayInfo.element);
        llvm::Metadata *subrange = dib_->getOrCreateSubrange(0, static_cast<int64_t>(e.arrayInfo.length));
        res = dib_->createArrayType(szBits, alignBits, elemDI, dib_->getOrCreateArray({subrange}));
        break;
    }
    case TypeKind::Vector: {
        llvm::Type *vecTy = toLlvmType(tid);
        const uint64_t szBits = dl.getTypeAllocSizeInBits(vecTy).getFixedValue();
        const uint32_t alignBits =
            static_cast<uint32_t>(dl.getABITypeAlign(vecTy).value() * 8ULL);
        llvm::DIType *elemDI = getOrCreateDIType(e.vecInfo.element);
        llvm::Metadata *subrange =
            dib_->getOrCreateSubrange(0, static_cast<int64_t>(e.vecInfo.lanes));
        res = dib_->createVectorType(szBits, alignBits, elemDI, dib_->getOrCreateArray({subrange}));
        break;
    }
    case TypeKind::Record: {
        const RecordDef &rec = tr.getRecord(e.recordId);
        llvm::DIFile *rf = getOrCreateDIFile(rec.span.fileId);
        const uint32_t line =
            sources_ ? sources_->getLineCol(rec.span.fileId, rec.span.begin).line : 1;
        if (rec.isOpaque || rec.isZeroSized) {
            res = dib_->createForwardDecl(llvm::dwarf::DW_TAG_structure_type, rec.name, diCU_, rf,
                                          line);
            break;
        }
        llvm::StructType *stTy = llvmRecordTypes_[e.recordId];
        const uint64_t szBits = dl.getTypeAllocSizeInBits(stTy).getFixedValue();
        const uint32_t alignBits =
            rec.isPacked ? 8U : static_cast<uint32_t>(dl.getABITypeAlign(stTy).value() * 8ULL);
        // Insert a forward placeholder in cache first to break self-referential pointer cycles.
        llvm::DICompositeType *fwd = dib_->createReplaceableCompositeType(
            rec.isUnion ? llvm::dwarf::DW_TAG_union_type : llvm::dwarf::DW_TAG_structure_type,
            rec.name, diCU_, rf, line, 0, szBits, alignBits);
        diTypes_[tid] = fwd;

        std::vector<llvm::Metadata *> members;
        const llvm::StructLayout *sl = dl.getStructLayout(stTy);
        for (size_t i = 0; i < rec.fields.size(); ++i) {
            if (tr.isZeroSized(rec.fields[i].type)) continue;
            llvm::DIType *fDI = getOrCreateDIType(rec.fields[i].type);
            llvm::Type *fLlvmTy = toLlvmType(rec.fields[i].type);
            const uint64_t fSzBits = dl.getTypeAllocSizeInBits(fLlvmTy).getFixedValue();
            const uint32_t fAlBits =
                rec.isPacked ? 8U
                             : static_cast<uint32_t>(dl.getABITypeAlign(fLlvmTy).value() * 8ULL);
            const uint64_t offBits =
                rec.hasExplicitCLayout
                    ? rec.fields[i].cTotalBitOffset
                    : (rec.isUnion ? 0ULL
                                   : sl->getElementOffsetInBits(recordFieldToLlvmIdx_[e.recordId][i]));
            members.push_back(dib_->createMemberType(diCU_, rec.fields[i].name, rf, line, fSzBits,
                                                     fAlBits, offBits, llvm::DINode::FlagZero,
                                                     fDI));
        }
        llvm::DICompositeType *finalTy =
            rec.isUnion
                ? dib_->createUnionType(diCU_, rec.name, rf, line, szBits, alignBits,
                                        llvm::DINode::FlagZero, dib_->getOrCreateArray(members))
                : dib_->createStructType(diCU_, rec.name, rf, line, szBits, alignBits,
                                         llvm::DINode::FlagZero, nullptr,
                                         dib_->getOrCreateArray(members));
        dib_->replaceTemporary(llvm::TempDIType(fwd), finalTy);
        diTypes_[tid] = finalTy;
        return finalTy;
    }
    case TypeKind::Choice: {
        const ChoiceDef &ch = tr.getChoice(e.choiceId);
        if (ch.isTagOnly) {
            res = dib_->createBasicType(ch.name, 32, llvm::dwarf::DW_ATE_unsigned);
            break;
        }
        if (tr.isZeroSized(tid)) {
            res = dib_->createBasicType(ch.name, 8, llvm::dwarf::DW_ATE_unsigned);
            break;
        }
        llvm::StructType *chTy = llvmChoiceTypes_[e.choiceId];
        const uint64_t szBits = dl.getTypeAllocSizeInBits(chTy).getFixedValue();
        const uint32_t alignBits =
            static_cast<uint32_t>(dl.getABITypeAlign(chTy).value() * 8ULL);
        llvm::DIFile *cf = getOrCreateDIFile(ch.span.fileId);
        const uint32_t line =
            sources_ ? sources_->getLineCol(ch.span.fileId, ch.span.begin).line : 1;
        llvm::DIType *tagDI = dib_->createBasicType("u32", 32, llvm::dwarf::DW_ATE_unsigned);
        llvm::Metadata *tagMem = dib_->createMemberType(diCU_, "__tag", cf, line, 32, 32, 0,
                                                        llvm::DINode::FlagZero, tagDI);
        res = dib_->createStructType(diCU_, ch.name, cf, line, szBits, alignBits,
                                     llvm::DINode::FlagZero, nullptr,
                                     dib_->getOrCreateArray({tagMem}));
        break;
    }
    case TypeKind::Tuple: {
        if (tr.isZeroSized(tid)) {
            res = dib_->createBasicType(tr.format(tid), 8, llvm::dwarf::DW_ATE_unsigned);
            break;
        }
        auto *tupTy = llvm::cast<llvm::StructType>(toLlvmType(tid));
        const llvm::StructLayout *sl = dl.getStructLayout(tupTy);
        const uint64_t szBits = dl.getTypeAllocSizeInBits(tupTy).getFixedValue();
        const uint32_t alignBits =
            static_cast<uint32_t>(dl.getABITypeAlign(tupTy).value() * 8ULL);
        std::vector<llvm::Metadata *> members;
        for (uint32_t i = 0; i < e.tupleInfo.elements.size(); ++i) {
            const uint32_t phys = tuplePhysicalIndex(tid, i);
            if (phys == kZeroSizedFieldIdx) continue;
            llvm::DIType *elDI = getOrCreateDIType(e.tupleInfo.elements[i]);
            if (!elDI) continue;
            const uint64_t offBits = sl->getElementOffsetInBits(phys);
            members.push_back(dib_->createMemberType(diCU_, std::to_string(i), diDefaultFile_, 1,
                                                     elDI->getSizeInBits(), elDI->getAlignInBits(),
                                                     offBits, llvm::DINode::FlagZero, elDI));
        }
        res = dib_->createStructType(diCU_, tr.format(tid), diDefaultFile_, 1, szBits, alignBits,
                                     llvm::DINode::FlagZero, nullptr,
                                     dib_->getOrCreateArray(members));
        break;
    }
    case TypeKind::Zone: {
        res = dib_->createPointerType(nullptr, dl.getPointerSizeInBits(0));
        break;
    }
    default:
        return nullptr;
    }

    diTypes_[tid] = res;
    return res;
}

llvm::DISubroutineType *CodeGen::createDISubroutineType(const std::vector<TypeId> &params,
                                                        TypeId ret) {
    std::vector<llvm::Metadata *> sigTys;
    sigTys.push_back(getOrCreateDIType(ret));
    for (TypeId p : params) {
        if (!types().isZeroSized(p)) {
            sigTys.push_back(getOrCreateDIType(p));
        }
    }
    return dib_->createSubroutineType(dib_->getOrCreateTypeArray(sigTys));
}

void CodeGen::setDebugLoc(Span span) {
    if (!dib_ || !currentDIScope_) {
        return;
    }
    uint32_t line = 1;
    uint32_t col = 1;
    if (sources_ != nullptr && span.fileId != kInvalidFileId) {
        const LineCol lc = sources_->getLineCol(span.fileId, span.begin);
        line = std::max<uint32_t>(1U, lc.line);
        col = std::max<uint32_t>(1U, lc.column);
    }
    builder_.SetCurrentDebugLocation(llvm::DILocation::get(ctx_, line, col, currentDIScope_));
}

void CodeGen::emitDebugLocalDeclare(const hir::LocalDecl &loc, llvm::Value *slot,
                                    uint32_t argNo) {
    if (!dib_ || !currentDIScope_ || !slot || loc.name.empty() || loc.name == "_") {
        return;
    }
    llvm::DIType *diTy = getOrCreateDIType(loc.type);
    if (!diTy) {
        return;
    }
    llvm::DIFile *df = getOrCreateDIFile(loc.span.fileId);
    uint32_t line = 1;
    uint32_t col = 1;
    if (sources_ != nullptr && loc.span.fileId != kInvalidFileId) {
        const LineCol lc = sources_->getLineCol(loc.span.fileId, loc.span.begin);
        line = std::max<uint32_t>(1U, lc.line);
        col = std::max<uint32_t>(1U, lc.column);
    }
    llvm::DILocalVariable *var =
        (argNo > 0)
            ? dib_->createParameterVariable(currentDIScope_, loc.name, argNo, df, line, diTy, true)
            : dib_->createAutoVariable(currentDIScope_, loc.name, df, line, diTy, true);
    llvm::DILocation *dl = llvm::DILocation::get(ctx_, line, col, currentDIScope_);
    dib_->insertDeclare(slot, var, dib_->createExpression(), dl, builder_.GetInsertBlock());
}

std::unique_ptr<llvm::Module> CodeGen::emitModule(const hir::Program &program,
                                                  const std::string &moduleName,
                                                  const std::string &targetTriple,
                                                  const CodeGenOptions &options,
                                                  const SourceManager *sources) {
    hirProgram_ = &program;
    options_ = options;
    sources_ = sources;
    module_ = std::make_unique<llvm::Module>(moduleName, ctx_);
    llvmExternGlobals_.clear();
    llvmFunctions_.clear();
    fnCAbiSigs_.clear();
    currentSRetPtr_ = nullptr;
    stringGlobals_.clear();
    dropGlueFns_.clear();
    localDropFlags_.clear();
    zoneAllocFn_ = nullptr;
    zoneSpillAllocFn_ = nullptr;
    zoneDestroyFn_ = nullptr;
    inParallelWorker_ = false;
    nextParWorkerId_ = 0;
    parForFn_ = nullptr;
    nextStrGlobalId_ = 0;

    if (!configureModuleTarget(*module_, targetTriple, diags_)) {
        return nullptr;
    }

    initDebugInfo(moduleName);
    declareTypes(program);

    // Whole-program reachability tree-shaking for standalone executables:
    // skip codegen/optimization of unreachable non-extern library functions and internalize
    // non-exported functions so LLVM IPO (Inliner, IPSCCP, DeadArgElim, GlobalDCE) can
    // optimize aggressively for both compile speed and runtime throughput.
    reachableFns_.assign(program.functions.size(), true);
    if (options_.wholeProgramExecutable) {
        reachableFns_.assign(program.functions.size(), false);
        std::vector<hir::FnId> worklist;
        std::unordered_set<TypeId> scannedDropTypes;

        auto markFn = [&](hir::FnId id) {
            if (id < reachableFns_.size() && !reachableFns_[id]) {
                reachableFns_[id] = true;
                worklist.push_back(id);
            }
        };
        auto scanDropType = [&](TypeId tid, auto &&self) -> void {
            if (!scannedDropTypes.insert(tid).second) return;
            if (auto it = program.dropImplFns.find(tid); it != program.dropImplFns.end()) {
                markFn(it->second);
            }
            const TypeEntry &e = program.types.get(tid);
            switch (e.kind) {
            case TypeKind::Array:
                self(e.arrayInfo.element, self);
                break;
            case TypeKind::Tuple:
                for (TypeId el : e.tupleInfo.elements) self(el, self);
                break;
            case TypeKind::Record: {
                const RecordDef &rec = program.types.getRecord(e.recordId);
                if (!rec.isOpaque && !rec.hasCycle) {
                    for (const auto &f : rec.fields) self(f.type, self);
                }
                break;
            }
            case TypeKind::Choice: {
                const ChoiceDef &ch = program.types.getChoice(e.choiceId);
                if (!ch.hasCycle) {
                    for (const auto &v : ch.variants) {
                        if (v.kind == VariantKind::Tuple) {
                            self(v.tuplePayloadType, self);
                        } else if (v.kind == VariantKind::Record) {
                            for (const auto &f : v.fields) self(f.type, self);
                        }
                    }
                }
                break;
            }
            default:
                break;
            }
        };
        auto scanConstVal = [&](const ConstValue &cv, auto &&self) -> void {
            if (cv.kind == ConstKind::FnPtr) {
                markFn(cv.fnId);
            }
            for (const auto &el : cv.elements) {
                self(el, self);
            }
        };
        auto scanExpr = [&](const hir::Expr &e, auto &&self) -> void {
            scanDropType(e.type, scanDropType);
            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::FnRef>) {
                        markFn(n.fn);
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        markFn(n.callee);
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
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
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        if (n.target) self(*n.target, self);
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr> ||
                                         std::is_same_v<T, hir::ReturnExpr>) {
                        if (n.value) self(*n.value, self);
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &in : n.inputs) {
                            if (in) self(*in, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        if (n.base) self(*n.base, self);
                        if (n.offset) self(*n.offset, self);
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        scanDropType(n.elemType, scanDropType);
                        for (const auto &a : n.args) {
                            if (a) self(*a, self);
                        }
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        if (n.body) self(*n.body, self);
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        scanDropType(n.elemType, scanDropType);
                        if (n.arg0) self(*n.arg0, self);
                        if (n.arg1) self(*n.arg1, self);
                    }
                },
                e.node);
        };

        if (options_.testMode) {
            for (const auto &t : program.tests) markFn(t.fnId);
        } else if (program.mainFn != hir::kInvalidFnId) {
            markFn(program.mainFn);
        }
        for (const auto &fn : program.functions) {
            if (fn.isExtern && fn.hasBody) {
                markFn(fn.id);
            }
        }
        for (const auto &g : program.externGlobals) {
            scanDropType(g.type, scanDropType);
            if (g.init.has_value()) {
                scanConstVal(*g.init, scanConstVal);
            }
        }
        for (size_t wi = 0; wi < worklist.size(); ++wi) {
            const hir::Function &fn = program.functions[worklist[wi]];
            scanDropType(fn.returnType, scanDropType);
            for (TypeId pt : fn.paramTypes) scanDropType(pt, scanDropType);
            for (const auto &loc : fn.locals) scanDropType(loc.type, scanDropType);
            if (fn.body) scanExpr(*fn.body, scanExpr);
        }
    }

    declareFunctions(program);
    if (diags_.hasErrors()) {
        return nullptr;
    }
    declareExternGlobals(program);
    if (diags_.hasErrors()) {
        return nullptr;
    }

    for (const auto &fn : program.functions) {
        if (fn.hasBody && (!options_.wholeProgramExecutable || reachableFns_[fn.id])) {
            emitFunctionBody(program, fn);
        }
    }
    if (diags_.hasErrors()) {
        return nullptr;
    }

    builder_.SetCurrentDebugLocation(llvm::DebugLoc());
    const bool storeRtArgs = (module_->getNamedGlobal("__stag_rt_argc") != nullptr ||
                              module_->getNamedGlobal("__stag_rt_argv") != nullptr);
    if (options_.testMode) {
        emitTestRunnerMain(program, storeRtArgs);
    } else if (program.mainFn != hir::kInvalidFnId) {
        const hir::Function &mainHir = program.functions[program.mainFn];
        const bool passArgs = !mainHir.paramTypes.empty();
        if (mainHir.returnType != TypeRegistry::kI32 || passArgs || storeRtArgs) {
            emitMainWrapper(llvmFunctions_[program.mainFn], mainHir.returnType, passArgs,
                            storeRtArgs);
        }
    }

    if (dib_) {
        dib_->finalize();
    }

    std::string verifyErr;
    llvm::raw_string_ostream verifyOs(verifyErr);
    if (llvm::verifyModule(*module_, &verifyOs)) {
        verifyOs.flush();
        diags_.error("E9001", "internal compiler error: generated LLVM IR failed verification:\n" +
                                  verifyErr,
                     Span{});
        return nullptr;
    }

    return std::move(module_);
}

llvm::Constant *CodeGen::buildPackedStructConstant(
    llvm::StructType *layoutTy, const std::vector<llvm::Constant *> &fieldConsts) {
    bool exactMatch = (fieldConsts.size() == layoutTy->getNumElements());
    if (exactMatch) {
        for (size_t i = 0; i < fieldConsts.size(); ++i) {
            if (fieldConsts[i]->getType() != layoutTy->getElementType(static_cast<unsigned>(i))) {
                exactMatch = false;
                break;
            }
        }
    }
    if (exactMatch) {
        return llvm::ConstantStruct::get(layoutTy, fieldConsts);
    }

    const llvm::DataLayout &dl = module_->getDataLayout();
    const llvm::StructLayout *sl = dl.getStructLayout(layoutTy);
    const uint64_t totalSize = dl.getTypeAllocSize(layoutTy).getFixedValue();
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);

    std::vector<llvm::Constant *> packedElems;
    uint64_t curOff = 0;
    for (size_t i = 0; i < fieldConsts.size(); ++i) {
        const uint64_t fOff = sl->getElementOffset(static_cast<unsigned>(i));
        if (fOff > curOff) {
            llvm::Type *padTy = llvm::ArrayType::get(i8Ty, fOff - curOff);
            packedElems.push_back(llvm::ConstantAggregateZero::get(padTy));
            curOff = fOff;
        }
        packedElems.push_back(fieldConsts[i]);
        curOff += dl.getTypeAllocSize(fieldConsts[i]->getType()).getFixedValue();
    }
    if (totalSize > curOff) {
        llvm::Type *padTy = llvm::ArrayType::get(i8Ty, totalSize - curOff);
        packedElems.push_back(llvm::ConstantAggregateZero::get(padTy));
    }
    return llvm::ConstantStruct::getAnon(ctx_, packedElems, /*Packed=*/true);
}

llvm::Constant *CodeGen::constValueToLlvm(const ConstValue &cv, TypeId expectedType) {
    const auto &tr = types();
    if (tr.isZeroSized(expectedType)) {
        return llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0);
    }
    switch (cv.kind) {
    case ConstKind::Bool:
        return llvm::ConstantInt::get(llvm::Type::getInt1Ty(ctx_), cv.boolVal ? 1 : 0);
    case ConstKind::Int:
        return llvm::ConstantInt::get(toLlvmType(expectedType), cv.intBits,
                                      tr.isSignedInt(expectedType));
    case ConstKind::Float:
        return llvm::ConstantFP::get(toLlvmType(expectedType), cv.floatVal);
    case ConstKind::Str:
        return emitStrConstConstant(cv.strVal);
    case ConstKind::NullPtr:
        return llvm::ConstantPointerNull::get(llvm::PointerType::getUnqual(ctx_));
    case ConstKind::FnPtr:
        return llvmFunctions_[cv.fnId];
    case ConstKind::Array: {
        const TypeEntry &e = tr.get(expectedType);
        const TypeId elemTy = e.arrayInfo.element;
        llvm::Type *elemLlvmTy = toLlvmType(elemTy);
        std::vector<llvm::Constant *> elems;
        elems.reserve(cv.elements.size());
        bool allSameType = true;
        for (const auto &el : cv.elements) {
            llvm::Constant *c = constValueToLlvm(el, elemTy);
            if (c->getType() != elemLlvmTy) {
                allSameType = false;
            }
            elems.push_back(c);
        }
        if (allSameType) {
            auto *arrTy = llvm::cast<llvm::ArrayType>(toLlvmType(expectedType));
            return llvm::ConstantArray::get(arrTy, elems);
        }
        return llvm::ConstantStruct::getAnon(ctx_, elems, /*Packed=*/true);
    }
    case ConstKind::Record: {
        const RecordId rid = tr.get(expectedType).recordId;
        const RecordDef &rec = tr.getRecord(rid);
        llvm::StructType *recTy = llvmRecordTypes_[rid];
        const llvm::DataLayout &dl = module_->getDataLayout();
        if (rec.isUnion) {
            const uint64_t totalSize = dl.getTypeAllocSize(recTy).getFixedValue();
            if (cv.activeIndex < rec.fields.size() && cv.activeIndex < cv.elements.size() &&
                !tr.isZeroSized(rec.fields[cv.activeIndex].type)) {
                llvm::Constant *activeConst =
                    constValueToLlvm(cv.elements[cv.activeIndex], rec.fields[cv.activeIndex].type);
                const uint64_t activeSize =
                    dl.getTypeAllocSize(activeConst->getType()).getFixedValue();
                std::vector<llvm::Constant *> elems;
                elems.push_back(activeConst);
                if (totalSize > activeSize) {
                    llvm::Type *padTy =
                        llvm::ArrayType::get(llvm::Type::getInt8Ty(ctx_), totalSize - activeSize);
                    elems.push_back(llvm::ConstantAggregateZero::get(padTy));
                }
                return llvm::ConstantStruct::getAnon(ctx_, elems, /*Packed=*/true);
            }
            return llvm::ConstantAggregateZero::get(recTy);
        }
        std::vector<llvm::Constant *> fieldConsts;
        for (size_t i = 0; i < rec.fields.size(); ++i) {
            if (recordFieldToLlvmIdx_[rid][i] == kZeroSizedFieldIdx) continue;
            if (i < cv.elements.size()) {
                fieldConsts.push_back(constValueToLlvm(cv.elements[i], rec.fields[i].type));
            } else {
                fieldConsts.push_back(llvm::Constant::getNullValue(toLlvmType(rec.fields[i].type)));
            }
        }
        return buildPackedStructConstant(recTy, fieldConsts);
    }
    case ConstKind::Tuple: {
        auto *tupTy = llvm::cast<llvm::StructType>(toLlvmType(expectedType));
        const auto &elTypes = tr.get(expectedType).tupleInfo.elements;
        std::vector<llvm::Constant *> elemConsts;
        for (uint32_t i = 0; i < elTypes.size(); ++i) {
            if (tuplePhysicalIndex(expectedType, i) == kZeroSizedFieldIdx) continue;
            if (i < cv.elements.size()) {
                elemConsts.push_back(constValueToLlvm(cv.elements[i], elTypes[i]));
            } else {
                elemConsts.push_back(llvm::Constant::getNullValue(toLlvmType(elTypes[i])));
            }
        }
        return llvm::ConstantStruct::get(tupTy, elemConsts);
    }
    case ConstKind::Choice: {
        const ChoiceId cid = tr.get(expectedType).choiceId;
        const ChoiceDef &ch = tr.getChoice(cid);
        llvm::Constant *tagConst =
            llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), cv.activeIndex);
        if (ch.isTagOnly) {
            return tagConst;
        }
        llvm::StructType *choiceTy = llvmChoiceTypes_[cid];
        const llvm::DataLayout &dl = module_->getDataLayout();
        const llvm::StructLayout *sl = dl.getStructLayout(choiceTy);
        const uint64_t payloadOff = sl->getElementOffset(1);
        const uint64_t totalSize = dl.getTypeAllocSize(choiceTy).getFixedValue();
        llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);

        llvm::Constant *payloadConst = nullptr;
        if (cv.activeIndex < ch.variants.size()) {
            const ChoiceVariantInfo &vInfo = ch.variants[cv.activeIndex];
            if (!vInfo.payloadZeroSized) {
                if (vInfo.kind == VariantKind::Tuple && !cv.elements.empty()) {
                    payloadConst = constValueToLlvm(cv.elements[0], vInfo.tuplePayloadType);
                } else if (vInfo.kind == VariantKind::Record) {
                    auto *varStructTy =
                        llvm::cast<llvm::StructType>(choiceVariantPayloadTypes_[cid][cv.activeIndex]);
                    std::vector<llvm::Constant *> fConsts;
                    for (size_t i = 0; i < vInfo.fields.size(); ++i) {
                        if (choiceVariantFieldToLlvmIdx_[cid][cv.activeIndex][i] ==
                            kZeroSizedFieldIdx) {
                            continue;
                        }
                        if (i < cv.elements.size()) {
                            fConsts.push_back(
                                constValueToLlvm(cv.elements[i], vInfo.fields[i].type));
                        } else {
                            fConsts.push_back(
                                llvm::Constant::getNullValue(toLlvmType(vInfo.fields[i].type)));
                        }
                    }
                    payloadConst = buildPackedStructConstant(varStructTy, fConsts);
                }
            }
        }

        std::vector<llvm::Constant *> packedElems;
        packedElems.push_back(tagConst);
        uint64_t curOff = 4;
        if (payloadConst != nullptr) {
            if (payloadOff > curOff) {
                llvm::Type *padTy = llvm::ArrayType::get(i8Ty, payloadOff - curOff);
                packedElems.push_back(llvm::ConstantAggregateZero::get(padTy));
                curOff = payloadOff;
            }
            packedElems.push_back(payloadConst);
            curOff += dl.getTypeAllocSize(payloadConst->getType()).getFixedValue();
        }
        if (totalSize > curOff) {
            llvm::Type *padTy = llvm::ArrayType::get(i8Ty, totalSize - curOff);
            packedElems.push_back(llvm::ConstantAggregateZero::get(padTy));
        }
        return llvm::ConstantStruct::getAnon(ctx_, packedElems, /*Packed=*/true);
    }
    case ConstKind::Unit:
    case ConstKind::Error:
        break;
    }
    return llvm::Constant::getNullValue(toLlvmType(expectedType));
}

void CodeGen::declareExternGlobals(const hir::Program &program) {
    llvmExternGlobals_.assign(program.externGlobals.size(), nullptr);
    const llvm::DataLayout &dl = module_->getDataLayout();
    for (const auto &g : program.externGlobals) {
        const std::string symName = g.irName.empty() ? g.name : g.irName;
        if (g.isExtern) {
            if (llvm::GlobalVariable *existing = module_->getNamedGlobal(symName)) {
                llvmExternGlobals_[g.id] = existing;
                continue;
            }
            llvm::Type *ty = toLlvmType(g.type);
            if (ty->isVoidTy()) {
                ty = llvm::Type::getInt8Ty(ctx_);
            }
            // Internal runtime startup globals populated by `main(argc, argv)` for `kit::args`.
            if (symName == "__stag_rt_argc" || symName == "__stag_rt_argv") {
                auto *gv = new llvm::GlobalVariable(
                    *module_, ty, /*isConstant=*/false, llvm::GlobalValue::InternalLinkage,
                    llvm::Constant::getNullValue(ty), symName);
                llvmExternGlobals_[g.id] = gv;
                continue;
            }
            // External C globals may be mutated by foreign code even when bound as read-only
            // `extern let` in Stag, so keep `isConstant=false` in LLVM IR while Sema enforces
            // immutability on the Stag side.
            auto *gv = new llvm::GlobalVariable(*module_, ty, /*isConstant=*/false,
                                                llvm::GlobalValue::ExternalLinkage,
                                                /*Initializer=*/nullptr, symName);
            llvmExternGlobals_[g.id] = gv;
        } else {
            llvm::Type *canonicalTy = toLlvmType(g.type);
            if (canonicalTy->isVoidTy()) {
                canonicalTy = llvm::Type::getInt8Ty(ctx_);
            }
            llvm::Constant *initConst = g.init.has_value()
                                            ? constValueToLlvm(*g.init, g.type)
                                            : llvm::Constant::getNullValue(canonicalTy);
            const auto linkage = g.isInternal ? llvm::GlobalValue::InternalLinkage
                                              : llvm::GlobalValue::ExternalLinkage;
            auto *gv = new llvm::GlobalVariable(*module_, initConst->getType(),
                                                /*isConstant=*/!g.isMutable, linkage, initConst,
                                                symName);
            if (types().isPackedRecord(g.type)) {
                gv->setAlignment(llvm::Align(1));
            } else {
                gv->setAlignment(dl.getABITypeAlign(canonicalTy));
            }
            llvmExternGlobals_[g.id] = gv;
        }
    }
}

void CodeGen::applyCAbiAttrs(llvm::AttributeList &attrs, const CAbiSignature &sig,
                             bool isCallSite) {
    // Return scalar extension attribute (signext / zeroext).
    if (sig.ret.kind == CAbiPassKind::Direct) {
        if (sig.ret.scalarExt == CAbiScalarExt::SignExt) {
            attrs = attrs.addRetAttribute(ctx_, llvm::Attribute::SExt);
        } else if (sig.ret.scalarExt == CAbiScalarExt::ZeroExt) {
            attrs = attrs.addRetAttribute(ctx_, llvm::Attribute::ZExt);
        }
    }

    unsigned llvmParamIdx = 0;
    if (sig.ret.kind == CAbiPassKind::SRet) {
        llvm::AttrBuilder ab(ctx_);
        ab.addStructRetAttr(sig.ret.originalLlvmType);
        ab.addAttribute(llvm::Attribute::NoAlias);
        ab.addAlignmentAttr(llvm::Align(sig.ret.align));
        attrs = attrs.addParamAttributes(ctx_, 0, ab);
        llvmParamIdx = 1;
    }

    const size_t limit = isCallSite ? sig.params.size() : sig.fixedParamCount;
    for (size_t i = 0; i < limit && i < sig.params.size(); ++i) {
        const CAbiArgInfo &p = sig.params[i];
        if (p.padInRegBefore) {
            llvm::AttrBuilder padAb(ctx_);
            padAb.addAttribute(llvm::Attribute::InReg);
            attrs = attrs.addParamAttributes(ctx_, llvmParamIdx, padAb);
            llvmParamIdx += 1;
        }
        switch (p.kind) {
        case CAbiPassKind::Ignore:
            break;
        case CAbiPassKind::Direct: {
            llvm::AttrBuilder ab(ctx_);
            if (p.scalarExt == CAbiScalarExt::SignExt) {
                ab.addAttribute(llvm::Attribute::SExt);
            } else if (p.scalarExt == CAbiScalarExt::ZeroExt) {
                ab.addAttribute(llvm::Attribute::ZExt);
            }
            if (p.inReg) {
                ab.addAttribute(llvm::Attribute::InReg);
            }
            if (ab.hasAttributes()) {
                attrs = attrs.addParamAttributes(ctx_, llvmParamIdx, ab);
            }
            llvmParamIdx += 1;
            break;
        }
        case CAbiPassKind::Coerce:
            for (size_t k = 0; k < p.coercedTypes.size(); ++k) {
                if (p.alignStack > 0) {
                    llvm::AttrBuilder ab(ctx_);
                    ab.addStackAlignmentAttr(llvm::Align(p.alignStack));
                    attrs = attrs.addParamAttributes(ctx_, llvmParamIdx, ab);
                }
                llvmParamIdx += 1;
            }
            break;
        case CAbiPassKind::Indirect: {
            llvm::AttrBuilder ab(ctx_);
            if (p.useByVal) {
                const uint64_t bvAlign = p.byValAlign > 0 ? p.byValAlign : p.align;
                ab.addByValAttr(p.originalLlvmType);
                ab.addAlignmentAttr(llvm::Align(bvAlign));
            } else if (p.align > 0) {
                ab.addAlignmentAttr(llvm::Align(p.align));
            }
            if (ab.hasAttributes()) {
                attrs = attrs.addParamAttributes(ctx_, llvmParamIdx, ab);
            }
            llvmParamIdx += 1;
            break;
        }
        case CAbiPassKind::SRet:
            llvmParamIdx += 1;
            break;
        }
    }
}

void CodeGen::declareFunctions(const hir::Program &program) {
    llvmFunctions_.assign(program.functions.size(), nullptr);
    fnCAbiSigs_.assign(program.functions.size(), std::nullopt);

    const llvm::Triple triple(module_->getTargetTriple());
    const llvm::DataLayout &dl = module_->getDataLayout();

    for (const auto &fn : program.functions) {
        if (options_.wholeProgramExecutable && !fn.isExtern && fn.hasBody &&
            !reachableFns_[fn.id]) {
            continue;
        }
        llvm::FunctionType *fnTy = nullptr;

        if (fn.isExtern) {
            std::string abiErr;
            auto sigOpt = classifyCAbiFunction(
                triple, fn.callingConv, dl, ctx_, types(), fn.paramTypes, fn.returnType,
                fn.isVariadic, [this](TypeId t) { return toLlvmType(t); }, abiErr);
            if (!sigOpt.has_value()) {
                diags_.error("E8010", abiErr, fn.span);
                continue;
            }
            fnTy = sigOpt->llvmFnType;
            fnCAbiSigs_[fn.id] = std::move(*sigOpt);

            const std::string extLookupName = fn.irName.empty() ? fn.name : fn.irName;
            if (llvm::Function *existing = module_->getFunction(extLookupName)) {
                llvmFunctions_[fn.id] = existing;
                continue;
            }
        } else {
            fnTy = toLlvmFnType(fn);
        }

        const bool hasRtArgs = (module_->getNamedGlobal("__stag_rt_argc") != nullptr ||
                                module_->getNamedGlobal("__stag_rt_argv") != nullptr);
        const bool needsMainWrapper =
            (!fn.isExtern && fn.id == program.mainFn &&
             (options_.testMode || fn.returnType != TypeRegistry::kI32 || !fn.paramTypes.empty() ||
              hasRtArgs));
        const std::string irName =
            needsMainWrapper ? "__stag_main" : (fn.irName.empty() ? fn.name : fn.irName);
        const bool internalizeInExe =
            (options_.wholeProgramExecutable && !fn.isExtern && fn.hasBody &&
             (needsMainWrapper || fn.id != program.mainFn));
        const auto linkage = (needsMainWrapper || fn.isInternal || internalizeInExe)
                                 ? llvm::Function::InternalLinkage
                                 : llvm::Function::ExternalLinkage;

        llvm::Function *llvmFn = llvm::Function::Create(fnTy, linkage, irName, module_.get());
        if (types().isNever(fn.returnType)) {
            llvmFn->addFnAttr(llvm::Attribute::NoReturn);
        }
        if (fn.isExtern && fnCAbiSigs_[fn.id].has_value()) {
            llvmFn->setCallingConv(fnCAbiSigs_[fn.id]->llvmCallingConv);
            llvm::AttributeList attrs = llvmFn->getAttributes();
            applyCAbiAttrs(attrs, *fnCAbiSigs_[fn.id], /*isCallSite=*/false);
            llvmFn->setAttributes(attrs);

            if (fn.isCImport) {
                if (fn.cAttrNoReturn) {
                    llvmFn->addFnAttr(llvm::Attribute::NoReturn);
                }
                if (fn.cAttrConst) {
                    llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                        ctx_, llvm::MemoryEffects::none()));
                    llvmFn->addFnAttr(llvm::Attribute::NoUnwind);
                    llvmFn->addFnAttr(llvm::Attribute::WillReturn);
                } else if (fn.cAttrPure) {
                    llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                        ctx_, llvm::MemoryEffects::readOnly()));
                    llvmFn->addFnAttr(llvm::Attribute::NoUnwind);
                }
                const CAbiSignature &cSig = *fnCAbiSigs_[fn.id];
                const unsigned argOffset =
                    (cSig.ret.kind == CAbiPassKind::Indirect) ? 1U : 0U;
                unsigned llvmArgIdx = argOffset;
                for (size_t p = 0; p < cSig.params.size(); ++p) {
                    const auto &pi = cSig.params[p];
                    if (pi.kind == CAbiPassKind::Ignore) {
                        continue;
                    }
                    if (pi.kind == CAbiPassKind::Direct && pi.coercedTypes.size() == 1 &&
                        pi.coercedTypes[0]->isPointerTy() &&
                        llvmArgIdx < llvmFn->arg_size()) {
                        if (p < fn.cParamNonNull.size() && fn.cParamNonNull[p]) {
                            llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::NonNull);
                        }
                        if (p < fn.paramNoAlias.size() && fn.paramNoAlias[p]) {
                            llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::NoAlias);
                        }
                    }
                    if (pi.kind == CAbiPassKind::Indirect) {
                        ++llvmArgIdx;
                    } else {
                        llvmArgIdx += static_cast<unsigned>(pi.coercedTypes.size());
                    }
                }
            }
        } else if (!fn.isExtern) {
            const bool hasInternalSRet = usesInternalSRet(fn.returnType);
            bool hasInternalIndirectParam = false;
            for (TypeId pTy : fn.paramTypes) {
                if (usesInternalIndirectParam(pTy)) {
                    hasInternalIndirectParam = true;
                    break;
                }
            }

            if (hasInternalSRet) {
                llvm::AttrBuilder sretAb(ctx_);
                sretAb.addStructRetAttr(toLlvmType(fn.returnType));
                sretAb.addAttribute(llvm::Attribute::NoAlias);
                sretAb.addAlignmentAttr(llvm::Align(typeAlignment(fn.returnType)));
                llvmFn->addParamAttrs(0, sretAb);
            }

            if (fn.hints.criticalHint) {
                // `@critical`: exact unoptimized emission (`optnone` + `noinline` + `nomerge`),
                // skipping all inferred memory-effect and speculative parameter attributes.
                llvmFn->addFnAttr(llvm::Attribute::OptimizeNone);
                llvmFn->addFnAttr(llvm::Attribute::NoInline);
                llvmFn->addFnAttr(llvm::Attribute::NoMerge);
            } else if (fn.hasBody && fn.id < program.fnMemorySummaries.size()) {
                // Apply compiler-proven SZSM memory attributes (LLVM 23 native attributes).
                // Functions lowered with hidden sret write to argument memory; functions lowered
                // with indirect aggregate parameters read argument memory.
                const hir::FnMemorySummary &sum = program.fnMemorySummaries[fn.id];
                if (!sum.canTrap) {
                    switch (sum.effect) {
                    case hir::MemoryEffectKind::Pure:
                        if (hasInternalSRet) {
                            llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                                ctx_, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::ModRef)));
                        } else if (hasInternalIndirectParam) {
                            llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                                ctx_, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref)));
                        } else {
                            llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                                ctx_, llvm::MemoryEffects::none()));
                        }
                        break;
                    case hir::MemoryEffectKind::ReadOnly:
                        if (!hasInternalSRet) {
                            llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                                ctx_, llvm::MemoryEffects::readOnly()));
                        }
                        break;
                    case hir::MemoryEffectKind::ArgMemRead:
                        llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                            ctx_, llvm::MemoryEffects::argMemOnly(hasInternalSRet
                                                                      ? llvm::ModRefInfo::ModRef
                                                                      : llvm::ModRefInfo::Ref)));
                        break;
                    case hir::MemoryEffectKind::ArgMemReadWrite:
                        llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                            ctx_, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::ModRef)));
                        break;
                    case hir::MemoryEffectKind::GlobalEffect:
                        break;
                    }
                }
                // Apply automatic and manual function-level optimization hints.
                if (fn.hints.inlineHint == hir::InlineHintKind::Inline) {
                    if (fn.hints.inlineSource == hir::HintSource::Manual) {
                        llvmFn->addFnAttr(llvm::Attribute::AlwaysInline);
                    } else {
                        llvmFn->addFnAttr(llvm::Attribute::InlineHint);
                    }
                } else if (fn.hints.inlineHint == hir::InlineHintKind::NoInline) {
                    llvmFn->addFnAttr(llvm::Attribute::NoInline);
                }
                if (fn.hints.tempHint == hir::TempHintKind::Hot) {
                    llvmFn->addFnAttr(llvm::Attribute::Hot);
                } else if (fn.hints.tempHint == hir::TempHintKind::Cold) {
                    llvmFn->addFnAttr(llvm::Attribute::Cold);
                }
                if (fn.hints.pureHint && fn.hints.pureSource == hir::HintSource::Manual) {
                    if (hasInternalSRet) {
                        llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                            ctx_, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::ModRef)));
                    } else if (hasInternalIndirectParam) {
                        llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                            ctx_, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref)));
                    } else {
                        llvmFn->addFnAttr(llvm::Attribute::getWithMemoryEffects(
                            ctx_, llvm::MemoryEffects::none()));
                    }
                }
            }

            // Per-parameter attributes (skip zero-sized params and account for optional sret arg 0).
            const bool hasSummary =
                !fn.hints.criticalHint && fn.hasBody && fn.id < program.fnMemorySummaries.size();
            unsigned llvmArgIdx = hasInternalSRet ? 1U : 0U;
            for (size_t p = 0; p < fn.paramTypes.size(); ++p) {
                const TypeId pTy = fn.paramTypes[p];
                if (types().isZeroSized(pTy)) continue;
                if (usesInternalIndirectParam(pTy)) {
                    llvm::AttrBuilder ab(ctx_);
                    if (!fn.hints.criticalHint) {
                        ab.addAttribute(llvm::Attribute::ReadOnly);
#if LLVM_VERSION_MAJOR >= 21
                        ab.addAttribute(
                            llvm::Attribute::getWithCaptureInfo(ctx_, llvm::CaptureInfo::none()));
#else
                        ab.addAttribute(llvm::Attribute::NoCapture);
#endif
                    }
                    ab.addAlignmentAttr(llvm::Align(typeAlignment(pTy)));
                    llvmFn->addParamAttrs(llvmArgIdx, ab);
                } else if (types().isPointer(pTy) && !fn.hints.criticalHint) {
                    const bool manualNoAlias =
                        (p < fn.paramNoAlias.size() && fn.paramNoAlias[p]);
                    if (manualNoAlias) {
                        llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::NoAlias);
                    }
                    if (hasSummary && p < program.fnMemorySummaries[fn.id].params.size()) {
                        const auto &pm = program.fnMemorySummaries[fn.id].params[p];
                        if (pm.noAliasProven) {
                            llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::NoAlias);
                        }
                        if (!pm.captured && !pm.returned) {
#if LLVM_VERSION_MAJOR >= 21
                            llvmFn->addParamAttr(
                                llvmArgIdx,
                                llvm::Attribute::getWithCaptureInfo(ctx_, llvm::CaptureInfo::none()));
#else
                            llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::NoCapture);
#endif
                            if (pm.reads && !pm.writes) {
                                llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::ReadOnly);
                            } else if (!pm.reads && pm.writes) {
                                llvmFn->addParamAttr(llvmArgIdx, llvm::Attribute::WriteOnly);
                            }
                        }
                    }
                }
                ++llvmArgIdx;
            }
        }
        llvmFunctions_[fn.id] = llvmFn;
    }
}

void CodeGen::emitMainWrapper(llvm::Function *stagMainFn, TypeId stagMainRetType, bool passArgsSlice,
                              bool storeRtArgs) {
    llvm::Type *i32Ty = llvm::Type::getInt32Ty(ctx_);
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *ptrTy = llvm::PointerType::get(ctx_, 0);

    const bool wantsArgcArgv = passArgsSlice || storeRtArgs;
    llvm::FunctionType *cMainTy =
        wantsArgcArgv ? llvm::FunctionType::get(i32Ty, {i32Ty, ptrTy}, false)
                      : llvm::FunctionType::get(i32Ty, false);
    llvm::Function *cMain =
        llvm::Function::Create(cMainTy, llvm::Function::ExternalLinkage, "main", module_.get());
    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", cMain);
    builder_.SetInsertPoint(entry);

    llvm::Value *argcVal = nullptr;
    llvm::Value *argvVal = nullptr;
    if (wantsArgcArgv) {
        argcVal = cMain->getArg(0);
        argvVal = cMain->getArg(1);
        argcVal->setName("argc");
        argvVal->setName("argv");
        if (llvm::GlobalVariable *gArgc = module_->getNamedGlobal("__stag_rt_argc")) {
            builder_.CreateStore(argcVal, gArgc);
        }
        if (llvm::GlobalVariable *gArgv = module_->getNamedGlobal("__stag_rt_argv")) {
            builder_.CreateStore(argvVal, gArgv);
        }
    }

    llvm::Value *callRes = nullptr;
    if (passArgsSlice) {
        // Build `[]str` slice ({ ptr, i64 }) from C `(argc, argv)` using libc malloc/strlen/free.
        llvm::StructType *strTy = llvm::StructType::get(ctx_, {ptrTy, i64Ty});
        llvm::FunctionCallee fnMalloc = module_->getOrInsertFunction(
            "malloc", llvm::FunctionType::get(ptrTy, {i64Ty}, false));
        llvm::FunctionCallee fnFree = module_->getOrInsertFunction(
            "free", llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), {ptrTy}, false));
        llvm::FunctionCallee fnStrlen = module_->getOrInsertFunction(
            "strlen", llvm::FunctionType::get(i64Ty, {ptrTy}, false));

        llvm::Value *zero32 = llvm::ConstantInt::get(i32Ty, 0);
        llvm::Value *zero64 = llvm::ConstantInt::get(i64Ty, 0);
        llvm::Value *one64 = llvm::ConstantInt::get(i64Ty, 1);
        llvm::Value *nullPtr = llvm::ConstantPointerNull::get(llvm::cast<llvm::PointerType>(ptrTy));

        llvm::Value *isPos = builder_.CreateICmpSGT(argcVal, zero32, "argc.pos");
        llvm::Value *argc64 = builder_.CreateSExt(argcVal, i64Ty, "argc.i64");
        llvm::Value *count = builder_.CreateSelect(isPos, argc64, zero64, "args.len");

        llvm::AllocaInst *bufSlot = createEntryAlloca(cMain, ptrTy, "args.buf");
        llvm::AllocaInst *idxSlot = createEntryAlloca(cMain, i64Ty, "args.idx");
        builder_.CreateStore(nullPtr, bufSlot);
        builder_.CreateStore(zero64, idxSlot);

        llvm::BasicBlock *allocBB = llvm::BasicBlock::Create(ctx_, "args.alloc", cMain);
        llvm::BasicBlock *loopCondBB = llvm::BasicBlock::Create(ctx_, "args.cond", cMain);
        llvm::BasicBlock *loopBodyBB = llvm::BasicBlock::Create(ctx_, "args.body", cMain);
        llvm::BasicBlock *callBB = llvm::BasicBlock::Create(ctx_, "args.call", cMain);

        llvm::Value *needAlloc = builder_.CreateICmpSGT(count, zero64, "args.need_alloc");
        builder_.CreateCondBr(needAlloc, allocBB, callBB);

        builder_.SetInsertPoint(allocBB);
        const uint64_t strSize = module_->getDataLayout().getTypeAllocSize(strTy);
        llvm::Value *bytes =
            builder_.CreateMul(count, llvm::ConstantInt::get(i64Ty, strSize), "args.bytes");
        llvm::Value *rawBuf = builder_.CreateCall(fnMalloc, {bytes}, "args.raw");
        builder_.CreateStore(rawBuf, bufSlot);
        builder_.CreateBr(loopCondBB);

        builder_.SetInsertPoint(loopCondBB);
        llvm::Value *iVal = builder_.CreateLoad(i64Ty, idxSlot, "i");
        llvm::Value *inBounds = builder_.CreateICmpSLT(iVal, count, "args.in");
        builder_.CreateCondBr(inBounds, loopBodyBB, callBB);

        builder_.SetInsertPoint(loopBodyBB);
        llvm::Value *argPtrSlot = builder_.CreateGEP(ptrTy, argvVal, iVal, "argv.slot");
        llvm::Value *cstr = builder_.CreateLoad(ptrTy, argPtrSlot, "argv.cstr");
        llvm::Value *cstrNonNull = builder_.CreateICmpNE(cstr, nullPtr, "cstr.nn");
        llvm::BasicBlock *lenBB = llvm::BasicBlock::Create(ctx_, "args.len.calc", cMain);
        llvm::BasicBlock *storeBB = llvm::BasicBlock::Create(ctx_, "args.store", cMain);
        builder_.CreateCondBr(cstrNonNull, lenBB, storeBB);

        builder_.SetInsertPoint(lenBB);
        llvm::Value *slen = builder_.CreateCall(fnStrlen, {cstr}, "cstr.len");
        builder_.CreateBr(storeBB);

        builder_.SetInsertPoint(storeBB);
        llvm::PHINode *lenPhi = builder_.CreatePHI(i64Ty, 2, "str.len");
        lenPhi->addIncoming(zero64, loopBodyBB);
        lenPhi->addIncoming(slen, lenBB);

        llvm::Value *strVal = llvm::UndefValue::get(strTy);
        strVal = builder_.CreateInsertValue(strVal, cstr, 0);
        strVal = builder_.CreateInsertValue(strVal, lenPhi, 1);

        llvm::Value *bufPtr = builder_.CreateLoad(ptrTy, bufSlot, "buf");
        llvm::Value *dstSlot = builder_.CreateGEP(strTy, bufPtr, iVal, "args.dst");
        builder_.CreateStore(strVal, dstSlot);
        builder_.CreateStore(builder_.CreateAdd(iVal, one64), idxSlot);
        builder_.CreateBr(loopCondBB);

        builder_.SetInsertPoint(callBB);
        llvm::Value *finalBuf = builder_.CreateLoad(ptrTy, bufSlot, "args.ptr");
        llvm::Value *sliceVal = llvm::UndefValue::get(strTy);
        sliceVal = builder_.CreateInsertValue(sliceVal, finalBuf, 0);
        sliceVal = builder_.CreateInsertValue(sliceVal, count, 1);
        callRes = builder_.CreateCall(stagMainFn, {sliceVal});

        if (types().isNever(stagMainRetType)) {
            builder_.CreateUnreachable();
            return;
        }
        llvm::Value *shouldFree = builder_.CreateICmpNE(finalBuf, nullPtr, "args.free.chk");
        llvm::BasicBlock *freeBB = llvm::BasicBlock::Create(ctx_, "args.free", cMain);
        llvm::BasicBlock *retBB = llvm::BasicBlock::Create(ctx_, "args.ret", cMain);
        builder_.CreateCondBr(shouldFree, freeBB, retBB);

        builder_.SetInsertPoint(freeBB);
        builder_.CreateCall(fnFree, {finalBuf});
        builder_.CreateBr(retBB);

        builder_.SetInsertPoint(retBB);
        if (stagMainRetType == TypeRegistry::kI32) {
            builder_.CreateRet(callRes);
        } else {
            builder_.CreateRet(zero32);
        }
        return;
    }

    callRes = builder_.CreateCall(stagMainFn);
    if (types().isNever(stagMainRetType)) {
        builder_.CreateUnreachable();
    } else if (stagMainRetType == TypeRegistry::kI32) {
        builder_.CreateRet(callRes);
    } else {
        builder_.CreateRet(llvm::ConstantInt::get(i32Ty, 0));
    }
}

void CodeGen::emitTestRunnerMain(const hir::Program &program, bool storeRtArgs) {
    llvm::IntegerType *i32Ty = llvm::Type::getInt32Ty(ctx_);
    llvm::IntegerType *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *ptrTy = llvm::PointerType::get(ctx_, 0);
    llvm::Value *nullPtr = llvm::ConstantPointerNull::get(llvm::cast<llvm::PointerType>(ptrTy));

    llvm::FunctionType *cMainTy = llvm::FunctionType::get(i32Ty, {i32Ty, ptrTy}, false);
    llvm::Function *cMain =
        llvm::Function::Create(cMainTy, llvm::Function::ExternalLinkage, "main", module_.get());
    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", cMain);
    builder_.SetInsertPoint(entry);

    llvm::Value *argcVal = cMain->getArg(0);
    llvm::Value *argvVal = cMain->getArg(1);

    if (storeRtArgs) {
        if (llvm::GlobalVariable *gArgc = module_->getNamedGlobal("__stag_rt_argc")) {
            builder_.CreateStore(argcVal, gArgc);
        }
        if (llvm::GlobalVariable *gArgv = module_->getNamedGlobal("__stag_rt_argv")) {
            builder_.CreateStore(argvVal, gArgv);
        }
    }

    llvm::FunctionCallee fnPuts =
        module_->getOrInsertFunction("puts", llvm::FunctionType::get(i32Ty, {ptrTy}, false));
    llvm::FunctionCallee fnFflush =
        module_->getOrInsertFunction("fflush", llvm::FunctionType::get(i32Ty, {ptrTy}, false));
    llvm::FunctionCallee fnStrcmp = module_->getOrInsertFunction(
        "strcmp", llvm::FunctionType::get(i32Ty, {ptrTy, ptrTy}, false));
    llvm::FunctionCallee fnStrtol = module_->getOrInsertFunction(
        "strtol", llvm::FunctionType::get(i64Ty, {ptrTy, ptrTy, i32Ty}, false));

    auto makeCString = [&](const std::string &line) -> llvm::GlobalVariable * {
        llvm::Constant *strConst = llvm::ConstantDataArray::getString(ctx_, line, /*AddNull=*/true);
        auto *gv = new llvm::GlobalVariable(
            *module_, strConst->getType(), /*isConstant=*/true,
            llvm::GlobalValue::PrivateLinkage, strConst,
            "__stag_test_str_" + std::to_string(nextStrGlobalId_++));
        gv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
        gv->setAlignment(llvm::Align(1));
        return gv;
    };

    auto emitPrintLine = [&](const std::string &line) {
        builder_.CreateCall(fnPuts, {makeCString(line)});
        builder_.CreateCall(fnFflush, {nullPtr});
    };

    llvm::BasicBlock *checkArgsBB = llvm::BasicBlock::Create(ctx_, "check_args", cMain);
    llvm::BasicBlock *listBB = llvm::BasicBlock::Create(ctx_, "list_tests", cMain);
    llvm::BasicBlock *checkSingleBB = llvm::BasicBlock::Create(ctx_, "check_single", cMain);
    llvm::BasicBlock *singleBB = llvm::BasicBlock::Create(ctx_, "run_single", cMain);
    llvm::BasicBlock *runAllBB = llvm::BasicBlock::Create(ctx_, "run_all", cMain);

    llvm::Value *hasArg1 =
        builder_.CreateICmpSGE(argcVal, llvm::ConstantInt::get(i32Ty, 2), "has_arg1");
    builder_.CreateCondBr(hasArg1, checkArgsBB, runAllBB);

    // Check `--list`
    builder_.SetInsertPoint(checkArgsBB);
    llvm::Value *arg1Ptr = builder_.CreateGEP(ptrTy, argvVal, llvm::ConstantInt::get(i64Ty, 1));
    llvm::Value *arg1 = builder_.CreateLoad(ptrTy, arg1Ptr, "arg1");
    llvm::Value *cmpList = builder_.CreateCall(fnStrcmp, {arg1, makeCString("--list")});
    llvm::Value *isList =
        builder_.CreateICmpEQ(cmpList, llvm::ConstantInt::get(i32Ty, 0), "is_list");
    builder_.CreateCondBr(isList, listBB, checkSingleBB);

    builder_.SetInsertPoint(listBB);
    for (const auto &entryInfo : program.tests) {
        emitPrintLine(entryInfo.name);
    }
    builder_.CreateRet(llvm::ConstantInt::get(i32Ty, 0));

    // Check `--stag-test-index <N>`
    builder_.SetInsertPoint(checkSingleBB);
    llvm::Value *hasArg2 =
        builder_.CreateICmpSGE(argcVal, llvm::ConstantInt::get(i32Ty, 3), "has_arg2");
    llvm::Value *cmpSingle =
        builder_.CreateCall(fnStrcmp, {arg1, makeCString("--stag-test-index")});
    llvm::Value *isSingleFlag =
        builder_.CreateICmpEQ(cmpSingle, llvm::ConstantInt::get(i32Ty, 0), "is_single_flag");
    llvm::Value *isSingle = builder_.CreateAnd(hasArg2, isSingleFlag, "is_single");
    builder_.CreateCondBr(isSingle, singleBB, runAllBB);

    builder_.SetInsertPoint(singleBB);
    llvm::Value *arg2Ptr = builder_.CreateGEP(ptrTy, argvVal, llvm::ConstantInt::get(i64Ty, 2));
    llvm::Value *arg2 = builder_.CreateLoad(ptrTy, arg2Ptr, "arg2");
    llvm::Value *idx64 =
        builder_.CreateCall(fnStrtol, {arg2, nullPtr, llvm::ConstantInt::get(i32Ty, 10)});
    llvm::Value *idx32 = builder_.CreateTrunc(idx64, i32Ty, "test_idx");

    llvm::BasicBlock *badIdxBB = llvm::BasicBlock::Create(ctx_, "bad_test_idx", cMain);
    llvm::SwitchInst *sw =
        builder_.CreateSwitch(idx32, badIdxBB, static_cast<unsigned>(program.tests.size()));
    for (size_t i = 0; i < program.tests.size(); ++i) {
        llvm::BasicBlock *caseBB =
            llvm::BasicBlock::Create(ctx_, "run_test_" + std::to_string(i), cMain);
        sw->addCase(llvm::ConstantInt::get(i32Ty, static_cast<uint64_t>(i)), caseBB);
        builder_.SetInsertPoint(caseBB);
        builder_.CreateCall(llvmFunctions_[program.tests[i].fnId]);
        builder_.CreateCall(fnFflush, {nullPtr});
        builder_.CreateRet(llvm::ConstantInt::get(i32Ty, 0));
    }
    builder_.SetInsertPoint(badIdxBB);
    emitPrintLine("error: invalid test index");
    builder_.CreateRet(llvm::ConstantInt::get(i32Ty, 2));

    // Default standalone mode: run all tests sequentially
    builder_.SetInsertPoint(runAllBB);
    const size_t nTests = program.tests.size();
    emitPrintLine("Running " + std::to_string(nTests) + " Stag test(s)...");
    for (const auto &entryInfo : program.tests) {
        llvm::Function *testFn = llvmFunctions_[entryInfo.fnId];
        builder_.CreateCall(testFn);
        emitPrintLine("  [PASS] " + entryInfo.name);
    }
    emitPrintLine("Summary: " + std::to_string(nTests) + " passed.");
    builder_.CreateRet(llvm::ConstantInt::get(i32Ty, 0));
}

namespace {

uint64_t alignmentAtOffset(uint64_t baseAlign, uint64_t offset, uint64_t naturalAlign) noexcept {
    const uint64_t offAlign = (offset == 0) ? baseAlign : (offset & (~offset + 1ULL));
    return std::max<uint64_t>(1ULL, std::min({baseAlign, offAlign, naturalAlign}));
}

} // namespace

std::vector<llvm::Value *>
CodeGen::emitCAbiPackToCoerced(llvm::Value *origVal, const CAbiArgInfo &argInfo) {
    const llvm::DataLayout &dl = module_->getDataLayout();
    llvm::Type *origTy = argInfo.originalLlvmType;
    const uint64_t origSize = dl.getTypeAllocSize(origTy).getFixedValue();
    const uint64_t origAlign = std::max<uint64_t>(1ULL, dl.getABITypeAlign(origTy).value());
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);

    uint64_t slotSize = origSize;
    uint64_t slotAlign = origAlign;
    for (size_t k = 0; k < argInfo.coercedTypes.size(); ++k) {
        llvm::Type *ct = argInfo.coercedTypes[k];
        const uint64_t off = (k < argInfo.coercedOffsets.size()) ? argInfo.coercedOffsets[k] : 0;
        const uint64_t cSize = dl.getTypeAllocSize(ct).getFixedValue();
        const uint64_t cAlign = std::max<uint64_t>(1ULL, dl.getABITypeAlign(ct).value());
        slotSize = std::max(slotSize, off + cSize);
        slotAlign = std::max(slotAlign, cAlign);
    }

    llvm::Type *bufTy = llvm::ArrayType::get(i8Ty, std::max<uint64_t>(1ULL, slotSize));
    llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, bufTy, "cabi.pack");
    slot->setAlignment(llvm::Align(slotAlign));
    builder_.CreateStore(llvm::ConstantAggregateZero::get(bufTy), slot);
    llvm::StoreInst *st = builder_.CreateStore(origVal, slot);
    st->setAlignment(llvm::Align(origAlign));

    std::vector<llvm::Value *> pieces;
    pieces.reserve(argInfo.coercedTypes.size());
    for (size_t k = 0; k < argInfo.coercedTypes.size(); ++k) {
        llvm::Type *ct = argInfo.coercedTypes[k];
        const uint64_t off = (k < argInfo.coercedOffsets.size()) ? argInfo.coercedOffsets[k] : 0;
        const uint64_t cAlign = std::max<uint64_t>(1ULL, dl.getABITypeAlign(ct).value());
        llvm::Value *ptr =
            (off == 0) ? static_cast<llvm::Value *>(slot)
                       : builder_.CreateConstInBoundsGEP1_64(i8Ty, slot, off, "cabi.p");
        llvm::LoadInst *ld = builder_.CreateLoad(ct, ptr, "cabi.c");
        ld->setAlignment(llvm::Align(alignmentAtOffset(slotAlign, off, cAlign)));
        pieces.push_back(ld);
    }

    if (argInfo.isStructCoerce) {
        llvm::StructType *stTy =
            llvm::StructType::get(ctx_, argInfo.coercedTypes, argInfo.isPackedStructCoerce);
        llvm::Value *agg = llvm::PoisonValue::get(stTy);
        for (size_t k = 0; k < pieces.size(); ++k) {
            agg = builder_.CreateInsertValue(agg, pieces[k], {static_cast<unsigned>(k)}, "cabi.sv");
        }
        return {agg};
    }
    return pieces;
}

llvm::Value *CodeGen::emitCAbiUnpackFromCoerced(const std::vector<llvm::Value *> &coercedVals,
                                                const CAbiArgInfo &argInfo) {
    const llvm::DataLayout &dl = module_->getDataLayout();
    llvm::Type *origTy = argInfo.originalLlvmType;
    const uint64_t origSize = dl.getTypeAllocSize(origTy).getFixedValue();
    const uint64_t origAlign = std::max<uint64_t>(1ULL, dl.getABITypeAlign(origTy).value());
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);

    std::vector<llvm::Value *> pieces;
    if (argInfo.isStructCoerce && coercedVals.size() == 1) {
        pieces.reserve(argInfo.coercedTypes.size());
        for (size_t k = 0; k < argInfo.coercedTypes.size(); ++k) {
            pieces.push_back(builder_.CreateExtractValue(coercedVals[0],
                                                         {static_cast<unsigned>(k)}, "cabi.ev"));
        }
    } else {
        pieces = coercedVals;
    }

    uint64_t slotSize = origSize;
    uint64_t slotAlign = origAlign;
    for (size_t k = 0; k < pieces.size(); ++k) {
        llvm::Type *ct = pieces[k]->getType();
        const uint64_t off = (k < argInfo.coercedOffsets.size()) ? argInfo.coercedOffsets[k] : 0;
        const uint64_t cSize = dl.getTypeAllocSize(ct).getFixedValue();
        const uint64_t cAlign = std::max<uint64_t>(1ULL, dl.getABITypeAlign(ct).value());
        slotSize = std::max(slotSize, off + cSize);
        slotAlign = std::max(slotAlign, cAlign);
    }

    llvm::Type *bufTy = llvm::ArrayType::get(i8Ty, std::max<uint64_t>(1ULL, slotSize));
    llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, bufTy, "cabi.unpack");
    slot->setAlignment(llvm::Align(slotAlign));
    for (size_t k = 0; k < pieces.size(); ++k) {
        llvm::Type *ct = pieces[k]->getType();
        const uint64_t off = (k < argInfo.coercedOffsets.size()) ? argInfo.coercedOffsets[k] : 0;
        const uint64_t cAlign = std::max<uint64_t>(1ULL, dl.getABITypeAlign(ct).value());
        llvm::Value *ptr =
            (off == 0) ? static_cast<llvm::Value *>(slot)
                       : builder_.CreateConstInBoundsGEP1_64(i8Ty, slot, off, "cabi.up");
        llvm::StoreInst *st = builder_.CreateStore(pieces[k], ptr);
        st->setAlignment(llvm::Align(alignmentAtOffset(slotAlign, off, cAlign)));
    }

    llvm::LoadInst *ld = builder_.CreateLoad(origTy, slot, "cabi.val");
    ld->setAlignment(llvm::Align(origAlign));
    return ld;
}

llvm::Value *CodeGen::emitCAbiCall(llvm::Value *calleePtr, const CAbiSignature &sig,
                                   const std::vector<llvm::Value *> &argVals, TypeId resultType,
                                   llvm::Value *sretDstPtr, uint64_t sretDstAlign) {
    std::vector<llvm::Value *> llvmArgs;
    llvmArgs.reserve(argVals.size() + 2);

    llvm::Value *sretSlot = nullptr;
    bool sretDirectToDst = false;
    if (sig.ret.kind == CAbiPassKind::SRet) {
        if (sretDstPtr != nullptr && sretDstAlign >= sig.ret.align) {
            sretSlot = sretDstPtr;
            sretDirectToDst = true;
        } else {
            llvm::AllocaInst *tmpSret =
                createEntryAlloca(currentLlvmFn_, sig.ret.originalLlvmType, "cabi.sret");
            tmpSret->setAlignment(llvm::Align(sig.ret.align));
            sretSlot = tmpSret;
        }
        llvmArgs.push_back(sretSlot);
    }

    for (size_t i = 0; i < argVals.size() && i < sig.params.size(); ++i) {
        const CAbiArgInfo &pInfo = sig.params[i];
        if (pInfo.padInRegBefore) {
            llvmArgs.push_back(llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), 0));
        }
        switch (pInfo.kind) {
        case CAbiPassKind::Ignore:
            break;
        case CAbiPassKind::Direct:
            if (argVals[i] != nullptr) {
                llvmArgs.push_back(argVals[i]);
            }
            break;
        case CAbiPassKind::Coerce: {
            auto packed = emitCAbiPackToCoerced(argVals[i], pInfo);
            for (llvm::Value *pv : packed) {
                llvmArgs.push_back(pv);
            }
            break;
        }
        case CAbiPassKind::Indirect: {
            const uint64_t slotAlign =
                std::max<uint64_t>(pInfo.align, pInfo.useByVal ? pInfo.byValAlign : 1ULL);
            llvm::AllocaInst *tmp =
                createEntryAlloca(currentLlvmFn_, pInfo.originalLlvmType, "cabi.arg.tmp");
            tmp->setAlignment(llvm::Align(slotAlign));
            llvm::StoreInst *st = builder_.CreateStore(argVals[i], tmp);
            st->setAlignment(llvm::Align(pInfo.align));
            llvmArgs.push_back(tmp);
            break;
        }
        case CAbiPassKind::SRet:
            break;
        }
    }

    const bool hasLlvmRet = !sig.llvmFnType->getReturnType()->isVoidTy();
    llvm::CallInst *call =
        builder_.CreateCall(sig.llvmFnType, calleePtr, llvmArgs, hasLlvmRet ? "ccall" : "");
    call->setCallingConv(sig.llvmCallingConv);

    llvm::AttributeList callAttrs = call->getAttributes();
    applyCAbiAttrs(callAttrs, sig, /*isCallSite=*/true);
    call->setAttributes(callAttrs);

    switch (sig.ret.kind) {
    case CAbiPassKind::Ignore:
        if (types().isNever(resultType)) {
            builder_.CreateUnreachable();
            builder_.ClearInsertionPoint();
        }
        return nullptr;
    case CAbiPassKind::Direct:
        return types().isZeroSized(resultType) ? nullptr : call;
    case CAbiPassKind::Coerce:
        return emitCAbiUnpackFromCoerced({call}, sig.ret);
    case CAbiPassKind::SRet: {
        if (sretDstPtr != nullptr) {
            if (!sretDirectToDst) {
                emitCopyValue(sretDstPtr, sretSlot, resultType, sretDstAlign, sig.ret.align);
            }
            return nullptr;
        }
        llvm::LoadInst *ld =
            builder_.CreateLoad(sig.ret.originalLlvmType, sretSlot, "cabi.sret.val");
        ld->setAlignment(llvm::Align(sig.ret.align));
        return ld;
    }
    case CAbiPassKind::Indirect:
        return nullptr;
    }
    return nullptr;
}

void CodeGen::emitFunctionReturn(llvm::Value *val) {
    if (currentHirFn_->isExtern && fnCAbiSigs_[currentHirFn_->id].has_value()) {
        const CAbiArgInfo &retInfo = fnCAbiSigs_[currentHirFn_->id]->ret;
        switch (retInfo.kind) {
        case CAbiPassKind::Ignore:
            if (types().isNever(currentHirFn_->returnType)) {
                builder_.CreateUnreachable();
            } else {
                builder_.CreateRetVoid();
            }
            return;
        case CAbiPassKind::SRet:
            if (val != nullptr && currentSRetPtr_ != nullptr) {
                llvm::StoreInst *st = builder_.CreateStore(val, currentSRetPtr_);
                st->setAlignment(llvm::Align(retInfo.align));
                builder_.CreateRetVoid();
            } else {
                builder_.CreateUnreachable();
            }
            return;
        case CAbiPassKind::Coerce:
            if (val != nullptr) {
                auto packed = emitCAbiPackToCoerced(val, retInfo);
                builder_.CreateRet(packed[0]);
            } else {
                builder_.CreateUnreachable();
            }
            return;
        case CAbiPassKind::Direct:
            if (val != nullptr) {
                builder_.CreateRet(val);
            } else {
                builder_.CreateUnreachable();
            }
            return;
        case CAbiPassKind::Indirect:
            builder_.CreateUnreachable();
            return;
        }
    }

    if (types().isZeroSized(currentHirFn_->returnType)) {
        if (types().isNever(currentHirFn_->returnType)) {
            builder_.CreateUnreachable();
        } else {
            builder_.CreateRetVoid();
        }
    } else if (val != nullptr) {
        builder_.CreateRet(val);
    } else {
        builder_.CreateUnreachable();
    }
}

void CodeGen::emitFunctionBody(const hir::Program & /*program*/, const hir::Function &hirFn) {
    currentHirFn_ = &hirFn;
    currentLlvmFn_ = llvmFunctions_[hirFn.id];
    currentSRetPtr_ = nullptr;
    const bool savedFnCritical = inCriticalCodeGen_;
    const bool savedFnRuntimeChecks = options_.runtimeChecks;
    if (hirFn.hints.criticalHint) {
        inCriticalCodeGen_ = true;
        options_.runtimeChecks = true;
    } else {
        inCriticalCodeGen_ = false;
    }
    loopTargets_.clear();
    dispatchTargets_.clear();
    deferStack_.clear();

    currentDIScope_ = nullptr;
    if (dib_) {
        llvm::DIFile *fnFile = getOrCreateDIFile(hirFn.span.fileId);
        uint32_t fnLine = 1;
        if (sources_ != nullptr && hirFn.span.fileId != kInvalidFileId) {
            fnLine = std::max<uint32_t>(
                1U, sources_->getLineCol(hirFn.span.fileId, hirFn.span.begin).line);
        }
        llvm::DISubroutineType *fnDITy = createDISubroutineType(hirFn.paramTypes, hirFn.returnType);
        llvm::DISubprogram *sp = dib_->createFunction(
            fnFile, hirFn.name, currentLlvmFn_->getName(), fnFile, fnLine, fnDITy, fnLine,
            llvm::DINode::FlagPrototyped,
            llvm::DISubprogram::SPFlagDefinition |
                (hirFn.isInternal ? llvm::DISubprogram::SPFlagLocalToUnit
                                  : llvm::DISubprogram::SPFlagZero));
        currentLlvmFn_->setSubprogram(sp);
        currentDIScope_ = sp;
    }

    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", currentLlvmFn_);
    builder_.SetInsertPoint(entry);
    setDebugLoc(hirFn.span);

    localAllocas_.assign(hirFn.locals.size(), nullptr);
    localDropFlags_.assign(hirFn.locals.size(), nullptr);

    for (const auto &loc : hirFn.locals) {
        if (loc.isParam && types().isZone(loc.type)) {
            // Borrowed zone parameter arrives as an LLVM `ptr` to the caller's `%stag.zone`.
            continue;
        }
        const bool locNeedsDrop = hirProgram_->needsDrop(loc.type);
        if (!types().isZeroSized(loc.type)) {
            llvm::AllocaInst *slot = createEntryAlloca(
                currentLlvmFn_, toLlvmType(loc.type), loc.isParam ? (loc.name + ".addr") : loc.name);
            if (types().isZone(loc.type)) {
                slot->setAlignment(llvm::Align(16));
            }
            localAllocas_[loc.id] = slot;
        } else if (locNeedsDrop) {
            localAllocas_[loc.id] = createEntryAlloca(
                currentLlvmFn_, llvm::Type::getInt8Ty(ctx_), loc.name + ".zst");
        }
        if (locNeedsDrop && loc.dropElision == hir::DropElision::Dynamic) {
            llvm::AllocaInst *flag = createEntryAlloca(
                currentLlvmFn_, llvm::Type::getInt1Ty(ctx_), loc.name + ".dropflag");
            builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), flag);
            localDropFlags_[loc.id] = flag;
        }
    }

    // Depth-0 cleanup scope holds function parameters that need Drop.
    deferStack_.emplace_back();

    if (hirFn.isExtern && fnCAbiSigs_[hirFn.id].has_value()) {
        const CAbiSignature &sig = *fnCAbiSigs_[hirFn.id];
        unsigned llvmArgIdx = 0;
        if (sig.ret.kind == CAbiPassKind::SRet) {
            currentSRetPtr_ = currentLlvmFn_->getArg(llvmArgIdx++);
            currentSRetPtr_->setName("agg.result");
        }
        size_t paramIdx = 0;
        uint32_t dbgArgNo = 1;
        for (const auto &loc : hirFn.locals) {
            if (!loc.isParam) {
                continue;
            }
            const CAbiArgInfo &pInfo = sig.params[paramIdx++];
            if (pInfo.padInRegBefore) {
                llvm::Argument *padArg = currentLlvmFn_->getArg(llvmArgIdx++);
                padArg->setName("inreg.pad");
            }
            switch (pInfo.kind) {
            case CAbiPassKind::Ignore:
                break;
            case CAbiPassKind::Direct: {
                llvm::Argument *arg = currentLlvmFn_->getArg(llvmArgIdx++);
                arg->setName(loc.name);
                builder_.CreateStore(arg, localAllocas_[loc.id]);
                emitDebugLocalDeclare(loc, localAllocas_[loc.id], dbgArgNo++);
                break;
            }
            case CAbiPassKind::Coerce: {
                std::vector<llvm::Value *> coercedVals;
                coercedVals.reserve(pInfo.coercedTypes.size());
                for (size_t k = 0; k < pInfo.coercedTypes.size(); ++k) {
                    llvm::Argument *arg = currentLlvmFn_->getArg(llvmArgIdx++);
                    arg->setName(loc.name + ".c" + std::to_string(k));
                    coercedVals.push_back(arg);
                }
                llvm::Value *unpacked = emitCAbiUnpackFromCoerced(coercedVals, pInfo);
                builder_.CreateStore(unpacked, localAllocas_[loc.id]);
                emitDebugLocalDeclare(loc, localAllocas_[loc.id], dbgArgNo++);
                break;
            }
            case CAbiPassKind::Indirect: {
                llvm::Argument *arg = currentLlvmFn_->getArg(llvmArgIdx++);
                arg->setName(loc.name + ".ptr");
                const uint64_t loadAlign = (pInfo.useByVal && pInfo.byValAlign > 0)
                                               ? std::min(pInfo.align, pInfo.byValAlign)
                                               : pInfo.align;
                emitCopyValue(localAllocas_[loc.id], arg, loc.type, typeAlignment(loc.type),
                              std::max<uint64_t>(1ULL, loadAlign));
                emitDebugLocalDeclare(loc, localAllocas_[loc.id], dbgArgNo++);
                break;
            }
            case CAbiPassKind::SRet:
                break;
            }
        }
    } else {
        unsigned llvmArgIdx = 0;
        if (usesInternalSRet(hirFn.returnType)) {
            currentSRetPtr_ = currentLlvmFn_->getArg(llvmArgIdx++);
            currentSRetPtr_->setName("agg.result");
        }
        uint32_t dbgArgNo = 1;
        for (const auto &loc : hirFn.locals) {
            if (!loc.isParam || types().isZeroSized(loc.type)) {
                continue;
            }
            llvm::Argument *arg = currentLlvmFn_->getArg(llvmArgIdx++);
            if (types().isZone(loc.type)) {
                arg->setName(loc.name);
                localAllocas_[loc.id] = arg;
                ++dbgArgNo;
                continue;
            }
            if (usesInternalIndirectParam(loc.type)) {
                arg->setName(loc.name + ".ptr");
                const uint64_t al = typeAlignment(loc.type);
                emitCopyValue(localAllocas_[loc.id], arg, loc.type, al, al);
                emitDebugLocalDeclare(loc, localAllocas_[loc.id], dbgArgNo++);
                continue;
            }
            arg->setName(loc.name);
            builder_.CreateStore(arg, localAllocas_[loc.id]);
            emitDebugLocalDeclare(loc, localAllocas_[loc.id], dbgArgNo++);
        }
    }

    // Mark Drop-needing parameters live and register them in depth-0 cleanup scope.
    for (const auto &loc : hirFn.locals) {
        if (loc.isParam && hirProgram_->needsDrop(loc.type) &&
            loc.dropElision != hir::DropElision::AlwaysMoved) {
            if (localDropFlags_[loc.id] != nullptr) {
                builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_), localDropFlags_[loc.id]);
            }
            deferStack_[0].actions.push_back(CleanupAction{nullptr, loc.id});
        }
    }

    const bool useSRetDirect = (currentSRetPtr_ != nullptr && isLargeAggregate(hirFn.returnType));
    llvm::Value *bodyVal = nullptr;
    if (hirFn.body) {
        if (useSRetDirect) {
            uint64_t sretAlign = typeAlignment(hirFn.returnType);
            if (hirFn.isExtern && fnCAbiSigs_[hirFn.id].has_value()) {
                sretAlign = fnCAbiSigs_[hirFn.id]->ret.align;
            }
            emitExprInto(*hirFn.body, currentSRetPtr_, sretAlign);
        } else {
            bodyVal = emitExpr(*hirFn.body);
        }
    }

    if (!isTerminated()) {
        emitDefersDownTo(0, bodyVal, useSRetDirect ? currentSRetPtr_ : nullptr);
    }
    deferStack_.clear();

    if (!isTerminated()) {
        setDebugLoc(hirFn.span);
        if (useSRetDirect) {
            builder_.CreateRetVoid();
        } else {
            emitFunctionReturn(bodyVal);
        }
    }

    builder_.SetCurrentDebugLocation(llvm::DebugLoc());
    currentDIScope_ = nullptr;
    inCriticalCodeGen_ = savedFnCritical;
    options_.runtimeChecks = savedFnRuntimeChecks;
    currentHirFn_ = nullptr;
    currentLlvmFn_ = nullptr;
    currentSRetPtr_ = nullptr;
    localAllocas_.clear();
    localDropFlags_.clear();
}

llvm::Value *CodeGen::emitAddress(const hir::Expr &place) {
    if (isTerminated()) {
        return nullptr;
    }

    if (types().isNever(place.type)) {
        (void)emitExpr(place);
        return nullptr;
    }

    if (const auto *lr = std::get_if<hir::LocalRef>(&place.node)) {
        if (localAllocas_[lr->local] == nullptr) {
            // Zero-sized local whose address is taken: allocate a unique 1-byte stack slot.
            localAllocas_[lr->local] = createEntryAlloca(
                currentLlvmFn_, llvm::Type::getInt8Ty(ctx_),
                currentHirFn_->locals[lr->local].name + ".zst");
        }
        return localAllocas_[lr->local];
    }

    if (const auto *gr = std::get_if<hir::GlobalRef>(&place.node)) {
        return llvmExternGlobals_[gr->global];
    }

    if (const auto *dr = std::get_if<hir::DerefExpr>(&place.node)) {
        return emitExpr(*dr->operand);
    }

    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&place.node)) {
        llvm::Value *basePtr = fa->autoDeref ? emitExpr(*fa->base) : emitAddress(*fa->base);
        if (isTerminated() || !basePtr) {
            return nullptr;
        }
        const RecordDef &rec = types().getRecord(fa->recordId);
        if (rec.hasExplicitCLayout) {
            return emitCFieldPtr(basePtr, rec, fa->fieldIndex);
        }
        if (rec.isUnion) {
            return basePtr;
        }
        const uint32_t llvmIdx = recordFieldToLlvmIdx_[fa->recordId][fa->fieldIndex];
        if (llvmIdx == kZeroSizedFieldIdx) {
            return basePtr;
        }
        return builder_.CreateStructGEP(llvmRecordTypes_[fa->recordId], basePtr, llvmIdx,
                                        "field.ptr");
    }

    if (const auto *ti = std::get_if<hir::TupleIndexExpr>(&place.node)) {
        llvm::Value *basePtr = ti->autoDeref ? emitExpr(*ti->base) : emitAddress(*ti->base);
        if (isTerminated() || !basePtr) {
            return nullptr;
        }
        const TypeId tupTy =
            ti->autoDeref ? types().get(ti->base->type).ptrInfo.pointee : ti->base->type;
        const uint32_t phys = tuplePhysicalIndex(tupTy, ti->index);
        if (phys == kZeroSizedFieldIdx) {
            return basePtr;
        }
        return builder_.CreateStructGEP(toLlvmType(tupTy), basePtr, phys, "tup.ptr");
    }

    if (const auto *ix = std::get_if<hir::IndexExpr>(&place.node)) {
        if (types().isSlice(ix->containerType) || types().isStr(ix->containerType)) {
            llvm::Value *sliceVal = nullptr;
            if (ix->autoDeref) {
                llvm::Value *slicePtr = emitExpr(*ix->base);
                if (isTerminated() || !slicePtr) {
                    return nullptr;
                }
                sliceVal = builder_.CreateLoad(sliceStructTy_, slicePtr, "slice.deref");
            } else {
                sliceVal = emitExpr(*ix->base);
                if (isTerminated() || !sliceVal) {
                    return nullptr;
                }
            }
            llvm::Value *idxVal = emitExpr(*ix->index);
            if (isTerminated() || !idxVal) {
                return nullptr;
            }
            if (options_.runtimeChecks) {
                llvm::Value *sliceLen = builder_.CreateExtractValue(sliceVal, {1}, "slice.len");
                llvm::Value *oob = builder_.CreateICmpUGE(idxVal, sliceLen, "idx.oob");
                emitTrapIf(oob, "slice.bounds");
            }
            llvm::Value *dataPtr = builder_.CreateExtractValue(sliceVal, {0}, "slice.ptr");
            if (types().isZeroSized(place.type)) {
                return dataPtr;
            }
            return builder_.CreateInBoundsGEP(toLlvmType(place.type), dataPtr, {idxVal},
                                              "elem.ptr");
        }

        llvm::Value *basePtr = ix->autoDeref ? emitExpr(*ix->base) : emitAddress(*ix->base);
        if (isTerminated() || !basePtr) {
            return nullptr;
        }
        llvm::Value *idxVal = emitExpr(*ix->index);
        if (isTerminated() || !idxVal) {
            return nullptr;
        }
        if (options_.runtimeChecks) {
            llvm::Value *arrLen = llvm::ConstantInt::get(
                llvm::Type::getInt64Ty(ctx_), types().get(ix->containerType).arrayInfo.length);
            llvm::Value *oob = builder_.CreateICmpUGE(idxVal, arrLen, "idx.oob");
            emitTrapIf(oob, "arr.bounds");
        }
        if (types().isZeroSized(place.type)) {
            return basePtr;
        }
        llvm::Value *zero = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
        return builder_.CreateInBoundsGEP(toLlvmType(ix->containerType), basePtr, {zero, idxVal},
                                          "elem.ptr");
    }

    return nullptr;
}

void CodeGen::emitExprInto(const hir::Expr &expr, llvm::Value *dstPtr, uint64_t dstAlign) {
    if (isTerminated()) {
        return;
    }
    if (types().isNever(expr.type) || types().isZeroSized(expr.type)) {
        (void)emitExpr(expr);
        return;
    }
    setDebugLoc(expr.span);
    const uint64_t align = dstAlign ? dstAlign : typeAlignment(expr.type);

    if (!isLargeAggregate(expr.type)) {
        llvm::Value *v = emitExpr(expr);
        if (!isTerminated() && v != nullptr && dstPtr != nullptr) {
            llvm::StoreInst *st = builder_.CreateStore(v, dstPtr);
            st->setAlignment(llvm::Align(align));
        }
        return;
    }

    std::visit(
        [&](const auto &node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::LocalRef>) {
                if (node.isMove && node.local < localDropFlags_.size() &&
                    localDropFlags_[node.local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_),
                                         localDropFlags_[node.local]);
                }
                emitCopyValue(dstPtr, localAllocas_[node.local], expr.type, align,
                              typeAlignment(expr.type));
            } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                const uint64_t srcAlign =
                    types().isPackedRecord(expr.type) ? 1ULL : typeAlignment(expr.type);
                emitCopyValue(dstPtr, llvmExternGlobals_[node.global], expr.type, align, srcAlign);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                llvm::Value *srcPtr = emitExpr(*node.operand);
                if (!isTerminated() && srcPtr != nullptr) {
                    const uint64_t srcAlign =
                        types().isPackedRecord(expr.type) ? 1ULL : typeAlignment(expr.type);
                    emitCopyValue(dstPtr, srcPtr, expr.type, align, srcAlign);
                }
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                if (node.autoDeref || isAddressable(*node.base)) {
                    llvm::Value *srcPtr = emitAddress(expr);
                    if (!isTerminated() && srcPtr != nullptr) {
                        const uint64_t srcAlign = (computePlaceAlignment(expr) == 1)
                                                      ? 1ULL
                                                      : typeAlignment(expr.type);
                        emitCopyValue(dstPtr, srcPtr, expr.type, align, srcAlign);
                    }
                    return;
                }
                const uint64_t baseAlign = typeAlignment(node.base->type);
                llvm::AllocaInst *baseTmp =
                    createEntryAlloca(currentLlvmFn_, toLlvmType(node.base->type), "rec.rval.tmp");
                baseTmp->setAlignment(llvm::Align(baseAlign));
                emitExprInto(*node.base, baseTmp, baseAlign);
                if (isTerminated()) return;
                const RecordDef &rec = types().getRecord(node.recordId);
                llvm::Value *fieldPtr = baseTmp;
                if (rec.hasExplicitCLayout) {
                    fieldPtr = emitCFieldPtr(baseTmp, rec, node.fieldIndex);
                } else if (!rec.isUnion) {
                    const uint32_t llvmIdx = recordFieldToLlvmIdx_[node.recordId][node.fieldIndex];
                    if (llvmIdx == kZeroSizedFieldIdx) return;
                    fieldPtr = builder_.CreateStructGEP(llvmRecordTypes_[node.recordId], baseTmp,
                                                        llvmIdx, "rec.rval.fld");
                }
                const uint64_t srcAlign =
                    (rec.isPacked || rec.hasExplicitCLayout) ? 1ULL : typeAlignment(expr.type);
                emitCopyValue(dstPtr, fieldPtr, expr.type, align, srcAlign);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                if (node.autoDeref || isAddressable(*node.base)) {
                    llvm::Value *srcPtr = emitAddress(expr);
                    if (!isTerminated() && srcPtr != nullptr) {
                        const uint64_t srcAlign = (computePlaceAlignment(expr) == 1)
                                                      ? 1ULL
                                                      : typeAlignment(expr.type);
                        emitCopyValue(dstPtr, srcPtr, expr.type, align, srcAlign);
                    }
                    return;
                }
                const TypeId tupTy = node.base->type;
                const uint64_t baseAlign = typeAlignment(tupTy);
                llvm::AllocaInst *baseTmp =
                    createEntryAlloca(currentLlvmFn_, toLlvmType(tupTy), "tup.rval.tmp");
                baseTmp->setAlignment(llvm::Align(baseAlign));
                emitExprInto(*node.base, baseTmp, baseAlign);
                if (isTerminated()) return;
                const uint32_t phys = tuplePhysicalIndex(tupTy, node.index);
                if (phys == kZeroSizedFieldIdx) return;
                llvm::Value *ep =
                    builder_.CreateStructGEP(toLlvmType(tupTy), baseTmp, phys, "tup.rval.el");
                emitCopyValue(dstPtr, ep, expr.type, align, typeAlignment(expr.type));
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                if (types().isSlice(node.containerType) || types().isStr(node.containerType) ||
                    node.autoDeref || isAddressable(*node.base)) {
                    llvm::Value *srcPtr = emitAddress(expr);
                    if (!isTerminated() && srcPtr != nullptr) {
                        const uint64_t srcAlign = (computePlaceAlignment(expr) == 1)
                                                      ? 1ULL
                                                      : typeAlignment(expr.type);
                        emitCopyValue(dstPtr, srcPtr, expr.type, align, srcAlign);
                    }
                    return;
                }
                const uint64_t baseAlign = typeAlignment(node.containerType);
                llvm::Type *arrLlvmTy = toLlvmType(node.containerType);
                llvm::AllocaInst *baseTmp =
                    createEntryAlloca(currentLlvmFn_, arrLlvmTy, "arr.rval.tmp");
                baseTmp->setAlignment(llvm::Align(baseAlign));
                emitExprInto(*node.base, baseTmp, baseAlign);
                if (isTerminated()) return;
                llvm::Value *idxVal = emitExpr(*node.index);
                if (isTerminated() || !idxVal) return;
                if (options_.runtimeChecks) {
                    llvm::Value *arrLen = llvm::ConstantInt::get(
                        llvm::Type::getInt64Ty(ctx_),
                        types().get(node.containerType).arrayInfo.length);
                    llvm::Value *oob = builder_.CreateICmpUGE(idxVal, arrLen, "idx.oob");
                    emitTrapIf(oob, "arr.bounds");
                }
                llvm::Value *zero = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
                llvm::Value *ep =
                    builder_.CreateInBoundsGEP(arrLlvmTy, baseTmp, {zero, idxVal}, "elem.ptr");
                emitCopyValue(dstPtr, ep, expr.type, align, typeAlignment(expr.type));
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                llvm::StructType *stTy = llvmRecordTypes_[node.recordId];
                const RecordDef &rec = types().getRecord(node.recordId);
                if (rec.hasExplicitCLayout) {
                    emitZeroInit(dstPtr, expr.type, align);
                    for (const auto &[fieldIdx, valExpr] : node.fieldInits) {
                        const RecordFieldInfo &fi = rec.fields[fieldIdx];
                        if (fi.isBitfield) {
                            llvm::Value *v = emitExpr(*valExpr);
                            if (isTerminated()) return;
                            if (v) emitBitfieldStore(dstPtr, fi, v);
                        } else {
                            llvm::Value *fp = emitCFieldPtr(dstPtr, rec, fieldIdx);
                            emitExprInto(*valExpr, fp,
                                         rec.isPacked ? 1ULL : std::min(align, typeAlignment(fi.type)));
                            if (isTerminated()) return;
                        }
                    }
                    return;
                }
                if (rec.isUnion) {
                    emitZeroInit(dstPtr, expr.type, align);
                    if (!node.fieldInits.empty()) {
                        emitExprInto(*node.fieldInits[0].second, dstPtr,
                                     rec.isPacked ? 1ULL : align);
                    }
                    return;
                }
                for (const auto &[fieldIdx, valExpr] : node.fieldInits) {
                    const uint32_t llvmIdx = recordFieldToLlvmIdx_[node.recordId][fieldIdx];
                    if (llvmIdx == kZeroSizedFieldIdx) {
                        (void)emitExpr(*valExpr);
                    } else {
                        llvm::Value *fp =
                            builder_.CreateStructGEP(stTy, dstPtr, llvmIdx, "rec.f.ptr");
                        const uint64_t fAlign =
                            rec.isPacked ? 1ULL : std::min(align, typeAlignment(valExpr->type));
                        emitExprInto(*valExpr, fp, fAlign);
                    }
                    if (isTerminated()) return;
                }
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                llvm::Type *tupTy = toLlvmType(expr.type);
                for (uint32_t i = 0; i < node.elements.size(); ++i) {
                    const uint32_t phys = tuplePhysicalIndex(expr.type, i);
                    if (phys == kZeroSizedFieldIdx) {
                        (void)emitExpr(*node.elements[i]);
                    } else {
                        llvm::Value *ep =
                            builder_.CreateStructGEP(tupTy, dstPtr, phys, "tup.e.ptr");
                        const uint64_t eAlign =
                            std::min(align, typeAlignment(node.elements[i]->type));
                        emitExprInto(*node.elements[i], ep, eAlign);
                    }
                    if (isTerminated()) return;
                }
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                const ChoiceDef &ch = types().getChoice(node.choiceId);
                const ChoiceVariantInfo &vInfo = ch.variants[node.variantIndex];
                llvm::StructType *choiceTy = llvmChoiceTypes_[node.choiceId];
                emitZeroInit(dstPtr, expr.type, align);
                llvm::Value *tagPtr =
                    builder_.CreateStructGEP(choiceTy, dstPtr, 0, "choice.tag.ptr");
                builder_.CreateStore(
                    llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), node.variantIndex),
                    tagPtr);
                if (!vInfo.payloadZeroSized) {
                    llvm::Value *payloadPtr =
                        builder_.CreateStructGEP(choiceTy, dstPtr, 1, "choice.payload.ptr");
                    if (vInfo.kind == VariantKind::Tuple && node.tuplePayload) {
                        emitExprInto(*node.tuplePayload, payloadPtr,
                                     std::min(align, typeAlignment(vInfo.tuplePayloadType)));
                    } else if (vInfo.kind == VariantKind::Record) {
                        auto *recPayloadTy = llvm::cast<llvm::StructType>(
                            choiceVariantPayloadTypes_[node.choiceId][node.variantIndex]);
                        for (const auto &[fIdx, exprPtr] : node.fieldInits) {
                            const uint32_t llvmIdx =
                                choiceVariantFieldToLlvmIdx_[node.choiceId][node.variantIndex]
                                                            [fIdx];
                            if (llvmIdx == kZeroSizedFieldIdx) {
                                (void)emitExpr(*exprPtr);
                            } else {
                                llvm::Value *fp = builder_.CreateStructGEP(
                                    recPayloadTy, payloadPtr, llvmIdx, "choice.f.ptr");
                                emitExprInto(*exprPtr, fp,
                                             std::min(align, typeAlignment(exprPtr->type)));
                            }
                            if (isTerminated()) return;
                        }
                    }
                } else {
                    if (vInfo.kind == VariantKind::Tuple && node.tuplePayload) {
                        (void)emitExpr(*node.tuplePayload);
                    } else if (vInfo.kind == VariantKind::Record) {
                        for (const auto &[fIdx, exprPtr] : node.fieldInits) {
                            (void)emitExpr(*exprPtr);
                            if (isTerminated()) return;
                        }
                    }
                }
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                llvm::Type *arrTy = toLlvmType(expr.type);
                llvm::Value *zero = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
                for (size_t i = 0; i < node.elements.size(); ++i) {
                    llvm::Value *idx = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), i);
                    llvm::Value *ep = builder_.CreateInBoundsGEP(arrTy, dstPtr, {zero, idx});
                    emitExprInto(*node.elements[i], ep,
                                 std::min(align, typeAlignment(node.elements[i]->type)));
                    if (isTerminated()) return;
                }
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                auto *arrTy = llvm::cast<llvm::ArrayType>(toLlvmType(expr.type));
                const TypeId elemTy = types().get(expr.type).arrayInfo.element;
                const uint64_t elemAlign = std::min(align, typeAlignment(elemTy));
                if (!isLargeAggregate(elemTy)) {
                    llvm::Value *val = emitExpr(*node.value);
                    if (isTerminated() || !val) return;
                    if (auto *c = llvm::dyn_cast<llvm::Constant>(val)) {
                        if (c->isNullValue()) {
                            emitZeroInit(dstPtr, expr.type, align);
                            return;
                        }
                    }
                    if (val->getType()->isIntegerTy(8)) {
                        const uint64_t sz =
                            module_->getDataLayout().getTypeAllocSize(arrTy).getFixedValue();
                        builder_.CreateMemSet(
                            dstPtr, val, llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), sz),
                            llvm::MaybeAlign(align));
                        return;
                    }
                    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::AllocaInst *idxSlot =
                        createEntryAlloca(currentLlvmFn_, i64Ty, "arr.rep.idx");
                    builder_.CreateStore(llvm::ConstantInt::get(i64Ty, 0), idxSlot);
                    llvm::BasicBlock *condBB =
                        llvm::BasicBlock::Create(ctx_, "arr.rep.cond", currentLlvmFn_);
                    llvm::BasicBlock *bodyBB =
                        llvm::BasicBlock::Create(ctx_, "arr.rep.body", currentLlvmFn_);
                    llvm::BasicBlock *doneBB =
                        llvm::BasicBlock::Create(ctx_, "arr.rep.done", currentLlvmFn_);
                    builder_.CreateBr(condBB);
                    builder_.SetInsertPoint(condBB);
                    llvm::Value *curIdx = builder_.CreateLoad(i64Ty, idxSlot, "i");
                    llvm::Value *cond =
                        builder_.CreateICmpULT(curIdx, llvm::ConstantInt::get(i64Ty, node.count));
                    builder_.CreateCondBr(cond, bodyBB, doneBB);
                    builder_.SetInsertPoint(bodyBB);
                    llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
                    llvm::Value *elemPtr =
                        builder_.CreateInBoundsGEP(arrTy, dstPtr, {zero, curIdx});
                    llvm::StoreInst *st = builder_.CreateStore(val, elemPtr);
                    st->setAlignment(llvm::Align(elemAlign));
                    builder_.CreateStore(
                        builder_.CreateAdd(curIdx, llvm::ConstantInt::get(i64Ty, 1)), idxSlot);
                    builder_.CreateBr(condBB);
                    builder_.SetInsertPoint(doneBB);
                    return;
                }
                // Large-aggregate element repeat: construct element 0 in-place, then memcpy 1..N-1.
                if (node.count == 0) {
                    (void)emitExpr(*node.value);
                    return;
                }
                llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
                llvm::Value *elem0Ptr = builder_.CreateInBoundsGEP(arrTy, dstPtr, {zero, zero});
                emitExprInto(*node.value, elem0Ptr, elemAlign);
                if (isTerminated() || node.count == 1) return;
                llvm::AllocaInst *idxSlot =
                    createEntryAlloca(currentLlvmFn_, i64Ty, "arr.rep.idx");
                builder_.CreateStore(llvm::ConstantInt::get(i64Ty, 1), idxSlot);
                llvm::BasicBlock *condBB =
                    llvm::BasicBlock::Create(ctx_, "arr.rep.cond", currentLlvmFn_);
                llvm::BasicBlock *bodyBB =
                    llvm::BasicBlock::Create(ctx_, "arr.rep.body", currentLlvmFn_);
                llvm::BasicBlock *doneBB =
                    llvm::BasicBlock::Create(ctx_, "arr.rep.done", currentLlvmFn_);
                builder_.CreateBr(condBB);
                builder_.SetInsertPoint(condBB);
                llvm::Value *curIdx = builder_.CreateLoad(i64Ty, idxSlot, "i");
                llvm::Value *cond =
                    builder_.CreateICmpULT(curIdx, llvm::ConstantInt::get(i64Ty, node.count));
                builder_.CreateCondBr(cond, bodyBB, doneBB);
                builder_.SetInsertPoint(bodyBB);
                llvm::Value *elemPtr = builder_.CreateInBoundsGEP(arrTy, dstPtr, {zero, curIdx});
                emitCopyValue(elemPtr, elem0Ptr, elemTy, elemAlign, elemAlign);
                builder_.CreateStore(builder_.CreateAdd(curIdx, llvm::ConstantInt::get(i64Ty, 1)),
                                     idxSlot);
                builder_.CreateBr(condBB);
                builder_.SetInsertPoint(doneBB);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                (void)emitCall(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                (void)emitIndirectCall(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                (void)emitBlock(node, expr.span, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                (void)emitIf(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                (void)emitWhen(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                (void)emitWhenMatch(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                (void)emitLoop(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                (void)emitDispatch(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                (void)emitZone(node, expr.type, dstPtr, align);
            } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                llvm::Value *v = emitAsm(node, expr.type);
                if (!isTerminated() && v != nullptr) {
                    if (node.outputTypes.size() > 1) {
                        llvm::Type *tupTy = toLlvmType(expr.type);
                        for (uint32_t i = 0; i < node.outputTypes.size(); ++i) {
                            const uint32_t phys = tuplePhysicalIndex(expr.type, i);
                            if (phys == kZeroSizedFieldIdx) continue;
                            llvm::Value *el = builder_.CreateExtractValue(v, {i}, "asm.out.el");
                            llvm::Value *ep =
                                builder_.CreateStructGEP(tupTy, dstPtr, phys, "asm.out.ptr");
                            const uint64_t eAlign =
                                std::min(align, typeAlignment(node.outputTypes[i]));
                            llvm::StoreInst *st = builder_.CreateStore(el, ep);
                            st->setAlignment(llvm::Align(eAlign));
                        }
                    } else {
                        llvm::StoreInst *st = builder_.CreateStore(v, dstPtr);
                        st->setAlignment(llvm::Align(align));
                    }
                }
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                if (node.kind == hir::IntrinsicKind::SimdToArray) {
                    llvm::Value *v = emitExpr(*node.args[0]);
                    if (!isTerminated() && v != nullptr) {
                        const auto &vi = types().get(node.elemType).vecInfo;
                        if (types().isBool(vi.element)) {
                            llvm::Type *arrLlvmTy = toLlvmType(expr.type);
                            llvm::Value *zero =
                                llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
                            for (uint32_t i = 0; i < vi.lanes; ++i) {
                                llvm::Value *el = builder_.CreateExtractElement(v, i, "v2a.el");
                                llvm::Value *ep = builder_.CreateInBoundsGEP(
                                    arrLlvmTy, dstPtr,
                                    {zero, llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), i)});
                                builder_.CreateStore(el, ep);
                            }
                        } else {
                            llvm::StoreInst *st = builder_.CreateStore(v, dstPtr);
                            st->setAlignment(llvm::Align(align));
                        }
                    }
                    return;
                }
                if (node.kind == hir::IntrinsicKind::PtrRead ||
                    node.kind == hir::IntrinsicKind::PtrReadUnaligned) {
                    llvm::Value *src = emitExpr(*node.args[0]);
                    if (!isTerminated() && src != nullptr) {
                        const uint64_t srcAlign =
                            (node.kind == hir::IntrinsicKind::PtrReadUnaligned ||
                             types().isPackedRecord(expr.type))
                                ? 1ULL
                                : typeAlignment(expr.type);
                        emitCopyValue(dstPtr, src, expr.type, align, srcAlign);
                    }
                    return;
                }
                if (node.kind == hir::IntrinsicKind::BitCast) {
                    const TypeId srcTy = node.args[0]->type;
                    if (!types().isZeroSized(srcTy)) {
                        const uint64_t srcAlign = typeAlignment(srcTy);
                        llvm::AllocaInst *tmp =
                            createEntryAlloca(currentLlvmFn_, toLlvmType(srcTy), "bcast.src");
                        tmp->setAlignment(llvm::Align(std::max(srcAlign, align)));
                        emitExprInto(*node.args[0], tmp, srcAlign);
                        if (!isTerminated()) {
                            emitCopyValue(dstPtr, tmp, expr.type, align, srcAlign);
                        }
                    }
                    return;
                }
                if (node.kind == hir::IntrinsicKind::BlackBox) {
                    emitExprInto(*node.args[0], dstPtr, align);
                    if (!isTerminated()) {
                        llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
                        llvm::FunctionType *ft =
                            llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), {ptrTy}, false);
                        llvm::InlineAsm *ia = llvm::InlineAsm::get(
                            ft, "", "r,~{memory}", /*hasSideEffects=*/true);
                        builder_.CreateCall(ia, {dstPtr});
                    }
                    return;
                }
                llvm::Value *v = emitIntrinsic(node, expr.type, expr.span);
                if (!isTerminated() && v != nullptr) {
                    llvm::StoreInst *st = builder_.CreateStore(v, dstPtr);
                    st->setAlignment(llvm::Align(align));
                }
            } else {
                llvm::Value *v = emitExpr(expr);
                if (!isTerminated() && v != nullptr) {
                    llvm::StoreInst *st = builder_.CreateStore(v, dstPtr);
                    st->setAlignment(llvm::Align(align));
                }
            }
        },
        expr.node);
}

llvm::Value *CodeGen::emitExpr(const hir::Expr &expr) {
    if (isTerminated()) {
        return nullptr;
    }
    setDebugLoc(expr.span);

    return std::visit(
        [&](const auto &node) -> llvm::Value * {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::IntConst>) {
                llvm::Type *ty = toLlvmType(expr.type);
                return llvm::ConstantInt::get(ty, node.bits, types().isSignedInt(expr.type));
            } else if constexpr (std::is_same_v<T, hir::FloatConst>) {
                llvm::Type *ty = toLlvmType(expr.type);
                return llvm::ConstantFP::get(ty, node.value);
            } else if constexpr (std::is_same_v<T, hir::BoolConst>) {
                return llvm::ConstantInt::get(llvm::Type::getInt1Ty(ctx_), node.value ? 1 : 0);
            } else if constexpr (std::is_same_v<T, hir::UnitConst>) {
                return nullptr;
            } else if constexpr (std::is_same_v<T, hir::NullConst>) {
                return llvm::ConstantPointerNull::get(llvm::PointerType::getUnqual(ctx_));
            } else if constexpr (std::is_same_v<T, hir::StrConst>) {
                return emitStrConst(node.value);
            } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                if (node.isMove && node.local < localDropFlags_.size() &&
                    localDropFlags_[node.local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_),
                                         localDropFlags_[node.local]);
                }
                if (types().isZeroSized(expr.type)) {
                    return nullptr;
                }
                llvm::Value *slot = localAllocas_[node.local];
                return builder_.CreateLoad(toLlvmType(expr.type), slot,
                                           currentHirFn_->locals[node.local].name + ".val");
            } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                if (types().isZeroSized(expr.type)) {
                    return nullptr;
                }
                llvm::GlobalVariable *gv = llvmExternGlobals_[node.global];
                llvm::LoadInst *ld =
                    builder_.CreateLoad(toLlvmType(expr.type), gv,
                                        hirProgram_->externGlobals[node.global].name + ".val");
                if (types().isPackedRecord(expr.type)) {
                    ld->setAlignment(llvm::Align(1));
                }
                return ld;
            } else if constexpr (std::is_same_v<T, hir::FnRef>) {
                return llvmFunctions_[node.fn];
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                return emitUnary(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                if (types().isNever(expr.type) || types().isNever(node.operand->type)) {
                    (void)emitExpr(*node.operand);
                    return nullptr;
                }
                if (node.allowRvalueTemp && !isAddressable(*node.operand)) {
                    if (types().isZeroSized(node.operand->type)) {
                        (void)emitExpr(*node.operand);
                        if (isTerminated()) {
                            return nullptr;
                        }
                        return createEntryAlloca(currentLlvmFn_, llvm::Type::getInt8Ty(ctx_),
                                                 "self.zst");
                    }
                    llvm::AllocaInst *tmp = createEntryAlloca(
                        currentLlvmFn_, toLlvmType(node.operand->type), "self.tmp");
                    tmp->setAlignment(llvm::Align(typeAlignment(node.operand->type)));
                    emitExprInto(*node.operand, tmp, typeAlignment(node.operand->type));
                    if (isTerminated()) {
                        return nullptr;
                    }
                    if (hirProgram_->needsDrop(node.operand->type) && !deferStack_.empty()) {
                        llvm::AllocaInst *flag = createEntryAlloca(
                            currentLlvmFn_, llvm::Type::getInt1Ty(ctx_), "self.tmp.dropflag");
                        // Initialize drop flag to false in entry block so skipped branches never drop.
                        {
                            llvm::IRBuilderBase::InsertPointGuard guard(builder_);
                            llvm::BasicBlock &entryBB = currentLlvmFn_->getEntryBlock();
                            builder_.SetInsertPoint(flag->getNextNode() ? flag->getNextNode()
                                                                        : entryBB.getTerminator());
                            if (!flag->getNextNode() && !entryBB.getTerminator()) {
                                builder_.SetInsertPoint(&entryBB);
                            }
                            builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), flag);
                        }
                        builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_), flag);
                        CleanupAction act;
                        act.tempDropPtr = tmp;
                        act.tempDropFlag = flag;
                        act.tempDropType = node.operand->type;
                        deferStack_.back().actions.push_back(act);
                    }
                    return tmp;
                }
                return emitAddress(*node.operand);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                llvm::Value *ptr = emitExpr(*node.operand);
                if (isTerminated() || !ptr || types().isZeroSized(expr.type)) {
                    return nullptr;
                }
                llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(expr.type), ptr, "deref");
                if (types().isPackedRecord(expr.type)) {
                    ld->setAlignment(llvm::Align(1));
                }
                return ld;
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                return emitFieldAccess(expr, node);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                return emitTupleIndex(expr, node);
            } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                return emitSliceProp(node);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                return emitIndex(expr, node);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                return emitSlice(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                return emitRecordLit(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                return emitTupleLit(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                return emitChoiceLit(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                return emitArrayLit(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                return emitArrayRepeat(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                return emitBinary(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                return emitAssign(node);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return emitCast(node);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                return emitCall(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                return emitIndirectCall(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                return emitBlock(node, expr.span);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                return emitIf(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                return emitWhen(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                return emitWhenMatch(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                return emitLoop(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                return emitBreak(node);
            } else if constexpr (std::is_same_v<T, hir::ContinueExpr>) {
                return emitContinue(node);
            } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                return emitReturn(node);
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                return emitDispatch(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                return emitJump(node);
            } else if constexpr (std::is_same_v<T, hir::DispatchAddrExpr>) {
                return emitDispatchAddr(node);
            } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                return emitAsm(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                return emitPtrOffset(node);
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                return emitIntrinsic(node, expr.type, expr.span);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                return emitZone(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                return emitZoneOp(node, expr.type);
            } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr> ||
                                 std::is_same_v<T, hir::ContractPredExpr> ||
                                 std::is_same_v<T, hir::ForallExpr>) {
                // Formal proof annotations generate zero runtime instructions.
                return nullptr;
            }
        },
        expr.node);
}

llvm::Constant *CodeGen::emitStrConstConstant(const std::string &value) {
    llvm::GlobalVariable *gv = nullptr;
    if (auto it = stringGlobals_.find(value); it != stringGlobals_.end()) {
        gv = it->second;
    } else {
        llvm::Constant *strData = llvm::ConstantDataArray::getString(ctx_, value, /*AddNull=*/true);
        const std::string baseName = ".str." + Sha256::hashString(value).substr(0, 16);
        std::string name = baseName;
        uint32_t suffix = 1;
        while (module_->getNamedGlobal(name) != nullptr) {
            name = baseName + "_" + std::to_string(suffix++);
        }
        gv = new llvm::GlobalVariable(*module_, strData->getType(), /*isConstant=*/true,
                                      llvm::GlobalValue::PrivateLinkage, strData, name);
        gv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
        gv->setAlignment(llvm::Align(1));
        stringGlobals_.emplace(value, gv);
    }

    llvm::Constant *lenVal =
        llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), static_cast<uint64_t>(value.size()));
    return llvm::ConstantStruct::get(sliceStructTy_, {gv, lenVal});
}

llvm::Value *CodeGen::emitStrConst(const std::string &value) {
    return emitStrConstConstant(value);
}

llvm::Value *CodeGen::emitStrEq(llvm::Value *lhs, llvm::Value *rhs, bool negate) {
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);
    llvm::Type *i1Ty = llvm::Type::getInt1Ty(ctx_);

    llvm::Value *lhsPtr = builder_.CreateExtractValue(lhs, {0}, "str.lptr");
    llvm::Value *lhsLen = builder_.CreateExtractValue(lhs, {1}, "str.llen");
    llvm::Value *rhsPtr = builder_.CreateExtractValue(rhs, {0}, "str.rptr");
    llvm::Value *rhsLen = builder_.CreateExtractValue(rhs, {1}, "str.rlen");

    llvm::BasicBlock *entryBB = builder_.GetInsertBlock();
    llvm::BasicBlock *condBB = llvm::BasicBlock::Create(ctx_, "streq.cond", currentLlvmFn_);
    llvm::BasicBlock *bodyBB = llvm::BasicBlock::Create(ctx_, "streq.body", currentLlvmFn_);
    llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "streq.done", currentLlvmFn_);

    llvm::Value *lenEq = builder_.CreateICmpEQ(lhsLen, rhsLen, "str.leneq");
    builder_.CreateCondBr(lenEq, condBB, doneBB);

    builder_.SetInsertPoint(condBB);
    llvm::PHINode *idxPhi = builder_.CreatePHI(i64Ty, 2, "streq.idx");
    idxPhi->addIncoming(llvm::ConstantInt::get(i64Ty, 0), entryBB);
    llvm::Value *more = builder_.CreateICmpULT(idxPhi, lhsLen, "streq.more");
    builder_.CreateCondBr(more, bodyBB, doneBB);

    builder_.SetInsertPoint(bodyBB);
    llvm::Value *lp = builder_.CreateInBoundsGEP(i8Ty, lhsPtr, {idxPhi}, "streq.lp");
    llvm::Value *rp = builder_.CreateInBoundsGEP(i8Ty, rhsPtr, {idxPhi}, "streq.rp");
    llvm::Value *lb = builder_.CreateLoad(i8Ty, lp, "streq.lb");
    llvm::Value *rb = builder_.CreateLoad(i8Ty, rp, "streq.rb");
    llvm::Value *byteEq = builder_.CreateICmpEQ(lb, rb, "streq.beq");
    llvm::Value *nextIdx =
        builder_.CreateAdd(idxPhi, llvm::ConstantInt::get(i64Ty, 1), "streq.next");
    idxPhi->addIncoming(nextIdx, bodyBB);
    builder_.CreateCondBr(byteEq, condBB, doneBB);

    builder_.SetInsertPoint(doneBB);
    llvm::PHINode *resPhi = builder_.CreatePHI(i1Ty, 3, "streq.res");
    resPhi->addIncoming(llvm::ConstantInt::getFalse(ctx_), entryBB);
    resPhi->addIncoming(llvm::ConstantInt::getTrue(ctx_), condBB);
    resPhi->addIncoming(llvm::ConstantInt::getFalse(ctx_), bodyBB);

    if (negate) {
        return builder_.CreateNot(resPhi, "strne.res");
    }
    return resPhi;
}

llvm::Value *CodeGen::emitUnary(const hir::UnaryExpr &u, TypeId resultType) {
    llvm::Value *val = emitExpr(*u.operand);
    if (isTerminated() || types().isZeroSized(resultType) || !val) {
        return nullptr;
    }

    switch (u.op) {
    case ast::UnaryOp::Neg:
        if (types().isVector(resultType)) {
            const TypeId el = types().get(resultType).vecInfo.element;
            if (types().isConcreteFloat(el)) {
                return builder_.CreateFNeg(val, "vfneg");
            }
            return builder_.CreateNeg(val, "vneg");
        }
        if (types().isConcreteFloat(resultType)) {
            return builder_.CreateFNeg(val, "fneg");
        }
        if (options_.runtimeChecks && types().isSignedInt(resultType)) {
            const uint32_t bw = types().bitWidth(resultType);
            llvm::Value *minVal =
                llvm::ConstantInt::get(val->getType(), static_cast<uint64_t>(1ULL << (bw - 1)));
            llvm::Value *isMin = builder_.CreateICmpEQ(val, minVal, "neg.ismin");
            emitTrapIf(isMin, "neg.ov");
        }
        return builder_.CreateNeg(val, "neg");
    case ast::UnaryOp::Pos:
        return val;
    case ast::UnaryOp::Not:
        return builder_.CreateNot(val, "lnot");
    case ast::UnaryOp::BitNot:
        return builder_.CreateNot(val, "bnot");
    }
    return nullptr;
}

llvm::Value *CodeGen::emitCFieldPtr(llvm::Value *basePtr, const RecordDef &rec,
                                    uint32_t fieldIndex) {
    if (!basePtr || fieldIndex >= rec.fields.size()) {
        return basePtr;
    }
    const uint64_t off = rec.fields[fieldIndex].cByteOffset;
    if (off == 0) {
        return basePtr;
    }
    return builder_.CreateInBoundsGEP(
        llvm::Type::getInt8Ty(ctx_), basePtr,
        llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), off), "cfield.ptr");
}

llvm::Value *CodeGen::emitBitfieldLoad(llvm::Value *basePtr, const RecordFieldInfo &field) {
    if (!basePtr || field.bitWidth == 0) {
        return nullptr;
    }
    const uint64_t byteOff = field.cTotalBitOffset / 8ULL;
    const uint32_t bitInByte = static_cast<uint32_t>(field.cTotalBitOffset % 8ULL);
    const uint32_t spanBytes = (bitInByte + field.bitWidth + 7U) / 8U;
    const uint32_t spanBits = spanBytes * 8U;

    llvm::Value *bytePtr =
        byteOff == 0
            ? basePtr
            : builder_.CreateInBoundsGEP(
                  llvm::Type::getInt8Ty(ctx_), basePtr,
                  llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), byteOff), "bf.ptr");

    llvm::IntegerType *spanTy = llvm::IntegerType::get(ctx_, spanBits);
    llvm::LoadInst *raw = builder_.CreateLoad(spanTy, bytePtr, "bf.raw");
    raw->setAlignment(llvm::Align(1));

    llvm::Value *shifted =
        bitInByte > 0 ? builder_.CreateLShr(raw, llvm::ConstantInt::get(spanTy, bitInByte), "bf.shr")
                      : static_cast<llvm::Value *>(raw);
    llvm::IntegerType *bfTy = llvm::IntegerType::get(ctx_, field.bitWidth);
    llvm::Value *trunc = builder_.CreateTrunc(shifted, bfTy, "bf.val");

    llvm::Type *dstTy = toLlvmType(field.type);
    if (types().isBool(field.type)) {
        return builder_.CreateICmpNE(trunc, llvm::ConstantInt::get(bfTy, 0), "bf.bool");
    }
    const unsigned dstBits = dstTy->getIntegerBitWidth();
    if (dstBits == field.bitWidth) {
        return trunc;
    }
    if (dstBits > field.bitWidth) {
        return types().isSignedInt(field.type)
                   ? builder_.CreateSExt(trunc, dstTy, "bf.sext")
                   : builder_.CreateZExt(trunc, dstTy, "bf.zext");
    }
    return builder_.CreateTrunc(trunc, dstTy, "bf.trunc");
}

void CodeGen::emitBitfieldStore(llvm::Value *basePtr, const RecordFieldInfo &field,
                                llvm::Value *val) {
    if (!basePtr || !val || field.bitWidth == 0 || isTerminated()) {
        return;
    }
    const uint64_t byteOff = field.cTotalBitOffset / 8ULL;
    const uint32_t bitInByte = static_cast<uint32_t>(field.cTotalBitOffset % 8ULL);
    const uint32_t spanBytes = (bitInByte + field.bitWidth + 7U) / 8U;
    const uint32_t spanBits = spanBytes * 8U;

    llvm::Value *bytePtr =
        byteOff == 0
            ? basePtr
            : builder_.CreateInBoundsGEP(
                  llvm::Type::getInt8Ty(ctx_), basePtr,
                  llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), byteOff), "bf.ptr");

    llvm::IntegerType *spanTy = llvm::IntegerType::get(ctx_, spanBits);
    llvm::LoadInst *oldRaw = builder_.CreateLoad(spanTy, bytePtr, "bf.old");
    oldRaw->setAlignment(llvm::Align(1));

    llvm::Value *valSpan = val;
    const unsigned valBits = val->getType()->getIntegerBitWidth();
    if (valBits < spanBits) {
        valSpan = builder_.CreateZExt(val, spanTy, "bf.vzext");
    } else if (valBits > spanBits) {
        valSpan = builder_.CreateTrunc(val, spanTy, "bf.vtrunc");
    }

    const llvm::APInt lowMask = llvm::APInt::getLowBitsSet(spanBits, field.bitWidth);
    llvm::Value *masked =
        builder_.CreateAnd(valSpan, llvm::ConstantInt::get(ctx_, lowMask), "bf.masked");
    llvm::Value *placed =
        bitInByte > 0
            ? builder_.CreateShl(masked, llvm::ConstantInt::get(spanTy, bitInByte), "bf.shl")
            : masked;
    const llvm::APInt clearMask = ~(lowMask.shl(bitInByte));
    llvm::Value *cleared =
        builder_.CreateAnd(oldRaw, llvm::ConstantInt::get(ctx_, clearMask), "bf.clr");
    llvm::Value *updated = builder_.CreateOr(cleared, placed, "bf.upd");
    llvm::StoreInst *st = builder_.CreateStore(updated, bytePtr);
    st->setAlignment(llvm::Align(1));
}

llvm::Value *CodeGen::emitFieldAccess(const hir::Expr &expr, const hir::FieldAccessExpr &fa) {
    const RecordDef &rec = types().getRecord(fa.recordId);
    const RecordFieldInfo &fi = rec.fields[fa.fieldIndex];

    if (fi.isBitfield) {
        llvm::Value *basePtr = nullptr;
        if (fa.autoDeref) {
            basePtr = emitExpr(*fa.base);
        } else if (isAddressable(*fa.base)) {
            basePtr = emitAddress(*fa.base);
        } else {
            llvm::StructType *stTy = llvmRecordTypes_[fa.recordId];
            const uint64_t baseAlign = typeAlignment(fa.base->type);
            llvm::AllocaInst *tmp = createEntryAlloca(currentLlvmFn_, stTy, "bf.rval.tmp");
            tmp->setAlignment(llvm::Align(baseAlign));
            emitExprInto(*fa.base, tmp, baseAlign);
            basePtr = tmp;
        }
        if (isTerminated() || !basePtr) {
            return nullptr;
        }
        return emitBitfieldLoad(basePtr, fi);
    }

    if (fa.autoDeref || isAddressable(*fa.base)) {
        llvm::Value *ptr = emitAddress(expr);
        if (isTerminated() || !ptr || types().isZeroSized(expr.type)) {
            return nullptr;
        }
        llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(expr.type), ptr, "field");
        if (computePlaceAlignment(expr) == 1 || rec.hasExplicitCLayout) {
            const uint64_t fAl =
                (computePlaceAlignment(expr) == 1 || (fi.cByteOffset % typeAlignment(expr.type)) != 0)
                    ? 1ULL
                    : typeAlignment(expr.type);
            ld->setAlignment(llvm::Align(fAl));
        }
        return ld;
    }

    // Rvalue record or union expression.
    if (rec.hasExplicitCLayout || isLargeAggregate(fa.base->type)) {
        llvm::StructType *stTy = llvmRecordTypes_[fa.recordId];
        const uint64_t baseAlign = typeAlignment(fa.base->type);
        llvm::AllocaInst *tmp = createEntryAlloca(currentLlvmFn_, stTy, "rec.rval.tmp");
        tmp->setAlignment(llvm::Align(baseAlign));
        emitExprInto(*fa.base, tmp, baseAlign);
        if (isTerminated() || types().isZeroSized(expr.type)) {
            return nullptr;
        }
        llvm::Value *fieldPtr = tmp;
        if (rec.hasExplicitCLayout) {
            fieldPtr = emitCFieldPtr(tmp, rec, fa.fieldIndex);
        } else if (!rec.isUnion) {
            const uint32_t llvmIdx = recordFieldToLlvmIdx_[fa.recordId][fa.fieldIndex];
            if (llvmIdx == kZeroSizedFieldIdx) {
                return nullptr;
            }
            fieldPtr = builder_.CreateStructGEP(stTy, tmp, llvmIdx, "rec.rval.fld");
        }
        llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(expr.type), fieldPtr, "field");
        if (rec.isPacked || rec.hasExplicitCLayout) {
            ld->setAlignment(llvm::Align(1));
        }
        return ld;
    }

    llvm::Value *baseVal = emitExpr(*fa.base);
    if (isTerminated() || !baseVal || types().isZeroSized(expr.type)) {
        return nullptr;
    }
    if (rec.isUnion) {
        llvm::StructType *uTy = llvmRecordTypes_[fa.recordId];
        llvm::AllocaInst *tmp = createEntryAlloca(currentLlvmFn_, uTy, "union.tmp");
        builder_.CreateStore(baseVal, tmp);
        llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(expr.type), tmp, "union.field");
        if (rec.isPacked) {
            ld->setAlignment(llvm::Align(1));
        }
        return ld;
    }
    const uint32_t llvmIdx = recordFieldToLlvmIdx_[fa.recordId][fa.fieldIndex];
    if (llvmIdx == kZeroSizedFieldIdx) {
        return nullptr;
    }
    return builder_.CreateExtractValue(baseVal, {llvmIdx}, "field");
}

llvm::Value *CodeGen::emitTupleIndex(const hir::Expr &expr, const hir::TupleIndexExpr &ti) {
    if (ti.autoDeref || isAddressable(*ti.base)) {
        llvm::Value *ptr = emitAddress(expr);
        if (isTerminated() || !ptr || types().isZeroSized(expr.type)) {
            return nullptr;
        }
        llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(expr.type), ptr, "tup.elem");
        if (computePlaceAlignment(expr) == 1) {
            ld->setAlignment(llvm::Align(1));
        }
        return ld;
    }

    const TypeId tupTy =
        ti.autoDeref ? types().get(ti.base->type).ptrInfo.pointee : ti.base->type;
    if (isLargeAggregate(tupTy)) {
        const uint64_t baseAlign = typeAlignment(tupTy);
        llvm::AllocaInst *tmp =
            createEntryAlloca(currentLlvmFn_, toLlvmType(tupTy), "tup.rval.tmp");
        tmp->setAlignment(llvm::Align(baseAlign));
        emitExprInto(*ti.base, tmp, baseAlign);
        if (isTerminated() || types().isZeroSized(expr.type)) {
            return nullptr;
        }
        const uint32_t phys = tuplePhysicalIndex(tupTy, ti.index);
        if (phys == kZeroSizedFieldIdx) {
            return nullptr;
        }
        llvm::Value *ep = builder_.CreateStructGEP(toLlvmType(tupTy), tmp, phys, "tup.rval.el");
        return builder_.CreateLoad(toLlvmType(expr.type), ep, "tup.elem");
    }

    llvm::Value *baseVal = emitExpr(*ti.base);
    if (isTerminated() || !baseVal || types().isZeroSized(expr.type)) {
        return nullptr;
    }
    const uint32_t phys = tuplePhysicalIndex(tupTy, ti.index);
    if (phys == kZeroSizedFieldIdx) {
        return nullptr;
    }
    return builder_.CreateExtractValue(baseVal, {phys}, "tup.elem");
}

llvm::Value *CodeGen::emitSliceProp(const hir::SlicePropExpr &sp) {
    llvm::Value *sliceVal = nullptr;
    if (sp.autoDeref) {
        llvm::Value *ptr = emitExpr(*sp.base);
        if (isTerminated() || !ptr) {
            return nullptr;
        }
        sliceVal = builder_.CreateLoad(sliceStructTy_, ptr, "slice.deref");
    } else {
        sliceVal = emitExpr(*sp.base);
        if (isTerminated() || !sliceVal) {
            return nullptr;
        }
    }
    return builder_.CreateExtractValue(sliceVal, {sp.isPtr ? 0U : 1U},
                                       sp.isPtr ? "slice.ptr" : "slice.len");
}

llvm::Value *CodeGen::emitIndex(const hir::Expr &expr, const hir::IndexExpr &ix) {
    if (types().isVector(ix.containerType)) {
        llvm::Value *vecVal = nullptr;
        if (ix.autoDeref) {
            llvm::Value *vp = emitExpr(*ix.base);
            if (isTerminated() || !vp) return nullptr;
            vecVal = builder_.CreateLoad(toLlvmType(ix.containerType), vp, "vec.deref");
        } else {
            vecVal = emitExpr(*ix.base);
            if (isTerminated() || !vecVal) return nullptr;
        }
        llvm::Value *idxVal = emitExpr(*ix.index);
        if (isTerminated() || !idxVal) return nullptr;
        if (options_.runtimeChecks) {
            const uint32_t lanes = types().get(ix.containerType).vecInfo.lanes;
            llvm::Value *lanesConst =
                llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), static_cast<uint64_t>(lanes));
            llvm::Value *oob = builder_.CreateICmpUGE(idxVal, lanesConst, "vidx.oob");
            emitTrapIf(oob, "vec.bounds");
        }
        return builder_.CreateExtractElement(vecVal, idxVal, "vec.lane");
    }

    if (types().isSlice(ix.containerType) || types().isStr(ix.containerType) || ix.autoDeref ||
        isAddressable(*ix.base)) {
        llvm::Value *ptr = emitAddress(expr);
        if (isTerminated() || !ptr || types().isZeroSized(expr.type)) {
            return nullptr;
        }
        llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(expr.type), ptr, "elem");
        if (computePlaceAlignment(expr) == 1) {
            ld->setAlignment(llvm::Align(1));
        }
        return ld;
    }

    // Rvalue fixed-size array expression (e.g. `[1, 2, 3][i]`): spill to a stack slot and GEP.
    llvm::Type *arrLlvmTy = toLlvmType(ix.containerType);
    llvm::AllocaInst *tmpSlot = createEntryAlloca(currentLlvmFn_, arrLlvmTy, "arr.tmp");
    const uint64_t arrAlign = typeAlignment(ix.containerType);
    tmpSlot->setAlignment(llvm::Align(arrAlign));
    emitExprInto(*ix.base, tmpSlot, arrAlign);
    if (isTerminated()) {
        return nullptr;
    }
    llvm::Value *idxVal = emitExpr(*ix.index);
    if (isTerminated() || !idxVal) {
        return nullptr;
    }
    if (options_.runtimeChecks) {
        llvm::Value *arrLen = llvm::ConstantInt::get(
            llvm::Type::getInt64Ty(ctx_), types().get(ix.containerType).arrayInfo.length);
        llvm::Value *oob = builder_.CreateICmpUGE(idxVal, arrLen, "idx.oob");
        emitTrapIf(oob, "arr.bounds");
    }
    if (types().isZeroSized(expr.type)) {
        return nullptr;
    }

    llvm::Value *zero = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
    llvm::Value *elemPtr =
        builder_.CreateInBoundsGEP(arrLlvmTy, tmpSlot, {zero, idxVal}, "elem.ptr");
    return builder_.CreateLoad(toLlvmType(expr.type), elemPtr, "elem");
}

llvm::Value *CodeGen::emitSlice(const hir::SliceExpr &sl, TypeId resultType) {
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Value *basePtr = nullptr;
    llvm::Value *baseLen = nullptr;

    if (types().isArray(sl.baseContainerType)) {
        basePtr = sl.autoDeref ? emitExpr(*sl.base) : emitAddress(*sl.base);
        if (isTerminated() || !basePtr) {
            return nullptr;
        }
        baseLen = llvm::ConstantInt::get(
            i64Ty, types().get(sl.baseContainerType).arrayInfo.length);
    } else {
        llvm::Value *baseSlice = nullptr;
        if (sl.autoDeref) {
            llvm::Value *sp = emitExpr(*sl.base);
            if (isTerminated() || !sp) {
                return nullptr;
            }
            baseSlice = builder_.CreateLoad(sliceStructTy_, sp, "slice.deref");
        } else {
            baseSlice = emitExpr(*sl.base);
            if (isTerminated() || !baseSlice) {
                return nullptr;
            }
        }
        basePtr = builder_.CreateExtractValue(baseSlice, {0}, "slice.base.ptr");
        baseLen = builder_.CreateExtractValue(baseSlice, {1}, "slice.base.len");
    }

    llvm::Value *startVal = sl.start ? emitExpr(*sl.start) : llvm::ConstantInt::get(i64Ty, 0);
    if (isTerminated() || !startVal) {
        return nullptr;
    }
    llvm::Value *endVal = sl.end ? emitExpr(*sl.end) : baseLen;
    if (isTerminated() || !endVal) {
        return nullptr;
    }
    if (sl.inclusive && sl.end) {
        if (options_.runtimeChecks) {
            llvm::Value *hiGeLen = builder_.CreateICmpUGE(endVal, baseLen, "slice.incl.hi.bad");
            emitTrapIf(hiGeLen, "slice.range");
        }
        endVal = builder_.CreateAdd(endVal, llvm::ConstantInt::get(i64Ty, 1), "slice.incl.end");
    }
    if (options_.runtimeChecks) {
        llvm::Value *loGtHi = builder_.CreateICmpUGT(startVal, endVal, "slice.lo.bad");
        llvm::Value *hiGtLen = builder_.CreateICmpUGT(endVal, baseLen, "slice.hi.bad");
        llvm::Value *badRange = builder_.CreateOr(loGtHi, hiGtLen, "slice.range.bad");
        emitTrapIf(badRange, "slice.range");
    }
    if (types().isZeroSized(resultType)) {
        return nullptr;
    }

    TypeId elemTy = TypeRegistry::kU8;
    if (types().isArray(sl.baseContainerType)) {
        elemTy = types().get(sl.baseContainerType).arrayInfo.element;
    } else if (types().isSlice(sl.baseContainerType)) {
        elemTy = types().get(sl.baseContainerType).sliceInfo.element;
    }

    llvm::Value *newLen = builder_.CreateSub(endVal, startVal, "slice.len");
    llvm::Value *newPtr = basePtr;
    if (!types().isZeroSized(elemTy)) {
        newPtr = builder_.CreateInBoundsGEP(toLlvmType(elemTy), basePtr, {startVal}, "slice.ptr");
    }

    llvm::Value *agg = llvm::PoisonValue::get(sliceStructTy_);
    agg = builder_.CreateInsertValue(agg, newPtr, {0}, "slice.set.ptr");
    agg = builder_.CreateInsertValue(agg, newLen, {1}, "slice.set.len");
    return agg;
}

llvm::Value *CodeGen::emitRecordLit(const hir::RecordLitExpr &lit, TypeId resultType) {
    std::vector<std::pair<uint32_t, llvm::Value *>> vals;
    vals.reserve(lit.fieldInits.size());
    for (const auto &[fieldIdx, valExpr] : lit.fieldInits) {
        llvm::Value *v = emitExpr(*valExpr);
        if (isTerminated()) {
            return nullptr;
        }
        vals.emplace_back(fieldIdx, v);
    }

    if (types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::StructType *stTy = llvmRecordTypes_[lit.recordId];
    const RecordDef &rec = types().getRecord(lit.recordId);
    if (rec.hasExplicitCLayout) {
        const uint64_t recAl = typeAlignment(resultType);
        llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, stTy, "crec.lit");
        slot->setAlignment(llvm::Align(recAl));
        builder_.CreateStore(llvm::ConstantAggregateZero::get(stTy), slot)
            ->setAlignment(llvm::Align(recAl));
        for (const auto &[fieldIdx, v] : vals) {
            if (!v) continue;
            const RecordFieldInfo &fi = rec.fields[fieldIdx];
            if (fi.isBitfield) {
                emitBitfieldStore(slot, fi, v);
            } else {
                llvm::Value *fp = emitCFieldPtr(slot, rec, fieldIdx);
                llvm::StoreInst *st = builder_.CreateStore(v, fp);
                st->setAlignment(llvm::Align(1));
            }
        }
        llvm::LoadInst *ld = builder_.CreateLoad(stTy, slot, "crec.val");
        ld->setAlignment(llvm::Align(recAl));
        return ld;
    }
    if (rec.isUnion) {
        llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, stTy, "union.lit");
        builder_.CreateStore(llvm::ConstantAggregateZero::get(stTy), slot);
        if (!vals.empty() && vals[0].second != nullptr) {
            llvm::StoreInst *st = builder_.CreateStore(vals[0].second, slot);
            if (rec.isPacked) {
                st->setAlignment(llvm::Align(1));
            }
        }
        return builder_.CreateLoad(stTy, slot, "union.val");
    }

    llvm::Value *agg = llvm::PoisonValue::get(stTy);
    for (const auto &[fieldIdx, v] : vals) {
        const uint32_t llvmIdx = recordFieldToLlvmIdx_[lit.recordId][fieldIdx];
        if (llvmIdx != kZeroSizedFieldIdx && v != nullptr) {
            agg = builder_.CreateInsertValue(agg, v, {llvmIdx}, "rec.set");
        }
    }
    return agg;
}

llvm::Value *CodeGen::emitTupleLit(const hir::TupleLitExpr &lit, TypeId resultType) {
    std::vector<llvm::Value *> vals;
    vals.reserve(lit.elements.size());
    for (const auto &el : lit.elements) {
        llvm::Value *v = emitExpr(*el);
        if (isTerminated()) {
            return nullptr;
        }
        vals.push_back(v);
    }

    if (types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::Type *tupTy = toLlvmType(resultType);
    llvm::Value *agg = llvm::PoisonValue::get(tupTy);
    for (uint32_t i = 0; i < vals.size(); ++i) {
        const uint32_t phys = tuplePhysicalIndex(resultType, i);
        if (phys != kZeroSizedFieldIdx && vals[i] != nullptr) {
            agg = builder_.CreateInsertValue(agg, vals[i], {phys}, "tup.set");
        }
    }
    return agg;
}

llvm::Value *CodeGen::emitChoiceLit(const hir::ChoiceLitExpr &lit, TypeId resultType) {
    const ChoiceDef &ch = types().getChoice(lit.choiceId);
    const ChoiceVariantInfo &vInfo = ch.variants[lit.variantIndex];

    llvm::Value *tupleVal = nullptr;
    std::vector<std::pair<uint32_t, llvm::Value *>> fieldVals;

    if (vInfo.kind == VariantKind::Tuple && lit.tuplePayload) {
        tupleVal = emitExpr(*lit.tuplePayload);
        if (isTerminated()) {
            return nullptr;
        }
    } else if (vInfo.kind == VariantKind::Record) {
        fieldVals.reserve(lit.fieldInits.size());
        for (const auto &[fIdx, exprPtr] : lit.fieldInits) {
            llvm::Value *v = emitExpr(*exprPtr);
            if (isTerminated()) {
                return nullptr;
            }
            fieldVals.emplace_back(fIdx, v);
        }
    }

    if (types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::Value *tagVal = llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), lit.variantIndex);
    if (ch.isTagOnly) {
        return tagVal;
    }

    llvm::StructType *choiceTy = llvmChoiceTypes_[lit.choiceId];
    llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, choiceTy, "choice.tmp");
    builder_.CreateStore(llvm::ConstantAggregateZero::get(choiceTy), slot);

    llvm::Value *tagPtr = builder_.CreateStructGEP(choiceTy, slot, 0, "choice.tag.ptr");
    builder_.CreateStore(tagVal, tagPtr);

    if (!vInfo.payloadZeroSized) {
        llvm::Value *payloadPtr =
            builder_.CreateStructGEP(choiceTy, slot, 1, "choice.payload.ptr");
        if (vInfo.kind == VariantKind::Tuple) {
            if (tupleVal != nullptr) {
                builder_.CreateStore(tupleVal, payloadPtr);
            }
        } else if (vInfo.kind == VariantKind::Record) {
            auto *recPayloadTy = llvm::cast<llvm::StructType>(
                choiceVariantPayloadTypes_[lit.choiceId][lit.variantIndex]);
            for (const auto &[fIdx, v] : fieldVals) {
                const uint32_t llvmIdx =
                    choiceVariantFieldToLlvmIdx_[lit.choiceId][lit.variantIndex][fIdx];
                if (llvmIdx != kZeroSizedFieldIdx && v != nullptr) {
                    llvm::Value *fp =
                        builder_.CreateStructGEP(recPayloadTy, payloadPtr, llvmIdx, "choice.f.ptr");
                    builder_.CreateStore(v, fp);
                }
            }
        }
    }

    return builder_.CreateLoad(choiceTy, slot, "choice.val");
}

llvm::Value *CodeGen::emitArrayLit(const hir::ArrayLitExpr &lit, TypeId resultType) {
    std::vector<llvm::Value *> elemVals;
    elemVals.reserve(lit.elements.size());
    for (const auto &el : lit.elements) {
        llvm::Value *v = emitExpr(*el);
        if (isTerminated()) {
            return nullptr;
        }
        elemVals.push_back(v);
    }

    if (types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::Type *arrTy = toLlvmType(resultType);
    if (elemVals.size() <= 64) {
        llvm::Value *agg = llvm::PoisonValue::get(arrTy);
        for (size_t i = 0; i < elemVals.size(); ++i) {
            if (elemVals[i] != nullptr) {
                agg = builder_.CreateInsertValue(agg, elemVals[i], {static_cast<unsigned>(i)},
                                                 "arr.set");
            }
        }
        return agg;
    }

    llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, arrTy, "arr.lit");
    llvm::Value *zero = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
    for (size_t i = 0; i < elemVals.size(); ++i) {
        if (elemVals[i] != nullptr) {
            llvm::Value *idx = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), i);
            llvm::Value *p = builder_.CreateInBoundsGEP(arrTy, slot, {zero, idx});
            builder_.CreateStore(elemVals[i], p);
        }
    }
    return builder_.CreateLoad(arrTy, slot, "arr.val");
}

llvm::Value *CodeGen::emitArrayRepeat(const hir::ArrayRepeatExpr &rep, TypeId resultType) {
    llvm::Value *val = emitExpr(*rep.value);
    if (isTerminated() || types().isZeroSized(resultType) || !val) {
        return nullptr;
    }

    auto *arrTy = llvm::cast<llvm::ArrayType>(toLlvmType(resultType));
    if (auto *c = llvm::dyn_cast<llvm::Constant>(val)) {
        if (c->isNullValue()) {
            return llvm::ConstantAggregateZero::get(arrTy);
        }
        if (rep.count <= 64) {
            std::vector<llvm::Constant *> elems(static_cast<size_t>(rep.count), c);
            return llvm::ConstantArray::get(arrTy, elems);
        }
    }

    if (rep.count <= 16) {
        llvm::Value *agg = llvm::PoisonValue::get(arrTy);
        for (uint64_t i = 0; i < rep.count; ++i) {
            agg = builder_.CreateInsertValue(agg, val, {static_cast<unsigned>(i)}, "arr.rep");
        }
        return agg;
    }

    // Large runtime repeat: emit a compact initialization loop into a stack slot.
    llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, arrTy, "arr.rep.slot");
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::AllocaInst *idxSlot = createEntryAlloca(currentLlvmFn_, i64Ty, "arr.rep.idx");
    builder_.CreateStore(llvm::ConstantInt::get(i64Ty, 0), idxSlot);

    llvm::BasicBlock *condBB = llvm::BasicBlock::Create(ctx_, "arr.rep.cond", currentLlvmFn_);
    llvm::BasicBlock *bodyBB = llvm::BasicBlock::Create(ctx_, "arr.rep.body", currentLlvmFn_);
    llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "arr.rep.done", currentLlvmFn_);

    builder_.CreateBr(condBB);
    builder_.SetInsertPoint(condBB);
    llvm::Value *curIdx = builder_.CreateLoad(i64Ty, idxSlot, "i");
    llvm::Value *cond = builder_.CreateICmpULT(curIdx, llvm::ConstantInt::get(i64Ty, rep.count));
    builder_.CreateCondBr(cond, bodyBB, doneBB);

    builder_.SetInsertPoint(bodyBB);
    llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
    llvm::Value *elemPtr = builder_.CreateInBoundsGEP(arrTy, slot, {zero, curIdx});
    builder_.CreateStore(val, elemPtr);
    llvm::Value *nextIdx = builder_.CreateAdd(curIdx, llvm::ConstantInt::get(i64Ty, 1));
    builder_.CreateStore(nextIdx, idxSlot);
    builder_.CreateBr(condBB);

    builder_.SetInsertPoint(doneBB);
    return builder_.CreateLoad(arrTy, slot, "arr.rep.val");
}

llvm::Value *CodeGen::emitShortCircuit(const hir::BinaryExpr &b) {
    llvm::Value *lhsVal = emitExpr(*b.lhs);
    if (isTerminated() || !lhsVal) {
        return nullptr;
    }

    llvm::BasicBlock *lhsEndBB = builder_.GetInsertBlock();
    llvm::BasicBlock *rhsBB = llvm::BasicBlock::Create(ctx_, "sc.rhs", currentLlvmFn_);
    llvm::BasicBlock *mergeBB = llvm::BasicBlock::Create(ctx_, "sc.merge", currentLlvmFn_);

    const bool isAnd = (b.op == ast::BinaryOp::LogAnd);
    if (isAnd) {
        builder_.CreateCondBr(lhsVal, rhsBB, mergeBB);
    } else {
        builder_.CreateCondBr(lhsVal, mergeBB, rhsBB);
    }

    builder_.SetInsertPoint(rhsBB);
    llvm::Value *rhsVal = emitExpr(*b.rhs);
    llvm::BasicBlock *rhsEndBB = nullptr;
    if (!isTerminated() && rhsVal) {
        rhsEndBB = builder_.GetInsertBlock();
        builder_.CreateBr(mergeBB);
    }

    builder_.SetInsertPoint(mergeBB);
    llvm::PHINode *phi =
        builder_.CreatePHI(llvm::Type::getInt1Ty(ctx_), rhsEndBB ? 2U : 1U, "sc.res");
    llvm::Constant *shortConst =
        isAnd ? llvm::ConstantInt::getFalse(ctx_) : llvm::ConstantInt::getTrue(ctx_);
    phi->addIncoming(shortConst, lhsEndBB);
    if (rhsEndBB) {
        phi->addIncoming(rhsVal, rhsEndBB);
    }
    return phi;
}

llvm::Value *CodeGen::emitBinaryOpValues(ast::BinaryOp op, TypeId operandType, llvm::Value *lhs,
                                         llvm::Value *rhs) {
    if (types().isUnit(operandType)) {
        if (op == ast::BinaryOp::Eq) return llvm::ConstantInt::getTrue(ctx_);
        if (op == ast::BinaryOp::Ne) return llvm::ConstantInt::getFalse(ctx_);
        return nullptr;
    }

    if (types().isPointer(operandType) || types().isFnPtr(operandType)) {
        if (op == ast::BinaryOp::Eq) return builder_.CreateICmpEQ(lhs, rhs, "peq");
        if (op == ast::BinaryOp::Ne) return builder_.CreateICmpNE(lhs, rhs, "pne");
        return nullptr;
    }

    if (types().isStr(operandType)) {
        if (op == ast::BinaryOp::Eq) return emitStrEq(lhs, rhs, false);
        if (op == ast::BinaryOp::Ne) return emitStrEq(lhs, rhs, true);
        return nullptr;
    }

    if (types().isChoice(operandType)) {
        if (types().isZeroSized(operandType)) {
            if (op == ast::BinaryOp::Eq) return llvm::ConstantInt::getTrue(ctx_);
            if (op == ast::BinaryOp::Ne) return llvm::ConstantInt::getFalse(ctx_);
            return nullptr;
        }
        if (op == ast::BinaryOp::Eq) return builder_.CreateICmpEQ(lhs, rhs, "ceq");
        if (op == ast::BinaryOp::Ne) return builder_.CreateICmpNE(lhs, rhs, "cne");
        return nullptr;
    }

    if (types().isVector(operandType)) {
        const auto &vi = types().get(operandType).vecInfo;
        const TypeId el = vi.element;
        if (types().isConcreteFloat(el)) {
            switch (op) {
            case ast::BinaryOp::Add: return builder_.CreateFAdd(lhs, rhs, "vfadd");
            case ast::BinaryOp::Sub: return builder_.CreateFSub(lhs, rhs, "vfsub");
            case ast::BinaryOp::Mul: return builder_.CreateFMul(lhs, rhs, "vfmul");
            case ast::BinaryOp::Div: return builder_.CreateFDiv(lhs, rhs, "vfdiv");
            case ast::BinaryOp::Rem: return builder_.CreateFRem(lhs, rhs, "vfrem");
            default: return nullptr;
            }
        }
        const bool isSigned = types().isSignedInt(el);
        switch (op) {
        case ast::BinaryOp::Add: return builder_.CreateAdd(lhs, rhs, "vadd");
        case ast::BinaryOp::Sub: return builder_.CreateSub(lhs, rhs, "vsub");
        case ast::BinaryOp::Mul: return builder_.CreateMul(lhs, rhs, "vmul");
        case ast::BinaryOp::Div:
            return isSigned ? builder_.CreateSDiv(lhs, rhs, "vsdiv")
                            : builder_.CreateUDiv(lhs, rhs, "vudiv");
        case ast::BinaryOp::Rem:
            return isSigned ? builder_.CreateSRem(lhs, rhs, "vsrem")
                            : builder_.CreateURem(lhs, rhs, "vurem");
        case ast::BinaryOp::BitAnd: return builder_.CreateAnd(lhs, rhs, "vand");
        case ast::BinaryOp::BitOr: return builder_.CreateOr(lhs, rhs, "vor");
        case ast::BinaryOp::BitXor: return builder_.CreateXor(lhs, rhs, "vxor");
        case ast::BinaryOp::Shl: {
            llvm::Constant *scalarMask = llvm::ConstantInt::get(
                toLlvmType(el), static_cast<uint64_t>(types().bitWidth(el) - 1));
            llvm::Value *mask = llvm::ConstantVector::getSplat(
                llvm::ElementCount::getFixed(vi.lanes), scalarMask);
            llvm::Value *amt = builder_.CreateAnd(rhs, mask, "vshl.amt");
            return builder_.CreateShl(lhs, amt, "vshl");
        }
        case ast::BinaryOp::Shr: {
            llvm::Constant *scalarMask = llvm::ConstantInt::get(
                toLlvmType(el), static_cast<uint64_t>(types().bitWidth(el) - 1));
            llvm::Value *mask = llvm::ConstantVector::getSplat(
                llvm::ElementCount::getFixed(vi.lanes), scalarMask);
            llvm::Value *amt = builder_.CreateAnd(rhs, mask, "vshr.amt");
            return isSigned ? builder_.CreateAShr(lhs, amt, "vashr")
                            : builder_.CreateLShr(lhs, amt, "vlshr");
        }
        default: return nullptr;
        }
    }

    if (types().isConcreteFloat(operandType)) {
        switch (op) {
        case ast::BinaryOp::Add: return builder_.CreateFAdd(lhs, rhs, "fadd");
        case ast::BinaryOp::Sub: return builder_.CreateFSub(lhs, rhs, "fsub");
        case ast::BinaryOp::Mul: return builder_.CreateFMul(lhs, rhs, "fmul");
        case ast::BinaryOp::Div: return builder_.CreateFDiv(lhs, rhs, "fdiv");
        case ast::BinaryOp::Rem: return builder_.CreateFRem(lhs, rhs, "frem");
        case ast::BinaryOp::Eq: return builder_.CreateFCmpOEQ(lhs, rhs, "feq");
        case ast::BinaryOp::Ne: return builder_.CreateFCmpUNE(lhs, rhs, "fne");
        case ast::BinaryOp::Lt: return builder_.CreateFCmpOLT(lhs, rhs, "flt");
        case ast::BinaryOp::Le: return builder_.CreateFCmpOLE(lhs, rhs, "fle");
        case ast::BinaryOp::Gt: return builder_.CreateFCmpOGT(lhs, rhs, "fgt");
        case ast::BinaryOp::Ge: return builder_.CreateFCmpOGE(lhs, rhs, "fge");
        default: return nullptr;
        }
    }

    if (types().isBool(operandType)) {
        if (op == ast::BinaryOp::Eq) return builder_.CreateICmpEQ(lhs, rhs, "beq");
        if (op == ast::BinaryOp::Ne) return builder_.CreateICmpNE(lhs, rhs, "bne");
        return nullptr;
    }

    const bool isSigned = types().isSignedInt(operandType);
    auto emitCheckedArith = [&](llvm::Intrinsic::ID intrId, const char *name) -> llvm::Value * {
        llvm::Function *intr =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), intrId, {lhs->getType()});
        llvm::Value *pair = builder_.CreateCall(intr, {lhs, rhs}, name);
        llvm::Value *res = builder_.CreateExtractValue(pair, {0}, std::string(name) + ".val");
        llvm::Value *ov = builder_.CreateExtractValue(pair, {1}, std::string(name) + ".ov");
        emitTrapIf(ov, name);
        return res;
    };
    auto emitCheckedDivGuard = [&]() {
        if (!options_.runtimeChecks) return;
        llvm::Value *zero = llvm::ConstantInt::get(rhs->getType(), 0);
        llvm::Value *isZero = builder_.CreateICmpEQ(rhs, zero, "div.zero");
        if (isSigned) {
            const uint32_t bw = types().bitWidth(operandType);
            llvm::Value *minVal =
                llvm::ConstantInt::get(lhs->getType(), static_cast<uint64_t>(1ULL << (bw - 1)));
            llvm::Value *negOne = llvm::ConstantInt::getAllOnesValue(rhs->getType());
            llvm::Value *isMin = builder_.CreateICmpEQ(lhs, minVal, "div.ismin");
            llvm::Value *isNeg1 = builder_.CreateICmpEQ(rhs, negOne, "div.isneg1");
            llvm::Value *isOv = builder_.CreateAnd(isMin, isNeg1, "div.ov");
            llvm::Value *bad = builder_.CreateOr(isZero, isOv, "div.bad");
            emitTrapIf(bad, "div.check");
        } else {
            emitTrapIf(isZero, "div.check");
        }
    };

    switch (op) {
    case ast::BinaryOp::Add:
        if (options_.runtimeChecks) {
            return emitCheckedArith(isSigned ? llvm::Intrinsic::sadd_with_overflow
                                             : llvm::Intrinsic::uadd_with_overflow,
                                    "add");
        }
        return builder_.CreateAdd(lhs, rhs, "add");
    case ast::BinaryOp::Sub:
        if (options_.runtimeChecks) {
            return emitCheckedArith(isSigned ? llvm::Intrinsic::ssub_with_overflow
                                             : llvm::Intrinsic::usub_with_overflow,
                                    "sub");
        }
        return builder_.CreateSub(lhs, rhs, "sub");
    case ast::BinaryOp::Mul:
        if (options_.runtimeChecks) {
            return emitCheckedArith(isSigned ? llvm::Intrinsic::smul_with_overflow
                                             : llvm::Intrinsic::umul_with_overflow,
                                    "mul");
        }
        return builder_.CreateMul(lhs, rhs, "mul");
    case ast::BinaryOp::Div:
        emitCheckedDivGuard();
        return isSigned ? builder_.CreateSDiv(lhs, rhs, "sdiv")
                        : builder_.CreateUDiv(lhs, rhs, "udiv");
    case ast::BinaryOp::Rem:
        emitCheckedDivGuard();
        return isSigned ? builder_.CreateSRem(lhs, rhs, "srem")
                        : builder_.CreateURem(lhs, rhs, "urem");
    case ast::BinaryOp::BitAnd: return builder_.CreateAnd(lhs, rhs, "and");
    case ast::BinaryOp::BitOr: return builder_.CreateOr(lhs, rhs, "or");
    case ast::BinaryOp::BitXor: return builder_.CreateXor(lhs, rhs, "xor");
    case ast::BinaryOp::Shl: {
        llvm::Value *mask = llvm::ConstantInt::get(
            lhs->getType(), static_cast<uint64_t>(types().bitWidth(operandType) - 1));
        llvm::Value *amt = builder_.CreateAnd(rhs, mask, "shl.amt");
        return builder_.CreateShl(lhs, amt, "shl");
    }
    case ast::BinaryOp::Shr: {
        llvm::Value *mask = llvm::ConstantInt::get(
            lhs->getType(), static_cast<uint64_t>(types().bitWidth(operandType) - 1));
        llvm::Value *amt = builder_.CreateAnd(rhs, mask, "shr.amt");
        return isSigned ? builder_.CreateAShr(lhs, amt, "ashr")
                        : builder_.CreateLShr(lhs, amt, "lshr");
    }
    case ast::BinaryOp::Eq: return builder_.CreateICmpEQ(lhs, rhs, "eq");
    case ast::BinaryOp::Ne: return builder_.CreateICmpNE(lhs, rhs, "ne");
    case ast::BinaryOp::Lt:
        return isSigned ? builder_.CreateICmpSLT(lhs, rhs, "slt")
                        : builder_.CreateICmpULT(lhs, rhs, "ult");
    case ast::BinaryOp::Le:
        return isSigned ? builder_.CreateICmpSLE(lhs, rhs, "sle")
                        : builder_.CreateICmpULE(lhs, rhs, "ule");
    case ast::BinaryOp::Gt:
        return isSigned ? builder_.CreateICmpSGT(lhs, rhs, "sgt")
                        : builder_.CreateICmpUGT(lhs, rhs, "ugt");
    case ast::BinaryOp::Ge:
        return isSigned ? builder_.CreateICmpSGE(lhs, rhs, "sge")
                        : builder_.CreateICmpUGE(lhs, rhs, "uge");
    default:
        return nullptr;
    }
}

llvm::Value *CodeGen::emitBinary(const hir::BinaryExpr &b, TypeId /*resultType*/) {
    if (b.op == ast::BinaryOp::LogAnd || b.op == ast::BinaryOp::LogOr) {
        return emitShortCircuit(b);
    }

    llvm::Value *lhs = emitExpr(*b.lhs);
    if (isTerminated()) {
        return nullptr;
    }
    llvm::Value *rhs = emitExpr(*b.rhs);
    if (isTerminated()) {
        return nullptr;
    }

    return emitBinaryOpValues(b.op, b.lhs->type, lhs, rhs);
}

llvm::Value *CodeGen::emitAssign(const hir::AssignExpr &a) {
    // C bitfield mutation (`s.bf = x` or `s.bf += x`): read-modify-write bit range.
    if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&a.target->node)) {
        const RecordDef &rec = types().getRecord(fa->recordId);
        if (fa->fieldIndex < rec.fields.size() && rec.fields[fa->fieldIndex].isBitfield) {
            const RecordFieldInfo &fi = rec.fields[fa->fieldIndex];
            llvm::Value *basePtr = fa->autoDeref ? emitExpr(*fa->base) : emitAddress(*fa->base);
            if (isTerminated() || !basePtr) return nullptr;
            llvm::Value *rhsVal = emitExpr(*a.value);
            if (isTerminated() || !rhsVal) return nullptr;
            llvm::Value *newVal = rhsVal;
            if (a.op != ast::AssignOp::Assign) {
                llvm::Value *curVal = emitBitfieldLoad(basePtr, fi);
                ast::BinaryOp binOp = ast::BinaryOp::Add;
                switch (a.op) {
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
                default: break;
                }
                newVal = emitBinaryOpValues(binOp, fi.type, curVal, rhsVal);
            }
            emitBitfieldStore(basePtr, fi, newVal);
            return nullptr;
        }
    }

    // Vector lane mutation (`v[i] = x` or `v[i] += x`): load vector, insert lane, store vector.
    if (const auto *ix = std::get_if<hir::IndexExpr>(&a.target->node)) {
        if (types().isVector(ix->containerType)) {
            llvm::Value *vecPtr = ix->autoDeref ? emitExpr(*ix->base) : emitAddress(*ix->base);
            if (isTerminated() || !vecPtr) return nullptr;
            llvm::Value *idxVal = emitExpr(*ix->index);
            if (isTerminated() || !idxVal) return nullptr;
            llvm::Value *rhsVal = emitExpr(*a.value);
            if (isTerminated() || !rhsVal) return nullptr;
            const auto &vi = types().get(ix->containerType).vecInfo;
            if (options_.runtimeChecks) {
                llvm::Value *lanesConst = llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_),
                                                                 static_cast<uint64_t>(vi.lanes));
                llvm::Value *oob = builder_.CreateICmpUGE(idxVal, lanesConst, "vidx.oob");
                emitTrapIf(oob, "vec.bounds");
            }
            llvm::Type *vecLlvmTy = toLlvmType(ix->containerType);
            llvm::Value *curVec = builder_.CreateLoad(vecLlvmTy, vecPtr, "vec.cur");
            llvm::Value *newLane = rhsVal;
            if (a.op != ast::AssignOp::Assign) {
                llvm::Value *curLane = builder_.CreateExtractElement(curVec, idxVal, "vec.cur.lane");
                ast::BinaryOp binOp = ast::BinaryOp::Add;
                switch (a.op) {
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
                default: break;
                }
                newLane = emitBinaryOpValues(binOp, vi.element, curLane, rhsVal);
            }
            llvm::Value *updVec = builder_.CreateInsertElement(curVec, newLane, idxVal, "vec.upd");
            builder_.CreateStore(updVec, vecPtr);
            return nullptr;
        }
    }

    llvm::Value *targetPtr = emitAddress(*a.target);
    if (isTerminated()) {
        return nullptr;
    }

    const TypeId targetTy = a.target->type;
    if (a.op == ast::AssignOp::Assign && isLargeAggregate(targetTy)) {
        const uint64_t dstAlign =
            (computePlaceAlignment(*a.target) == 1) ? 1ULL : typeAlignment(targetTy);
        const bool targetNeedsDrop = hirProgram_->needsDrop(targetTy);

        // Zero-stack-overhead path for addressable non-Drop RHS: use memmove (overlap-safe).
        if (!targetNeedsDrop && isAddressable(*a.value)) {
            if (const auto *rhsLr = std::get_if<hir::LocalRef>(&a.value->node)) {
                if (rhsLr->isMove && rhsLr->local < localDropFlags_.size() &&
                    localDropFlags_[rhsLr->local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_),
                                         localDropFlags_[rhsLr->local]);
                }
            }
            llvm::Value *srcPtr = emitAddress(*a.value);
            if (!isTerminated() && targetPtr && srcPtr) {
                const uint64_t srcAlign =
                    (computePlaceAlignment(*a.value) == 1) ? 1ULL : typeAlignment(targetTy);
                const uint64_t sz =
                    module_->getDataLayout().getTypeAllocSize(toLlvmType(targetTy)).getFixedValue();
                builder_.CreateMemMove(targetPtr, llvm::MaybeAlign(dstAlign), srcPtr,
                                       llvm::MaybeAlign(srcAlign),
                                       llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), sz));
            }
            return nullptr;
        }

        // Zero-stack-overhead path for constant array repeat (e.g., `buf = [0; 4096]`).
        if (!targetNeedsDrop) {
            if (const auto *rep = std::get_if<hir::ArrayRepeatExpr>(&a.value->node)) {
                if (rep->value && (std::holds_alternative<hir::IntConst>(rep->value->node) ||
                                   std::holds_alternative<hir::FloatConst>(rep->value->node) ||
                                   std::holds_alternative<hir::BoolConst>(rep->value->node) ||
                                   std::holds_alternative<hir::NullConst>(rep->value->node))) {
                    if (targetPtr) {
                        emitExprInto(*a.value, targetPtr, dstAlign);
                    }
                    return nullptr;
                }
            }
        }

        // General path: construct RHS into temporary slot (handles self-aliasing & drop order).
        const uint64_t tmpAlign = typeAlignment(targetTy);
        llvm::AllocaInst *tmp =
            createEntryAlloca(currentLlvmFn_, toLlvmType(targetTy), "assign.tmp");
        tmp->setAlignment(llvm::Align(tmpAlign));
        emitExprInto(*a.value, tmp, tmpAlign);
        if (isTerminated()) {
            return nullptr;
        }
        if (targetNeedsDrop) {
            if (const auto *lr = std::get_if<hir::LocalRef>(&a.target->node)) {
                emitDropLocal(lr->local);
                if (isTerminated()) {
                    return nullptr;
                }
                if (targetPtr) {
                    emitCopyValue(targetPtr, tmp, targetTy, dstAlign, tmpAlign);
                }
                if (lr->local < localDropFlags_.size() && localDropFlags_[lr->local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                         localDropFlags_[lr->local]);
                }
                return nullptr;
            }
            if (targetPtr) {
                if (llvm::Function *glue = getOrEmitDropGlue(targetTy)) {
                    builder_.CreateCall(glue, {targetPtr});
                }
            }
        }
        if (targetPtr) {
            emitCopyValue(targetPtr, tmp, targetTy, dstAlign, tmpAlign);
        }
        return nullptr;
    }

    llvm::Value *rhs = emitExpr(*a.value);
    if (isTerminated()) {
        return nullptr;
    }

    if (a.op == ast::AssignOp::Assign && hirProgram_->needsDrop(targetTy)) {
        if (const auto *lr = std::get_if<hir::LocalRef>(&a.target->node)) {
            emitDropLocal(lr->local);
            if (isTerminated()) {
                return nullptr;
            }
            if (!types().isZeroSized(targetTy) && targetPtr && rhs) {
                const uint64_t placeAlign = computePlaceAlignment(*a.target);
                llvm::StoreInst *st = builder_.CreateStore(rhs, targetPtr);
                if (placeAlign == 1) {
                    st->setAlignment(llvm::Align(1));
                }
            }
            if (lr->local < localDropFlags_.size() && localDropFlags_[lr->local] != nullptr) {
                builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                     localDropFlags_[lr->local]);
            }
            return nullptr;
        }
        if (targetPtr) {
            if (llvm::Function *glue = getOrEmitDropGlue(targetTy)) {
                builder_.CreateCall(glue, {targetPtr});
            }
        }
    }

    if (types().isZeroSized(targetTy) || !targetPtr || !rhs) {
        return nullptr;
    }

    const uint64_t placeAlign = computePlaceAlignment(*a.target);
    if (a.op == ast::AssignOp::Assign) {
        llvm::StoreInst *st = builder_.CreateStore(rhs, targetPtr);
        if (placeAlign == 1) {
            st->setAlignment(llvm::Align(1));
        }
        return nullptr;
    }

    llvm::LoadInst *cur = builder_.CreateLoad(toLlvmType(targetTy), targetPtr, "cur");
    if (placeAlign == 1) {
        cur->setAlignment(llvm::Align(1));
    }
    ast::BinaryOp binOp = ast::BinaryOp::Add;
    switch (a.op) {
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

    llvm::Value *updated = emitBinaryOpValues(binOp, targetTy, cur, rhs);
    llvm::StoreInst *st = builder_.CreateStore(updated, targetPtr);
    if (placeAlign == 1) {
        st->setAlignment(llvm::Align(1));
    }
    return nullptr;
}

llvm::Value *CodeGen::emitCast(const hir::CastExpr &c) {
    llvm::Value *val = emitExpr(*c.expr);
    if (isTerminated()) {
        return nullptr;
    }

    const TypeId from = c.expr->type;
    const TypeId to = c.targetType;
    if (types().isZeroSized(from) || types().isZeroSized(to) || !val) {
        return nullptr;
    }
    if (from == to) {
        return val;
    }

    llvm::Type *dstTy = toLlvmType(to);

    const bool fromPtrLike = types().isPointer(from) || types().isFnPtr(from);
    const bool toPtrLike = types().isPointer(to) || types().isFnPtr(to);

    if (fromPtrLike && toPtrLike) {
        return val;
    }
    if (types().isSlice(from) && types().isSlice(to)) {
        return val;
    }
    if (fromPtrLike && types().isConcreteInt(to)) {
        return builder_.CreatePtrToInt(val, dstTy, "ptrtoint");
    }
    if (types().isConcreteInt(from) && toPtrLike) {
        return builder_.CreateIntToPtr(val, dstTy, "inttoptr");
    }
    if (fromPtrLike && types().isBool(to)) {
        return builder_.CreateICmpNE(
            val, llvm::ConstantPointerNull::get(llvm::PointerType::getUnqual(ctx_)), "ptrtob");
    }

    if (types().isConcreteInt(from) && types().isConcreteInt(to)) {
        const uint32_t fromBits = types().bitWidth(from);
        const uint32_t toBits = types().bitWidth(to);
        if (toBits < fromBits) {
            return builder_.CreateTrunc(val, dstTy, "trunc");
        }
        if (toBits > fromBits) {
            return types().isSignedInt(from) ? builder_.CreateSExt(val, dstTy, "sext")
                                             : builder_.CreateZExt(val, dstTy, "zext");
        }
        return val;
    }

    if (types().isConcreteInt(from) && types().isConcreteFloat(to)) {
        return types().isSignedInt(from) ? builder_.CreateSIToFP(val, dstTy, "sitofp")
                                         : builder_.CreateUIToFP(val, dstTy, "uitofp");
    }

    if (types().isConcreteFloat(from) && types().isConcreteInt(to)) {
        return types().isSignedInt(to) ? builder_.CreateFPToSI(val, dstTy, "fptosi")
                                       : builder_.CreateFPToUI(val, dstTy, "fptoui");
    }

    if (types().isConcreteFloat(from) && types().isConcreteFloat(to)) {
        return types().bitWidth(to) > types().bitWidth(from)
                   ? builder_.CreateFPExt(val, dstTy, "fpext")
                   : builder_.CreateFPTrunc(val, dstTy, "fptrunc");
    }

    if (types().isBool(from) && types().isConcreteInt(to)) {
        return builder_.CreateZExt(val, dstTy, "btoi");
    }

    if (types().isConcreteInt(from) && types().isBool(to)) {
        llvm::Value *zero = llvm::ConstantInt::get(val->getType(), 0);
        return builder_.CreateICmpNE(val, zero, "itob");
    }

    return val;
}

llvm::Value *CodeGen::emitCall(const hir::CallExpr &c, TypeId resultType,
                               llvm::Value *dstPtr, uint64_t dstAlign) {
    llvm::Function *callee = llvmFunctions_[c.callee];
    const hir::Function &calleeHir = hirProgram_->functions[c.callee];

    if (calleeHir.isExtern && fnCAbiSigs_[c.callee].has_value()) {
        std::vector<llvm::Value *> argVals;
        std::vector<TypeId> argTypes;
        argVals.reserve(c.args.size());
        argTypes.reserve(c.args.size());
        for (const auto &arg : c.args) {
            llvm::Value *v = emitExpr(*arg);
            if (isTerminated()) {
                return nullptr;
            }
            argVals.push_back(v);
            argTypes.push_back(arg->type);
        }
        if (calleeHir.isVariadic && argTypes.size() > calleeHir.paramTypes.size()) {
            std::string abiErr;
            auto callSig = classifyCAbiCall(
                llvm::Triple(module_->getTargetTriple()), calleeHir.callingConv, module_->getDataLayout(), ctx_,
                types(), calleeHir.paramTypes, argTypes, calleeHir.returnType, true,
                [this](TypeId t) { return toLlvmType(t); }, abiErr);
            if (!callSig.has_value()) {
                diags_.error("E8010", abiErr, calleeHir.span);
                return nullptr;
            }
            return emitCAbiCall(callee, *callSig, argVals, resultType, dstPtr, dstAlign);
        }
        return emitCAbiCall(callee, *fnCAbiSigs_[c.callee], argVals, resultType, dstPtr, dstAlign);
    }

    const bool hasSRet = usesInternalSRet(calleeHir.returnType);
    const uint64_t sretAlign = hasSRet ? typeAlignment(calleeHir.returnType) : 1ULL;
    llvm::Value *sretSlot = nullptr;
    bool sretDirectToDst = false;
    if (hasSRet) {
        if (dstPtr != nullptr && (dstAlign == 0 || dstAlign >= sretAlign)) {
            sretSlot = dstPtr;
            sretDirectToDst = true;
        } else {
            llvm::AllocaInst *tmpSret =
                createEntryAlloca(currentLlvmFn_, toLlvmType(calleeHir.returnType), "sret.tmp");
            tmpSret->setAlignment(llvm::Align(sretAlign));
            sretSlot = tmpSret;
        }
    }

    std::vector<llvm::Value *> argVals;
    argVals.reserve(c.args.size() + (hasSRet ? 1U : 0U));
    if (hasSRet) {
        argVals.push_back(sretSlot);
    }

    for (size_t i = 0; i < c.args.size(); ++i) {
        const auto &arg = c.args[i];
        if (types().isZone(arg->type)) {
            if (const auto *lr = std::get_if<hir::LocalRef>(&arg->node)) {
                argVals.push_back(localAllocas_[lr->local]);
            }
            continue;
        }
        if (usesInternalIndirectParam(arg->type)) {
            const uint64_t pAlign = typeAlignment(arg->type);
            const bool isLastArg = (i + 1 == c.args.size());
            if (isLastArg && isAddressable(*arg) && computePlaceAlignment(*arg) != 1) {
                if (const auto *lr = std::get_if<hir::LocalRef>(&arg->node)) {
                    if (lr->isMove && lr->local < localDropFlags_.size() &&
                        localDropFlags_[lr->local] != nullptr) {
                        builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_),
                                             localDropFlags_[lr->local]);
                    }
                }
                llvm::Value *addr = emitAddress(*arg);
                if (isTerminated()) {
                    return nullptr;
                }
                argVals.push_back(addr);
            } else {
                llvm::AllocaInst *argTmp =
                    createEntryAlloca(currentLlvmFn_, toLlvmType(arg->type), "arg.tmp");
                argTmp->setAlignment(llvm::Align(pAlign));
                emitExprInto(*arg, argTmp, pAlign);
                if (isTerminated()) {
                    return nullptr;
                }
                argVals.push_back(argTmp);
            }
            continue;
        }
        llvm::Value *v = emitExpr(*arg);
        if (isTerminated()) {
            return nullptr;
        }
        if (!types().isZeroSized(arg->type) && v != nullptr) {
            argVals.push_back(v);
        }
    }

    if (hasSRet) {
        llvm::CallInst *call = builder_.CreateCall(callee, argVals);
        call->addParamAttr(0, llvm::Attribute::getWithStructRetType(
                                  ctx_, toLlvmType(calleeHir.returnType)));
        call->addParamAttr(0, llvm::Attribute::NoAlias);
        call->addParamAttr(0, llvm::Attribute::getWithAlignment(ctx_, llvm::Align(sretAlign)));
        if (dstPtr != nullptr) {
            if (!sretDirectToDst) {
                emitCopyValue(dstPtr, sretSlot, calleeHir.returnType, dstAlign, sretAlign);
            }
            return nullptr;
        }
        llvm::LoadInst *ld =
            builder_.CreateLoad(toLlvmType(calleeHir.returnType), sretSlot, "call.sret.val");
        ld->setAlignment(llvm::Align(sretAlign));
        return ld;
    }

    if (types().isZeroSized(calleeHir.returnType)) {
        builder_.CreateCall(callee, argVals);
        if (types().isNever(calleeHir.returnType)) {
            builder_.CreateUnreachable();
            builder_.ClearInsertionPoint();
        }
        return nullptr;
    }

    llvm::CallInst *call = builder_.CreateCall(callee, argVals, "call");
    if (types().isZeroSized(resultType)) {
        return nullptr;
    }
    return call;
}

llvm::Value *CodeGen::emitIndirectCall(const hir::IndirectCallExpr &ic, TypeId resultType,
                                       llvm::Value *dstPtr, uint64_t dstAlign) {
    llvm::Value *calleePtr = emitExpr(*ic.callee);
    if (isTerminated() || !calleePtr) {
        return nullptr;
    }

    const FnPtrTypeInfo &fp = types().get(ic.callee->type).fnPtrInfo;
    if (ic.isExtern) {
        std::vector<llvm::Value *> argVals;
        std::vector<TypeId> argTypes;
        argVals.reserve(ic.args.size());
        argTypes.reserve(ic.args.size());
        for (const auto &arg : ic.args) {
            llvm::Value *v = emitExpr(*arg);
            if (isTerminated()) {
                return nullptr;
            }
            argVals.push_back(v);
            argTypes.push_back(arg->type);
        }
        std::string abiErr;
        auto sigOpt = classifyCAbiCall(
            llvm::Triple(module_->getTargetTriple()), fp.callingConv, module_->getDataLayout(), ctx_, types(),
            fp.params, argTypes, fp.returnType, fp.isVariadic,
            [this](TypeId t) { return toLlvmType(t); }, abiErr);
        if (!sigOpt.has_value()) {
            diags_.error("E8010", abiErr, ic.callee->span);
            return nullptr;
        }
        return emitCAbiCall(calleePtr, *sigOpt, argVals, resultType, dstPtr, dstAlign);
    }

    const bool hasSRet = usesInternalSRet(fp.returnType);
    const uint64_t sretAlign = hasSRet ? typeAlignment(fp.returnType) : 1ULL;
    llvm::Value *sretSlot = nullptr;
    bool sretDirectToDst = false;
    if (hasSRet) {
        if (dstPtr != nullptr && (dstAlign == 0 || dstAlign >= sretAlign)) {
            sretSlot = dstPtr;
            sretDirectToDst = true;
        } else {
            llvm::AllocaInst *tmpSret =
                createEntryAlloca(currentLlvmFn_, toLlvmType(fp.returnType), "isret.tmp");
            tmpSret->setAlignment(llvm::Align(sretAlign));
            sretSlot = tmpSret;
        }
    }

    std::vector<llvm::Value *> llvmArgs;
    llvmArgs.reserve(ic.args.size() + (hasSRet ? 1U : 0U));
    if (hasSRet) {
        llvmArgs.push_back(sretSlot);
    }

    for (size_t i = 0; i < fp.params.size() && i < ic.args.size(); ++i) {
        const auto &arg = ic.args[i];
        const TypeId pTy = fp.params[i];
        if (types().isZeroSized(pTy)) {
            (void)emitExpr(*arg);
            if (isTerminated()) {
                return nullptr;
            }
            continue;
        }
        if (usesInternalIndirectParam(pTy)) {
            const uint64_t pAlign = typeAlignment(pTy);
            const bool isLastArg = (i + 1 == ic.args.size());
            if (isLastArg && isAddressable(*arg) && computePlaceAlignment(*arg) != 1) {
                if (const auto *lr = std::get_if<hir::LocalRef>(&arg->node)) {
                    if (lr->isMove && lr->local < localDropFlags_.size() &&
                        localDropFlags_[lr->local] != nullptr) {
                        builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_),
                                             localDropFlags_[lr->local]);
                    }
                }
                llvm::Value *addr = emitAddress(*arg);
                if (isTerminated()) {
                    return nullptr;
                }
                llvmArgs.push_back(addr);
            } else {
                llvm::AllocaInst *argTmp =
                    createEntryAlloca(currentLlvmFn_, toLlvmType(pTy), "iarg.tmp");
                argTmp->setAlignment(llvm::Align(pAlign));
                emitExprInto(*arg, argTmp, pAlign);
                if (isTerminated()) {
                    return nullptr;
                }
                llvmArgs.push_back(argTmp);
            }
            continue;
        }
        llvm::Value *v = emitExpr(*arg);
        if (isTerminated()) {
            return nullptr;
        }
        if (v != nullptr) {
            llvmArgs.push_back(v);
        }
    }

    llvm::FunctionType *fnTy = toInternalLlvmFnType(fp.params, fp.returnType);

    if (hasSRet) {
        llvm::CallInst *call = builder_.CreateCall(fnTy, calleePtr, llvmArgs);
        call->addParamAttr(
            0, llvm::Attribute::getWithStructRetType(ctx_, toLlvmType(fp.returnType)));
        call->addParamAttr(0, llvm::Attribute::NoAlias);
        call->addParamAttr(0, llvm::Attribute::getWithAlignment(ctx_, llvm::Align(sretAlign)));
        if (dstPtr != nullptr) {
            if (!sretDirectToDst) {
                emitCopyValue(dstPtr, sretSlot, fp.returnType, dstAlign, sretAlign);
            }
            return nullptr;
        }
        llvm::LoadInst *ld =
            builder_.CreateLoad(toLlvmType(fp.returnType), sretSlot, "icall.sret.val");
        ld->setAlignment(llvm::Align(sretAlign));
        return ld;
    }

    if (types().isZeroSized(fp.returnType)) {
        builder_.CreateCall(fnTy, calleePtr, llvmArgs);
        if (types().isNever(fp.returnType)) {
            builder_.CreateUnreachable();
            builder_.ClearInsertionPoint();
        }
        return nullptr;
    }

    llvm::CallInst *call = builder_.CreateCall(fnTy, calleePtr, llvmArgs, "icall");
    if (types().isZeroSized(resultType)) {
        return nullptr;
    }
    return call;
}

llvm::Function *CodeGen::getOrEmitDropGlue(TypeId tid) {
    if (!hirProgram_->needsDrop(tid)) {
        return nullptr;
    }
    if (auto it = dropGlueFns_.find(tid); it != dropGlueFns_.end()) {
        return it->second;
    }

    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::FunctionType *glueTy =
        llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), {ptrTy}, false);
    const std::string fnName = "__stag_drop_glue_" + std::to_string(tid);
    llvm::Function *glueFn =
        llvm::Function::Create(glueTy, llvm::Function::InternalLinkage, fnName, module_.get());
    dropGlueFns_.emplace(tid, glueFn);

    // Save current builder/function/debug state before emitting synthetic drop glue.
    const llvm::IRBuilderBase::InsertPoint savedIP = builder_.saveIP();
    const llvm::DebugLoc savedDL = builder_.getCurrentDebugLocation();
    llvm::Function *savedFn = currentLlvmFn_;
    llvm::DIScope *savedScope = currentDIScope_;

    currentLlvmFn_ = glueFn;
    currentDIScope_ = nullptr;
    builder_.SetCurrentDebugLocation(llvm::DebugLoc());

    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", glueFn);
    builder_.SetInsertPoint(entry);
    llvm::Value *selfPtr = glueFn->getArg(0);
    selfPtr->setName("self");

    // 1. Run user's explicit `Drop::drop(&mut self)` first while fields are still live.
    if (auto dit = hirProgram_->dropImplFns.find(tid); dit != hirProgram_->dropImplFns.end()) {
        llvm::Function *userDrop = llvmFunctions_[dit->second];
        if (userDrop != nullptr) {
            builder_.CreateCall(userDrop, {selfPtr});
        }
    }

    // 2. Recursively drop owned sub-components in reverse declaration order.
    const TypeEntry &e = types().get(tid);
    if (e.kind == TypeKind::Record) {
        const RecordDef &rec = types().getRecord(e.recordId);
        if (!rec.isUnion && !rec.isOpaque) {
            llvm::StructType *stTy = llvmRecordTypes_[e.recordId];
            for (size_t i = rec.fields.size(); i > 0; --i) {
                const uint32_t fIdx = static_cast<uint32_t>(i - 1);
                const TypeId fTy = rec.fields[fIdx].type;
                if (!hirProgram_->needsDrop(fTy)) {
                    continue;
                }
                llvm::Function *fGlue = getOrEmitDropGlue(fTy);
                if (!fGlue) continue;
                const uint32_t llvmIdx = recordFieldToLlvmIdx_[e.recordId][fIdx];
                llvm::Value *fPtr = (llvmIdx == kZeroSizedFieldIdx)
                                        ? selfPtr
                                        : builder_.CreateStructGEP(stTy, selfPtr, llvmIdx,
                                                                   "drop.field");
                builder_.CreateCall(fGlue, {fPtr});
            }
        }
    } else if (e.kind == TypeKind::Choice) {
        const ChoiceDef &ch = types().getChoice(e.choiceId);
        bool anyVariantNeedsDrop = false;
        for (const auto &v : ch.variants) {
            if (v.kind == VariantKind::Tuple && hirProgram_->needsDrop(v.tuplePayloadType)) {
                anyVariantNeedsDrop = true;
            } else if (v.kind == VariantKind::Record) {
                for (const auto &f : v.fields) {
                    if (hirProgram_->needsDrop(f.type)) anyVariantNeedsDrop = true;
                }
            }
        }
        if (anyVariantNeedsDrop) {
            llvm::Value *tagVal = nullptr;
            llvm::Value *payloadPtr = nullptr;
            if (ch.isTagOnly) {
                tagVal = builder_.CreateLoad(llvm::Type::getInt32Ty(ctx_), selfPtr, "drop.tag");
                payloadPtr = selfPtr;
            } else {
                llvm::StructType *chTy = llvmChoiceTypes_[e.choiceId];
                llvm::Value *tagPtr = builder_.CreateStructGEP(chTy, selfPtr, 0, "drop.tag.ptr");
                tagVal = builder_.CreateLoad(llvm::Type::getInt32Ty(ctx_), tagPtr, "drop.tag");
                payloadPtr = builder_.CreateStructGEP(chTy, selfPtr, 1, "drop.payload.ptr");
            }
            llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "drop.ch.done", glueFn);
            llvm::SwitchInst *sw =
                builder_.CreateSwitch(tagVal, doneBB, static_cast<unsigned>(ch.variants.size()));
            for (uint32_t vIdx = 0; vIdx < ch.variants.size(); ++vIdx) {
                const auto &v = ch.variants[vIdx];
                bool vNeedsDrop = false;
                if (v.kind == VariantKind::Tuple) {
                    vNeedsDrop = hirProgram_->needsDrop(v.tuplePayloadType);
                } else if (v.kind == VariantKind::Record) {
                    for (const auto &f : v.fields) {
                        if (hirProgram_->needsDrop(f.type)) vNeedsDrop = true;
                    }
                }
                if (!vNeedsDrop) continue;

                llvm::BasicBlock *armBB =
                    llvm::BasicBlock::Create(ctx_, "drop.ch.v" + std::to_string(vIdx), glueFn);
                sw->addCase(llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), vIdx), armBB);
                builder_.SetInsertPoint(armBB);
                if (v.kind == VariantKind::Tuple) {
                    if (llvm::Function *pGlue = getOrEmitDropGlue(v.tuplePayloadType)) {
                        builder_.CreateCall(pGlue, {payloadPtr});
                    }
                } else if (v.kind == VariantKind::Record) {
                    auto *recPayloadTy =
                        v.payloadZeroSized
                            ? nullptr
                            : llvm::cast<llvm::StructType>(
                                  choiceVariantPayloadTypes_[e.choiceId][vIdx]);
                    for (size_t fi = v.fields.size(); fi > 0; --fi) {
                        const uint32_t fIdx = static_cast<uint32_t>(fi - 1);
                        const TypeId fTy = v.fields[fIdx].type;
                        if (!hirProgram_->needsDrop(fTy)) continue;
                        llvm::Function *fGlue = getOrEmitDropGlue(fTy);
                        if (!fGlue) continue;
                        const uint32_t llvmIdx =
                            choiceVariantFieldToLlvmIdx_[e.choiceId][vIdx][fIdx];
                        llvm::Value *fp =
                            (llvmIdx == kZeroSizedFieldIdx || recPayloadTy == nullptr)
                                ? payloadPtr
                                : builder_.CreateStructGEP(recPayloadTy, payloadPtr, llvmIdx,
                                                           "drop.vf");
                        builder_.CreateCall(fGlue, {fp});
                    }
                }
                builder_.CreateBr(doneBB);
            }
            builder_.SetInsertPoint(doneBB);
        }
    } else if (e.kind == TypeKind::Array) {
        const uint64_t len = e.arrayInfo.length;
        const TypeId elemTy = e.arrayInfo.element;
        if (len > 0 && hirProgram_->needsDrop(elemTy)) {
            if (llvm::Function *eGlue = getOrEmitDropGlue(elemTy)) {
                llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
                llvm::BasicBlock *entryBB = builder_.GetInsertBlock();
                llvm::BasicBlock *condBB = llvm::BasicBlock::Create(ctx_, "drop.arr.cond", glueFn);
                llvm::BasicBlock *bodyBB = llvm::BasicBlock::Create(ctx_, "drop.arr.body", glueFn);
                llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "drop.arr.done", glueFn);
                builder_.CreateBr(condBB);

                builder_.SetInsertPoint(condBB);
                llvm::PHINode *rem = builder_.CreatePHI(i64Ty, 2, "drop.arr.rem");
                rem->addIncoming(llvm::ConstantInt::get(i64Ty, len), entryBB);
                llvm::Value *hasMore =
                    builder_.CreateICmpUGT(rem, llvm::ConstantInt::get(i64Ty, 0), "drop.arr.more");
                builder_.CreateCondBr(hasMore, bodyBB, doneBB);

                builder_.SetInsertPoint(bodyBB);
                llvm::Value *idx =
                    builder_.CreateSub(rem, llvm::ConstantInt::get(i64Ty, 1), "drop.arr.idx");
                llvm::Value *ePtr = selfPtr;
                if (!types().isZeroSized(elemTy)) {
                    llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
                    ePtr = builder_.CreateInBoundsGEP(toLlvmType(tid), selfPtr, {zero, idx},
                                                      "drop.arr.elem");
                }
                builder_.CreateCall(eGlue, {ePtr});
                rem->addIncoming(idx, builder_.GetInsertBlock());
                builder_.CreateBr(condBB);

                builder_.SetInsertPoint(doneBB);
            }
        }
    } else if (e.kind == TypeKind::Tuple) {
        const auto &elems = e.tupleInfo.elements;
        llvm::Type *tupTy = types().isZeroSized(tid) ? nullptr : toLlvmType(tid);
        for (size_t i = elems.size(); i-- > 0;) {
            const TypeId elemTy = elems[i];
            if (!hirProgram_->needsDrop(elemTy)) {
                continue;
            }
            if (llvm::Function *eGlue = getOrEmitDropGlue(elemTy)) {
                const uint32_t phys = tuplePhysicalIndex(tid, static_cast<uint32_t>(i));
                llvm::Value *ePtr = (phys == kZeroSizedFieldIdx || !tupTy)
                                        ? selfPtr
                                        : builder_.CreateStructGEP(tupTy, selfPtr, phys,
                                                                   "drop.tup.elem");
                builder_.CreateCall(eGlue, {ePtr});
            }
        }
    }

    builder_.CreateRetVoid();

    currentLlvmFn_ = savedFn;
    currentDIScope_ = savedScope;
    builder_.restoreIP(savedIP);
    builder_.SetCurrentDebugLocation(savedDL);
    return glueFn;
}

void CodeGen::emitDropLocal(hir::LocalId lid) {
    if (isTerminated() || !currentHirFn_ || lid >= currentHirFn_->locals.size()) {
        return;
    }
    const hir::LocalDecl &loc = currentHirFn_->locals[lid];
    if (!hirProgram_->needsDrop(loc.type) || loc.dropElision == hir::DropElision::AlwaysMoved) {
        return;
    }
    llvm::Function *glue = getOrEmitDropGlue(loc.type);
    if (!glue || lid >= localAllocas_.size() || localAllocas_[lid] == nullptr) {
        return;
    }

    // Statically proven AlwaysLive: elide drop-flag load & conditional branch completely!
    if (loc.dropElision == hir::DropElision::AlwaysLive ||
        lid >= localDropFlags_.size() || localDropFlags_[lid] == nullptr) {
        builder_.CreateCall(glue, {localAllocas_[lid]});
        return;
    }

    llvm::Value *isLive =
        builder_.CreateLoad(llvm::Type::getInt1Ty(ctx_), localDropFlags_[lid], "drop.live");
    llvm::BasicBlock *doDropBB = llvm::BasicBlock::Create(ctx_, "drop.run", currentLlvmFn_);
    llvm::BasicBlock *afterBB = llvm::BasicBlock::Create(ctx_, "drop.after", currentLlvmFn_);
    builder_.CreateCondBr(isLive, doDropBB, afterBB);

    builder_.SetInsertPoint(doDropBB);
    builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), localDropFlags_[lid]);
    builder_.CreateCall(glue, {localAllocas_[lid]});
    builder_.CreateBr(afterBB);

    builder_.SetInsertPoint(afterBB);
}

void CodeGen::emitDropValue(llvm::Value *val, TypeId ty) {
    if (isTerminated() || !hirProgram_->needsDrop(ty)) {
        return;
    }
    llvm::Function *glue = getOrEmitDropGlue(ty);
    if (!glue) {
        return;
    }
    llvm::AllocaInst *tmp = nullptr;
    if (types().isZeroSized(ty)) {
        tmp = createEntryAlloca(currentLlvmFn_, llvm::Type::getInt8Ty(ctx_), "drop.tmp.zst");
    } else {
        tmp = createEntryAlloca(currentLlvmFn_, toLlvmType(ty), "drop.tmp");
        if (val != nullptr) {
            builder_.CreateStore(val, tmp);
        }
    }
    builder_.CreateCall(glue, {tmp});
}

void CodeGen::emitCleanupAction(const CleanupAction &act) {
    if (isTerminated() || act.isErrDefer) {
        return;
    }
    if (act.deferExpr != nullptr) {
        (void)emitExpr(*act.deferExpr);
    } else if (act.dropLocal != hir::kInvalidLocalId) {
        emitDropLocal(act.dropLocal);
    } else if (act.zoneLocal != hir::kInvalidLocalId) {
        emitDestroyZoneLocal(act.zoneLocal);
    } else if (act.tempDropPtr != nullptr && act.tempDropFlag != nullptr) {
        llvm::Function *glue = getOrEmitDropGlue(act.tempDropType);
        if (glue != nullptr) {
            llvm::Value *live =
                builder_.CreateLoad(llvm::Type::getInt1Ty(ctx_), act.tempDropFlag, "tmp.live");
            llvm::BasicBlock *doDropBB =
                llvm::BasicBlock::Create(ctx_, "tmp.drop.do", currentLlvmFn_);
            llvm::BasicBlock *doneBB =
                llvm::BasicBlock::Create(ctx_, "tmp.drop.done", currentLlvmFn_);
            builder_.CreateCondBr(live, doDropBB, doneBB);
            builder_.SetInsertPoint(doDropBB);
            builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), act.tempDropFlag);
            builder_.CreateCall(glue, {act.tempDropPtr});
            if (!isTerminated()) {
                builder_.CreateBr(doneBB);
            }
            builder_.SetInsertPoint(doneBB);
        }
    }
}

bool CodeGen::hasPendingErrDefers(size_t targetDepth) const noexcept {
    if (deferStack_.size() <= targetDepth) return false;
    for (size_t s = deferStack_.size(); s > targetDepth; --s) {
        for (const auto &act : deferStack_[s - 1].actions) {
            if (act.isErrDefer) return true;
        }
    }
    return false;
}

void CodeGen::ensureErrorTraceGlobals() {
    if (errTraceBufGlobal_ != nullptr && errTraceLenGlobal_ != nullptr) {
        return;
    }
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *strTy = toLlvmType(TypeRegistry::kStr);
    errTraceFrameTy_ = llvm::StructType::create(ctx_, {strTy, i64Ty, strTy}, "__stag_err_frame");
    llvm::ArrayType *bufTy = llvm::ArrayType::get(errTraceFrameTy_, 16);
    errTraceBufGlobal_ = new llvm::GlobalVariable(
        *module_, bufTy, /*isConstant=*/false, llvm::GlobalValue::InternalLinkage,
        llvm::ConstantAggregateZero::get(bufTy), "__stag_err_trace_buf", nullptr,
        llvm::GlobalValue::GeneralDynamicTLSModel);
    errTraceLenGlobal_ = new llvm::GlobalVariable(
        *module_, i64Ty, /*isConstant=*/false, llvm::GlobalValue::InternalLinkage,
        llvm::ConstantInt::get(i64Ty, 0), "__stag_err_trace_len", nullptr,
        llvm::GlobalValue::GeneralDynamicTLSModel);
}

void CodeGen::emitDefersDownTo(size_t targetDepth, llvm::Value *retValForErr,
                               llvm::Value *sretPtrForErr) {
    if (isTerminated() || deferStack_.size() <= targetDepth) {
        return;
    }
    std::vector<CleanupAction> toRun;
    for (size_t s = deferStack_.size(); s > targetDepth; --s) {
        const auto &actions = deferStack_[s - 1].actions;
        for (auto it = actions.rbegin(); it != actions.rend(); ++it) {
            toRun.push_back(*it);
        }
    }

    // Determine whether we are unwinding on function return with active `errdefer` actions.
    llvm::Value *isErrExit = nullptr;
    llvm::Value *errPayloadPtr = nullptr;
    TypeId errPayloadTy = TypeRegistry::kError;
    const bool returningWithErrDefer =
        (targetDepth == 0 && currentHirFn_ != nullptr &&
         (retValForErr != nullptr || sretPtrForErr != nullptr) &&
         hasPendingErrDefers(targetDepth) && types().isChoice(currentHirFn_->returnType));
    if (returningWithErrDefer) {
        const TypeId retTy = currentHirFn_->returnType;
        const ChoiceId cid = types().get(retTy).choiceId;
        const ChoiceDef &ch = types().getChoice(cid);
        std::optional<uint32_t> errVarIdx;
        for (uint32_t i = 0; i < ch.variants.size(); ++i) {
            if (ch.variants[i].name == "Err" && ch.variants[i].kind == VariantKind::Tuple) {
                errVarIdx = i;
                errPayloadTy = ch.variants[i].tuplePayloadType;
                break;
            }
            if (ch.variants[i].name == "None" && ch.variants[i].kind == VariantKind::Unit) {
                errVarIdx = i;
                break;
            }
        }
        if (errVarIdx.has_value()) {
            llvm::Type *i32Ty = llvm::Type::getInt32Ty(ctx_);
            llvm::Value *tagVal = nullptr;
            if (ch.isTagOnly) {
                if (sretPtrForErr != nullptr) {
                    tagVal = builder_.CreateLoad(i32Ty, sretPtrForErr, "errdefer.tag");
                } else {
                    tagVal = retValForErr;
                }
            } else {
                llvm::StructType *choiceTy = llvmChoiceTypes_[cid];
                llvm::Value *slotPtr = sretPtrForErr;
                if (slotPtr == nullptr) {
                    llvm::AllocaInst *tmp =
                        createEntryAlloca(currentLlvmFn_, choiceTy, "errdefer.ret");
                    tmp->setAlignment(llvm::Align(typeAlignment(retTy)));
                    builder_.CreateStore(retValForErr, tmp);
                    slotPtr = tmp;
                }
                llvm::Value *tagPtr =
                    builder_.CreateStructGEP(choiceTy, slotPtr, 0, "errdefer.tag.ptr");
                tagVal = builder_.CreateLoad(i32Ty, tagPtr, "errdefer.tag");
                errPayloadPtr =
                    builder_.CreateStructGEP(choiceTy, slotPtr, 1, "errdefer.payload.ptr");
            }
            isErrExit = builder_.CreateICmpEQ(
                tagVal, llvm::ConstantInt::get(i32Ty, *errVarIdx), "errdefer.is_err");
        }
    }

    for (const CleanupAction &act : toRun) {
        if (isTerminated()) {
            break;
        }
        if (act.isErrDefer) {
            if (isErrExit == nullptr || act.deferExpr == nullptr) {
                continue;
            }
            llvm::BasicBlock *runBB =
                llvm::BasicBlock::Create(ctx_, "errdefer.run", currentLlvmFn_);
            llvm::BasicBlock *doneBB =
                llvm::BasicBlock::Create(ctx_, "errdefer.done", currentLlvmFn_);
            auto *br = builder_.CreateCondBr(isErrExit, runBB, doneBB);
            llvm::MDBuilder mdb(ctx_);
            br->setMetadata(llvm::LLVMContext::MD_prof, mdb.createBranchWeights(1, 2000));
            builder_.SetInsertPoint(runBB);
            if (act.errBindLocal != hir::kInvalidLocalId && errPayloadPtr != nullptr &&
                !types().isError(errPayloadTy) && !types().isZeroSized(errPayloadTy)) {
                const TypeId bindTy = currentHirFn_->locals[act.errBindLocal].type;
                llvm::Value *dst = localAllocas_[act.errBindLocal];
                if (dst != nullptr) {
                    if (bindTy == errPayloadTy) {
                        emitCopyValue(dst, errPayloadPtr, errPayloadTy);
                    } else if (types().isPointer(bindTy)) {
                        builder_.CreateStore(errPayloadPtr, dst);
                    }
                }
            }
            (void)emitExpr(*act.deferExpr);
            if (!isTerminated()) {
                builder_.CreateBr(doneBB);
            }
            builder_.SetInsertPoint(doneBB);
            continue;
        }
        emitCleanupAction(act);
    }
}

llvm::Value *CodeGen::emitCriticalBlockOutlined(const hir::BlockExpr &b, Span blockSpan,
                                                llvm::Value *dstPtr, uint64_t dstAlign) {
    // Collect locals declared inside `b`, outer locals referenced inside `b`, and check if any
    // control flow (`return`, outer `break`/`continue`, `jump`, outer `zone`) escapes `b`.
    std::unordered_set<hir::LocalId> innerLocals;
    std::unordered_set<hir::LoopId> innerLoops;
    std::unordered_set<hir::ZoneId> innerZones;
    std::unordered_set<hir::LocalId> capturedLocalsSet;
    bool escapesBlock = false;

    auto scanBlock = [&](const hir::BlockExpr &blk, auto &&selfExpr, auto &&selfBlk) -> void {
        for (const auto &st : blk.stmts) {
            if (const auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                innerLocals.insert(bs->local);
                if (bs->init) selfExpr(*bs->init, selfExpr, selfBlk);
            } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                if (es->expr) selfExpr(*es->expr, selfExpr, selfBlk);
            } else if (const auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                if (ds->isErrDefer) escapesBlock = true;
                if (ds->action) selfExpr(*ds->action, selfExpr, selfBlk);
            }
        }
        if (blk.tail) selfExpr(*blk.tail, selfExpr, selfBlk);
    };
    auto scanExpr = [&](const hir::Expr &e, auto &&selfExpr, auto &&selfBlk) -> void {
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::LocalRef>) {
                    if (innerLocals.count(n.local) == 0) capturedLocalsSet.insert(n.local);
                } else if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                                     std::is_same_v<T, hir::JumpExpr> ||
                                     std::is_same_v<T, hir::DispatchAddrExpr>) {
                    escapesBlock = true;
                } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                    if (innerLoops.count(n.target) == 0) escapesBlock = true;
                    if (n.value) selfExpr(*n.value, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::ContinueExpr>) {
                    if (innerLoops.count(n.target) == 0) escapesBlock = true;
                } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                    innerZones.insert(n.id);
                    innerLocals.insert(n.handleLocal);
                    if (n.body) selfExpr(*n.body, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                    if (innerZones.count(n.zoneId) == 0) escapesBlock = true;
                    if (n.arg0) selfExpr(*n.arg0, selfExpr, selfBlk);
                    if (n.arg1) selfExpr(*n.arg1, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                    innerLoops.insert(n.id);
                    if (n.condition) selfExpr(*n.condition, selfExpr, selfBlk);
                    if (n.body) selfExpr(*n.body, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    selfBlk(n, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    if (n.condition) selfExpr(*n.condition, selfExpr, selfBlk);
                    if (n.thenBranch) selfExpr(*n.thenBranch, selfExpr, selfBlk);
                    if (n.elseBranch) selfExpr(*n.elseBranch, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                    for (const auto &arm : n.arms) {
                        if (arm.condition) selfExpr(*arm.condition, selfExpr, selfBlk);
                        if (arm.body) selfExpr(*arm.body, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                    if (n.subject) selfExpr(*n.subject, selfExpr, selfBlk);
                    for (const auto &arm : n.arms) {
                        if (arm.tupleBindLocal) innerLocals.insert(*arm.tupleBindLocal);
                        for (const auto &[_, lid] : arm.recordFieldBinds) innerLocals.insert(lid);
                        if (arm.body) selfExpr(*arm.body, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                     std::is_same_v<T, hir::AddrOfExpr> ||
                                     std::is_same_v<T, hir::DerefExpr>) {
                    if (n.operand) selfExpr(*n.operand, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    if (n.lhs) selfExpr(*n.lhs, selfExpr, selfBlk);
                    if (n.rhs) selfExpr(*n.rhs, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                    if (n.target) selfExpr(*n.target, selfExpr, selfBlk);
                    if (n.value) selfExpr(*n.value, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    if (n.expr) selfExpr(*n.expr, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    for (const auto &a : n.args) {
                        if (a) selfExpr(*a, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                    if (n.callee) selfExpr(*n.callee, selfExpr, selfBlk);
                    for (const auto &a : n.args) {
                        if (a) selfExpr(*a, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    if (n.base) selfExpr(*n.base, selfExpr, selfBlk);
                    if (n.index) selfExpr(*n.index, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                    if (n.base) selfExpr(*n.base, selfExpr, selfBlk);
                    if (n.start) selfExpr(*n.start, selfExpr, selfBlk);
                    if (n.end) selfExpr(*n.end, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr> ||
                                     std::is_same_v<T, hir::TupleIndexExpr> ||
                                     std::is_same_v<T, hir::SlicePropExpr>) {
                    if (n.base) selfExpr(*n.base, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                    if (n.base) selfExpr(*n.base, selfExpr, selfBlk);
                    if (n.offset) selfExpr(*n.offset, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    for (const auto &a : n.args) {
                        if (a) selfExpr(*a, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::TupleLitExpr> ||
                                     std::is_same_v<T, hir::ArrayLitExpr>) {
                    for (const auto &el : n.elements) {
                        if (el) selfExpr(*el, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                    if (n.value) selfExpr(*n.value, selfExpr, selfBlk);
                } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                    for (const auto &[_, fe] : n.fieldInits) {
                        if (fe) selfExpr(*fe, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                    if (n.tuplePayload) selfExpr(*n.tuplePayload, selfExpr, selfBlk);
                    for (const auto &[_, fe] : n.fieldInits) {
                        if (fe) selfExpr(*fe, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                    if (n.indexExpr) selfExpr(*n.indexExpr, selfExpr, selfBlk);
                    for (const auto &arm : n.arms) {
                        if (arm.body) selfExpr(*arm.body, selfExpr, selfBlk);
                    }
                } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                    for (const auto &in : n.inputs) {
                        if (in) selfExpr(*in, selfExpr, selfBlk);
                    }
                }
            },
            e.node);
    };
    scanBlock(b, scanExpr, scanBlock);

    for (hir::LocalId lid : capturedLocalsSet) {
        if (lid < currentHirFn_->locals.size()) {
            const TypeId lt = currentHirFn_->locals[lid].type;
            if (hirProgram_->needsDrop(lt) || types().isZone(lt)) {
                escapesBlock = true;
                break;
            }
        }
    }

    if (escapesBlock || inParallelWorker_) {
        // Block contains non-local control flow (e.g. early `return` or outer `break`)
        // or captures an outer Drop/Zone local: enforce `optnone` + `noinline` on the
        // enclosing LLVM function so nothing inside `@critical` can ever be optimized away.
        // Strip incompatible attributes (e.g. from `@inline` or size optimization) first.
        currentLlvmFn_->removeFnAttr(llvm::Attribute::AlwaysInline);
        currentLlvmFn_->removeFnAttr(llvm::Attribute::InlineHint);
        currentLlvmFn_->removeFnAttr(llvm::Attribute::OptimizeForSize);
        currentLlvmFn_->removeFnAttr(llvm::Attribute::MinSize);
        currentLlvmFn_->addFnAttr(llvm::Attribute::OptimizeNone);
        currentLlvmFn_->addFnAttr(llvm::Attribute::NoInline);
        currentLlvmFn_->addFnAttr(llvm::Attribute::NoMerge);
        const bool savedCrit = inCriticalCodeGen_;
        const bool savedChecks = options_.runtimeChecks;
        inCriticalCodeGen_ = true;
        options_.runtimeChecks = true;
        // Delegate to normal inline emission path without re-entering outlining
        llvm::Value *res = nullptr;
        {
            deferStack_.emplace_back();
            llvm::DIScope *prevScope = currentDIScope_;
            for (const auto &stmt : b.stmts) {
                if (isTerminated()) break;
                setDebugLoc(stmt.span);
                if (const auto *bind = std::get_if<hir::BindingStmt>(&stmt.node)) {
                    const hir::LocalDecl &loc = currentHirFn_->locals[bind->local];
                    if (!types().isZeroSized(loc.type) && isLargeAggregate(loc.type)) {
                        emitExprInto(*bind->init, localAllocas_[bind->local],
                                     typeAlignment(loc.type));
                        if (isTerminated()) break;
                    } else {
                        llvm::Value *initVal = emitExpr(*bind->init);
                        if (isTerminated()) break;
                        if (!types().isZeroSized(loc.type) && initVal != nullptr) {
                            builder_.CreateStore(initVal, localAllocas_[bind->local]);
                        }
                    }
                    if (hirProgram_->needsDrop(loc.type) &&
                        loc.dropElision != hir::DropElision::AlwaysMoved) {
                        if (bind->local < localDropFlags_.size() &&
                            localDropFlags_[bind->local] != nullptr) {
                            builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                                 localDropFlags_[bind->local]);
                        }
                        deferStack_.back().actions.push_back(CleanupAction{nullptr, bind->local});
                    }
                } else if (const auto *es = std::get_if<hir::ExprStmt>(&stmt.node)) {
                    if (isLargeAggregate(es->expr->type)) {
                        const uint64_t al = typeAlignment(es->expr->type);
                        llvm::AllocaInst *tmp = createEntryAlloca(
                            currentLlvmFn_, toLlvmType(es->expr->type), "discard.tmp");
                        tmp->setAlignment(llvm::Align(al));
                        emitExprInto(*es->expr, tmp, al);
                        if (!isTerminated() && hirProgram_->needsDrop(es->expr->type)) {
                            if (llvm::Function *glue = getOrEmitDropGlue(es->expr->type)) {
                                builder_.CreateCall(glue, {tmp});
                            }
                        }
                    } else {
                        (void)emitExpr(*es->expr);
                    }
                } else if (const auto *df = std::get_if<hir::DeferStmt>(&stmt.node)) {
                    deferStack_.back().actions.push_back(
                        CleanupAction{df->action.get(), hir::kInvalidLocalId});
                }
            }
            if (!isTerminated() && b.tail) {
                if (dstPtr != nullptr && isLargeAggregate(b.tail->type)) {
                    emitExprInto(*b.tail, dstPtr, dstAlign);
                } else {
                    res = emitExpr(*b.tail);
                }
            }
            DeferScope scope = std::move(deferStack_.back());
            deferStack_.pop_back();
            if (!isTerminated()) {
                for (auto it = scope.actions.rbegin(); it != scope.actions.rend(); ++it) {
                    if (isTerminated()) break;
                    emitCleanupAction(*it);
                }
            }
            currentDIScope_ = prevScope;
        }
        inCriticalCodeGen_ = savedCrit;
        options_.runtimeChecks = savedChecks;
        return isTerminated() ? nullptr : res;
    }

    // Self-contained `@critical:` block: outline into a dedicated `internal noinline optnone`
    // LLVM function so LLVM skips ALL optimization passes inside `@critical:` while optimizing
    // the enclosing function normally!
    std::vector<hir::LocalId> caps(capturedLocalsSet.begin(), capturedLocalsSet.end());
    std::sort(caps.begin(), caps.end());

    const TypeId tailTy = b.tail ? b.tail->type : TypeRegistry::kUnit;
    const bool hasResult = !types().isUnit(tailTy) && !types().isNever(tailTy) &&
                           !types().isZeroSized(tailTy);
    const bool largeTail = hasResult && isLargeAggregate(tailTy);

    llvm::PointerType *ptrTy = llvm::PointerType::getUnqual(ctx_);
    std::vector<llvm::Type *> argTys;
    std::vector<llvm::Value *> callArgs;
    for (hir::LocalId lid : caps) {
        if (lid < localAllocas_.size() && localAllocas_[lid] != nullptr) {
            argTys.push_back(ptrTy);
            callArgs.push_back(localAllocas_[lid]);
        }
    }
    llvm::Value *outSlot = nullptr;
    if (largeTail) {
        argTys.push_back(ptrTy);
        if (dstPtr != nullptr) {
            outSlot = dstPtr;
        } else {
            llvm::AllocaInst *tmp =
                createEntryAlloca(currentLlvmFn_, toLlvmType(tailTy), "crit.out");
            tmp->setAlignment(llvm::Align(typeAlignment(tailTy)));
            outSlot = tmp;
        }
        callArgs.push_back(outSlot);
    }

    llvm::Type *retLlvmTy = (hasResult && !largeTail) ? toLlvmType(tailTy)
                                                      : llvm::Type::getVoidTy(ctx_);
    llvm::FunctionType *helperTy = llvm::FunctionType::get(retLlvmTy, argTys, false);
    const std::string helperName =
        "__stag_critical_" + currentHirFn_->irName + "_" + std::to_string(nextCriticalBlockId_++);
    llvm::Function *helperFn =
        llvm::Function::Create(helperTy, llvm::Function::InternalLinkage, helperName, *module_);
    helperFn->addFnAttr(llvm::Attribute::OptimizeNone);
    helperFn->addFnAttr(llvm::Attribute::NoInline);
    helperFn->addFnAttr(llvm::Attribute::NoMerge);

    // Save caller codegen state
    llvm::BasicBlock *savedInsertBB = builder_.GetInsertBlock();
    llvm::Function *savedLlvmFn = currentLlvmFn_;
    std::vector<llvm::Value *> savedAllocas = localAllocas_;
    std::vector<llvm::AllocaInst *> savedDropFlags = localDropFlags_;
    std::vector<DeferScope> savedDefers = std::move(deferStack_);
    std::vector<LoopTarget> savedLoops = std::move(loopTargets_);
    std::vector<DispatchTarget> savedDispatches = std::move(dispatchTargets_);
    llvm::DIScope *savedDIScope = currentDIScope_;
    const bool savedCrit = inCriticalCodeGen_;
    const bool savedChecks = options_.runtimeChecks;

    // Set up helper function frame
    currentLlvmFn_ = helperFn;
    currentDIScope_ = nullptr;
    inCriticalCodeGen_ = true;
    options_.runtimeChecks = true;
    deferStack_.clear();
    loopTargets_.clear();
    dispatchTargets_.clear();

    llvm::BasicBlock *entryBB = llvm::BasicBlock::Create(ctx_, "entry", helperFn);
    builder_.SetInsertPoint(entryBB);
    builder_.SetCurrentDebugLocation(llvm::DebugLoc());

    localAllocas_.assign(currentHirFn_->locals.size(), nullptr);
    localDropFlags_.assign(currentHirFn_->locals.size(), nullptr);

    unsigned argCursor = 0;
    for (hir::LocalId lid : caps) {
        if (lid < savedAllocas.size() && savedAllocas[lid] != nullptr) {
            localAllocas_[lid] = helperFn->getArg(argCursor++);
        }
    }
    llvm::Value *helperOutPtr = largeTail ? helperFn->getArg(argCursor++) : nullptr;

    // Allocate stack slots for locals declared inside the `@critical:` block.
    for (hir::LocalId lid : innerLocals) {
        if (lid >= currentHirFn_->locals.size()) continue;
        const auto &ld = currentHirFn_->locals[lid];
        if (!types().isZeroSized(ld.type)) {
            llvm::AllocaInst *a =
                createEntryAlloca(helperFn, toLlvmType(ld.type), ld.name + ".crit");
            a->setAlignment(llvm::Align(typeAlignment(ld.type)));
            localAllocas_[lid] = a;
        }
        if (hirProgram_->needsDrop(ld.type) && ld.dropElision != hir::DropElision::AlwaysMoved) {
            llvm::AllocaInst *df =
                createEntryAlloca(helperFn, llvm::Type::getInt1Ty(ctx_), ld.name + ".crit.drop");
            builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), df);
            localDropFlags_[lid] = df;
        }
    }

    // Emit the block body inside the `optnone noinline` helper!
    deferStack_.emplace_back();
    for (const auto &stmt : b.stmts) {
        if (isTerminated()) break;
        if (const auto *bind = std::get_if<hir::BindingStmt>(&stmt.node)) {
            const hir::LocalDecl &loc = currentHirFn_->locals[bind->local];
            if (!types().isZeroSized(loc.type) && isLargeAggregate(loc.type)) {
                emitExprInto(*bind->init, localAllocas_[bind->local], typeAlignment(loc.type));
                if (isTerminated()) break;
            } else {
                llvm::Value *initVal = emitExpr(*bind->init);
                if (isTerminated()) break;
                if (!types().isZeroSized(loc.type) && initVal != nullptr) {
                    builder_.CreateStore(initVal, localAllocas_[bind->local]);
                }
            }
            if (hirProgram_->needsDrop(loc.type) &&
                loc.dropElision != hir::DropElision::AlwaysMoved) {
                if (bind->local < localDropFlags_.size() && localDropFlags_[bind->local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                         localDropFlags_[bind->local]);
                }
                deferStack_.back().actions.push_back(CleanupAction{nullptr, bind->local});
            }
        } else if (const auto *es = std::get_if<hir::ExprStmt>(&stmt.node)) {
            if (isLargeAggregate(es->expr->type)) {
                const uint64_t al = typeAlignment(es->expr->type);
                llvm::AllocaInst *tmp =
                    createEntryAlloca(helperFn, toLlvmType(es->expr->type), "discard.tmp");
                tmp->setAlignment(llvm::Align(al));
                emitExprInto(*es->expr, tmp, al);
                if (!isTerminated() && hirProgram_->needsDrop(es->expr->type)) {
                    if (llvm::Function *glue = getOrEmitDropGlue(es->expr->type)) {
                        builder_.CreateCall(glue, {tmp});
                    }
                }
            } else {
                (void)emitExpr(*es->expr);
            }
        } else if (const auto *df = std::get_if<hir::DeferStmt>(&stmt.node)) {
            deferStack_.back().actions.push_back(
                CleanupAction{df->action.get(), hir::kInvalidLocalId});
        }
    }

    llvm::Value *helperTailVal = nullptr;
    if (!isTerminated() && b.tail) {
        if (largeTail) {
            emitExprInto(*b.tail, helperOutPtr, typeAlignment(tailTy));
        } else {
            helperTailVal = emitExpr(*b.tail);
        }
    }

    DeferScope helperScope = std::move(deferStack_.back());
    deferStack_.pop_back();
    if (!isTerminated()) {
        for (auto it = helperScope.actions.rbegin(); it != helperScope.actions.rend(); ++it) {
            if (isTerminated()) break;
            emitCleanupAction(*it);
        }
    }
    if (!isTerminated()) {
        if (hasResult && !largeTail && helperTailVal != nullptr) {
            builder_.CreateRet(helperTailVal);
        } else {
            builder_.CreateRetVoid();
        }
    }

    // Restore caller state and emit call to the `optnone noinline` critical helper!
    currentLlvmFn_ = savedLlvmFn;
    localAllocas_ = std::move(savedAllocas);
    localDropFlags_ = std::move(savedDropFlags);
    deferStack_ = std::move(savedDefers);
    loopTargets_ = std::move(savedLoops);
    dispatchTargets_ = std::move(savedDispatches);
    currentDIScope_ = savedDIScope;
    inCriticalCodeGen_ = savedCrit;
    options_.runtimeChecks = savedChecks;
    builder_.SetInsertPoint(savedInsertBB);
    setDebugLoc(blockSpan);

    llvm::CallInst *ci = builder_.CreateCall(helperFn, callArgs);
    if (types().isNever(tailTy)) {
        builder_.CreateUnreachable();
        return nullptr;
    }
    if (largeTail) return nullptr;
    return hasResult ? static_cast<llvm::Value *>(ci) : nullptr;
}

llvm::Value *CodeGen::emitBlock(const hir::BlockExpr &b, Span blockSpan,
                                llvm::Value *dstPtr, uint64_t dstAlign) {
    if (b.isCritical && !inCriticalCodeGen_) {
        return emitCriticalBlockOutlined(b, blockSpan, dstPtr, dstAlign);
    }
    deferStack_.emplace_back();

    llvm::DIScope *prevScope = currentDIScope_;
    if (dib_ && currentDIScope_) {
        llvm::DIFile *bf = getOrCreateDIFile(blockSpan.fileId);
        uint32_t line = 1;
        uint32_t col = 1;
        if (sources_ != nullptr && blockSpan.fileId != kInvalidFileId) {
            const LineCol lc = sources_->getLineCol(blockSpan.fileId, blockSpan.begin);
            line = std::max<uint32_t>(1U, lc.line);
            col = std::max<uint32_t>(1U, lc.column);
        }
        currentDIScope_ = dib_->createLexicalBlock(currentDIScope_, bf, line, col);
    }

    for (const auto &stmt : b.stmts) {
        if (isTerminated()) {
            break;
        }
        setDebugLoc(stmt.span);
        if (const auto *bind = std::get_if<hir::BindingStmt>(&stmt.node)) {
            const hir::LocalDecl &loc = currentHirFn_->locals[bind->local];
            if (!types().isZeroSized(loc.type) && isLargeAggregate(loc.type)) {
                emitExprInto(*bind->init, localAllocas_[bind->local], typeAlignment(loc.type));
                if (isTerminated()) {
                    break;
                }
                setDebugLoc(stmt.span);
                emitDebugLocalDeclare(loc, localAllocas_[bind->local]);
            } else {
                llvm::Value *initVal = emitExpr(*bind->init);
                if (isTerminated()) {
                    break;
                }
                if (!types().isZeroSized(loc.type) && initVal != nullptr) {
                    setDebugLoc(stmt.span);
                    builder_.CreateStore(initVal, localAllocas_[bind->local]);
                    emitDebugLocalDeclare(loc, localAllocas_[bind->local]);
                }
            }
            if (hirProgram_->needsDrop(loc.type) &&
                loc.dropElision != hir::DropElision::AlwaysMoved) {
                if (bind->local < localDropFlags_.size() && localDropFlags_[bind->local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                         localDropFlags_[bind->local]);
                }
                deferStack_.back().actions.push_back(CleanupAction{nullptr, bind->local});
            }
        } else if (const auto *es = std::get_if<hir::ExprStmt>(&stmt.node)) {
            if (isLargeAggregate(es->expr->type)) {
                const uint64_t al = typeAlignment(es->expr->type);
                llvm::AllocaInst *tmp =
                    createEntryAlloca(currentLlvmFn_, toLlvmType(es->expr->type), "discard.tmp");
                tmp->setAlignment(llvm::Align(al));
                emitExprInto(*es->expr, tmp, al);
                if (!isTerminated() && hirProgram_->needsDrop(es->expr->type)) {
                    if (llvm::Function *glue = getOrEmitDropGlue(es->expr->type)) {
                        builder_.CreateCall(glue, {tmp});
                    }
                }
            } else {
                llvm::Value *v = emitExpr(*es->expr);
                if (!isTerminated() && hirProgram_->needsDrop(es->expr->type)) {
                    emitDropValue(v, es->expr->type);
                }
            }
        } else if (const auto *def = std::get_if<hir::DeferStmt>(&stmt.node)) {
            if (def->action) {
                CleanupAction act;
                act.deferExpr = def->action.get();
                act.isErrDefer = def->isErrDefer;
                act.errBindLocal = def->errBindLocal.value_or(hir::kInvalidLocalId);
                deferStack_.back().actions.push_back(act);
            }
        }
    }

    llvm::Value *tailVal = nullptr;
    if (!isTerminated() && b.tail) {
        if (dstPtr != nullptr && isLargeAggregate(b.tail->type)) {
            emitExprInto(*b.tail, dstPtr, dstAlign);
        } else {
            tailVal = emitExpr(*b.tail);
        }
    }

    DeferScope scope = std::move(deferStack_.back());
    deferStack_.pop_back();

    if (!isTerminated()) {
        bool scopeHasErrDefer = false;
        for (const auto &act : scope.actions) {
            if (act.isErrDefer) {
                scopeHasErrDefer = true;
                break;
            }
        }
        if (deferStack_.empty() && scopeHasErrDefer) {
            // Top-level function body implicit tail exit: run `errdefer` conditionally on Err/None.
            deferStack_.push_back(std::move(scope));
            emitDefersDownTo(0, tailVal, dstPtr);
            deferStack_.pop_back();
        } else {
            for (auto it = scope.actions.rbegin(); it != scope.actions.rend(); ++it) {
                if (isTerminated()) {
                    break;
                }
                emitCleanupAction(*it);
            }
        }
    }

    currentDIScope_ = prevScope;
    return isTerminated() ? nullptr : tailVal;
}

llvm::Value *CodeGen::emitIf(const hir::IfExpr &ifExpr, TypeId resultType,
                             llvm::Value *dstPtr, uint64_t dstAlign) {
    llvm::Value *condVal = emitExpr(*ifExpr.condition);
    if (isTerminated() || !condVal) {
        return nullptr;
    }

    llvm::BasicBlock *thenBB = llvm::BasicBlock::Create(ctx_, "if.then", currentLlvmFn_);
    llvm::BasicBlock *elseBB = nullptr;
    llvm::BasicBlock *mergeBB = llvm::BasicBlock::Create(ctx_, "if.merge");

    llvm::Instruction *condBr = nullptr;
    if (ifExpr.elseBranch) {
        elseBB = llvm::BasicBlock::Create(ctx_, "if.else", currentLlvmFn_);
        condBr = builder_.CreateCondBr(condVal, thenBB, elseBB);
    } else {
        condBr = builder_.CreateCondBr(condVal, thenBB, mergeBB);
    }
    if (condBr && !inCriticalCodeGen_ && ifExpr.hints.kind != hir::BranchHintKind::None) {
        llvm::MDBuilder mdb(ctx_);
        llvm::MDNode *weights =
            (ifExpr.hints.kind == hir::BranchHintKind::Likely)
                ? mdb.createBranchWeights(2000, 1)
                : mdb.createBranchWeights(1, 2000);
        condBr->setMetadata(llvm::LLVMContext::MD_prof, weights);
    }

    const bool writeToDst = (dstPtr != nullptr && isLargeAggregate(resultType));
    std::vector<std::pair<llvm::Value *, llvm::BasicBlock *>> incomings;

    if (!ifExpr.elseBranch) {
        incomings.emplace_back(nullptr, builder_.GetInsertBlock());
    }

    builder_.SetInsertPoint(thenBB);
    llvm::Value *thenVal = nullptr;
    if (writeToDst) {
        emitExprInto(*ifExpr.thenBranch, dstPtr, dstAlign);
    } else {
        thenVal = emitExpr(*ifExpr.thenBranch);
    }
    if (!isTerminated()) {
        incomings.emplace_back(thenVal, builder_.GetInsertBlock());
        builder_.CreateBr(mergeBB);
    }

    if (ifExpr.elseBranch) {
        builder_.SetInsertPoint(elseBB);
        llvm::Value *elseVal = nullptr;
        if (writeToDst) {
            emitExprInto(*ifExpr.elseBranch, dstPtr, dstAlign);
        } else {
            elseVal = emitExpr(*ifExpr.elseBranch);
        }
        if (!isTerminated()) {
            incomings.emplace_back(elseVal, builder_.GetInsertBlock());
            builder_.CreateBr(mergeBB);
        }
    }

    if (incomings.empty()) {
        delete mergeBB;
        builder_.ClearInsertionPoint();
        return nullptr;
    }

    mergeBB->insertInto(currentLlvmFn_);
    builder_.SetInsertPoint(mergeBB);

    if (writeToDst || types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::PHINode *phi =
        builder_.CreatePHI(toLlvmType(resultType), static_cast<unsigned>(incomings.size()), "if.res");
    for (const auto &[val, pred] : incomings) {
        phi->addIncoming(val, pred);
    }
    return phi;
}

llvm::Value *CodeGen::emitWhen(const hir::WhenExpr &whenExpr, TypeId resultType,
                               llvm::Value *dstPtr, uint64_t dstAlign) {
    if (whenExpr.arms.empty()) {
        return nullptr;
    }

    const bool writeToDst = (dstPtr != nullptr && isLargeAggregate(resultType));
    llvm::BasicBlock *mergeBB = llvm::BasicBlock::Create(ctx_, "when.merge");
    std::vector<std::pair<llvm::Value *, llvm::BasicBlock *>> incomings;

    for (size_t i = 0; i < whenExpr.arms.size(); ++i) {
        if (isTerminated()) {
            break;
        }
        const auto &arm = whenExpr.arms[i];
        if (arm.isElse) {
            llvm::Value *bodyVal = nullptr;
            if (writeToDst) {
                emitExprInto(*arm.body, dstPtr, dstAlign);
            } else {
                bodyVal = emitExpr(*arm.body);
            }
            if (!isTerminated()) {
                incomings.emplace_back(bodyVal, builder_.GetInsertBlock());
                builder_.CreateBr(mergeBB);
            }
            break;
        }

        llvm::Value *condVal = emitExpr(*arm.condition);
        if (isTerminated() || !condVal) {
            break;
        }

        const bool hasMoreArms = (i + 1 < whenExpr.arms.size());
        llvm::BasicBlock *bodyBB = llvm::BasicBlock::Create(ctx_, "when.body", currentLlvmFn_);
        llvm::BasicBlock *nextBB =
            hasMoreArms ? llvm::BasicBlock::Create(ctx_, "when.next", currentLlvmFn_) : mergeBB;

        llvm::BasicBlock *condEndBB = builder_.GetInsertBlock();
        builder_.CreateCondBr(condVal, bodyBB, nextBB);

        if (!hasMoreArms) {
            incomings.emplace_back(nullptr, condEndBB);
        }

        builder_.SetInsertPoint(bodyBB);
        llvm::Value *bodyVal = nullptr;
        if (writeToDst) {
            emitExprInto(*arm.body, dstPtr, dstAlign);
        } else {
            bodyVal = emitExpr(*arm.body);
        }
        if (!isTerminated()) {
            incomings.emplace_back(bodyVal, builder_.GetInsertBlock());
            builder_.CreateBr(mergeBB);
        }

        if (hasMoreArms) {
            builder_.SetInsertPoint(nextBB);
        } else {
            builder_.ClearInsertionPoint();
        }
    }

    if (incomings.empty()) {
        delete mergeBB;
        builder_.ClearInsertionPoint();
        return nullptr;
    }

    mergeBB->insertInto(currentLlvmFn_);
    builder_.SetInsertPoint(mergeBB);

    if (writeToDst || types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::PHINode *phi = builder_.CreatePHI(toLlvmType(resultType),
                                            static_cast<unsigned>(incomings.size()), "when.res");
    for (const auto &[val, pred] : incomings) {
        phi->addIncoming(val, pred);
    }
    return phi;
}

llvm::Value *CodeGen::emitWhenMatch(const hir::WhenMatchExpr &wm, TypeId resultType,
                                    llvm::Value *dstPtr, uint64_t dstAlign) {
    const bool writeToDst = (dstPtr != nullptr && isLargeAggregate(resultType));
    const bool subjIsPtr = types().isPointer(wm.subject->type);
    const TypeId subjTy =
        subjIsPtr ? types().get(wm.subject->type).ptrInfo.pointee : wm.subject->type;
    llvm::Value *subjVal = nullptr;
    llvm::Value *borrowedSubjAddr = nullptr;
    llvm::AllocaInst *preSubjSlot = nullptr;
    if (subjIsPtr) {
        borrowedSubjAddr = emitExpr(*wm.subject);
    } else if (wm.borrowsSubject) {
        borrowedSubjAddr = emitAddress(*wm.subject);
    } else if (types().isChoice(subjTy) && isLargeAggregate(subjTy)) {
        const ChoiceId cid = types().get(subjTy).choiceId;
        llvm::StructType *choiceTy = llvmChoiceTypes_[cid];
        const uint64_t al = typeAlignment(subjTy);
        preSubjSlot = createEntryAlloca(currentLlvmFn_, choiceTy, "match.subj");
        preSubjSlot->setAlignment(llvm::Align(al));
        emitExprInto(*wm.subject, preSubjSlot, al);
    } else {
        subjVal = emitExpr(*wm.subject);
    }
    if (isTerminated()) {
        return nullptr;
    }

    if (wm.arms.empty()) {
        if (types().isNever(resultType)) {
            builder_.CreateUnreachable();
            builder_.ClearInsertionPoint();
        }
        return nullptr;
    }

    // String subject: sequential content comparison chain.
    if (types().isStr(subjTy)) {
        llvm::BasicBlock *mergeBB = llvm::BasicBlock::Create(ctx_, "match.merge");
        std::vector<std::pair<llvm::Value *, llvm::BasicBlock *>> incomings;
        bool hasFallthroughToMerge = false;

        for (size_t i = 0; i < wm.arms.size(); ++i) {
            if (isTerminated()) {
                break;
            }
            const auto &arm = wm.arms[i];
            if (arm.kind == hir::MatchArmKind::Else) {
                llvm::Value *bodyVal = nullptr;
                if (writeToDst) {
                    emitExprInto(*arm.body, dstPtr, dstAlign);
                } else {
                    bodyVal = emitExpr(*arm.body);
                }
                if (!isTerminated()) {
                    incomings.emplace_back(bodyVal, builder_.GetInsertBlock());
                    builder_.CreateBr(mergeBB);
                }
                break;
            }

            llvm::Value *patVal = emitStrConst(arm.strVal);
            llvm::Value *condVal = emitStrEq(subjVal, patVal, false);
            const bool hasMoreArms = (i + 1 < wm.arms.size());
            llvm::BasicBlock *armBB = llvm::BasicBlock::Create(ctx_, "match.arm", currentLlvmFn_);
            llvm::BasicBlock *nextBB =
                hasMoreArms ? llvm::BasicBlock::Create(ctx_, "match.next", currentLlvmFn_)
                            : mergeBB;

            builder_.CreateCondBr(condVal, armBB, nextBB);
            if (!hasMoreArms) {
                hasFallthroughToMerge = true;
            }

            builder_.SetInsertPoint(armBB);
            llvm::Value *bodyVal = nullptr;
            if (writeToDst) {
                emitExprInto(*arm.body, dstPtr, dstAlign);
            } else {
                bodyVal = emitExpr(*arm.body);
            }
            if (!isTerminated()) {
                incomings.emplace_back(bodyVal, builder_.GetInsertBlock());
                builder_.CreateBr(mergeBB);
            }

            if (hasMoreArms) {
                builder_.SetInsertPoint(nextBB);
            } else {
                builder_.ClearInsertionPoint();
            }
        }

        if (incomings.empty() && !hasFallthroughToMerge) {
            delete mergeBB;
            builder_.ClearInsertionPoint();
            return nullptr;
        }

        mergeBB->insertInto(currentLlvmFn_);
        builder_.SetInsertPoint(mergeBB);
        if (writeToDst || types().isZeroSized(resultType)) {
            return nullptr;
        }
        llvm::PHINode *phi = builder_.CreatePHI(
            toLlvmType(resultType), static_cast<unsigned>(incomings.size()), "match.res");
        for (const auto &[val, pred] : incomings) {
            phi->addIncoming(val, pred);
        }
        return phi;
    }

    // Zero-sized subject (e.g., 0-variant choice).
    if (types().isZeroSized(subjTy)) {
        for (const auto &arm : wm.arms) {
            if (arm.kind == hir::MatchArmKind::Else) {
                if (writeToDst) {
                    emitExprInto(*arm.body, dstPtr, dstAlign);
                    return nullptr;
                }
                return emitExpr(*arm.body);
            }
        }
        if (types().isNever(resultType)) {
            builder_.CreateUnreachable();
            builder_.ClearInsertionPoint();
        }
        return nullptr;
    }

    // Choice, integer, or bool subject: lower via LLVM `switch`.
    llvm::Value *discrim = nullptr;
    llvm::Value *payloadPtr = nullptr;
    llvm::AllocaInst *subjSlot = preSubjSlot;
    const bool subjNeedsDrop =
        !wm.borrowsSubject && types().isChoice(subjTy) && hirProgram_->needsDrop(subjTy);

    if (types().isChoice(subjTy)) {
        const ChoiceId cid = types().get(subjTy).choiceId;
        const ChoiceDef &ch = types().getChoice(cid);
        if (wm.borrowsSubject) {
            if (ch.isTagOnly) {
                discrim = builder_.CreateLoad(llvm::Type::getInt32Ty(ctx_), borrowedSubjAddr,
                                              "match.borrow.tag");
            } else {
                llvm::StructType *choiceTy = llvmChoiceTypes_[cid];
                llvm::Value *tagPtr =
                    builder_.CreateStructGEP(choiceTy, borrowedSubjAddr, 0, "match.borrow.tag.ptr");
                discrim = builder_.CreateLoad(llvm::Type::getInt32Ty(ctx_), tagPtr,
                                              "match.borrow.tag");
                if (subjIsPtr) {
                    payloadPtr = builder_.CreateStructGEP(choiceTy, borrowedSubjAddr, 1,
                                                          "match.borrow.payload.ptr");
                }
            }
        } else if (ch.isTagOnly) {
            discrim = subjVal;
            if (subjNeedsDrop) {
                subjSlot = createEntryAlloca(currentLlvmFn_, llvm::Type::getInt32Ty(ctx_),
                                             "match.subj.tag");
                builder_.CreateStore(subjVal, subjSlot);
                payloadPtr = subjSlot;
            }
        } else {
            llvm::StructType *choiceTy = llvmChoiceTypes_[cid];
            if (subjSlot == nullptr) {
                subjSlot = createEntryAlloca(currentLlvmFn_, choiceTy, "match.subj");
                builder_.CreateStore(subjVal, subjSlot);
            }
            llvm::Value *tagPtr = builder_.CreateStructGEP(choiceTy, subjSlot, 0, "match.tag.ptr");
            discrim = builder_.CreateLoad(llvm::Type::getInt32Ty(ctx_), tagPtr, "match.tag");
            payloadPtr = builder_.CreateStructGEP(choiceTy, subjSlot, 1, "match.payload.ptr");
        }
    } else {
        discrim = subjVal;
    }

    std::optional<size_t> elseIdx;
    std::vector<size_t> caseArmIndices;
    caseArmIndices.reserve(wm.arms.size());
    for (size_t i = 0; i < wm.arms.size(); ++i) {
        if (wm.arms[i].kind == hir::MatchArmKind::Else) {
            elseIdx = i;
            break;
        }
        caseArmIndices.push_back(i);
    }

    bool isExhaustiveNoElse = false;
    if (!elseIdx.has_value()) {
        if (types().isChoice(subjTy)) {
            isExhaustiveNoElse = true;
        } else if (types().isBool(subjTy) && caseArmIndices.size() == 2) {
            isExhaustiveNoElse = true;
        }
    }

    if (caseArmIndices.empty()) {
        if (elseIdx.has_value()) {
            if (writeToDst) {
                emitExprInto(*wm.arms[*elseIdx].body, dstPtr, dstAlign);
                return nullptr;
            }
            return emitExpr(*wm.arms[*elseIdx].body);
        }
        if (types().isNever(resultType)) {
            builder_.CreateUnreachable();
            builder_.ClearInsertionPoint();
        }
        return nullptr;
    }

    llvm::BasicBlock *mergeBB = llvm::BasicBlock::Create(ctx_, "match.merge");
    llvm::BasicBlock *defaultBB = nullptr;
    bool hasFallthroughToMerge = false;

    if (elseIdx.has_value()) {
        defaultBB = llvm::BasicBlock::Create(ctx_, "match.else", currentLlvmFn_);
    } else if (isExhaustiveNoElse) {
        defaultBB = llvm::BasicBlock::Create(ctx_, "match.unreach", currentLlvmFn_);
    } else {
        defaultBB = mergeBB;
        hasFallthroughToMerge = true;
    }

    llvm::SwitchInst *sw =
        builder_.CreateSwitch(discrim, defaultBB, static_cast<unsigned>(caseArmIndices.size()));
    if (wm.isTryColdErr && caseArmIndices.size() == 2) {
        llvm::MDBuilder mdb(ctx_);
        sw->setMetadata(llvm::LLVMContext::MD_prof, mdb.createBranchWeights({1, 2000, 1}));
    }
    std::vector<std::pair<llvm::Value *, llvm::BasicBlock *>> incomings;

    for (size_t idx : caseArmIndices) {
        const auto &arm = wm.arms[idx];
        llvm::BasicBlock *armBB = llvm::BasicBlock::Create(ctx_, "match.arm", currentLlvmFn_);

        llvm::ConstantInt *caseVal = nullptr;
        if (arm.kind == hir::MatchArmKind::ChoiceVariant) {
            caseVal = llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), arm.variantIndex);
        } else if (arm.kind == hir::MatchArmKind::Int) {
            caseVal = llvm::ConstantInt::get(llvm::cast<llvm::IntegerType>(toLlvmType(subjTy)),
                                             arm.intBits, types().isSignedInt(subjTy));
        } else if (arm.kind == hir::MatchArmKind::Bool) {
            caseVal = llvm::ConstantInt::get(llvm::Type::getInt1Ty(ctx_), arm.boolVal ? 1 : 0);
        }
        sw->addCase(caseVal, armBB);

        builder_.SetInsertPoint(armBB);
        deferStack_.emplace_back();
        std::vector<std::pair<TypeId, llvm::Value *>> unboundDrops;

        if (subjIsPtr && arm.kind == hir::MatchArmKind::ChoiceVariant) {
            const ChoiceDef &ch = types().getChoice(arm.choiceId);
            const ChoiceVariantInfo &vInfo = ch.variants[arm.variantIndex];
            if (arm.tupleBindLocal.has_value()) {
                llvm::Value *dst = localAllocas_[*arm.tupleBindLocal];
                if (dst != nullptr) {
                    if (arm.tupleBindDeref) {
                        if (!vInfo.payloadZeroSized && payloadPtr != nullptr) {
                            emitCopyValue(dst, payloadPtr, vInfo.tuplePayloadType);
                        }
                    } else {
                        llvm::Value *ptrVal =
                            (!vInfo.payloadZeroSized && payloadPtr != nullptr) ? payloadPtr
                                                                               : borrowedSubjAddr;
                        builder_.CreateStore(ptrVal, dst);
                    }
                }
            }
            if (vInfo.kind == VariantKind::Record) {
                auto *recPayloadTy =
                    vInfo.payloadZeroSized
                        ? nullptr
                        : llvm::cast<llvm::StructType>(
                              choiceVariantPayloadTypes_[arm.choiceId][arm.variantIndex]);
                for (const auto &[fIdx, locId] : arm.recordFieldBinds) {
                    llvm::Value *dst = localAllocas_[locId];
                    if (dst != nullptr) {
                        llvm::Value *fPtr = borrowedSubjAddr;
                        if (!vInfo.payloadZeroSized && payloadPtr != nullptr &&
                            recPayloadTy != nullptr) {
                            const uint32_t llvmIdx =
                                choiceVariantFieldToLlvmIdx_[arm.choiceId][arm.variantIndex][fIdx];
                            fPtr = builder_.CreateStructGEP(recPayloadTy, payloadPtr, llvmIdx,
                                                            "match.borrow.fld.ptr");
                        }
                        builder_.CreateStore(fPtr, dst);
                    }
                }
            }
        } else if (!wm.borrowsSubject && arm.kind == hir::MatchArmKind::ChoiceVariant) {
            const ChoiceDef &ch = types().getChoice(arm.choiceId);
            const ChoiceVariantInfo &vInfo = ch.variants[arm.variantIndex];

            if (arm.tupleBindLocal.has_value()) {
                if (!vInfo.payloadZeroSized && payloadPtr != nullptr) {
                    llvm::Value *dst = localAllocas_[*arm.tupleBindLocal];
                    if (dst != nullptr) {
                        emitCopyValue(dst, payloadPtr, vInfo.tuplePayloadType);
                    }
                }
                if (hirProgram_->needsDrop(currentHirFn_->locals[*arm.tupleBindLocal].type) &&
                    currentHirFn_->locals[*arm.tupleBindLocal].dropElision !=
                        hir::DropElision::AlwaysMoved) {
                    if (*arm.tupleBindLocal < localDropFlags_.size() &&
                        localDropFlags_[*arm.tupleBindLocal] != nullptr) {
                        builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                             localDropFlags_[*arm.tupleBindLocal]);
                    }
                    deferStack_.back().actions.push_back(
                        CleanupAction{nullptr, *arm.tupleBindLocal});
                }
            } else if (vInfo.kind == VariantKind::Tuple &&
                       hirProgram_->needsDrop(vInfo.tuplePayloadType) && payloadPtr != nullptr) {
                unboundDrops.emplace_back(vInfo.tuplePayloadType, payloadPtr);
            }

            if (vInfo.kind == VariantKind::Record) {
                auto *recPayloadTy =
                    vInfo.payloadZeroSized
                        ? nullptr
                        : llvm::cast<llvm::StructType>(
                              choiceVariantPayloadTypes_[arm.choiceId][arm.variantIndex]);
                std::vector<bool> fieldBound(vInfo.fields.size(), false);
                for (const auto &[fIdx, locId] : arm.recordFieldBinds) {
                    fieldBound[fIdx] = true;
                    if (!vInfo.payloadZeroSized && payloadPtr != nullptr &&
                        recPayloadTy != nullptr) {
                        const uint32_t llvmIdx =
                            choiceVariantFieldToLlvmIdx_[arm.choiceId][arm.variantIndex][fIdx];
                        llvm::Value *dst = localAllocas_[locId];
                        if (llvmIdx != kZeroSizedFieldIdx && dst != nullptr) {
                            llvm::Value *fp = builder_.CreateStructGEP(recPayloadTy, payloadPtr,
                                                                       llvmIdx, "match.f.ptr");
                            emitCopyValue(dst, fp, vInfo.fields[fIdx].type);
                        }
                    }
                    if (hirProgram_->needsDrop(currentHirFn_->locals[locId].type) &&
                        currentHirFn_->locals[locId].dropElision != hir::DropElision::AlwaysMoved) {
                        if (locId < localDropFlags_.size() && localDropFlags_[locId] != nullptr) {
                            builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                                 localDropFlags_[locId]);
                        }
                        deferStack_.back().actions.push_back(CleanupAction{nullptr, locId});
                    }
                }
                if (payloadPtr != nullptr) {
                    for (size_t fi = vInfo.fields.size(); fi > 0; --fi) {
                        const uint32_t fIdx = static_cast<uint32_t>(fi - 1);
                        if (fieldBound[fIdx]) continue;
                        const TypeId fTy = vInfo.fields[fIdx].type;
                        if (!hirProgram_->needsDrop(fTy)) continue;
                        const uint32_t llvmIdx =
                            choiceVariantFieldToLlvmIdx_[arm.choiceId][arm.variantIndex][fIdx];
                        llvm::Value *fp =
                            (llvmIdx == kZeroSizedFieldIdx || recPayloadTy == nullptr)
                                ? payloadPtr
                                : builder_.CreateStructGEP(recPayloadTy, payloadPtr, llvmIdx,
                                                           "match.ub.ptr");
                        unboundDrops.emplace_back(fTy, fp);
                    }
                }
            }
        }

        for (const auto &[uTy, uPtr] : unboundDrops) {
            if (isTerminated()) break;
            if (llvm::Function *uGlue = getOrEmitDropGlue(uTy)) {
                builder_.CreateCall(uGlue, {uPtr});
            }
        }

        llvm::Value *bodyVal = nullptr;
        if (writeToDst) {
            emitExprInto(*arm.body, dstPtr, dstAlign);
        } else {
            bodyVal = emitExpr(*arm.body);
        }
        DeferScope armScope = std::move(deferStack_.back());
        deferStack_.pop_back();
        if (!isTerminated()) {
            for (auto it = armScope.actions.rbegin(); it != armScope.actions.rend(); ++it) {
                if (isTerminated()) break;
                emitCleanupAction(*it);
            }
        }
        if (!isTerminated()) {
            incomings.emplace_back(bodyVal, builder_.GetInsertBlock());
            builder_.CreateBr(mergeBB);
        }
    }

    if (elseIdx.has_value()) {
        builder_.SetInsertPoint(defaultBB);
        if (subjNeedsDrop && subjSlot != nullptr) {
            if (llvm::Function *sGlue = getOrEmitDropGlue(subjTy)) {
                builder_.CreateCall(sGlue, {subjSlot});
            }
        }
        llvm::Value *elseVal = nullptr;
        if (writeToDst) {
            emitExprInto(*wm.arms[*elseIdx].body, dstPtr, dstAlign);
        } else {
            elseVal = emitExpr(*wm.arms[*elseIdx].body);
        }
        if (!isTerminated()) {
            incomings.emplace_back(elseVal, builder_.GetInsertBlock());
            builder_.CreateBr(mergeBB);
        }
    } else if (isExhaustiveNoElse) {
        builder_.SetInsertPoint(defaultBB);
        builder_.CreateUnreachable();
    }

    if (incomings.empty() && !hasFallthroughToMerge) {
        delete mergeBB;
        builder_.ClearInsertionPoint();
        return nullptr;
    }

    mergeBB->insertInto(currentLlvmFn_);
    builder_.SetInsertPoint(mergeBB);

    if (writeToDst || types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::PHINode *phi = builder_.CreatePHI(
        toLlvmType(resultType), static_cast<unsigned>(incomings.size()), "match.res");
    for (const auto &[val, pred] : incomings) {
        phi->addIncoming(val, pred);
    }
    return phi;
}

llvm::Value *CodeGen::emitLoop(const hir::LoopExpr &loopExpr, TypeId resultType,
                               llvm::Value *dstPtr, uint64_t dstAlign) {
    llvm::BasicBlock *aliasMergeBB = nullptr;
    if (loopExpr.condition && options_.parMode != hir::ParMode::Off && !inParallelWorker_ &&
        !inCriticalCodeGen_ && loopExpr.parCert.has_value() && loopExpr.parCert->willParallelize) {
        if (loopExpr.parCert->runtimeAliasChecks.empty()) {
            if (emitParallelLoop(loopExpr)) {
                return nullptr;
            }
        } else {
            llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
            llvm::Value *allDisjoint = llvm::ConstantInt::getTrue(ctx_);
            bool guardValid = true;
            auto getRange = [&](hir::LocalId lid, llvm::Value *&outStart, llvm::Value *&outEnd,
                                llvm::Value *&outEmpty) -> bool {
                if (lid >= localAllocas_.size() || !localAllocas_[lid] ||
                    lid >= currentHirFn_->locals.size()) {
                    return false;
                }
                const TypeId t = currentHirFn_->locals[lid].type;
                const llvm::DataLayout &dl = module_->getDataLayout();
                auto rangeFromSlicePtr = [&](llvm::Value *sliceAddr, TypeId st) -> bool {
                    llvm::Value *sv = builder_.CreateLoad(sliceStructTy_, sliceAddr, "alias.sv");
                    llvm::Value *ptr = builder_.CreateExtractValue(sv, {0}, "alias.ptr");
                    llvm::Value *len = builder_.CreateExtractValue(sv, {1}, "alias.len");
                    const uint64_t elemSz =
                        types().isStr(st)
                            ? 1ULL
                            : dl.getTypeAllocSize(toLlvmType(types().get(st).sliceInfo.element));
                    llvm::Value *isEmpty = builder_.CreateICmpSLE(
                        len, llvm::ConstantInt::get(i64Ty, 0), "alias.empty");
                    llvm::Value *startI = builder_.CreatePtrToInt(ptr, i64Ty, "alias.start");
                    llvm::Value *bytes = builder_.CreateMul(
                        len, llvm::ConstantInt::get(i64Ty, elemSz), "alias.bytes");
                    llvm::Value *endI = builder_.CreateAdd(startI, bytes, "alias.end");
                    outStart = startI;
                    outEnd = endI;
                    outEmpty = isEmpty;
                    return true;
                };
                if (types().isSlice(t) || types().isStr(t)) {
                    return rangeFromSlicePtr(localAllocas_[lid], t);
                }
                if (types().isArray(t)) {
                    const uint64_t totalSz = dl.getTypeAllocSize(toLlvmType(t));
                    llvm::Value *startI =
                        builder_.CreatePtrToInt(localAllocas_[lid], i64Ty, "alias.arr.start");
                    llvm::Value *endI = builder_.CreateAdd(
                        startI, llvm::ConstantInt::get(i64Ty, totalSz), "alias.arr.end");
                    outStart = startI;
                    outEnd = endI;
                    outEmpty = llvm::ConstantInt::getBool(ctx_, totalSz == 0ULL);
                    return true;
                }
                if (types().isPointer(t)) {
                    const TypeId pt = types().get(t).ptrInfo.pointee;
                    if (types().isSlice(pt) || types().isStr(pt)) {
                        llvm::Value *p = builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_), localAllocas_[lid], "alias.ps");
                        return rangeFromSlicePtr(p, pt);
                    }
                    if (types().isArray(pt)) {
                        const uint64_t totalSz = dl.getTypeAllocSize(toLlvmType(pt));
                        llvm::Value *p = builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_), localAllocas_[lid], "alias.pa");
                        llvm::Value *startI =
                            builder_.CreatePtrToInt(p, i64Ty, "alias.parr.start");
                        llvm::Value *endI = builder_.CreateAdd(
                            startI, llvm::ConstantInt::get(i64Ty, totalSz), "alias.parr.end");
                        outStart = startI;
                        outEnd = endI;
                        outEmpty = llvm::ConstantInt::getBool(ctx_, totalSz == 0ULL);
                        return true;
                    }
                }
                return false;
            };
            for (const auto &pair : loopExpr.parCert->runtimeAliasChecks) {
                llvm::Value *sA = nullptr, *eA = nullptr, *emptyA = nullptr;
                llvm::Value *sB = nullptr, *eB = nullptr, *emptyB = nullptr;
                if (!getRange(pair.lhs, sA, eA, emptyA) || !getRange(pair.rhs, sB, eB, emptyB)) {
                    guardValid = false;
                    break;
                }
                llvm::Value *aBeforeB = builder_.CreateICmpULE(eA, sB, "alias.ab");
                llvm::Value *bBeforeA = builder_.CreateICmpULE(eB, sA, "alias.ba");
                llvm::Value *nonOverlap = builder_.CreateOr(aBeforeB, bBeforeA, "alias.nonov");
                llvm::Value *anyEmpty = builder_.CreateOr(emptyA, emptyB, "alias.anyempty");
                llvm::Value *pairDisjoint = builder_.CreateOr(anyEmpty, nonOverlap, "alias.disj");
                allDisjoint = builder_.CreateAnd(allDisjoint, pairDisjoint, "alias.all");
            }
            if (guardValid) {
                llvm::BasicBlock *parBB =
                    llvm::BasicBlock::Create(ctx_, "par.alias.ok", currentLlvmFn_);
                llvm::BasicBlock *seqBB =
                    llvm::BasicBlock::Create(ctx_, "par.alias.seq", currentLlvmFn_);
                llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "par.alias.done");
                llvm::Instruction *guardBr = builder_.CreateCondBr(allDisjoint, parBB, seqBB);
                llvm::MDBuilder mdb(ctx_);
                guardBr->setMetadata(llvm::LLVMContext::MD_prof, mdb.createBranchWeights(2000, 1));

                builder_.SetInsertPoint(parBB);
                if (emitParallelLoop(loopExpr)) {
                    if (!isTerminated()) {
                        builder_.CreateBr(doneBB);
                    }
                    builder_.SetInsertPoint(seqBB);
                    aliasMergeBB = doneBB;
                } else {
                    // Clean rollback if emitParallelLoop declined
                    builder_.CreateBr(seqBB);
                    delete doneBB;
                    builder_.SetInsertPoint(seqBB);
                }
            }
        }
    }
    if (loopExpr.condition) {
        llvm::BasicBlock *condBB = llvm::BasicBlock::Create(ctx_, "loop.cond", currentLlvmFn_);
        llvm::BasicBlock *bodyBB = llvm::BasicBlock::Create(ctx_, "loop.body", currentLlvmFn_);
        llvm::BasicBlock *exitBB = llvm::BasicBlock::Create(ctx_, "loop.exit");

        builder_.CreateBr(condBB);
        builder_.SetInsertPoint(condBB);

        llvm::Value *condVal = emitExpr(*loopExpr.condition);
        if (isTerminated() || !condVal) {
            bodyBB->eraseFromParent();
            delete exitBB;
            builder_.ClearInsertionPoint();
            return nullptr;
        }
        builder_.CreateCondBr(condVal, bodyBB, exitBB);

        loopTargets_.push_back(
            LoopTarget{loopExpr.id, condBB, exitBB, TypeRegistry::kUnit, deferStack_.size(), {}});

        builder_.SetInsertPoint(bodyBB);
        const size_t blocksBeforeBody = currentLlvmFn_->size();
        (void)emitExpr(*loopExpr.body);
        llvm::Instruction *backedgeBr = nullptr;
        if (!isTerminated()) {
            backedgeBr = builder_.CreateBr(condBB);
        }

        // Emit combined LLVM loop metadata (parallel_accesses + @vectorize/@unroll hints).
        if (backedgeBr != nullptr) {
            const bool emitParAccess =
                (loopExpr.parallelKind == hir::ParallelKind::Independent) &&
                (!loopExpr.parCert.has_value() || loopExpr.parCert->runtimeAliasChecks.empty());
            llvm::SmallVector<llvm::Metadata *, 6> mdOps;
            mdOps.push_back(nullptr); // self-reference slot 0
            llvm::MDNode *accessGroup = nullptr;
            if (emitParAccess) {
                accessGroup = llvm::MDNode::getDistinct(ctx_, {});
                mdOps.push_back(llvm::MDNode::get(
                    ctx_, {llvm::MDString::get(ctx_, "llvm.loop.parallel_accesses"), accessGroup}));
            }
            if (!inCriticalCodeGen_ && loopExpr.hints.vecHint == hir::VecHintKind::Vectorize &&
                loopExpr.hints.vecSource == hir::HintSource::Manual) {
                mdOps.push_back(llvm::MDNode::get(
                    ctx_,
                    {llvm::MDString::get(ctx_, "llvm.loop.vectorize.enable"),
                     llvm::ConstantAsMetadata::get(llvm::ConstantInt::getTrue(ctx_))}));
            } else if (loopExpr.hints.vecHint == hir::VecHintKind::NoVectorize) {
                mdOps.push_back(llvm::MDNode::get(
                    ctx_,
                    {llvm::MDString::get(ctx_, "llvm.loop.vectorize.enable"),
                     llvm::ConstantAsMetadata::get(llvm::ConstantInt::getFalse(ctx_))}));
            }
            if (!inCriticalCodeGen_ && loopExpr.hints.unrollSource == hir::HintSource::Manual) {
                if (loopExpr.hints.unrollHint == hir::UnrollHintKind::Full) {
                    mdOps.push_back(llvm::MDNode::get(
                        ctx_, {llvm::MDString::get(ctx_, "llvm.loop.unroll.full")}));
                } else if (loopExpr.hints.unrollHint == hir::UnrollHintKind::Count &&
                           loopExpr.hints.unrollCount > 0) {
                    const uint32_t cappedCount =
                        static_cast<uint32_t>(std::min<int64_t>(loopExpr.hints.unrollCount, 64));
                    mdOps.push_back(llvm::MDNode::get(
                        ctx_,
                        {llvm::MDString::get(ctx_, "llvm.loop.unroll.count"),
                         llvm::ConstantAsMetadata::get(llvm::ConstantInt::get(
                             llvm::Type::getInt32Ty(ctx_), cappedCount))}));
                } else if (loopExpr.hints.unrollHint == hir::UnrollHintKind::Disable) {
                    mdOps.push_back(llvm::MDNode::get(
                        ctx_, {llvm::MDString::get(ctx_, "llvm.loop.unroll.disable")}));
                }
            }
            if (mdOps.size() > 1) {
                llvm::MDNode *loopId = llvm::MDNode::getDistinct(ctx_, mdOps);
                loopId->replaceOperandWith(0, loopId);
                backedgeBr->setMetadata(llvm::LLVMContext::MD_loop, loopId);
            }
            if (accessGroup != nullptr) {
                size_t bbIdx = 0;
                for (llvm::BasicBlock &bb : *currentLlvmFn_) {
                    if (bbIdx + 1 >= blocksBeforeBody) {
                        for (llvm::Instruction &inst : bb) {
                            if (auto *ld = llvm::dyn_cast<llvm::LoadInst>(&inst)) {
                                if (!llvm::isa<llvm::AllocaInst>(ld->getPointerOperand())) {
                                    ld->setMetadata(llvm::LLVMContext::MD_access_group,
                                                    accessGroup);
                                }
                            } else if (auto *st = llvm::dyn_cast<llvm::StoreInst>(&inst)) {
                                if (!llvm::isa<llvm::AllocaInst>(st->getPointerOperand())) {
                                    st->setMetadata(llvm::LLVMContext::MD_access_group,
                                                    accessGroup);
                                }
                            }
                        }
                    }
                    ++bbIdx;
                }
            }
        }

        loopTargets_.pop_back();

        exitBB->insertInto(currentLlvmFn_);
        builder_.SetInsertPoint(exitBB);
        if (aliasMergeBB != nullptr) {
            builder_.CreateBr(aliasMergeBB);
            aliasMergeBB->insertInto(currentLlvmFn_);
            builder_.SetInsertPoint(aliasMergeBB);
        }
        return nullptr;
    }

    llvm::BasicBlock *bodyBB = llvm::BasicBlock::Create(ctx_, "loop.body", currentLlvmFn_);
    llvm::BasicBlock *exitBB = llvm::BasicBlock::Create(ctx_, "loop.exit");

    const bool writeToDst = (dstPtr != nullptr && isLargeAggregate(resultType));
    builder_.CreateBr(bodyBB);
    LoopTarget initTarget;
    initTarget.id = loopExpr.id;
    initTarget.continueBB = bodyBB;
    initTarget.breakBB = exitBB;
    initTarget.resultType = resultType;
    initTarget.deferStackDepth = deferStack_.size();
    initTarget.breakDstPtr = writeToDst ? dstPtr : nullptr;
    initTarget.breakDstAlign = writeToDst ? dstAlign : 0;
    loopTargets_.push_back(std::move(initTarget));

    builder_.SetInsertPoint(bodyBB);
    (void)emitExpr(*loopExpr.body);
    if (!isTerminated()) {
        builder_.CreateBr(bodyBB);
    }

    LoopTarget target = std::move(loopTargets_.back());
    loopTargets_.pop_back();

    if (target.breakIncomings.empty() && !target.hasBreakToDst) {
        delete exitBB;
        builder_.ClearInsertionPoint();
        return nullptr;
    }

    exitBB->insertInto(currentLlvmFn_);
    builder_.SetInsertPoint(exitBB);

    if (writeToDst || types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::PHINode *phi = builder_.CreatePHI(
        toLlvmType(resultType), static_cast<unsigned>(target.breakIncomings.size()), "loop.res");
    for (const auto &[val, pred] : target.breakIncomings) {
        phi->addIncoming(val, pred);
    }
    return phi;
}

llvm::Value *CodeGen::emitBreak(const hir::BreakExpr &brk) {
    llvm::Value *targetDstPtr = nullptr;
    uint64_t targetDstAlign = 0;
    for (auto it = loopTargets_.rbegin(); it != loopTargets_.rend(); ++it) {
        if (it->id == brk.target) {
            targetDstPtr = it->breakDstPtr;
            targetDstAlign = it->breakDstAlign;
            break;
        }
    }

    llvm::Value *val = nullptr;
    if (brk.value) {
        if (targetDstPtr != nullptr && isLargeAggregate(brk.value->type)) {
            emitExprInto(*brk.value, targetDstPtr, targetDstAlign);
        } else {
            val = emitExpr(*brk.value);
        }
        if (isTerminated()) {
            return nullptr;
        }
    }

    for (auto it = loopTargets_.rbegin(); it != loopTargets_.rend(); ++it) {
        if (it->id == brk.target) {
            const size_t targetDeferDepth = it->deferStackDepth;
            llvm::BasicBlock *breakBB = it->breakBB;
            emitDefersDownTo(targetDeferDepth);
            if (isTerminated()) {
                return nullptr;
            }
            // Re-lookup target in loopTargets_ after emitDefersDownTo in case defers contained loops.
            for (auto jt = loopTargets_.rbegin(); jt != loopTargets_.rend(); ++jt) {
                if (jt->id == brk.target) {
                    if (jt->breakDstPtr != nullptr) {
                        jt->hasBreakToDst = true;
                    } else {
                        jt->breakIncomings.emplace_back(val, builder_.GetInsertBlock());
                    }
                    break;
                }
            }
            builder_.CreateBr(breakBB);
            builder_.ClearInsertionPoint();
            return nullptr;
        }
    }
    return nullptr;
}

llvm::Value *CodeGen::emitContinue(const hir::ContinueExpr &cont) {
    for (auto it = loopTargets_.rbegin(); it != loopTargets_.rend(); ++it) {
        if (it->id == cont.target) {
            const size_t targetDeferDepth = it->deferStackDepth;
            llvm::BasicBlock *contBB = it->continueBB;
            emitDefersDownTo(targetDeferDepth);
            if (isTerminated()) {
                return nullptr;
            }
            builder_.CreateBr(contBB);
            builder_.ClearInsertionPoint();
            return nullptr;
        }
    }
    return nullptr;
}

llvm::Value *CodeGen::emitReturn(const hir::ReturnExpr &ret) {
    const bool useSRetDirect =
        (currentSRetPtr_ != nullptr && isLargeAggregate(currentHirFn_->returnType));
    llvm::Value *val = nullptr;
    if (ret.value) {
        if (useSRetDirect) {
            uint64_t sretAlign = typeAlignment(currentHirFn_->returnType);
            if (currentHirFn_->isExtern && fnCAbiSigs_[currentHirFn_->id].has_value()) {
                sretAlign = fnCAbiSigs_[currentHirFn_->id]->ret.align;
            }
            emitExprInto(*ret.value, currentSRetPtr_, sretAlign);
        } else {
            val = emitExpr(*ret.value);
        }
        if (isTerminated()) {
            return nullptr;
        }
    }

    if (ret.isMustTail) {
        llvm::BasicBlock *curBB = builder_.GetInsertBlock();
        if (curBB != nullptr && !curBB->empty()) {
            if (auto *ci = llvm::dyn_cast<llvm::CallInst>(&curBB->back())) {
                const bool retMatches =
                    useSRetDirect ? ci->getType()->isVoidTy()
                                  : (ci->getType() == currentLlvmFn_->getReturnType());
                const bool ccMatches =
                    (ci->getCallingConv() == currentLlvmFn_->getCallingConv()) &&
                    (!ci->getFunctionType()->isVarArg() && !currentLlvmFn_->isVarArg());
                if (retMatches && ccMatches) {
                    ci->setTailCallKind(llvm::CallInst::TCK_MustTail);
                    if (useSRetDirect || ci->getType()->isVoidTy()) {
                        builder_.CreateRetVoid();
                    } else {
                        builder_.CreateRet(ci);
                    }
                    builder_.ClearInsertionPoint();
                    return nullptr;
                }
            }
        }
    }

    emitDefersDownTo(0, val, useSRetDirect ? currentSRetPtr_ : nullptr);
    if (isTerminated()) {
        return nullptr;
    }

    if (useSRetDirect) {
        builder_.CreateRetVoid();
    } else {
        emitFunctionReturn(val);
    }
    builder_.ClearInsertionPoint();
    return nullptr;
}

llvm::Value *CodeGen::emitDispatch(const hir::DispatchExpr &disp, TypeId resultType,
                                   llvm::Value *dstPtr, uint64_t dstAlign) {
    llvm::Value *initIdx = emitExpr(*disp.indexExpr);
    if (isTerminated() || !initIdx) {
        return nullptr;
    }

    const size_t nArms = disp.arms.size();
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);

    // Create one basic block per dispatch arm + a single exit block.
    std::vector<llvm::BasicBlock *> armBlocks;
    armBlocks.reserve(nArms);
    std::vector<llvm::Constant *> blockAddrs;
    blockAddrs.reserve(nArms);
    for (size_t i = 0; i < nArms; ++i) {
        llvm::BasicBlock *armBB =
            llvm::BasicBlock::Create(ctx_, "disp." + disp.arms[i].label, currentLlvmFn_);
        armBlocks.push_back(armBB);
        blockAddrs.push_back(llvm::BlockAddress::get(currentLlvmFn_, armBB));
    }

    llvm::ArrayType *tableTy = llvm::ArrayType::get(ptrTy, nArms);
    llvm::Constant *tableInit = llvm::ConstantArray::get(tableTy, blockAddrs);
    const std::string tableName =
        "__stag_disp_tbl_" + std::to_string(nextDispatchTableId_++);
    auto *tableGV = new llvm::GlobalVariable(*module_, tableTy, /*isConstant=*/true,
                                             llvm::GlobalValue::PrivateLinkage, tableInit,
                                             tableName);
    tableGV->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);

    // Cast initial index to i64, bounds-check unless --unchecked, and emit entry indirectbr.
    llvm::Value *idx64 = initIdx;
    if (idx64->getType() != i64Ty) {
        idx64 = types().isSignedInt(disp.indexExpr->type)
                    ? builder_.CreateSExt(idx64, i64Ty, "disp.idx64")
                    : builder_.CreateZExt(idx64, i64Ty, "disp.idx64");
    }
    if (options_.runtimeChecks) {
        llvm::Value *oob = builder_.CreateICmpUGE(
            idx64, llvm::ConstantInt::get(i64Ty, static_cast<uint64_t>(nArms)), "disp.oob");
        emitTrapIf(oob, "dispatch.bounds");
    }
    llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
    llvm::Value *slotPtr = builder_.CreateInBoundsGEP(tableTy, tableGV, {zero, idx64}, "disp.slot");
    llvm::Value *targetAddr = builder_.CreateLoad(ptrTy, slotPtr, "disp.addr");
    llvm::IndirectBrInst *entryBr =
        builder_.CreateIndirectBr(targetAddr, static_cast<unsigned>(nArms));
    for (llvm::BasicBlock *bb : armBlocks) {
        entryBr->addDestination(bb);
    }

    llvm::BasicBlock *exitBB = llvm::BasicBlock::Create(ctx_, "disp.exit");
    const bool writeToDst = (dstPtr != nullptr && isLargeAggregate(resultType));

    LoopTarget loopTarget;
    loopTarget.id = disp.breakLoopId;
    loopTarget.continueBB = armBlocks[0];
    loopTarget.breakBB = exitBB;
    loopTarget.resultType = resultType;
    loopTarget.deferStackDepth = deferStack_.size();
    loopTarget.breakDstPtr = writeToDst ? dstPtr : nullptr;
    loopTarget.breakDstAlign = writeToDst ? dstAlign : 0;
    loopTargets_.push_back(std::move(loopTarget));

    DispatchTarget dispTarget;
    dispTarget.id = disp.id;
    dispTarget.deferStackDepth = deferStack_.size();
    dispTarget.tableGlobal = tableGV;
    dispTarget.tableType = tableTy;
    dispTarget.armBlocks = armBlocks;
    dispatchTargets_.push_back(std::move(dispTarget));

    bool anyFallthrough = false;
    for (size_t i = 0; i < nArms; ++i) {
        builder_.SetInsertPoint(armBlocks[i]);
        (void)emitExpr(*disp.arms[i].body);
        if (!isTerminated()) {
            anyFallthrough = true;
            builder_.CreateBr(exitBB);
        }
    }

    dispatchTargets_.pop_back();
    LoopTarget finalTarget = std::move(loopTargets_.back());
    loopTargets_.pop_back();

    if (!anyFallthrough && finalTarget.breakIncomings.empty() && !finalTarget.hasBreakToDst) {
        delete exitBB;
        builder_.ClearInsertionPoint();
        return nullptr;
    }

    exitBB->insertInto(currentLlvmFn_);
    builder_.SetInsertPoint(exitBB);

    if (writeToDst || types().isZeroSized(resultType)) {
        return nullptr;
    }

    llvm::PHINode *phi = builder_.CreatePHI(
        toLlvmType(resultType), static_cast<unsigned>(finalTarget.breakIncomings.size()),
        "disp.res");
    for (const auto &[val, pred] : finalTarget.breakIncomings) {
        phi->addIncoming(val, pred);
    }
    return phi;
}

llvm::Value *CodeGen::emitJump(const hir::JumpExpr &jmp) {
    llvm::Value *targetVal = emitExpr(*jmp.target);
    if (isTerminated() || !targetVal) {
        return nullptr;
    }

    const DispatchTarget *found = nullptr;
    for (auto it = dispatchTargets_.rbegin(); it != dispatchTargets_.rend(); ++it) {
        if (it->id == jmp.targetDispatch) {
            found = &(*it);
            break;
        }
    }
    if (!found) {
        return nullptr;
    }

    const size_t targetDeferDepth = found->deferStackDepth;
    llvm::GlobalVariable *tableGV = found->tableGlobal;
    llvm::ArrayType *tableTy = found->tableType;
    std::vector<llvm::BasicBlock *> armBlocks = found->armBlocks;

    // Unwind any arm-local defers/zones/Drops before transferring control to the next arm.
    emitDefersDownTo(targetDeferDepth);
    if (isTerminated()) {
        return nullptr;
    }

    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Value *targetAddr = targetVal;
    if (!jmp.isAddr) {
        llvm::Value *idx64 = targetVal;
        if (idx64->getType() != i64Ty) {
            idx64 = types().isSignedInt(jmp.target->type)
                        ? builder_.CreateSExt(idx64, i64Ty, "jmp.idx64")
                        : builder_.CreateZExt(idx64, i64Ty, "jmp.idx64");
        }
        if (options_.runtimeChecks) {
            llvm::Value *oob = builder_.CreateICmpUGE(
                idx64, llvm::ConstantInt::get(i64Ty, static_cast<uint64_t>(armBlocks.size())),
                "jmp.oob");
            emitTrapIf(oob, "dispatch.bounds");
        }
        llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
        llvm::Value *slotPtr =
            builder_.CreateInBoundsGEP(tableTy, tableGV, {zero, idx64}, "jmp.slot");
        targetAddr = builder_.CreateLoad(ptrTy, slotPtr, "jmp.addr");
    }

    llvm::IndirectBrInst *ibr =
        builder_.CreateIndirectBr(targetAddr, static_cast<unsigned>(armBlocks.size()));
    for (llvm::BasicBlock *bb : armBlocks) {
        ibr->addDestination(bb);
    }
    builder_.ClearInsertionPoint();
    return nullptr;
}

llvm::Value *CodeGen::emitDispatchAddr(const hir::DispatchAddrExpr &da) {
    for (auto it = dispatchTargets_.rbegin(); it != dispatchTargets_.rend(); ++it) {
        if (it->id == da.targetDispatch && da.armIndex < it->armBlocks.size()) {
            return llvm::BlockAddress::get(currentLlvmFn_, it->armBlocks[da.armIndex]);
        }
    }
    return llvm::ConstantPointerNull::get(llvm::PointerType::getUnqual(ctx_));
}

llvm::Value *CodeGen::emitAsm(const hir::AsmExpr &asmExpr, TypeId resultType) {
    std::vector<llvm::Value *> argVals;
    std::vector<llvm::Type *> argTypes;
    argVals.reserve(asmExpr.inputs.size());
    argTypes.reserve(asmExpr.inputs.size());

    for (const auto &inExpr : asmExpr.inputs) {
        llvm::Value *v = emitExpr(*inExpr);
        if (isTerminated() || !v) {
            return nullptr;
        }
        argVals.push_back(v);
        argTypes.push_back(v->getType());
    }

    llvm::Type *retTy = llvm::Type::getVoidTy(ctx_);
    if (asmExpr.outputTypes.size() > 1) {
        std::vector<llvm::Type *> outTys;
        outTys.reserve(asmExpr.outputTypes.size());
        for (TypeId ot : asmExpr.outputTypes) {
            outTys.push_back(toLlvmType(ot));
        }
        retTy = llvm::StructType::get(ctx_, outTys, /*isPacked=*/false);
    } else if (asmExpr.hasOutput) {
        retTy = toLlvmType(resultType);
    }

    llvm::FunctionType *fnTy = llvm::FunctionType::get(retTy, argTypes, false);
    const auto dialect =
        asmExpr.isIntelDialect ? llvm::InlineAsm::AD_Intel : llvm::InlineAsm::AD_ATT;

    llvm::InlineAsm *inlineAsm =
        llvm::InlineAsm::get(fnTy, asmExpr.asmTemplate, asmExpr.constraints, asmExpr.hasSideEffects,
                             asmExpr.isAlignStack, dialect);

    if (asmExpr.hasOutput && !types().isZeroSized(resultType)) {
        return builder_.CreateCall(inlineAsm, argVals, "asm.res");
    }
    builder_.CreateCall(inlineAsm, argVals);
    return nullptr;
}

llvm::Value *CodeGen::emitPtrOffset(const hir::PtrOffsetExpr &po) {
    llvm::Value *basePtr = emitExpr(*po.base);
    if (isTerminated() || !basePtr) {
        return nullptr;
    }
    llvm::Value *offVal = emitExpr(*po.offset);
    if (isTerminated() || !offVal) {
        return nullptr;
    }
    if (types().isZeroSized(po.pointeeType)) {
        return basePtr;
    }
    return builder_.CreateGEP(toLlvmType(po.pointeeType), basePtr, {offVal}, "ptr.off");
}

llvm::Value *CodeGen::emitIntrinsic(const hir::IntrinsicExpr &intr, TypeId resultType,
                                    Span intrSpan) {
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    switch (intr.kind) {
    case hir::IntrinsicKind::Trap: {
        llvm::Function *trapFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::trap);
        builder_.CreateCall(trapFn);
        builder_.CreateUnreachable();
        builder_.ClearInsertionPoint();
        return nullptr;
    }
    case hir::IntrinsicKind::SliceFromRaw:
    case hir::IntrinsicKind::StrFromRaw: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        llvm::Value *len = emitExpr(*intr.args[1]);
        if (isTerminated() || !len) return nullptr;
        if (options_.runtimeChecks) {
            llvm::Value *neg =
                builder_.CreateICmpSLT(len, llvm::ConstantInt::get(i64Ty, 0), "raw.len.neg");
            emitTrapIf(neg, "raw.slice.len");
        }
        llvm::Value *agg = llvm::PoisonValue::get(sliceStructTy_);
        agg = builder_.CreateInsertValue(agg, ptr, {0}, "raw.slice.ptr");
        agg = builder_.CreateInsertValue(agg, len, {1}, "raw.slice.len");
        return agg;
    }
    case hir::IntrinsicKind::PtrRead: {
        llvm::Value *src = emitExpr(*intr.args[0]);
        if (isTerminated() || !src || types().isZeroSized(resultType)) return nullptr;
        llvm::LoadInst *ld = builder_.CreateLoad(toLlvmType(resultType), src, "ptr.read");
        if (types().isPackedRecord(resultType)) {
            ld->setAlignment(llvm::Align(1));
        }
        return ld;
    }
    case hir::IntrinsicKind::PtrWrite: {
        llvm::Value *dst = emitExpr(*intr.args[0]);
        if (isTerminated() || !dst) return nullptr;
        if (!types().isZeroSized(intr.elemType) && isLargeAggregate(intr.elemType)) {
            const uint64_t tmpAlign = typeAlignment(intr.elemType);
            const uint64_t dstAlign =
                types().isPackedRecord(intr.elemType) ? 1ULL : tmpAlign;
            llvm::AllocaInst *tmp =
                createEntryAlloca(currentLlvmFn_, toLlvmType(intr.elemType), "ptrw.tmp");
            tmp->setAlignment(llvm::Align(tmpAlign));
            emitExprInto(*intr.args[1], tmp, tmpAlign);
            if (!isTerminated()) {
                emitCopyValue(dst, tmp, intr.elemType, dstAlign, tmpAlign);
            }
            return nullptr;
        }
        llvm::Value *val = emitExpr(*intr.args[1]);
        if (isTerminated()) return nullptr;
        if (!types().isZeroSized(intr.elemType) && val != nullptr) {
            llvm::StoreInst *st = builder_.CreateStore(val, dst);
            if (types().isPackedRecord(intr.elemType)) {
                st->setAlignment(llvm::Align(1));
            }
        }
        return nullptr;
    }
    case hir::IntrinsicKind::DropInPlace: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        if (llvm::Function *glue = getOrEmitDropGlue(intr.elemType)) {
            builder_.CreateCall(glue, {ptr});
        }
        return nullptr;
    }
    case hir::IntrinsicKind::Forget: {
        if (isLargeAggregate(intr.args[0]->type)) {
            if (const auto *lr = std::get_if<hir::LocalRef>(&intr.args[0]->node)) {
                if (lr->isMove && lr->local < localDropFlags_.size() &&
                    localDropFlags_[lr->local] != nullptr) {
                    builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_),
                                         localDropFlags_[lr->local]);
                }
            } else {
                const uint64_t al = typeAlignment(intr.args[0]->type);
                llvm::AllocaInst *tmp = createEntryAlloca(
                    currentLlvmFn_, toLlvmType(intr.args[0]->type), "forget.tmp");
                tmp->setAlignment(llvm::Align(al));
                emitExprInto(*intr.args[0], tmp, al);
            }
            return nullptr;
        }
        (void)emitExpr(*intr.args[0]);
        return nullptr;
    }
    case hir::IntrinsicKind::MemCopy:
    case hir::IntrinsicKind::MemMove: {
        llvm::Value *dst = emitExpr(*intr.args[0]);
        if (isTerminated() || !dst) return nullptr;
        llvm::Value *src = emitExpr(*intr.args[1]);
        if (isTerminated() || !src) return nullptr;
        llvm::Value *cnt = emitExpr(*intr.args[2]);
        if (isTerminated() || !cnt) return nullptr;
        if (options_.runtimeChecks) {
            llvm::Value *neg =
                builder_.CreateICmpSLT(cnt, llvm::ConstantInt::get(i64Ty, 0), "mem.cnt.neg");
            emitTrapIf(neg, "mem.count");
        }
        if (types().isZeroSized(intr.elemType)) {
            return nullptr;
        }
        llvm::Type *elemLlvmTy = toLlvmType(intr.elemType);
        const uint64_t elemSize = module_->getDataLayout().getTypeAllocSize(elemLlvmTy);
        const uint64_t elemAlign =
            types().isPackedRecord(intr.elemType)
                ? 1ULL
                : std::max<uint64_t>(1ULL, module_->getDataLayout().getABITypeAlign(elemLlvmTy).value());
        llvm::Value *bytes = emitBinaryOpValues(ast::BinaryOp::Mul, TypeRegistry::kI64, cnt,
                                                llvm::ConstantInt::get(i64Ty, elemSize));
        if (intr.kind == hir::IntrinsicKind::MemCopy) {
            builder_.CreateMemCpy(dst, llvm::MaybeAlign(elemAlign), src,
                                  llvm::MaybeAlign(elemAlign), bytes);
        } else {
            builder_.CreateMemMove(dst, llvm::MaybeAlign(elemAlign), src,
                                   llvm::MaybeAlign(elemAlign), bytes);
        }
        return nullptr;
    }
    case hir::IntrinsicKind::MemSet: {
        llvm::Value *dst = emitExpr(*intr.args[0]);
        if (isTerminated() || !dst) return nullptr;
        llvm::Value *byteVal = emitExpr(*intr.args[1]);
        if (isTerminated() || !byteVal) return nullptr;
        llvm::Value *cnt = emitExpr(*intr.args[2]);
        if (isTerminated() || !cnt) return nullptr;
        if (options_.runtimeChecks) {
            llvm::Value *neg =
                builder_.CreateICmpSLT(cnt, llvm::ConstantInt::get(i64Ty, 0), "memset.cnt.neg");
            emitTrapIf(neg, "memset.count");
        }
        builder_.CreateMemSet(dst, byteVal, cnt, llvm::MaybeAlign(1));
        return nullptr;
    }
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
    case hir::IntrinsicKind::MathPow: {
        llvm::SmallVector<llvm::Value *, 3> vals;
        for (const auto &a : intr.args) {
            llvm::Value *v = emitExpr(*a);
            if (isTerminated() || !v) return nullptr;
            vals.push_back(v);
        }
        llvm::Type *fpTy = toLlvmType(resultType);
        llvm::Intrinsic::ID id = llvm::Intrinsic::sqrt;
        switch (intr.kind) {
        case hir::IntrinsicKind::MathSqrt: id = llvm::Intrinsic::sqrt; break;
        case hir::IntrinsicKind::MathAbs: id = llvm::Intrinsic::fabs; break;
        case hir::IntrinsicKind::MathFloor: id = llvm::Intrinsic::floor; break;
        case hir::IntrinsicKind::MathCeil: id = llvm::Intrinsic::ceil; break;
        case hir::IntrinsicKind::MathRound: id = llvm::Intrinsic::round; break;
        case hir::IntrinsicKind::MathTrunc: id = llvm::Intrinsic::trunc; break;
        case hir::IntrinsicKind::MathFma: id = llvm::Intrinsic::fma; break;
        case hir::IntrinsicKind::MathMin: id = llvm::Intrinsic::minnum; break;
        case hir::IntrinsicKind::MathMax: id = llvm::Intrinsic::maxnum; break;
        case hir::IntrinsicKind::MathSin: id = llvm::Intrinsic::sin; break;
        case hir::IntrinsicKind::MathCos: id = llvm::Intrinsic::cos; break;
        case hir::IntrinsicKind::MathExp: id = llvm::Intrinsic::exp; break;
        case hir::IntrinsicKind::MathLog: id = llvm::Intrinsic::log; break;
        case hir::IntrinsicKind::MathLog10: id = llvm::Intrinsic::log10; break;
        case hir::IntrinsicKind::MathPow: id = llvm::Intrinsic::pow; break;
        default: break;
        }
        llvm::Function *mathFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), id, {fpTy});
        return builder_.CreateCall(mathFn, vals, "math.intr");
    }

    // -------------------------------------------------------------------------
    // Low-level opt-in hardware & systems intrinsics (--unsafe)
    // -------------------------------------------------------------------------
    case hir::IntrinsicKind::PtrReadUnaligned:
    case hir::IntrinsicKind::PtrReadVolatile:
    case hir::IntrinsicKind::PtrReadNonTemporal: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr || types().isZeroSized(intr.elemType)) return nullptr;
        llvm::Type *elemTy = toLlvmType(intr.elemType);
        const bool isVol = (intr.kind == hir::IntrinsicKind::PtrReadVolatile);
        llvm::LoadInst *ld = builder_.CreateLoad(elemTy, ptr, isVol, "ptr.rd");
        if (intr.kind == hir::IntrinsicKind::PtrReadUnaligned) {
            ld->setAlignment(llvm::Align(1));
        } else {
            ld->setAlignment(llvm::Align(typeAlignment(intr.elemType)));
        }
        if (intr.kind == hir::IntrinsicKind::PtrReadNonTemporal) {
            llvm::MDNode *ntMd = llvm::MDNode::get(
                ctx_, {llvm::ConstantAsMetadata::get(
                          llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), 1))});
            ld->setMetadata(llvm::LLVMContext::MD_nontemporal, ntMd);
        }
        return ld;
    }
    case hir::IntrinsicKind::PtrWriteUnaligned:
    case hir::IntrinsicKind::PtrWriteVolatile:
    case hir::IntrinsicKind::PtrWriteNonTemporal: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        if (types().isZeroSized(intr.elemType)) {
            (void)emitExpr(*intr.args[1]);
            return nullptr;
        }
        if (intr.kind == hir::IntrinsicKind::PtrWriteUnaligned && isLargeAggregate(intr.elemType)) {
            const uint64_t tmpAl = typeAlignment(intr.elemType);
            llvm::AllocaInst *tmp =
                createEntryAlloca(currentLlvmFn_, toLlvmType(intr.elemType), "unalign.wr");
            tmp->setAlignment(llvm::Align(tmpAl));
            emitExprInto(*intr.args[1], tmp, tmpAl);
            if (!isTerminated()) {
                emitCopyValue(ptr, tmp, intr.elemType, 1ULL, tmpAl);
            }
            return nullptr;
        }
        llvm::Value *val = emitExpr(*intr.args[1]);
        if (isTerminated() || !val) return nullptr;
        const bool isVol = (intr.kind == hir::IntrinsicKind::PtrWriteVolatile);
        llvm::StoreInst *st = builder_.CreateStore(val, ptr, isVol);
        if (intr.kind == hir::IntrinsicKind::PtrWriteUnaligned) {
            st->setAlignment(llvm::Align(1));
        } else {
            st->setAlignment(llvm::Align(typeAlignment(intr.elemType)));
        }
        if (intr.kind == hir::IntrinsicKind::PtrWriteNonTemporal) {
            llvm::MDNode *ntMd = llvm::MDNode::get(
                ctx_, {llvm::ConstantAsMetadata::get(
                          llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), 1))});
            st->setMetadata(llvm::LLVMContext::MD_nontemporal, ntMd);
        }
        return nullptr;
    }
    case hir::IntrinsicKind::MemZeroSecure: {
        llvm::Value *dst = emitExpr(*intr.args[0]);
        if (isTerminated() || !dst) return nullptr;
        llvm::Value *cnt = emitExpr(*intr.args[1]);
        if (isTerminated() || !cnt) return nullptr;
        if (options_.runtimeChecks) {
            llvm::Value *neg =
                builder_.CreateICmpSLT(cnt, llvm::ConstantInt::get(i64Ty, 0), "zsec.cnt.neg");
            emitTrapIf(neg, "mem_zero_secure.count");
        }
        llvm::Value *zeroByte = llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0);
        builder_.CreateMemSet(dst, zeroByte, cnt, llvm::MaybeAlign(1), /*isVolatile=*/true);
        llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
        llvm::FunctionType *ft =
            llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), {ptrTy}, false);
        llvm::InlineAsm *barrier =
            llvm::InlineAsm::get(ft, "", "r,~{memory}", /*hasSideEffects=*/true);
        builder_.CreateCall(barrier, {dst});
        return nullptr;
    }
    case hir::IntrinsicKind::PrefetchRead:
    case hir::IntrinsicKind::PrefetchWrite: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        llvm::Type *i32Ty = llvm::Type::getInt32Ty(ctx_);
        llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
        llvm::Function *pfFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::prefetch,
                                                    {ptrTy});
        const int64_t loc = intr.intImmediates.empty() ? 3 : intr.intImmediates[0];
        llvm::Value *rw =
            llvm::ConstantInt::get(i32Ty, intr.kind == hir::IntrinsicKind::PrefetchWrite ? 1 : 0);
        llvm::Value *locality = llvm::ConstantInt::get(i32Ty, static_cast<uint64_t>(loc));
        llvm::Value *cacheType = llvm::ConstantInt::get(i32Ty, 1); // data cache
        builder_.CreateCall(pfFn, {ptr, rw, locality, cacheType});
        return nullptr;
    }
    case hir::IntrinsicKind::Assume: {
        llvm::Value *cond = emitExpr(*intr.args[0]);
        if (isTerminated() || !cond) return nullptr;
        llvm::Function *assumeFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::assume);
        builder_.CreateCall(assumeFn, {cond});
        return nullptr;
    }
    case hir::IntrinsicKind::AssumeAligned: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        const uint64_t al =
            intr.intImmediates.empty() ? 1ULL : static_cast<uint64_t>(intr.intImmediates[0]);
        llvm::Function *assumeFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::assume);
        llvm::Value *bundleArgs[2] = {ptr, llvm::ConstantInt::get(i64Ty, al)};
        llvm::OperandBundleDef alignBundle("align", bundleArgs);
        builder_.CreateCall(assumeFn, {llvm::ConstantInt::getTrue(ctx_)}, {alignBundle});
        return ptr;
    }
    case hir::IntrinsicKind::AssumeRange: {
        llvm::Value *val = emitExpr(*intr.args[0]);
        if (isTerminated() || !val) return nullptr;
        const int64_t lo = intr.intImmediates.size() > 0 ? intr.intImmediates[0] : 0;
        const int64_t hi = intr.intImmediates.size() > 1 ? intr.intImmediates[1] : 0;
        const bool isSigned = types().isSignedInt(intr.elemType);
        llvm::Value *loC = llvm::ConstantInt::get(val->getType(), static_cast<uint64_t>(lo), isSigned);
        llvm::Value *hiC = llvm::ConstantInt::get(val->getType(), static_cast<uint64_t>(hi), isSigned);
        llvm::Value *ge = isSigned ? builder_.CreateICmpSGE(val, loC, "rng.ge")
                                   : builder_.CreateICmpUGE(val, loC, "rng.ge");
        llvm::Value *le = isSigned ? builder_.CreateICmpSLE(val, hiC, "rng.le")
                                   : builder_.CreateICmpULE(val, hiC, "rng.le");
        llvm::Value *inRng = builder_.CreateAnd(ge, le, "rng.ok");
        llvm::Function *assumeFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::assume);
        builder_.CreateCall(assumeFn, {inRng});
        return nullptr;
    }
    case hir::IntrinsicKind::UnreachableUnchecked: {
        builder_.CreateUnreachable();
        builder_.ClearInsertionPoint();
        return nullptr;
    }
    case hir::IntrinsicKind::ExpectLikely:
    case hir::IntrinsicKind::ExpectUnlikely: {
        llvm::Value *cond = emitExpr(*intr.args[0]);
        if (isTerminated() || !cond) return nullptr;
        llvm::Type *i1Ty = llvm::Type::getInt1Ty(ctx_);
        llvm::Function *expFn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::expect, {i1Ty});
        llvm::Value *expectedVal =
            (intr.kind == hir::IntrinsicKind::ExpectLikely) ? llvm::ConstantInt::getTrue(ctx_)
                                                            : llvm::ConstantInt::getFalse(ctx_);
        return builder_.CreateCall(expFn, {cond, expectedVal}, "expect");
    }
    case hir::IntrinsicKind::CpuPause: {
        const llvm::Triple triple(module_->getTargetTriple());
        const char *asmStr = "";
        if (triple.isX86()) {
            asmStr = "pause";
        } else if (triple.isAArch64() || triple.isARM()) {
            asmStr = "yield";
        }
        llvm::FunctionType *ft = llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), false);
        llvm::InlineAsm *ia = llvm::InlineAsm::get(ft, asmStr, "", /*hasSideEffects=*/true);
        builder_.CreateCall(ia);
        return nullptr;
    }
    case hir::IntrinsicKind::CompilerFence: {
        llvm::FunctionType *ft = llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), false);
        llvm::InlineAsm *ia =
            llvm::InlineAsm::get(ft, "", "~{memory}", /*hasSideEffects=*/true);
        builder_.CreateCall(ia);
        return nullptr;
    }
    case hir::IntrinsicKind::MemoryFence: {
        builder_.CreateFence(llvm::AtomicOrdering::SequentiallyConsistent);
        return nullptr;
    }
    case hir::IntrinsicKind::BlackBox: {
        if (types().isZeroSized(resultType)) {
            (void)emitExpr(*intr.args[0]);
            return nullptr;
        }
        llvm::Type *valTy = toLlvmType(resultType);
        const uint64_t al = typeAlignment(resultType);
        llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, valTy, "bb.slot");
        slot->setAlignment(llvm::Align(al));
        emitExprInto(*intr.args[0], slot, al);
        if (isTerminated()) return nullptr;
        llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
        llvm::FunctionType *ft =
            llvm::FunctionType::get(llvm::Type::getVoidTy(ctx_), {ptrTy}, false);
        llvm::InlineAsm *ia =
            llvm::InlineAsm::get(ft, "", "r,~{memory}", /*hasSideEffects=*/true);
        builder_.CreateCall(ia, {slot});
        llvm::LoadInst *ld = builder_.CreateLoad(valTy, slot, "bb.val");
        ld->setAlignment(llvm::Align(al));
        return ld;
    }
    case hir::IntrinsicKind::SelectBranchless: {
        llvm::Value *cond = emitExpr(*intr.args[0]);
        if (isTerminated() || !cond) return nullptr;
        llvm::Value *tVal = emitExpr(*intr.args[1]);
        if (isTerminated() || !tVal) return nullptr;
        llvm::Value *fVal = emitExpr(*intr.args[2]);
        if (isTerminated() || !fVal) return nullptr;
        llvm::Value *sel = builder_.CreateSelect(cond, tVal, fVal, "sel.bl");
        if (auto *inst = llvm::dyn_cast<llvm::Instruction>(sel)) {
            inst->setMetadata(llvm::LLVMContext::MD_unpredictable, llvm::MDNode::get(ctx_, {}));
        }
        return sel;
    }
    case hir::IntrinsicKind::CtSelect: {
        llvm::Value *cond = emitExpr(*intr.args[0]);
        if (isTerminated() || !cond) return nullptr;
        llvm::Value *tVal = emitExpr(*intr.args[1]);
        if (isTerminated() || !tVal) return nullptr;
        llvm::Value *fVal = emitExpr(*intr.args[2]);
        if (isTerminated() || !fVal) return nullptr;

        // Data-oblivious constant-time select: mask = 0 - zext(cond), passed through opaque
        // single-register inline asm identity so LLVM cannot rewrite it into a branch or cmov.
        llvm::Value *cond64 = builder_.CreateZExt(cond, i64Ty, "ct.c64");
        llvm::Value *mask64 =
            builder_.CreateSub(llvm::ConstantInt::get(i64Ty, 0), cond64, "ct.mask64");
        llvm::FunctionType *idFt = llvm::FunctionType::get(i64Ty, {i64Ty}, false);
        llvm::InlineAsm *opaque =
            llvm::InlineAsm::get(idFt, "", "=r,0", /*hasSideEffects=*/true);
        llvm::Value *opaqueMask64 = builder_.CreateCall(opaque, {mask64}, "ct.omask64");

        if (types().isPointer(resultType)) {
            llvm::Value *ti = builder_.CreatePtrToInt(tVal, i64Ty, "ct.ti");
            llvm::Value *fi = builder_.CreatePtrToInt(fVal, i64Ty, "ct.fi");
            llvm::Value *invMask = builder_.CreateNot(opaqueMask64, "ct.inv");
            llvm::Value *resI = builder_.CreateOr(builder_.CreateAnd(ti, opaqueMask64),
                                                  builder_.CreateAnd(fi, invMask), "ct.resi");
            return builder_.CreateIntToPtr(resI, tVal->getType(), "ct.res");
        }
        llvm::Type *intTy = tVal->getType();
        llvm::Value *mask =
            (intTy == i64Ty) ? opaqueMask64 : builder_.CreateTrunc(opaqueMask64, intTy, "ct.mask");
        llvm::Value *invMask = builder_.CreateNot(mask, "ct.inv");
        return builder_.CreateOr(builder_.CreateAnd(tVal, mask), builder_.CreateAnd(fVal, invMask),
                                 "ct.res");
    }
    case hir::IntrinsicKind::BitClz:
    case hir::IntrinsicKind::BitCtz:
    case hir::IntrinsicKind::BitPopcnt:
    case hir::IntrinsicKind::BitBswap:
    case hir::IntrinsicKind::BitReverse: {
        llvm::Value *v = emitExpr(*intr.args[0]);
        if (isTerminated() || !v) return nullptr;
        llvm::Type *vTy = v->getType();
        if (intr.kind == hir::IntrinsicKind::BitClz || intr.kind == hir::IntrinsicKind::BitCtz) {
            const llvm::Intrinsic::ID id = (intr.kind == hir::IntrinsicKind::BitClz)
                                               ? llvm::Intrinsic::ctlz
                                               : llvm::Intrinsic::cttz;
            llvm::Function *fn = llvm::Intrinsic::getOrInsertDeclaration(module_.get(), id, {vTy});
            return builder_.CreateCall(fn, {v, llvm::ConstantInt::getFalse(ctx_)}, "bit.cnt");
        }
        const llvm::Intrinsic::ID id = (intr.kind == hir::IntrinsicKind::BitPopcnt)
                                           ? llvm::Intrinsic::ctpop
                                           : (intr.kind == hir::IntrinsicKind::BitBswap)
                                                 ? llvm::Intrinsic::bswap
                                                 : llvm::Intrinsic::bitreverse;
        llvm::Function *fn = llvm::Intrinsic::getOrInsertDeclaration(module_.get(), id, {vTy});
        return builder_.CreateCall(fn, {v}, "bit.op");
    }
    case hir::IntrinsicKind::BitRotl:
    case hir::IntrinsicKind::BitRotr: {
        llvm::Value *v = emitExpr(*intr.args[0]);
        if (isTerminated() || !v) return nullptr;
        llvm::Value *amt = emitExpr(*intr.args[1]);
        if (isTerminated() || !amt) return nullptr;
        llvm::Type *vTy = v->getType();
        if (auto *fvTy = llvm::dyn_cast<llvm::FixedVectorType>(vTy)) {
            llvm::Type *elTy = fvTy->getElementType();
            if (amt->getType() != vTy) {
                if (!amt->getType()->isVectorTy()) {
                    if (amt->getType() != elTy) {
                        const unsigned srcBits = amt->getType()->getIntegerBitWidth();
                        const unsigned dstBits = elTy->getIntegerBitWidth();
                        amt = (srcBits < dstBits) ? builder_.CreateZExt(amt, elTy, "rot.amt")
                                                  : builder_.CreateTrunc(amt, elTy, "rot.amt");
                    }
                    amt = builder_.CreateVectorSplat(fvTy->getNumElements(), amt, "rot.splat");
                }
            }
        } else if (amt->getType() != vTy) {
            const unsigned srcBits = amt->getType()->getIntegerBitWidth();
            const unsigned dstBits = vTy->getIntegerBitWidth();
            if (srcBits < dstBits) {
                amt = builder_.CreateZExt(amt, vTy, "rot.amt");
            } else {
                amt = builder_.CreateTrunc(amt, vTy, "rot.amt");
            }
        }
        const llvm::Intrinsic::ID id = (intr.kind == hir::IntrinsicKind::BitRotl)
                                           ? llvm::Intrinsic::fshl
                                           : llvm::Intrinsic::fshr;
        llvm::Function *fn = llvm::Intrinsic::getOrInsertDeclaration(module_.get(), id, {vTy});
        return builder_.CreateCall(fn, {v, v, amt}, "bit.rot");
    }
    case hir::IntrinsicKind::BitPdep:
    case hir::IntrinsicKind::BitPext: {
        llvm::Value *src = emitExpr(*intr.args[0]);
        if (isTerminated() || !src) return nullptr;
        llvm::Value *maskInit = emitExpr(*intr.args[1]);
        if (isTerminated() || !maskInit) return nullptr;
        llvm::Type *intTy = src->getType();
        llvm::Value *zero = llvm::ConstantInt::get(intTy, 0);
        llvm::Value *one = llvm::ConstantInt::get(intTy, 1);

        llvm::BasicBlock *entryBB = builder_.GetInsertBlock();
        llvm::BasicBlock *loopBB = llvm::BasicBlock::Create(ctx_, "bit.pm.loop", currentLlvmFn_);
        llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "bit.pm.done", currentLlvmFn_);

        llvm::Value *nonZeroInit = builder_.CreateICmpNE(maskInit, zero, "pm.nz");
        builder_.CreateCondBr(nonZeroInit, loopBB, doneBB);

        builder_.SetInsertPoint(loopBB);
        llvm::PHINode *mPhi = builder_.CreatePHI(intTy, 2, "pm.m");
        llvm::PHINode *resPhi = builder_.CreatePHI(intTy, 2, "pm.res");
        llvm::PHINode *auxPhi = builder_.CreatePHI(intTy, 2, "pm.aux");
        mPhi->addIncoming(maskInit, entryBB);
        resPhi->addIncoming(zero, entryBB);
        auxPhi->addIncoming(intr.kind == hir::IntrinsicKind::BitPdep ? zero : one, entryBB);

        llvm::Value *negM = builder_.CreateSub(zero, mPhi, "pm.negm");
        llvm::Value *lsb = builder_.CreateAnd(mPhi, negM, "pm.lsb");
        llvm::Value *nextRes = nullptr;
        llvm::Value *nextAux = nullptr;
        if (intr.kind == hir::IntrinsicKind::BitPdep) {
            llvm::Value *shifted = builder_.CreateLShr(src, auxPhi, "pdep.sh");
            llvm::Value *bit = builder_.CreateAnd(shifted, one, "pdep.bit");
            llvm::Value *bmask = builder_.CreateSub(zero, bit, "pdep.bmask");
            nextRes = builder_.CreateOr(resPhi, builder_.CreateAnd(bmask, lsb), "pdep.nres");
            nextAux = builder_.CreateAdd(auxPhi, one, "pdep.nk");
        } else {
            llvm::Value *hasBit = builder_.CreateICmpNE(builder_.CreateAnd(src, lsb), zero, "pext.hb");
            llvm::Value *bmask = builder_.CreateSub(zero, builder_.CreateZExt(hasBit, intTy), "pext.bmask");
            nextRes = builder_.CreateOr(resPhi, builder_.CreateAnd(bmask, auxPhi), "pext.nres");
            nextAux = builder_.CreateShl(auxPhi, one, "pext.ndst");
        }
        llvm::Value *nextM = builder_.CreateAnd(mPhi, builder_.CreateSub(mPhi, one), "pm.nm");
        mPhi->addIncoming(nextM, loopBB);
        resPhi->addIncoming(nextRes, loopBB);
        auxPhi->addIncoming(nextAux, loopBB);
        llvm::Value *more = builder_.CreateICmpNE(nextM, zero, "pm.more");
        builder_.CreateCondBr(more, loopBB, doneBB);

        builder_.SetInsertPoint(doneBB);
        llvm::PHINode *outPhi = builder_.CreatePHI(intTy, 2, "pm.out");
        outPhi->addIncoming(zero, entryBB);
        outPhi->addIncoming(nextRes, loopBB);
        return outPhi;
    }
    case hir::IntrinsicKind::BitCast: {
        if (types().isZeroSized(resultType)) {
            (void)emitExpr(*intr.args[0]);
            return nullptr;
        }
        const TypeId srcTy = intr.args[0]->type;
        llvm::Type *srcLlvmTy = toLlvmType(srcTy);
        llvm::Type *dstLlvmTy = toLlvmType(resultType);
        if ((srcLlvmTy->isIntegerTy() || srcLlvmTy->isFloatingPointTy() || srcLlvmTy->isVectorTy()) &&
            (dstLlvmTy->isIntegerTy() || dstLlvmTy->isFloatingPointTy() || dstLlvmTy->isVectorTy())) {
            llvm::Value *v = emitExpr(*intr.args[0]);
            if (isTerminated() || !v) return nullptr;
            if (srcLlvmTy == dstLlvmTy) return v;
            return builder_.CreateBitCast(v, dstLlvmTy, "bcast");
        }
        const uint64_t al = std::max(typeAlignment(srcTy), typeAlignment(resultType));
        llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, srcLlvmTy, "bcast.slot");
        slot->setAlignment(llvm::Align(al));
        emitExprInto(*intr.args[0], slot, al);
        if (isTerminated()) return nullptr;
        llvm::LoadInst *ld = builder_.CreateLoad(dstLlvmTy, slot, "bcast.val");
        ld->setAlignment(llvm::Align(al));
        return ld;
    }

    // 4. Native SIMD vector operations
    case hir::IntrinsicKind::SimdSplat: {
        llvm::Value *scalar = emitExpr(*intr.args[0]);
        if (isTerminated() || !scalar) return nullptr;
        const auto &vi = types().get(resultType).vecInfo;
        return builder_.CreateVectorSplat(vi.lanes, scalar, "simd.splat");
    }
    case hir::IntrinsicKind::SimdFromArray: {
        const auto &vi = types().get(resultType).vecInfo;
        llvm::Type *arrLlvmTy = toLlvmType(intr.args[0]->type);
        llvm::Type *vecLlvmTy = toLlvmType(resultType);
        const uint64_t arrAl = typeAlignment(intr.args[0]->type);
        const uint64_t vecAl = typeAlignment(resultType);
        llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, arrLlvmTy, "a2v.slot");
        slot->setAlignment(llvm::Align(std::max(arrAl, vecAl)));
        emitExprInto(*intr.args[0], slot, arrAl);
        if (isTerminated()) return nullptr;
        if (types().isBool(vi.element)) {
            llvm::Value *vec = llvm::PoisonValue::get(vecLlvmTy);
            llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
            for (uint32_t i = 0; i < vi.lanes; ++i) {
                llvm::Value *ep = builder_.CreateInBoundsGEP(
                    arrLlvmTy, slot, {zero, llvm::ConstantInt::get(i64Ty, i)});
                llvm::Value *el = builder_.CreateLoad(llvm::Type::getInt1Ty(ctx_), ep, "a2v.el");
                vec = builder_.CreateInsertElement(vec, el, i, "a2v.ins");
            }
            return vec;
        }
        llvm::LoadInst *ld = builder_.CreateLoad(vecLlvmTy, slot, "a2v.vec");
        ld->setAlignment(llvm::Align(std::max(arrAl, vecAl)));
        return ld;
    }
    case hir::IntrinsicKind::SimdToArray: {
        llvm::Value *v = emitExpr(*intr.args[0]);
        if (isTerminated() || !v) return nullptr;
        const auto &vi = types().get(intr.elemType).vecInfo;
        llvm::Type *arrLlvmTy = toLlvmType(resultType);
        const uint64_t arrAl = typeAlignment(resultType);
        const uint64_t vecAl = typeAlignment(intr.elemType);
        llvm::AllocaInst *slot = createEntryAlloca(currentLlvmFn_, arrLlvmTy, "v2a.slot");
        slot->setAlignment(llvm::Align(std::max(arrAl, vecAl)));
        if (types().isBool(vi.element)) {
            llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
            for (uint32_t i = 0; i < vi.lanes; ++i) {
                llvm::Value *el = builder_.CreateExtractElement(v, i, "v2a.el");
                llvm::Value *ep = builder_.CreateInBoundsGEP(
                    arrLlvmTy, slot, {zero, llvm::ConstantInt::get(i64Ty, i)});
                builder_.CreateStore(el, ep);
            }
        } else {
            llvm::StoreInst *st = builder_.CreateStore(v, slot);
            st->setAlignment(llvm::Align(std::max(arrAl, vecAl)));
        }
        llvm::LoadInst *ld = builder_.CreateLoad(arrLlvmTy, slot, "v2a.arr");
        ld->setAlignment(llvm::Align(arrAl));
        return ld;
    }
    case hir::IntrinsicKind::SimdLoad:
    case hir::IntrinsicKind::SimdLoadUnaligned: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        const auto &vi = types().get(resultType).vecInfo;
        llvm::Type *vecLlvmTy = toLlvmType(resultType);
        if (types().isBool(vi.element)) {
            llvm::Type *i1Ty = llvm::Type::getInt1Ty(ctx_);
            llvm::Value *vec = llvm::PoisonValue::get(vecLlvmTy);
            for (uint32_t i = 0; i < vi.lanes; ++i) {
                llvm::Value *ep =
                    builder_.CreateConstInBoundsGEP1_64(i1Ty, ptr, i, "vld.b.ep");
                llvm::Value *el = builder_.CreateLoad(i1Ty, ep, "vld.b.el");
                vec = builder_.CreateInsertElement(vec, el, i, "vld.b.ins");
            }
            return vec;
        }
        llvm::LoadInst *ld = builder_.CreateLoad(vecLlvmTy, ptr, "simd.ld");
        if (intr.kind == hir::IntrinsicKind::SimdLoadUnaligned) {
            ld->setAlignment(llvm::Align(1));
        } else {
            ld->setAlignment(llvm::Align(typeAlignment(resultType)));
        }
        return ld;
    }
    case hir::IntrinsicKind::SimdStore:
    case hir::IntrinsicKind::SimdStoreUnaligned:
    case hir::IntrinsicKind::SimdStoreNonTemporal: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        llvm::Value *v = emitExpr(*intr.args[1]);
        if (isTerminated() || !v) return nullptr;
        const auto &vi = types().get(intr.elemType).vecInfo;
        if (types().isBool(vi.element)) {
            llvm::Type *i1Ty = llvm::Type::getInt1Ty(ctx_);
            for (uint32_t i = 0; i < vi.lanes; ++i) {
                llvm::Value *el = builder_.CreateExtractElement(v, i, "vst.b.el");
                llvm::Value *ep =
                    builder_.CreateConstInBoundsGEP1_64(i1Ty, ptr, i, "vst.b.ep");
                builder_.CreateStore(el, ep);
            }
            return nullptr;
        }
        llvm::StoreInst *st = builder_.CreateStore(v, ptr);
        if (intr.kind == hir::IntrinsicKind::SimdStoreUnaligned) {
            st->setAlignment(llvm::Align(1));
        } else {
            st->setAlignment(llvm::Align(typeAlignment(intr.elemType)));
        }
        if (intr.kind == hir::IntrinsicKind::SimdStoreNonTemporal) {
            llvm::MDNode *ntMd = llvm::MDNode::get(
                ctx_, {llvm::ConstantAsMetadata::get(
                          llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), 1))});
            st->setMetadata(llvm::LLVMContext::MD_nontemporal, ntMd);
        }
        return nullptr;
    }
    case hir::IntrinsicKind::SimdEq:
    case hir::IntrinsicKind::SimdNe:
    case hir::IntrinsicKind::SimdLt:
    case hir::IntrinsicKind::SimdLe:
    case hir::IntrinsicKind::SimdGt:
    case hir::IntrinsicKind::SimdGe: {
        llvm::Value *a = emitExpr(*intr.args[0]);
        if (isTerminated() || !a) return nullptr;
        llvm::Value *b = emitExpr(*intr.args[1]);
        if (isTerminated() || !b) return nullptr;
        const TypeId el = types().get(intr.elemType).vecInfo.element;
        if (types().isConcreteFloat(el)) {
            switch (intr.kind) {
            case hir::IntrinsicKind::SimdEq: return builder_.CreateFCmpOEQ(a, b, "vfeq");
            case hir::IntrinsicKind::SimdNe: return builder_.CreateFCmpUNE(a, b, "vfne");
            case hir::IntrinsicKind::SimdLt: return builder_.CreateFCmpOLT(a, b, "vflt");
            case hir::IntrinsicKind::SimdLe: return builder_.CreateFCmpOLE(a, b, "vfle");
            case hir::IntrinsicKind::SimdGt: return builder_.CreateFCmpOGT(a, b, "vfgt");
            case hir::IntrinsicKind::SimdGe: return builder_.CreateFCmpOGE(a, b, "vfge");
            default: return nullptr;
            }
        }
        const bool isSigned = types().isSignedInt(el);
        switch (intr.kind) {
        case hir::IntrinsicKind::SimdEq: return builder_.CreateICmpEQ(a, b, "vieq");
        case hir::IntrinsicKind::SimdNe: return builder_.CreateICmpNE(a, b, "vine");
        case hir::IntrinsicKind::SimdLt:
            return isSigned ? builder_.CreateICmpSLT(a, b, "vislt")
                            : builder_.CreateICmpULT(a, b, "viult");
        case hir::IntrinsicKind::SimdLe:
            return isSigned ? builder_.CreateICmpSLE(a, b, "visle")
                            : builder_.CreateICmpULE(a, b, "viule");
        case hir::IntrinsicKind::SimdGt:
            return isSigned ? builder_.CreateICmpSGT(a, b, "visgt")
                            : builder_.CreateICmpUGT(a, b, "viugt");
        case hir::IntrinsicKind::SimdGe:
            return isSigned ? builder_.CreateICmpSGE(a, b, "visge")
                            : builder_.CreateICmpUGE(a, b, "viuge");
        default: return nullptr;
        }
    }
    case hir::IntrinsicKind::SimdSelect: {
        llvm::Value *m = emitExpr(*intr.args[0]);
        if (isTerminated() || !m) return nullptr;
        llvm::Value *a = emitExpr(*intr.args[1]);
        if (isTerminated() || !a) return nullptr;
        llvm::Value *b = emitExpr(*intr.args[2]);
        if (isTerminated() || !b) return nullptr;
        return builder_.CreateSelect(m, a, b, "simd.sel");
    }
    case hir::IntrinsicKind::SimdBitmask: {
        llvm::Value *m = emitExpr(*intr.args[0]);
        if (isTerminated() || !m) return nullptr;
        const uint32_t lanes = types().get(intr.elemType).vecInfo.lanes;
        llvm::Value *bits =
            builder_.CreateBitCast(m, llvm::Type::getIntNTy(ctx_, lanes), "simd.bm");
        if (lanes == 64) return bits;
        return builder_.CreateZExt(bits, i64Ty, "simd.bm64");
    }
    case hir::IntrinsicKind::SimdAny: {
        llvm::Value *m = emitExpr(*intr.args[0]);
        if (isTerminated() || !m) return nullptr;
        return builder_.CreateOrReduce(m);
    }
    case hir::IntrinsicKind::SimdAll: {
        llvm::Value *m = emitExpr(*intr.args[0]);
        if (isTerminated() || !m) return nullptr;
        return builder_.CreateAndReduce(m);
    }
    case hir::IntrinsicKind::SimdFma: {
        llvm::Value *a = emitExpr(*intr.args[0]);
        if (isTerminated() || !a) return nullptr;
        llvm::Value *b = emitExpr(*intr.args[1]);
        if (isTerminated() || !b) return nullptr;
        llvm::Value *c = emitExpr(*intr.args[2]);
        if (isTerminated() || !c) return nullptr;
        llvm::Function *fn = llvm::Intrinsic::getOrInsertDeclaration(
            module_.get(), llvm::Intrinsic::fma, {a->getType()});
        return builder_.CreateCall(fn, {a, b, c}, "simd.fma");
    }
    case hir::IntrinsicKind::SimdSqrt:
    case hir::IntrinsicKind::SimdFloor:
    case hir::IntrinsicKind::SimdCeil:
    case hir::IntrinsicKind::SimdAbs: {
        llvm::Value *v = emitExpr(*intr.args[0]);
        if (isTerminated() || !v) return nullptr;
        const TypeId el = types().get(intr.elemType).vecInfo.element;
        if (intr.kind == hir::IntrinsicKind::SimdAbs && types().isSignedInt(el)) {
            llvm::Function *fn = llvm::Intrinsic::getOrInsertDeclaration(
                module_.get(), llvm::Intrinsic::abs, {v->getType()});
            return builder_.CreateCall(fn, {v, llvm::ConstantInt::getFalse(ctx_)}, "simd.iabs");
        }
        const llvm::Intrinsic::ID id = (intr.kind == hir::IntrinsicKind::SimdSqrt) ? llvm::Intrinsic::sqrt
                                       : (intr.kind == hir::IntrinsicKind::SimdFloor) ? llvm::Intrinsic::floor
                                       : (intr.kind == hir::IntrinsicKind::SimdCeil)  ? llvm::Intrinsic::ceil
                                                                                      : llvm::Intrinsic::fabs;
        llvm::Function *fn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), id, {v->getType()});
        return builder_.CreateCall(fn, {v}, "simd.un");
    }
    case hir::IntrinsicKind::SimdMin:
    case hir::IntrinsicKind::SimdMax:
    case hir::IntrinsicKind::SimdAddSat:
    case hir::IntrinsicKind::SimdSubSat: {
        llvm::Value *a = emitExpr(*intr.args[0]);
        if (isTerminated() || !a) return nullptr;
        llvm::Value *b = emitExpr(*intr.args[1]);
        if (isTerminated() || !b) return nullptr;
        const TypeId el = types().get(intr.elemType).vecInfo.element;
        llvm::Intrinsic::ID id = llvm::Intrinsic::minnum;
        if (intr.kind == hir::IntrinsicKind::SimdMin) {
            id = types().isConcreteFloat(el) ? llvm::Intrinsic::minnum
                 : types().isSignedInt(el)   ? llvm::Intrinsic::smin
                                             : llvm::Intrinsic::umin;
        } else if (intr.kind == hir::IntrinsicKind::SimdMax) {
            id = types().isConcreteFloat(el) ? llvm::Intrinsic::maxnum
                 : types().isSignedInt(el)   ? llvm::Intrinsic::smax
                                             : llvm::Intrinsic::umax;
        } else if (intr.kind == hir::IntrinsicKind::SimdAddSat) {
            id = types().isSignedInt(el) ? llvm::Intrinsic::sadd_sat : llvm::Intrinsic::uadd_sat;
        } else {
            id = types().isSignedInt(el) ? llvm::Intrinsic::ssub_sat : llvm::Intrinsic::usub_sat;
        }
        llvm::Function *fn =
            llvm::Intrinsic::getOrInsertDeclaration(module_.get(), id, {a->getType()});
        return builder_.CreateCall(fn, {a, b}, "simd.bin");
    }
    case hir::IntrinsicKind::SimdReduceAdd:
    case hir::IntrinsicKind::SimdReduceMul:
    case hir::IntrinsicKind::SimdReduceMin:
    case hir::IntrinsicKind::SimdReduceMax:
    case hir::IntrinsicKind::SimdReduceAnd:
    case hir::IntrinsicKind::SimdReduceOr:
    case hir::IntrinsicKind::SimdReduceXor: {
        llvm::Value *v = emitExpr(*intr.args[0]);
        if (isTerminated() || !v) return nullptr;
        const TypeId el = types().get(intr.elemType).vecInfo.element;
        llvm::Type *elTy = toLlvmType(el);
        switch (intr.kind) {
        case hir::IntrinsicKind::SimdReduceAdd:
            if (types().isConcreteFloat(el)) {
                return builder_.CreateFAddReduce(llvm::ConstantFP::get(elTy, 0.0), v);
            }
            return builder_.CreateAddReduce(v);
        case hir::IntrinsicKind::SimdReduceMul:
            if (types().isConcreteFloat(el)) {
                return builder_.CreateFMulReduce(llvm::ConstantFP::get(elTy, 1.0), v);
            }
            return builder_.CreateMulReduce(v);
        case hir::IntrinsicKind::SimdReduceMin:
            if (types().isConcreteFloat(el)) {
                return builder_.CreateFPMinReduce(v);
            }
            return builder_.CreateIntMinReduce(v, types().isSignedInt(el));
        case hir::IntrinsicKind::SimdReduceMax:
            if (types().isConcreteFloat(el)) {
                return builder_.CreateFPMaxReduce(v);
            }
            return builder_.CreateIntMaxReduce(v, types().isSignedInt(el));
        case hir::IntrinsicKind::SimdReduceAnd:
            return builder_.CreateAndReduce(v);
        case hir::IntrinsicKind::SimdReduceOr:
            return builder_.CreateOrReduce(v);
        case hir::IntrinsicKind::SimdReduceXor:
            return builder_.CreateXorReduce(v);
        default:
            return nullptr;
        }
    }
    case hir::IntrinsicKind::SimdShuffle: {
        llvm::Value *a = emitExpr(*intr.args[0]);
        if (isTerminated() || !a) return nullptr;
        llvm::Value *b = emitExpr(*intr.args[1]);
        if (isTerminated() || !b) return nullptr;
        llvm::SmallVector<int, 64> mask;
        mask.reserve(intr.intImmediates.size());
        for (int64_t idx : intr.intImmediates) {
            mask.push_back(idx < 0 ? llvm::PoisonMaskElem : static_cast<int>(idx));
        }
        return builder_.CreateShuffleVector(a, b, mask, "simd.shuf");
    }
    case hir::IntrinsicKind::SimdBitcast: {
        llvm::Value *v = emitExpr(*intr.args[0]);
        if (isTerminated() || !v) return nullptr;
        return builder_.CreateBitCast(v, toLlvmType(resultType), "simd.bcast");
    }
    case hir::IntrinsicKind::SimdGather: {
        llvm::Value *basePtr = emitExpr(*intr.args[0]);
        if (isTerminated() || !basePtr) return nullptr;
        llvm::Value *idxVec = emitExpr(*intr.args[1]);
        if (isTerminated() || !idxVec) return nullptr;
        llvm::Value *maskVec = emitExpr(*intr.args[2]);
        if (isTerminated() || !maskVec) return nullptr;
        llvm::Value *passthru = emitExpr(*intr.args[3]);
        if (isTerminated() || !passthru) return nullptr;
        const auto &vi = types().get(resultType).vecInfo;
        llvm::Type *elemLlvmTy = toLlvmType(vi.element);
        llvm::Type *vecLlvmTy = toLlvmType(resultType);
        llvm::Value *ptrVec = builder_.CreateGEP(elemLlvmTy, basePtr, {idxVec}, "gather.ptrs");
        const uint64_t elAl = typeAlignment(vi.element);
        return builder_.CreateMaskedGather(vecLlvmTy, ptrVec, llvm::Align(elAl), maskVec, passthru,
                                           "simd.gather");
    }
    case hir::IntrinsicKind::SimdScatter: {
        llvm::Value *basePtr = emitExpr(*intr.args[0]);
        if (isTerminated() || !basePtr) return nullptr;
        llvm::Value *idxVec = emitExpr(*intr.args[1]);
        if (isTerminated() || !idxVec) return nullptr;
        llvm::Value *maskVec = emitExpr(*intr.args[2]);
        if (isTerminated() || !maskVec) return nullptr;
        llvm::Value *valVec = emitExpr(*intr.args[3]);
        if (isTerminated() || !valVec) return nullptr;
        const auto &vi = types().get(intr.elemType).vecInfo;
        llvm::Type *elemLlvmTy = toLlvmType(vi.element);
        llvm::Value *ptrVec = builder_.CreateGEP(elemLlvmTy, basePtr, {idxVec}, "scatter.ptrs");
        const uint64_t elAl = typeAlignment(vi.element);
        builder_.CreateMaskedScatter(valVec, ptrVec, llvm::Align(elAl), maskVec);
        return nullptr;
    }

    // 5. Lock-free hardware atomics
    case hir::IntrinsicKind::AtomicLoadSeqCst:
    case hir::IntrinsicKind::AtomicLoadAcquire:
    case hir::IntrinsicKind::AtomicLoadRelaxed: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        const bool isBool = types().isBool(intr.elemType);
        llvm::Type *elemTy = isBool ? llvm::Type::getInt8Ty(ctx_) : toLlvmType(intr.elemType);
        const llvm::AtomicOrdering ord =
            (intr.kind == hir::IntrinsicKind::AtomicLoadSeqCst)
                ? llvm::AtomicOrdering::SequentiallyConsistent
                : (intr.kind == hir::IntrinsicKind::AtomicLoadAcquire)
                      ? llvm::AtomicOrdering::Acquire
                      : llvm::AtomicOrdering::Monotonic;
        llvm::LoadInst *ld = builder_.CreateLoad(elemTy, ptr, "atom.ld");
        ld->setAlignment(llvm::Align(typeAlignment(intr.elemType)));
        ld->setAtomic(ord);
        if (isBool) {
            return builder_.CreateICmpNE(ld, llvm::ConstantInt::get(elemTy, 0), "atom.b");
        }
        return ld;
    }
    case hir::IntrinsicKind::AtomicStoreSeqCst:
    case hir::IntrinsicKind::AtomicStoreRelease:
    case hir::IntrinsicKind::AtomicStoreRelaxed: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        llvm::Value *val = emitExpr(*intr.args[1]);
        if (isTerminated() || !val) return nullptr;
        if (types().isBool(intr.elemType)) {
            val = builder_.CreateZExt(val, llvm::Type::getInt8Ty(ctx_), "atom.b8");
        }
        const llvm::AtomicOrdering ord =
            (intr.kind == hir::IntrinsicKind::AtomicStoreSeqCst)
                ? llvm::AtomicOrdering::SequentiallyConsistent
                : (intr.kind == hir::IntrinsicKind::AtomicStoreRelease)
                      ? llvm::AtomicOrdering::Release
                      : llvm::AtomicOrdering::Monotonic;
        llvm::StoreInst *st = builder_.CreateStore(val, ptr);
        st->setAlignment(llvm::Align(typeAlignment(intr.elemType)));
        st->setAtomic(ord);
        return nullptr;
    }
    case hir::IntrinsicKind::AtomicCasSeqCst: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        llvm::Value *expVal = emitExpr(*intr.args[1]);
        if (isTerminated() || !expVal) return nullptr;
        llvm::Value *desVal = emitExpr(*intr.args[2]);
        if (isTerminated() || !desVal) return nullptr;
        const bool isBool = types().isBool(intr.elemType);
        if (isBool) {
            llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);
            expVal = builder_.CreateZExt(expVal, i8Ty, "cas.exp8");
            desVal = builder_.CreateZExt(desVal, i8Ty, "cas.des8");
        }
        llvm::AtomicCmpXchgInst *cx = builder_.CreateAtomicCmpXchg(
            ptr, expVal, desVal, llvm::Align(typeAlignment(intr.elemType)),
            llvm::AtomicOrdering::SequentiallyConsistent,
            llvm::AtomicOrdering::SequentiallyConsistent);
        llvm::Value *prevVal = builder_.CreateExtractValue(cx, {0}, "cas.prev");
        if (isBool) {
            prevVal = builder_.CreateICmpNE(
                prevVal, llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0), "cas.prev.b");
        }
        llvm::Value *okVal = builder_.CreateExtractValue(cx, {1}, "cas.ok");
        llvm::Value *res = llvm::PoisonValue::get(toLlvmType(resultType));
        res = builder_.CreateInsertValue(res, prevVal, {0}, "cas.t0");
        res = builder_.CreateInsertValue(res, okVal, {1}, "cas.t1");
        return res;
    }
    case hir::IntrinsicKind::AtomicXchgSeqCst:
    case hir::IntrinsicKind::AtomicFetchAdd:
    case hir::IntrinsicKind::AtomicFetchSub:
    case hir::IntrinsicKind::AtomicFetchAnd:
    case hir::IntrinsicKind::AtomicFetchOr:
    case hir::IntrinsicKind::AtomicFetchXor: {
        llvm::Value *ptr = emitExpr(*intr.args[0]);
        if (isTerminated() || !ptr) return nullptr;
        llvm::Value *val = emitExpr(*intr.args[1]);
        if (isTerminated() || !val) return nullptr;
        const bool isBool = types().isBool(intr.elemType);
        if (isBool) {
            val = builder_.CreateZExt(val, llvm::Type::getInt8Ty(ctx_), "rmw.b8");
        }
        llvm::AtomicRMWInst::BinOp op = llvm::AtomicRMWInst::Xchg;
        switch (intr.kind) {
        case hir::IntrinsicKind::AtomicXchgSeqCst: op = llvm::AtomicRMWInst::Xchg; break;
        case hir::IntrinsicKind::AtomicFetchAdd: op = llvm::AtomicRMWInst::Add; break;
        case hir::IntrinsicKind::AtomicFetchSub: op = llvm::AtomicRMWInst::Sub; break;
        case hir::IntrinsicKind::AtomicFetchAnd: op = llvm::AtomicRMWInst::And; break;
        case hir::IntrinsicKind::AtomicFetchOr: op = llvm::AtomicRMWInst::Or; break;
        case hir::IntrinsicKind::AtomicFetchXor: op = llvm::AtomicRMWInst::Xor; break;
        default: break;
        }
        llvm::Value *old = builder_.CreateAtomicRMW(op, ptr, val,
                                                    llvm::Align(typeAlignment(intr.elemType)),
                                                    llvm::AtomicOrdering::SequentiallyConsistent);
        if (isBool) {
            return builder_.CreateICmpNE(
                old, llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0), "rmw.b");
        }
        return old;
    }

    // 6. Zero-cost error return trace (thread-local 16-slot ring buffer, cold path only)
    case hir::IntrinsicKind::ErrorTracePush: {
        if (!options_.runtimeChecks) {
            return nullptr;
        }
        ensureErrorTraceGlobals();
        std::string fileStr = "<unknown>";
        int64_t lineNum = 0;
        if (sources_ != nullptr && intrSpan.isValid()) {
            if (const SourceFile *sf = sources_->getFile(intrSpan.fileId)) {
                fileStr = sf->path;
            }
            const LineCol lc = sources_->getLineCol(intrSpan.fileId, intrSpan.begin);
            lineNum = static_cast<int64_t>(lc.line);
        }
        const std::string fnStr =
            (currentHirFn_ != nullptr) ? currentHirFn_->name : std::string("<unknown>");
        llvm::Value *curLen = builder_.CreateLoad(i64Ty, errTraceLenGlobal_, "et.len");
        llvm::Value *hasRoom =
            builder_.CreateICmpULT(curLen, llvm::ConstantInt::get(i64Ty, 16), "et.room");
        llvm::BasicBlock *pushBB = llvm::BasicBlock::Create(ctx_, "et.push", currentLlvmFn_);
        llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "et.done", currentLlvmFn_);
        builder_.CreateCondBr(hasRoom, pushBB, doneBB);
        builder_.SetInsertPoint(pushBB);
        llvm::ArrayType *bufTy = llvm::ArrayType::get(errTraceFrameTy_, 16);
        llvm::Value *zero = llvm::ConstantInt::get(i64Ty, 0);
        llvm::Value *slotPtr =
            builder_.CreateInBoundsGEP(bufTy, errTraceBufGlobal_, {zero, curLen}, "et.slot");
        llvm::Value *filePtr = builder_.CreateStructGEP(errTraceFrameTy_, slotPtr, 0, "et.f.ptr");
        llvm::Value *linePtr = builder_.CreateStructGEP(errTraceFrameTy_, slotPtr, 1, "et.l.ptr");
        llvm::Value *fnPtr = builder_.CreateStructGEP(errTraceFrameTy_, slotPtr, 2, "et.fn.ptr");
        builder_.CreateStore(emitStrConst(fileStr), filePtr);
        builder_.CreateStore(llvm::ConstantInt::get(i64Ty, static_cast<uint64_t>(lineNum)),
                             linePtr);
        builder_.CreateStore(emitStrConst(fnStr), fnPtr);
        llvm::Value *nextLen =
            builder_.CreateAdd(curLen, llvm::ConstantInt::get(i64Ty, 1), "et.next");
        builder_.CreateStore(nextLen, errTraceLenGlobal_);
        builder_.CreateBr(doneBB);
        builder_.SetInsertPoint(doneBB);
        return nullptr;
    }
    case hir::IntrinsicKind::ErrorTraceDepth: {
        if (!options_.runtimeChecks) {
            return llvm::ConstantInt::get(i64Ty, 0);
        }
        ensureErrorTraceGlobals();
        return builder_.CreateLoad(i64Ty, errTraceLenGlobal_, "et.depth");
    }
    case hir::IntrinsicKind::ErrorTraceClear: {
        if (!options_.runtimeChecks) {
            return nullptr;
        }
        ensureErrorTraceGlobals();
        builder_.CreateStore(llvm::ConstantInt::get(i64Ty, 0), errTraceLenGlobal_);
        return nullptr;
    }
    case hir::IntrinsicKind::ErrorTraceFile:
    case hir::IntrinsicKind::ErrorTraceLine:
    case hir::IntrinsicKind::ErrorTraceFunc: {
        llvm::Value *idx = emitExpr(*intr.args[0]);
        if (isTerminated() || !idx) return nullptr;
        const bool isLine = (intr.kind == hir::IntrinsicKind::ErrorTraceLine);
        llvm::Type *resLlvmTy = isLine ? static_cast<llvm::Type *>(i64Ty)
                                       : toLlvmType(TypeRegistry::kStr);
        if (!options_.runtimeChecks) {
            return isLine ? static_cast<llvm::Value *>(llvm::ConstantInt::get(i64Ty, 0))
                          : emitStrConst("");
        }
        ensureErrorTraceGlobals();
        llvm::Value *curLen = builder_.CreateLoad(i64Ty, errTraceLenGlobal_, "et.len");
        llvm::Value *nonNeg =
            builder_.CreateICmpSGE(idx, llvm::ConstantInt::get(i64Ty, 0), "et.ge0");
        llvm::Value *inLen = builder_.CreateICmpSLT(idx, curLen, "et.lt");
        llvm::Value *inCap =
            builder_.CreateICmpSLT(idx, llvm::ConstantInt::get(i64Ty, 16), "et.cap");
        llvm::Value *ok =
            builder_.CreateAnd(builder_.CreateAnd(nonNeg, inLen), inCap, "et.ok");
        llvm::BasicBlock *loadBB = llvm::BasicBlock::Create(ctx_, "et.load", currentLlvmFn_);
        llvm::BasicBlock *emptyBB = llvm::BasicBlock::Create(ctx_, "et.empty", currentLlvmFn_);
        llvm::BasicBlock *mergeBB = llvm::BasicBlock::Create(ctx_, "et.merge", currentLlvmFn_);
        builder_.CreateCondBr(ok, loadBB, emptyBB);
        builder_.SetInsertPoint(loadBB);
        llvm::ArrayType *bufTy = llvm::ArrayType::get(errTraceFrameTy_, 16);
        llvm::Value *slotPtr = builder_.CreateInBoundsGEP(
            bufTy, errTraceBufGlobal_, {llvm::ConstantInt::get(i64Ty, 0), idx}, "et.slot");
        const unsigned fIdx = (intr.kind == hir::IntrinsicKind::ErrorTraceFile)
                                  ? 0U
                                  : (isLine ? 1U : 2U);
        llvm::Value *fieldPtr =
            builder_.CreateStructGEP(errTraceFrameTy_, slotPtr, fIdx, "et.fld.ptr");
        llvm::Value *loaded = builder_.CreateLoad(resLlvmTy, fieldPtr, "et.fld");
        builder_.CreateBr(mergeBB);
        builder_.SetInsertPoint(emptyBB);
        llvm::Value *fallback = isLine ? static_cast<llvm::Value *>(llvm::ConstantInt::get(i64Ty, 0))
                                       : emitStrConst("");
        builder_.CreateBr(mergeBB);
        builder_.SetInsertPoint(mergeBB);
        llvm::PHINode *phi = builder_.CreatePHI(resLlvmTy, 2, "et.res");
        phi->addIncoming(loaded, loadBB);
        phi->addIncoming(fallback, emptyBB);
        return phi;
    }
    }
    return nullptr;
}

llvm::Function *CodeGen::getOrEmitZoneSpillAllocFn() {
    if (zoneSpillAllocFn_) {
        return zoneSpillAllocFn_;
    }

    llvm::IRBuilderBase::InsertPointGuard ipGuard(builder_);
    const llvm::DebugLoc savedLoc = builder_.getCurrentDebugLocation();
    builder_.SetCurrentDebugLocation(llvm::DebugLoc());

    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);
    llvm::FunctionType *fnTy = llvm::FunctionType::get(ptrTy, {ptrTy, i64Ty, i64Ty}, false);
    llvm::Function *fn = llvm::Function::Create(fnTy, llvm::Function::InternalLinkage,
                                                "__stag_zone_spill_alloc", module_.get());
    fn->addFnAttr(llvm::Attribute::NoInline);
    fn->addFnAttr(llvm::Attribute::Cold);
    zoneSpillAllocFn_ = fn;

    llvm::FunctionCallee mallocFn =
        module_->getOrInsertFunction("malloc", llvm::FunctionType::get(ptrTy, {i64Ty}, false));

    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", fn);
    llvm::BasicBlock *oomBB = llvm::BasicBlock::Create(ctx_, "oom", fn);
    llvm::BasicBlock *okBB = llvm::BasicBlock::Create(ctx_, "ok", fn);

    builder_.SetInsertPoint(entry);
    llvm::Value *zPtr = fn->getArg(0);
    llvm::Value *size = fn->getArg(1);
    llvm::Value *align = fn->getArg(2);

    // chunkPayload = max(8192, size + align + 16); totalBytes = chunkPayload + 16
    llvm::Value *needed = builder_.CreateAdd(
        builder_.CreateAdd(size, align, "spill.sa"), llvm::ConstantInt::get(i64Ty, 16), "spill.need");
    llvm::Value *minChunk = llvm::ConstantInt::get(i64Ty, 8192);
    llvm::Value *useMin = builder_.CreateICmpULT(needed, minChunk, "spill.small");
    llvm::Value *chunkPayload = builder_.CreateSelect(useMin, minChunk, needed, "spill.payload");
    llvm::Value *totalBytes =
        builder_.CreateAdd(chunkPayload, llvm::ConstantInt::get(i64Ty, 16), "spill.total");

    llvm::Value *raw = builder_.CreateCall(mallocFn, {totalBytes}, "spill.raw");
    llvm::Value *isNull =
        builder_.CreateICmpEQ(raw, llvm::ConstantPointerNull::get(llvm::cast<llvm::PointerType>(ptrTy)));
    builder_.CreateCondBr(isNull, oomBB, okBB);

    builder_.SetInsertPoint(oomBB);
    llvm::Function *trapFn = llvm::Intrinsic::getOrInsertDeclaration(module_.get(), llvm::Intrinsic::trap);
    builder_.CreateCall(trapFn);
    builder_.CreateUnreachable();

    builder_.SetInsertPoint(okBB);
    // Prepend chunk onto zone.spill_head (field 2)
    llvm::Value *spillHeadPtr = builder_.CreateStructGEP(zoneStructTy_, zPtr, 2, "zone.spill.ptr");
    llvm::Value *oldHead = builder_.CreateLoad(ptrTy, spillHeadPtr, "zone.spill.old");
    builder_.CreateStore(oldHead, raw);
    builder_.CreateStore(raw, spillHeadPtr);

    llvm::Value *payloadStart =
        builder_.CreateGEP(i8Ty, raw, llvm::ConstantInt::get(i64Ty, 16), "spill.start");
    llvm::Value *payloadEnd = builder_.CreateGEP(i8Ty, raw, totalBytes, "spill.end");

    llvm::Value *startInt = builder_.CreatePtrToInt(payloadStart, i64Ty, "spill.si");
    llvm::Value *mask = builder_.CreateSub(align, llvm::ConstantInt::get(i64Ty, 1), "spill.mask");
    llvm::Value *notMask = builder_.CreateNot(mask, "spill.nmask");
    llvm::Value *alignedInt =
        builder_.CreateAnd(builder_.CreateAdd(startInt, mask), notMask, "spill.aligned");
    llvm::Value *nextInt = builder_.CreateAdd(alignedInt, size, "spill.next");
    llvm::Value *nextPtr = builder_.CreateIntToPtr(nextInt, ptrTy, "spill.next.ptr");
    llvm::Value *retPtr = builder_.CreateIntToPtr(alignedInt, ptrTy, "spill.ret");

    builder_.CreateStore(nextPtr, builder_.CreateStructGEP(zoneStructTy_, zPtr, 0, "zone.cur.ptr"));
    builder_.CreateStore(payloadEnd, builder_.CreateStructGEP(zoneStructTy_, zPtr, 1, "zone.end.ptr"));
    llvm::Value *usedPtr = builder_.CreateStructGEP(zoneStructTy_, zPtr, 4, "zone.used.ptr");
    llvm::Value *oldUsed = builder_.CreateLoad(i64Ty, usedPtr, "zone.used.old");
    builder_.CreateStore(builder_.CreateAdd(oldUsed, size), usedPtr);

    builder_.CreateRet(retPtr);
    builder_.SetCurrentDebugLocation(savedLoc);
    return fn;
}

llvm::Function *CodeGen::getOrEmitZoneAllocFn() {
    if (zoneAllocFn_) {
        return zoneAllocFn_;
    }

    llvm::Function *spillFn = getOrEmitZoneSpillAllocFn();

    llvm::IRBuilderBase::InsertPointGuard ipGuard(builder_);
    const llvm::DebugLoc savedLoc = builder_.getCurrentDebugLocation();
    builder_.SetCurrentDebugLocation(llvm::DebugLoc());

    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::FunctionType *fnTy = llvm::FunctionType::get(ptrTy, {ptrTy, i64Ty, i64Ty}, false);
    llvm::Function *fn = llvm::Function::Create(fnTy, llvm::Function::InternalLinkage,
                                                "__stag_zone_alloc", module_.get());
    fn->addFnAttr(llvm::Attribute::AlwaysInline);
    zoneAllocFn_ = fn;

    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", fn);
    llvm::BasicBlock *fastBB = llvm::BasicBlock::Create(ctx_, "fast", fn);
    llvm::BasicBlock *spillBB = llvm::BasicBlock::Create(ctx_, "spill", fn);

    builder_.SetInsertPoint(entry);
    llvm::Value *zPtr = fn->getArg(0);
    llvm::Value *size = fn->getArg(1);
    llvm::Value *align = fn->getArg(2);

    llvm::Value *curPtrSlot = builder_.CreateStructGEP(zoneStructTy_, zPtr, 0, "zone.cur.ptr");
    llvm::Value *endPtrSlot = builder_.CreateStructGEP(zoneStructTy_, zPtr, 1, "zone.end.ptr");
    llvm::Value *curPtr = builder_.CreateLoad(ptrTy, curPtrSlot, "zone.cur");
    llvm::Value *endPtr = builder_.CreateLoad(ptrTy, endPtrSlot, "zone.end");

    llvm::Value *curInt = builder_.CreatePtrToInt(curPtr, i64Ty, "cur.i");
    llvm::Value *endInt = builder_.CreatePtrToInt(endPtr, i64Ty, "end.i");
    llvm::Value *mask = builder_.CreateSub(align, llvm::ConstantInt::get(i64Ty, 1), "mask");
    llvm::Value *notMask = builder_.CreateNot(mask, "nmask");
    llvm::Value *alignedInt =
        builder_.CreateAnd(builder_.CreateAdd(curInt, mask), notMask, "aligned.i");
    llvm::Value *nextInt = builder_.CreateAdd(alignedInt, size, "next.i");

    llvm::Value *noOv1 = builder_.CreateICmpUGE(alignedInt, curInt, "noov1");
    llvm::Value *noOv2 = builder_.CreateICmpUGE(nextInt, alignedInt, "noov2");
    llvm::Value *inSlab = builder_.CreateICmpULE(nextInt, endInt, "inslab");
    llvm::Value *fits = builder_.CreateAnd(builder_.CreateAnd(noOv1, noOv2), inSlab, "fits");
    builder_.CreateCondBr(fits, fastBB, spillBB);

    builder_.SetInsertPoint(fastBB);
    builder_.CreateStore(builder_.CreateIntToPtr(nextInt, ptrTy), curPtrSlot);
    llvm::Value *usedPtr = builder_.CreateStructGEP(zoneStructTy_, zPtr, 4, "zone.used.ptr");
    llvm::Value *oldUsed = builder_.CreateLoad(i64Ty, usedPtr, "zone.used.old");
    builder_.CreateStore(builder_.CreateAdd(oldUsed, size), usedPtr);
    builder_.CreateRet(builder_.CreateIntToPtr(alignedInt, ptrTy));

    builder_.SetInsertPoint(spillBB);
    llvm::Value *spilled = builder_.CreateCall(spillFn, {zPtr, size, align}, "spilled");
    builder_.CreateRet(spilled);

    builder_.SetCurrentDebugLocation(savedLoc);
    return fn;
}

llvm::Function *CodeGen::getOrEmitZoneDestroyFn() {
    if (zoneDestroyFn_) {
        return zoneDestroyFn_;
    }

    llvm::IRBuilderBase::InsertPointGuard ipGuard(builder_);
    const llvm::DebugLoc savedLoc = builder_.getCurrentDebugLocation();
    builder_.SetCurrentDebugLocation(llvm::DebugLoc());

    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Type *voidTy = llvm::Type::getVoidTy(ctx_);
    llvm::FunctionType *fnTy = llvm::FunctionType::get(voidTy, {ptrTy}, false);
    llvm::Function *fn = llvm::Function::Create(fnTy, llvm::Function::InternalLinkage,
                                                "__stag_zone_destroy", module_.get());
    fn->addFnAttr(llvm::Attribute::AlwaysInline);
    zoneDestroyFn_ = fn;

    llvm::FunctionCallee freeFn =
        module_->getOrInsertFunction("free", llvm::FunctionType::get(voidTy, {ptrTy}, false));
    llvm::FunctionType *dtorFnTy = llvm::FunctionType::get(voidTy, {ptrTy}, false);
    llvm::Constant *nullPtr = llvm::ConstantPointerNull::get(llvm::cast<llvm::PointerType>(ptrTy));

    llvm::BasicBlock *entry = llvm::BasicBlock::Create(ctx_, "entry", fn);
    llvm::BasicBlock *dtorLoop = llvm::BasicBlock::Create(ctx_, "dtor.loop", fn);
    llvm::BasicBlock *dtorBody = llvm::BasicBlock::Create(ctx_, "dtor.body", fn);
    llvm::BasicBlock *spillStart = llvm::BasicBlock::Create(ctx_, "spill.start", fn);
    llvm::BasicBlock *spillLoop = llvm::BasicBlock::Create(ctx_, "spill.loop", fn);
    llvm::BasicBlock *spillBody = llvm::BasicBlock::Create(ctx_, "spill.body", fn);
    llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "done", fn);

    builder_.SetInsertPoint(entry);
    llvm::Value *zPtr = fn->getArg(0);
    llvm::Value *dtorHeadSlot = builder_.CreateStructGEP(zoneStructTy_, zPtr, 3, "dtor.head.slot");
    llvm::Value *dtorHead = builder_.CreateLoad(ptrTy, dtorHeadSlot, "dtor.head");
    builder_.CreateStore(nullPtr, dtorHeadSlot);
    builder_.CreateBr(dtorLoop);

    builder_.SetInsertPoint(dtorLoop);
    llvm::PHINode *curDtor = builder_.CreatePHI(ptrTy, 2, "cur.dtor");
    curDtor->addIncoming(dtorHead, entry);
    llvm::Value *hasDtor = builder_.CreateICmpNE(curDtor, nullPtr, "has.dtor");
    builder_.CreateCondBr(hasDtor, dtorBody, spillStart);

    builder_.SetInsertPoint(dtorBody);
    llvm::Value *nextDtor =
        builder_.CreateLoad(ptrTy, builder_.CreateStructGEP(zoneDtorNodeTy_, curDtor, 0));
    llvm::Value *dtorFnPtr =
        builder_.CreateLoad(ptrTy, builder_.CreateStructGEP(zoneDtorNodeTy_, curDtor, 1));
    llvm::Value *objPtr =
        builder_.CreateLoad(ptrTy, builder_.CreateStructGEP(zoneDtorNodeTy_, curDtor, 2));
    builder_.CreateCall(dtorFnTy, dtorFnPtr, {objPtr});
    curDtor->addIncoming(nextDtor, dtorBody);
    builder_.CreateBr(dtorLoop);

    builder_.SetInsertPoint(spillStart);
    llvm::Value *spillHeadSlot = builder_.CreateStructGEP(zoneStructTy_, zPtr, 2, "spill.head.slot");
    llvm::Value *spillHead = builder_.CreateLoad(ptrTy, spillHeadSlot, "spill.head");
    builder_.CreateStore(nullPtr, spillHeadSlot);
    builder_.CreateBr(spillLoop);

    builder_.SetInsertPoint(spillLoop);
    llvm::PHINode *curSpill = builder_.CreatePHI(ptrTy, 2, "cur.spill");
    curSpill->addIncoming(spillHead, spillStart);
    llvm::Value *hasSpill = builder_.CreateICmpNE(curSpill, nullPtr, "has.spill");
    builder_.CreateCondBr(hasSpill, spillBody, doneBB);

    builder_.SetInsertPoint(spillBody);
    llvm::Value *nextSpill = builder_.CreateLoad(ptrTy, curSpill, "next.spill");
    builder_.CreateCall(freeFn, {curSpill});
    curSpill->addIncoming(nextSpill, spillBody);
    builder_.CreateBr(spillLoop);

    builder_.SetInsertPoint(doneBB);
    builder_.CreateRetVoid();

    builder_.SetCurrentDebugLocation(savedLoc);
    return fn;
}

void CodeGen::emitDestroyZoneLocal(hir::LocalId lid) {
    if (isTerminated() || lid >= localAllocas_.size() || localAllocas_[lid] == nullptr) {
        return;
    }
    llvm::Function *destroyFn = getOrEmitZoneDestroyFn();
    builder_.CreateCall(destroyFn, {localAllocas_[lid]});
}

llvm::Value *CodeGen::emitZone(const hir::ZoneExpr &ze, TypeId resultType,
                               llvm::Value *dstPtr, uint64_t dstAlign) {
    if (ze.handleLocal >= localAllocas_.size() || localAllocas_[ze.handleLocal] == nullptr) {
        return nullptr;
    }
    llvm::Value *zPtr = localAllocas_[ze.handleLocal];
    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *i8Ty = llvm::Type::getInt8Ty(ctx_);
    llvm::Constant *nullPtr = llvm::ConstantPointerNull::get(llvm::cast<llvm::PointerType>(ptrTy));

    // Initialize inline 4 KB stack bump slab (zero syscalls!)
    llvm::Value *bufPtr = builder_.CreateStructGEP(zoneStructTy_, zPtr, 5, "zone.buf");
    llvm::Value *bufEnd =
        builder_.CreateGEP(i8Ty, bufPtr, llvm::ConstantInt::get(i64Ty, 4096), "zone.buf.end");
    builder_.CreateStore(bufPtr, builder_.CreateStructGEP(zoneStructTy_, zPtr, 0));
    builder_.CreateStore(bufEnd, builder_.CreateStructGEP(zoneStructTy_, zPtr, 1));
    builder_.CreateStore(nullPtr, builder_.CreateStructGEP(zoneStructTy_, zPtr, 2));
    builder_.CreateStore(nullPtr, builder_.CreateStructGEP(zoneStructTy_, zPtr, 3));
    builder_.CreateStore(llvm::ConstantInt::get(i64Ty, 0),
                         builder_.CreateStructGEP(zoneStructTy_, zPtr, 4));

    deferStack_.emplace_back();
    deferStack_.back().actions.push_back(
        CleanupAction{nullptr, hir::kInvalidLocalId, ze.handleLocal});

    const bool writeToDst = (dstPtr != nullptr && isLargeAggregate(resultType));
    llvm::Value *res = nullptr;
    if (ze.body) {
        if (writeToDst) {
            emitExprInto(*ze.body, dstPtr, dstAlign);
        } else {
            res = emitExpr(*ze.body);
        }
    }

    DeferScope scope = std::move(deferStack_.back());
    deferStack_.pop_back();
    if (!isTerminated()) {
        for (auto it = scope.actions.rbegin(); it != scope.actions.rend(); ++it) {
            if (isTerminated()) break;
            emitCleanupAction(*it);
        }
    }
    return res;
}

llvm::Value *CodeGen::emitZoneOp(const hir::ZoneOpExpr &zo, TypeId /*resultType*/) {
    if (zo.handleLocal >= localAllocas_.size() || localAllocas_[zo.handleLocal] == nullptr) {
        return nullptr;
    }
    llvm::Value *zPtr = localAllocas_[zo.handleLocal];
    llvm::Type *ptrTy = llvm::PointerType::getUnqual(ctx_);
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Constant *nullPtr = llvm::ConstantPointerNull::get(llvm::cast<llvm::PointerType>(ptrTy));
    const llvm::DataLayout &dl = module_->getDataLayout();

    switch (zo.kind) {
    case hir::ZoneOpKind::Used: {
        llvm::Value *usedSlot = builder_.CreateStructGEP(zoneStructTy_, zPtr, 4, "zone.used.slot");
        return builder_.CreateLoad(i64Ty, usedSlot, "zone.used");
    }
    case hir::ZoneOpKind::New: {
        const bool isZst = types().isZeroSized(zo.elemType);
        const bool isLarge = !isZst && isLargeAggregate(zo.elemType);
        llvm::Value *val = (!isLarge && zo.arg0) ? emitExpr(*zo.arg0) : nullptr;
        if (isTerminated()) return nullptr;
        llvm::Type *elemLlvmTy = isZst ? llvm::Type::getInt8Ty(ctx_) : toLlvmType(zo.elemType);
        const uint64_t elemSize = isZst ? 1ULL : std::max<uint64_t>(1ULL, dl.getTypeAllocSize(elemLlvmTy));
        const uint64_t elemAlign =
            isZst ? 1ULL : std::max<uint64_t>(1ULL, dl.getABITypeAlign(elemLlvmTy).value());

        llvm::Function *allocFn = getOrEmitZoneAllocFn();
        llvm::Value *objPtr = builder_.CreateCall(
            allocFn,
            {zPtr, llvm::ConstantInt::get(i64Ty, elemSize), llvm::ConstantInt::get(i64Ty, elemAlign)},
            "zone.new");
        if (isLarge && zo.arg0) {
            emitExprInto(*zo.arg0, objPtr, elemAlign);
            if (isTerminated()) return nullptr;
        } else if (!isZst && val) {
            builder_.CreateStore(val, objPtr);
        }
        if (hirProgram_->needsDrop(zo.elemType)) {
            if (llvm::Function *glue = getOrEmitDropGlue(zo.elemType)) {
                const uint64_t nodeSz = dl.getTypeAllocSize(zoneDtorNodeTy_);
                const uint64_t nodeAlign =
                    std::max<uint64_t>(1ULL, dl.getABITypeAlign(zoneDtorNodeTy_).value());
                llvm::Value *nodePtr = builder_.CreateCall(
                    allocFn,
                    {zPtr, llvm::ConstantInt::get(i64Ty, nodeSz),
                     llvm::ConstantInt::get(i64Ty, nodeAlign)},
                    "zone.dtor.node");
                llvm::Value *dtorHeadSlot =
                    builder_.CreateStructGEP(zoneStructTy_, zPtr, 3, "zone.dtor.head");
                llvm::Value *oldHead = builder_.CreateLoad(ptrTy, dtorHeadSlot);
                builder_.CreateStore(oldHead,
                                     builder_.CreateStructGEP(zoneDtorNodeTy_, nodePtr, 0));
                builder_.CreateStore(glue, builder_.CreateStructGEP(zoneDtorNodeTy_, nodePtr, 1));
                builder_.CreateStore(objPtr, builder_.CreateStructGEP(zoneDtorNodeTy_, nodePtr, 2));
                builder_.CreateStore(nodePtr, dtorHeadSlot);
            }
        }
        return objPtr;
    }
    case hir::ZoneOpKind::AllocZeroed:
    case hir::ZoneOpKind::Fill: {
        llvm::Value *cnt = zo.arg0 ? emitExpr(*zo.arg0) : nullptr;
        if (isTerminated() || !cnt) return nullptr;
        const bool isZst = types().isZeroSized(zo.elemType);
        const bool isLargeFill = (zo.kind == hir::ZoneOpKind::Fill) && !isZst &&
                                 isLargeAggregate(zo.elemType);
        llvm::Value *fillVal = nullptr;
        llvm::AllocaInst *fillTmp = nullptr;
        if (zo.kind == hir::ZoneOpKind::Fill && zo.arg1) {
            if (isLargeFill) {
                const uint64_t al = typeAlignment(zo.elemType);
                fillTmp =
                    createEntryAlloca(currentLlvmFn_, toLlvmType(zo.elemType), "zfill.tmp");
                fillTmp->setAlignment(llvm::Align(al));
                emitExprInto(*zo.arg1, fillTmp, al);
            } else {
                fillVal = emitExpr(*zo.arg1);
            }
            if (isTerminated()) return nullptr;
        }
        if (options_.runtimeChecks) {
            llvm::Value *neg =
                builder_.CreateICmpSLT(cnt, llvm::ConstantInt::get(i64Ty, 0), "zalloc.neg");
            emitTrapIf(neg, "zone.alloc.neg");
        }
        if (isZst) {
            llvm::Value *agg = llvm::PoisonValue::get(sliceStructTy_);
            agg = builder_.CreateInsertValue(agg, nullPtr, 0);
            agg = builder_.CreateInsertValue(agg, cnt, 1);
            return agg;
        }
        llvm::Type *elemLlvmTy = toLlvmType(zo.elemType);
        const uint64_t elemSize = dl.getTypeAllocSize(elemLlvmTy);
        const uint64_t elemAlign =
            std::max<uint64_t>(1ULL, dl.getABITypeAlign(elemLlvmTy).value());

        llvm::BasicBlock *nonEmptyBB =
            llvm::BasicBlock::Create(ctx_, "zalloc.nonempty", currentLlvmFn_);
        llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "zalloc.done", currentLlvmFn_);
        llvm::BasicBlock *entryBB = builder_.GetInsertBlock();
        llvm::Value *isZero =
            builder_.CreateICmpEQ(cnt, llvm::ConstantInt::get(i64Ty, 0), "zalloc.zero");
        builder_.CreateCondBr(isZero, doneBB, nonEmptyBB);

        builder_.SetInsertPoint(nonEmptyBB);
        llvm::Value *totalBytes = emitBinaryOpValues(ast::BinaryOp::Mul, TypeRegistry::kI64, cnt,
                                                     llvm::ConstantInt::get(i64Ty, elemSize));
        llvm::Function *allocFn = getOrEmitZoneAllocFn();
        llvm::Value *rawPtr = builder_.CreateCall(
            allocFn, {zPtr, totalBytes, llvm::ConstantInt::get(i64Ty, elemAlign)}, "zalloc.ptr");

        if (zo.kind == hir::ZoneOpKind::AllocZeroed) {
            builder_.CreateMemSet(rawPtr, llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0),
                                  totalBytes, llvm::MaybeAlign(elemAlign));
        } else if (fillVal || fillTmp) {
            llvm::BasicBlock *fillCond =
                llvm::BasicBlock::Create(ctx_, "zfill.cond", currentLlvmFn_);
            llvm::BasicBlock *fillBody =
                llvm::BasicBlock::Create(ctx_, "zfill.body", currentLlvmFn_);
            llvm::BasicBlock *fillAfter =
                llvm::BasicBlock::Create(ctx_, "zfill.after", currentLlvmFn_);
            llvm::BasicBlock *fromBB = builder_.GetInsertBlock();
            builder_.CreateBr(fillCond);

            builder_.SetInsertPoint(fillCond);
            llvm::PHINode *idx = builder_.CreatePHI(i64Ty, 2, "zfill.i");
            idx->addIncoming(llvm::ConstantInt::get(i64Ty, 0), fromBB);
            llvm::Value *more = builder_.CreateICmpSLT(idx, cnt, "zfill.more");
            builder_.CreateCondBr(more, fillBody, fillAfter);

            builder_.SetInsertPoint(fillBody);
            llvm::Value *elemPtr = builder_.CreateGEP(elemLlvmTy, rawPtr, idx, "zfill.elem");
            if (fillTmp) {
                emitCopyValue(elemPtr, fillTmp, zo.elemType, elemAlign, elemAlign);
            } else {
                builder_.CreateStore(fillVal, elemPtr);
            }
            llvm::Value *nextIdx =
                builder_.CreateAdd(idx, llvm::ConstantInt::get(i64Ty, 1), "zfill.next");
            idx->addIncoming(nextIdx, fillBody);
            builder_.CreateBr(fillCond);

            builder_.SetInsertPoint(fillAfter);
        }
        llvm::BasicBlock *allocEndBB = builder_.GetInsertBlock();
        builder_.CreateBr(doneBB);

        builder_.SetInsertPoint(doneBB);
        llvm::PHINode *ptrPhi = builder_.CreatePHI(ptrTy, 2, "zalloc.res.ptr");
        ptrPhi->addIncoming(nullPtr, entryBB);
        ptrPhi->addIncoming(rawPtr, allocEndBB);

        llvm::Value *agg = llvm::PoisonValue::get(sliceStructTy_);
        agg = builder_.CreateInsertValue(agg, ptrPhi, 0);
        agg = builder_.CreateInsertValue(agg, cnt, 1);
        return agg;
    }
    case hir::ZoneOpKind::CopySlice: {
        llvm::Value *srcSlice = zo.arg0 ? emitExpr(*zo.arg0) : nullptr;
        if (isTerminated() || !srcSlice) return nullptr;
        llvm::Value *srcPtr = builder_.CreateExtractValue(srcSlice, 0, "zcp.src.ptr");
        llvm::Value *srcLen = builder_.CreateExtractValue(srcSlice, 1, "zcp.src.len");
        const bool isZst = types().isZeroSized(zo.elemType);
        if (isZst) {
            llvm::Value *agg = llvm::PoisonValue::get(sliceStructTy_);
            agg = builder_.CreateInsertValue(agg, nullPtr, 0);
            agg = builder_.CreateInsertValue(agg, srcLen, 1);
            return agg;
        }
        llvm::Type *elemLlvmTy = toLlvmType(zo.elemType);
        const uint64_t elemSize = dl.getTypeAllocSize(elemLlvmTy);
        const uint64_t elemAlign =
            std::max<uint64_t>(1ULL, dl.getABITypeAlign(elemLlvmTy).value());

        llvm::BasicBlock *nonEmptyBB =
            llvm::BasicBlock::Create(ctx_, "zcp.nonempty", currentLlvmFn_);
        llvm::BasicBlock *doneBB = llvm::BasicBlock::Create(ctx_, "zcp.done", currentLlvmFn_);
        llvm::BasicBlock *entryBB = builder_.GetInsertBlock();
        llvm::Value *isZero =
            builder_.CreateICmpSLE(srcLen, llvm::ConstantInt::get(i64Ty, 0), "zcp.zero");
        builder_.CreateCondBr(isZero, doneBB, nonEmptyBB);

        builder_.SetInsertPoint(nonEmptyBB);
        llvm::Value *totalBytes = emitBinaryOpValues(ast::BinaryOp::Mul, TypeRegistry::kI64, srcLen,
                                                     llvm::ConstantInt::get(i64Ty, elemSize));
        llvm::Function *allocFn = getOrEmitZoneAllocFn();
        llvm::Value *dstPtr = builder_.CreateCall(
            allocFn, {zPtr, totalBytes, llvm::ConstantInt::get(i64Ty, elemAlign)}, "zcp.dst");
        builder_.CreateMemCpy(dstPtr, llvm::MaybeAlign(elemAlign), srcPtr,
                              llvm::MaybeAlign(elemAlign), totalBytes);
        llvm::BasicBlock *copyEndBB = builder_.GetInsertBlock();
        builder_.CreateBr(doneBB);

        builder_.SetInsertPoint(doneBB);
        llvm::PHINode *ptrPhi = builder_.CreatePHI(ptrTy, 2, "zcp.res.ptr");
        ptrPhi->addIncoming(nullPtr, entryBB);
        ptrPhi->addIncoming(dstPtr, copyEndBB);

        llvm::Value *agg = llvm::PoisonValue::get(sliceStructTy_);
        agg = builder_.CreateInsertValue(agg, ptrPhi, 0);
        agg = builder_.CreateInsertValue(agg, srcLen, 1);
        return agg;
    }
    }
    return nullptr;
}

// ============================================================================
// Phase 15/16: Automatic Compiler Parallelization (Loop Outlining & Reductions)
// ============================================================================

llvm::Function *CodeGen::getOrDeclareParForFn() {
    if (parForFn_ != nullptr) {
        return parForFn_;
    }
    if (llvm::Function *existing = module_->getFunction("__stag_par_for")) {
        parForFn_ = existing;
        return parForFn_;
    }
    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *i32Ty = llvm::Type::getInt32Ty(ctx_);
    llvm::PointerType *ptrTy = llvm::PointerType::getUnqual(ctx_);
    // int32_t __stag_par_for(int64_t start, int64_t end, int64_t min_trips, int32_t mode,
    //                       int32_t loop_site_id, int32_t requested_threads, int32_t flags,
    //                       stag_par_worker_fn worker, void *env,
    //                       int64_t *reduce_buf, int32_t num_reductions)
    llvm::FunctionType *fnTy = llvm::FunctionType::get(
        i32Ty,
        {i64Ty, i64Ty, i64Ty, i32Ty, i32Ty, i32Ty, i32Ty, ptrTy, ptrTy, ptrTy, i32Ty},
        /*isVarArg=*/false);
    parForFn_ = llvm::Function::Create(fnTy, llvm::Function::ExternalLinkage, "__stag_par_for",
                                       module_.get());
    return parForFn_;
}

bool CodeGen::emitParallelLoop(const hir::LoopExpr &loopExpr) {
    if (!loopExpr.parCert.has_value() || !loopExpr.parCert->willParallelize ||
        !loopExpr.condition || !loopExpr.body || !currentHirFn_ || !currentLlvmFn_) {
        return false;
    }
    const hir::LoopParallelCert &cert = *loopExpr.parCert;
    if (cert.step < 1 || cert.reductions.size() > 16) {
        return false;
    }
    if (cert.counterVar >= localAllocas_.size() || localAllocas_[cert.counterVar] == nullptr) {
        return false;
    }
    const auto *condBin = std::get_if<hir::BinaryExpr>(&loopExpr.condition->node);
    const hir::Expr *boundNode =
        cert.explicitBoundExpr != nullptr
            ? cert.explicitBoundExpr
            : (condBin ? (cert.condCounterOnRhs ? condBin->lhs.get() : condBin->rhs.get())
                       : nullptr);
    if (!boundNode) {
        return false;
    }
    llvm::Type *cntLlvmTy = toLlvmType(cert.counterType);
    if (!cntLlvmTy || !cntLlvmTy->isIntegerTy() || cntLlvmTy->getIntegerBitWidth() > 64) {
        return false;
    }
    const bool isCollapsed = cert.isCollapsed2D && cert.innerLoopPtr != nullptr &&
                             cert.innerLoopPtr->body != nullptr &&
                             cert.innerInitExpr != nullptr && cert.innerBoundExpr != nullptr;
    for (const auto &r : cert.reductions) {
        if (r.local >= localAllocas_.size() || localAllocas_[r.local] == nullptr) {
            return false;
        }
        llvm::Type *rTy = toLlvmType(r.type);
        if (!rTy || !rTy->isIntegerTy() || rTy->getIntegerBitWidth() > 64) {
            return false;
        }
    }

    llvm::Type *i64Ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type *i32Ty = llvm::Type::getInt32Ty(ctx_);
    llvm::Type *voidTy = llvm::Type::getVoidTy(ctx_);
    llvm::PointerType *ptrTy = llvm::PointerType::getUnqual(ctx_);

    const unsigned cntBits = cntLlvmTy->getIntegerBitWidth();
    const bool cntUnsigned = types().isUnsignedInt(cert.counterType);
    const bool hasStride = (cert.step > 1);
    const bool hasInclusiveDone = (cert.inclusiveDoneVar != hir::kInvalidLocalId);
    const bool needNormalize =
        hasStride || cert.isDescending || (cntBits != 64) || cntUnsigned || isCollapsed ||
        hasInclusiveDone;
    llvm::Value *stepConst = llvm::ConstantInt::get(i64Ty, static_cast<uint64_t>(cert.step));

    // Helper: compute exact unsigned trip count in i64 for any (start, end, incl, desc, step, signedness)
    auto computeTrips64 = [&](llvm::Value *sVal, llvm::Value *eVal, llvm::Type *ty, bool isUnsigned,
                              bool isIncl, bool isDesc, int64_t stepVal,
                              const char *pfx) -> llvm::Value * {
        llvm::Value *hasAny = nullptr;
        if (isDesc) {
            if (isIncl) {
                hasAny = isUnsigned ? builder_.CreateICmpUGE(sVal, eVal, std::string(pfx) + ".any")
                                    : builder_.CreateICmpSGE(sVal, eVal, std::string(pfx) + ".any");
            } else {
                hasAny = isUnsigned ? builder_.CreateICmpUGT(sVal, eVal, std::string(pfx) + ".any")
                                    : builder_.CreateICmpSGT(sVal, eVal, std::string(pfx) + ".any");
            }
        } else {
            if (isIncl) {
                hasAny = isUnsigned ? builder_.CreateICmpULE(sVal, eVal, std::string(pfx) + ".any")
                                    : builder_.CreateICmpSLE(sVal, eVal, std::string(pfx) + ".any");
            } else {
                hasAny = isUnsigned ? builder_.CreateICmpULT(sVal, eVal, std::string(pfx) + ".any")
                                    : builder_.CreateICmpSLT(sVal, eVal, std::string(pfx) + ".any");
            }
        }
        llvm::Value *dist = isDesc
                                ? builder_.CreateSub(sVal, eVal, std::string(pfx) + ".dist")
                                : builder_.CreateSub(eVal, sVal, std::string(pfx) + ".dist");
        llvm::Value *dist64 =
            (ty->getIntegerBitWidth() < 64)
                ? builder_.CreateZExt(dist, i64Ty, std::string(pfx) + ".dist64")
                : dist;
        llvm::Value *stepC = llvm::ConstantInt::get(i64Ty, static_cast<uint64_t>(stepVal));
        llvm::Value *cnt = nullptr;
        if (isIncl) {
            llvm::Value *q = (stepVal > 1)
                                 ? builder_.CreateUDiv(dist64, stepC, std::string(pfx) + ".q")
                                 : dist64;
            cnt = builder_.CreateAdd(q, llvm::ConstantInt::get(i64Ty, 1), std::string(pfx) + ".cnt");
        } else {
            llvm::Value *dm1 =
                builder_.CreateSub(dist64, llvm::ConstantInt::get(i64Ty, 1),
                                   std::string(pfx) + ".dm1");
            llvm::Value *q = (stepVal > 1)
                                 ? builder_.CreateUDiv(dm1, stepC, std::string(pfx) + ".q")
                                 : dm1;
            cnt = builder_.CreateAdd(q, llvm::ConstantInt::get(i64Ty, 1), std::string(pfx) + ".cnt");
        }
        return builder_.CreateSelect(hasAny, cnt, llvm::ConstantInt::get(i64Ty, 0),
                                     std::string(pfx) + ".trips");
    };

    // 1. Evaluate start & end bounds in the caller
    llvm::Value *rawStart =
        builder_.CreateLoad(cntLlvmTy, localAllocas_[cert.counterVar], "par.start");
    llvm::Value *rawEnd = emitExpr(*boundNode);
    if (isTerminated() || !rawEnd) {
        return true;
    }

    llvm::Value *dispatchStart = nullptr;
    llvm::Value *dispatchEnd = nullptr;
    llvm::Value *outerTrips = nullptr;
    llvm::Value *startVal64 =
        (cntBits < 64)
            ? (cntUnsigned ? builder_.CreateZExt(rawStart, i64Ty, "par.start.zext")
                           : builder_.CreateSExt(rawStart, i64Ty, "par.start.sext"))
            : rawStart;
    llvm::Value *innerStartVal = nullptr;
    llvm::Value *innerTrips = nullptr;

    if (isCollapsed) {
        outerTrips = computeTrips64(rawStart, rawEnd, cntLlvmTy, false, cert.isInclusive, false, 1,
                                    "par.out");
        innerStartVal = emitExpr(*cert.innerInitExpr);
        if (isTerminated() || !innerStartVal) return true;
        llvm::Value *innerRawEnd = emitExpr(*cert.innerBoundExpr);
        if (isTerminated() || !innerRawEnd) return true;
        innerTrips = computeTrips64(innerStartVal, innerRawEnd, i64Ty, false, cert.innerIsInclusive,
                                    false, 1, "par.in");
        llvm::Value *totalTrips = builder_.CreateMul(outerTrips, innerTrips, "par.2d.trips");
        dispatchStart = llvm::ConstantInt::get(i64Ty, 0);
        dispatchEnd = totalTrips;
    } else if (needNormalize) {
        outerTrips = computeTrips64(rawStart, rawEnd, cntLlvmTy, cntUnsigned, cert.isInclusive,
                                    cert.isDescending, cert.step,
                                    hasStride ? "par.stride" : "par.norm");
        if (hasStride) {
            outerTrips->setName("par.stride.n");
        }
        dispatchStart = llvm::ConstantInt::get(i64Ty, 0);
        dispatchEnd = outerTrips;
    } else {
        llvm::Value *endVal = rawEnd;
        if (cert.isInclusive) {
            if (options_.runtimeChecks) {
                llvm::Value *isMax = builder_.CreateICmpEQ(
                    rawEnd, llvm::ConstantInt::get(i64Ty, std::numeric_limits<int64_t>::max()),
                    "par.incl.ismax");
                emitTrapIf(isMax, "par.incl.ovf");
            }
            endVal = builder_.CreateAdd(rawEnd, llvm::ConstantInt::get(i64Ty, 1), "par.end.excl");
        }
        dispatchStart = rawStart;
        dispatchEnd = endVal;
    }

    // 2. Pack captured outer locals by pointer into stack-allocated %par.env struct
    //    Extra i64 trailing fields:
    //    - collapsed2D: [outerStart, innerStart, innerTrips]
    //    - normalized 1D: [startVal64]
    std::vector<hir::LocalId> capturedNonZst;
    capturedNonZst.reserve(cert.capturedOuterLocals.size());
    for (hir::LocalId lid : cert.capturedOuterLocals) {
        if (lid < localAllocas_.size() && localAllocas_[lid] != nullptr) {
            capturedNonZst.push_back(lid);
        }
    }

    const unsigned extraI64Fields = isCollapsed ? 3U : (needNormalize ? 1U : 0U);
    llvm::StructType *envStructTy = nullptr;
    llvm::Value *envPtr = llvm::ConstantPointerNull::get(ptrTy);
    if (!capturedNonZst.empty() || extraI64Fields > 0) {
        std::vector<llvm::Type *> envFields(capturedNonZst.size(), ptrTy);
        for (unsigned k = 0; k < extraI64Fields; ++k) {
            envFields.push_back(i64Ty);
        }
        envStructTy = llvm::StructType::get(ctx_, envFields);
        llvm::AllocaInst *envAlloca =
            createEntryAlloca(currentLlvmFn_, envStructTy, "par.env");
        for (size_t i = 0; i < capturedNonZst.size(); ++i) {
            llvm::Value *fldPtr = builder_.CreateStructGEP(
                envStructTy, envAlloca, static_cast<unsigned>(i), "par.env.slot");
            builder_.CreateStore(localAllocas_[capturedNonZst[i]], fldPtr);
        }
        const unsigned baseIdx = static_cast<unsigned>(capturedNonZst.size());
        if (isCollapsed) {
            builder_.CreateStore(
                startVal64,
                builder_.CreateStructGEP(envStructTy, envAlloca, baseIdx, "par.env.ostart"));
            builder_.CreateStore(
                innerStartVal,
                builder_.CreateStructGEP(envStructTy, envAlloca, baseIdx + 1U, "par.env.istart"));
            builder_.CreateStore(
                innerTrips,
                builder_.CreateStructGEP(envStructTy, envAlloca, baseIdx + 2U, "par.env.itrips"));
        } else if (needNormalize) {
            builder_.CreateStore(
                startVal64,
                builder_.CreateStructGEP(envStructTy, envAlloca, baseIdx, "par.env.base"));
        }
        envPtr = envAlloca;
    }

    // 3. Allocate 128-byte cache-line-aligned per-worker reduction buffer when needed
    //    Layout: 64 workers * 16 i64 slots (STAG_PAR_REDUCE_STRIDE = 16, 128 bytes/worker)
    constexpr uint64_t kMaxWorkers = 64ULL;
    constexpr uint64_t kReduceStride = 16ULL;
    llvm::Value *reduceBufPtr = llvm::ConstantPointerNull::get(ptrTy);
    if (!cert.reductions.empty()) {
        llvm::ArrayType *redBufTy = llvm::ArrayType::get(i64Ty, kMaxWorkers * kReduceStride);
        llvm::AllocaInst *redBufAlloca =
            createEntryAlloca(currentLlvmFn_, redBufTy, "par.reduce.buf");
        redBufAlloca->setAlignment(llvm::Align(128));
        reduceBufPtr = redBufAlloca;
    }

    // 4. Create the outlined worker function:
    //    void worker(i64 chunk_start, i64 chunk_end, i32 init_reduce, ptr env, ptr reduce_out)
    llvm::FunctionType *workerFnTy =
        llvm::FunctionType::get(voidTy, {i64Ty, i64Ty, i32Ty, ptrTy, ptrTy}, false);
    const std::string workerName = "__stag_par_worker_" + currentHirFn_->irName + "_" +
                                   std::to_string(nextParWorkerId_++);
    llvm::Function *workerFn = llvm::Function::Create(
        workerFnTy, llvm::Function::InternalLinkage, workerName, module_.get());
    workerFn->setDoesNotThrow();

    llvm::Argument *chunkStartArg = workerFn->getArg(0);
    llvm::Argument *chunkEndArg = workerFn->getArg(1);
    llvm::Argument *initReduceArg = workerFn->getArg(2);
    llvm::Argument *envArg = workerFn->getArg(3);
    llvm::Argument *reduceOutArg = workerFn->getArg(4);
    chunkStartArg->setName("chunk.start");
    chunkEndArg->setName("chunk.end");
    initReduceArg->setName("init.reduce");
    envArg->setName("env");
    reduceOutArg->setName("reduce.out");

    // Save all caller CodeGen state (especially debug scope & location for DWARF verifier!)
    llvm::Function *savedLlvmFn = currentLlvmFn_;
    llvm::BasicBlock *savedInsertBlock = builder_.GetInsertBlock();
    const llvm::DebugLoc savedDebugLoc = builder_.getCurrentDebugLocation();
    llvm::DIScope *savedDIScope = currentDIScope_;
    llvm::Value *savedSRetPtr = currentSRetPtr_;
    auto savedAllocas = localAllocas_;
    auto savedDropFlags = localDropFlags_;
    auto savedLoopTargets = loopTargets_;
    auto savedDeferStack = deferStack_;
    const bool savedInParWorker = inParallelWorker_;

    // Switch CodeGen into the outlined worker function
    currentLlvmFn_ = workerFn;
    builder_.SetCurrentDebugLocation(llvm::DebugLoc());
    currentDIScope_ = nullptr;
    currentSRetPtr_ = nullptr;
    inParallelWorker_ = true;
    loopTargets_.clear();
    dispatchTargets_.clear();
    deferStack_.clear();
    deferStack_.emplace_back();
    localAllocas_.assign(currentHirFn_->locals.size(), nullptr);
    localDropFlags_.assign(currentHirFn_->locals.size(), nullptr);

    llvm::BasicBlock *wEntry = llvm::BasicBlock::Create(ctx_, "entry", workerFn);
    builder_.SetInsertPoint(wEntry);

    // Emit sound range assumption for LLVM IndVarSimplify / bounds-check hoisting in checked workers:
    // ParRuntime always splits [start, end) into sub-intervals [chunk_start, chunk_end) with
    // chunk_start >= start (or >= 0 when normalized/collapsed).
    if (needNormalize || isCollapsed) {
        builder_.CreateAssumption(builder_.CreateICmpSGE(
            chunkStartArg, llvm::ConstantInt::get(i64Ty, 0), "par.cs.nonneg"));
    } else if (cert.constStart.has_value() && *cert.constStart >= 0) {
        builder_.CreateAssumption(builder_.CreateICmpSGE(
            chunkStartArg,
            llvm::ConstantInt::get(i64Ty, static_cast<uint64_t>(*cert.constStart)),
            "par.cs.ge.start"));
    }

    // 4a. Unpack captured outer locals from %env.
    //     For read-only scalar / pointer / slice / str handles whose address is never taken in
    //     the loop body, copy the handle ONCE into a fresh worker-local alloca so LLVM mem2reg /
    //     SROA promotes them to SSA registers (zero env reloads & full SIMD vectorization!).
    //     Fixed arrays, structs/tuples, zones, and address-taken locals keep the parent pointer.
    std::vector<bool> addrTakenInWorker(currentHirFn_->locals.size(), false);
    {
        const hir::Expr &scanRoot = isCollapsed ? *cert.innerLoopPtr->body : *loopExpr.body;
        auto scanAddrTaken = [&](const hir::Expr &e, auto &&self) -> void {
            std::visit(
                [&](const auto &n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (n.operand) {
                            if (const auto *lr = std::get_if<hir::LocalRef>(&n.operand->node)) {
                                if (lr->local < addrTakenInWorker.size()) {
                                    addrTakenInWorker[lr->local] = true;
                                }
                            }
                            self(*n.operand, self);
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
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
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
                    }
                },
                e.node);
        };
        scanAddrTaken(scanRoot, scanAddrTaken);
    }

    llvm::Value *workerBaseStart = nullptr;
    llvm::Value *workerInnerStart = nullptr;
    llvm::Value *workerInnerTrips = nullptr;
    if (envStructTy != nullptr) {
        for (size_t i = 0; i < capturedNonZst.size(); ++i) {
            const hir::LocalId lid = capturedNonZst[i];
            llvm::Value *fldPtr = builder_.CreateStructGEP(
                envStructTy, envArg, static_cast<unsigned>(i), "env.gep");
            llvm::Value *outerPtr = builder_.CreateLoad(ptrTy, fldPtr, "env.ptr");
            const TypeId capTy = currentHirFn_->locals[lid].type;
            const bool canCacheByValue =
                (lid < addrTakenInWorker.size() && !addrTakenInWorker[lid]) &&
                (types().isConcreteInt(capTy) || types().isConcreteFloat(capTy) ||
                 capTy == TypeRegistry::kBool || types().isPointer(capTy) ||
                 types().isSlice(capTy) || types().isStr(capTy));
            if (canCacheByValue) {
                llvm::Type *capLlvmTy = toLlvmType(capTy);
                llvm::AllocaInst *localCopy = createEntryAlloca(
                    workerFn, capLlvmTy, currentHirFn_->locals[lid].name + ".cap");
                llvm::Value *capVal = builder_.CreateLoad(
                    capLlvmTy, outerPtr, currentHirFn_->locals[lid].name + ".cap.val");
                builder_.CreateStore(capVal, localCopy);
                localAllocas_[lid] = localCopy;
            } else {
                localAllocas_[lid] = outerPtr;
            }
        }
        const unsigned baseIdx = static_cast<unsigned>(capturedNonZst.size());
        if (isCollapsed) {
            workerBaseStart = builder_.CreateLoad(
                i64Ty,
                builder_.CreateStructGEP(envStructTy, envArg, baseIdx, "env.ostart.gep"),
                "env.ostart");
            workerInnerStart = builder_.CreateLoad(
                i64Ty,
                builder_.CreateStructGEP(envStructTy, envArg, baseIdx + 1U, "env.istart.gep"),
                "env.istart");
            workerInnerTrips = builder_.CreateLoad(
                i64Ty,
                builder_.CreateStructGEP(envStructTy, envArg, baseIdx + 2U, "env.itrips.gep"),
                "env.itrips");
        } else if (needNormalize) {
            workerBaseStart = builder_.CreateLoad(
                i64Ty,
                builder_.CreateStructGEP(envStructTy, envArg, baseIdx, "env.base.gep"),
                "env.base");
        }
    }

    // 4b. Allocate worker-private induction counter(s)
    llvm::AllocaInst *wCounterAlloca = createEntryAlloca(workerFn, cntLlvmTy, "par.iv");
    llvm::AllocaInst *wTripAlloca = nullptr;
    llvm::AllocaInst *wInnerCounterAlloca = nullptr;
    llvm::AllocaInst *wInnerIdxAlloca = nullptr;
    if (isCollapsed) {
        wTripAlloca = createEntryAlloca(workerFn, i64Ty, "par.trip");
        builder_.CreateStore(chunkStartArg, wTripAlloca);
        wInnerCounterAlloca = createEntryAlloca(workerFn, i64Ty, "par.inner.iv");
        wInnerIdxAlloca = createEntryAlloca(workerFn, i64Ty, "par.inner.idx");
        localAllocas_[cert.counterVar] = wCounterAlloca;
        localAllocas_[cert.innerCounterVar] = wInnerCounterAlloca;
    } else if (needNormalize) {
        llvm::Value *scaledStart =
            hasStride ? builder_.CreateMul(chunkStartArg, stepConst, "par.iv.scaled")
                      : static_cast<llvm::Value *>(chunkStartArg);
        llvm::Value *initIv64 =
            cert.isDescending ? builder_.CreateSub(workerBaseStart, scaledStart, "par.iv.init64")
                              : builder_.CreateAdd(workerBaseStart, scaledStart, "par.iv.init64");
        llvm::Value *initIv =
            (cntBits < 64) ? builder_.CreateTrunc(initIv64, cntLlvmTy, "par.iv.init") : initIv64;
        builder_.CreateStore(initIv, wCounterAlloca);
        wTripAlloca = createEntryAlloca(workerFn, i64Ty, "par.trip");
        builder_.CreateStore(chunkStartArg, wTripAlloca);
        localAllocas_[cert.counterVar] = wCounterAlloca;
    } else {
        builder_.CreateStore(chunkStartArg, wCounterAlloca);
        localAllocas_[cert.counterVar] = wCounterAlloca;
    }

    // 4c. Allocate worker-private reduction accumulators:
    //     - init_reduce != 0 -> initialize to exact monoid identity
    //     - init_reduce == 0 -> resume from reduce_out[rIdx] (for guided dynamic stolen chunks!)
    std::vector<llvm::AllocaInst *> redSlots;
    redSlots.reserve(cert.reductions.size());
    for (const auto &r : cert.reductions) {
        llvm::Type *rTy = toLlvmType(r.type);
        llvm::AllocaInst *rSlot = createEntryAlloca(workerFn, rTy, "par.red." + r.localName);
        localAllocas_[r.local] = rSlot;
        redSlots.push_back(rSlot);
    }
    if (!cert.reductions.empty()) {
        llvm::BasicBlock *wInitIdBB = llvm::BasicBlock::Create(ctx_, "par.red.init", workerFn);
        llvm::BasicBlock *wLoadPrevBB = llvm::BasicBlock::Create(ctx_, "par.red.resume", workerFn);
        llvm::BasicBlock *wAfterInitBB = llvm::BasicBlock::Create(ctx_, "par.red.ready", workerFn);
        llvm::Value *isFirst =
            builder_.CreateICmpNE(initReduceArg, llvm::ConstantInt::get(i32Ty, 0), "par.first");
        builder_.CreateCondBr(isFirst, wInitIdBB, wLoadPrevBB);

        builder_.SetInsertPoint(wInitIdBB);
        for (size_t rIdx = 0; rIdx < cert.reductions.size(); ++rIdx) {
            const auto &r = cert.reductions[rIdx];
            llvm::Type *rTy = toLlvmType(r.type);
            const unsigned bits = rTy->getIntegerBitWidth();
            const bool isSigned = types().isSignedInt(r.type);
            llvm::Constant *identity = nullptr;
            switch (r.op) {
            case hir::ReductionOpKind::Add:
            case hir::ReductionOpKind::BitOr:
            case hir::ReductionOpKind::BitXor:
            case hir::ReductionOpKind::BoolOr:
                identity = llvm::ConstantInt::get(rTy, 0);
                break;
            case hir::ReductionOpKind::Mul:
            case hir::ReductionOpKind::BoolAnd:
                identity = llvm::ConstantInt::get(rTy, 1);
                break;
            case hir::ReductionOpKind::BitAnd:
                identity = llvm::ConstantInt::getAllOnesValue(rTy);
                break;
            case hir::ReductionOpKind::Min:
                identity = llvm::ConstantInt::get(
                    ctx_, isSigned ? llvm::APInt::getSignedMaxValue(bits)
                                   : llvm::APInt::getMaxValue(bits));
                break;
            case hir::ReductionOpKind::Max:
                identity = llvm::ConstantInt::get(
                    ctx_, isSigned ? llvm::APInt::getSignedMinValue(bits)
                                   : llvm::APInt::getZero(bits));
                break;
            }
            builder_.CreateStore(identity, redSlots[rIdx]);
        }
        builder_.CreateBr(wAfterInitBB);

        builder_.SetInsertPoint(wLoadPrevBB);
        for (size_t rIdx = 0; rIdx < cert.reductions.size(); ++rIdx) {
            const auto &r = cert.reductions[rIdx];
            llvm::Type *rTy = toLlvmType(r.type);
            llvm::Value *inSlot = builder_.CreateInBoundsGEP(
                i64Ty, reduceOutArg, llvm::ConstantInt::get(i64Ty, rIdx), "par.red.in");
            llvm::Value *prev64 = builder_.CreateLoad(i64Ty, inSlot, "par.red.prev64");
            llvm::Value *prevVal = (rTy->getIntegerBitWidth() < 64)
                                       ? builder_.CreateTrunc(prev64, rTy, "par.red.prev")
                                       : prev64;
            builder_.CreateStore(prevVal, redSlots[rIdx]);
        }
        builder_.CreateBr(wAfterInitBB);

        builder_.SetInsertPoint(wAfterInitBB);
    }

    // 4d. Collect all loop-private locals referenced/declared inside worker body
    std::vector<hir::LocalId> bodyLocals;
    std::vector<bool> bodyLocalSeen(currentHirFn_->locals.size(), false);
    auto markBodyLocal = [&](hir::LocalId lid) {
        if (lid < bodyLocalSeen.size() && !bodyLocalSeen[lid] && localAllocas_[lid] == nullptr) {
            bodyLocalSeen[lid] = true;
            bodyLocals.push_back(lid);
        }
    };
    auto collectBodyLocals = [&](const hir::Expr &e, auto &&self) -> void {
        std::visit(
            [&](const auto &n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::LocalRef>) {
                    markBodyLocal(n.local);
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    for (const auto &st : n.stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            markBodyLocal(b->local);
                            if (b->init) self(*b->init, self);
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (es->expr) self(*es->expr, self);
                        } else if (const auto *df = std::get_if<hir::DeferStmt>(&st.node)) {
                            if (df->action) self(*df->action, self);
                        }
                    }
                    if (n.tail) self(*n.tail, self);
                } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                    markBodyLocal(n.handleLocal);
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                    markBodyLocal(n.handleLocal);
                    if (n.arg0) self(*n.arg0, self);
                    if (n.arg1) self(*n.arg1, self);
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
                        if (arm.tupleBindLocal.has_value()) markBodyLocal(*arm.tupleBindLocal);
                        for (const auto &[_, lid] : arm.recordFieldBinds) markBodyLocal(lid);
                        if (arm.body) self(*arm.body, self);
                    }
                } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                    if (n.condition) self(*n.condition, self);
                    if (n.body) self(*n.body, self);
                } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                    if (n.value) self(*n.value, self);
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
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                    if (n.base) self(*n.base, self);
                    if (n.offset) self(*n.offset, self);
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    for (const auto &a : n.args) {
                        if (a) self(*a, self);
                    }
                }
            },
            e.node);
    };
    const hir::Expr &workerBodyExpr = isCollapsed ? *cert.innerLoopPtr->body : *loopExpr.body;
    if (isCollapsed && cert.inductionVar != cert.counterVar) {
        markBodyLocal(cert.inductionVar);
    }
    collectBodyLocals(workerBodyExpr, collectBodyLocals);
    std::sort(bodyLocals.begin(), bodyLocals.end());

    for (hir::LocalId lid : bodyLocals) {
        const auto &loc = currentHirFn_->locals[lid];
        const bool locNeedsDrop = hirProgram_->needsDrop(loc.type);
        if (!types().isZeroSized(loc.type)) {
            llvm::AllocaInst *slot =
                createEntryAlloca(workerFn, toLlvmType(loc.type), loc.name);
            if (types().isZone(loc.type)) {
                slot->setAlignment(llvm::Align(16));
            }
            localAllocas_[lid] = slot;
        } else if (locNeedsDrop) {
            localAllocas_[lid] = createEntryAlloca(workerFn, llvm::Type::getInt8Ty(ctx_),
                                                   loc.name + ".zst");
        }
        if (locNeedsDrop && loc.dropElision == hir::DropElision::Dynamic) {
            llvm::AllocaInst *flag = createEntryAlloca(workerFn, llvm::Type::getInt1Ty(ctx_),
                                                       loc.name + ".dropflag");
            builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), flag);
            localDropFlags_[lid] = flag;
        }
    }

    // 4e. Emit worker chunk loop (flat 1D OR division-free incremental 2D collapsed!)
    llvm::BasicBlock *wCondBB = llvm::BasicBlock::Create(ctx_, "par.cond", workerFn);
    llvm::BasicBlock *wBodyBB = llvm::BasicBlock::Create(ctx_, "par.body", workerFn);
    llvm::BasicBlock *wWrapBB =
        isCollapsed ? llvm::BasicBlock::Create(ctx_, "par.2d.wrap", workerFn) : nullptr;
    llvm::BasicBlock *wExitBB = llvm::BasicBlock::Create(ctx_, "par.exit", workerFn);

    if (isCollapsed) {
        llvm::BasicBlock *wPrepBB = llvm::BasicBlock::Create(ctx_, "par.2d.prep", workerFn);
        llvm::Value *hasWork = builder_.CreateICmpSLT(chunkStartArg, chunkEndArg, "par.2d.haswork");
        builder_.CreateCondBr(hasWork, wPrepBB, wExitBB);

        // Compute initial (i, j) ONCE per chunk; hot loop uses 0 divisions!
        builder_.SetInsertPoint(wPrepBB);
        llvm::Value *initOutK = builder_.CreateUDiv(chunkStartArg, workerInnerTrips, "par.2d.i0");
        llvm::Value *initInK = builder_.CreateURem(chunkStartArg, workerInnerTrips, "par.2d.j0");
        builder_.CreateStore(builder_.CreateAdd(workerBaseStart, initOutK, "par.2d.iv0"),
                             wCounterAlloca);
        builder_.CreateStore(builder_.CreateAdd(workerInnerStart, initInK, "par.2d.jv0"),
                             wInnerCounterAlloca);
        builder_.CreateStore(initInK, wInnerIdxAlloca);
        builder_.CreateBr(wCondBB);
    } else {
        builder_.CreateBr(wCondBB);
    }

    builder_.SetInsertPoint(wCondBB);
    llvm::Value *curCheck =
        builder_.CreateLoad(i64Ty, needNormalize ? wTripAlloca : wCounterAlloca, "par.cur");
    llvm::Value *hasMore = builder_.CreateICmpSLT(curCheck, chunkEndArg, "par.more");
    builder_.CreateCondBr(hasMore, wBodyBB, wExitBB);

    if (isCollapsed) {
        loopTargets_.push_back(LoopTarget{cert.collapsedInnerLoopId, wWrapBB, wExitBB,
                                          TypeRegistry::kUnit, deferStack_.size(), {}});
    } else {
        loopTargets_.push_back(
            LoopTarget{loopExpr.id, wCondBB, wExitBB, TypeRegistry::kUnit, deferStack_.size(), {}});
    }

    builder_.SetInsertPoint(wBodyBB);
    if (needNormalize) {
        llvm::Value *nextTrip =
            builder_.CreateAdd(curCheck, llvm::ConstantInt::get(i64Ty, 1), "par.trip.next");
        builder_.CreateStore(nextTrip, wTripAlloca);
    }
    if (isCollapsed && cert.inductionVar != cert.counterVar &&
        localAllocas_[cert.inductionVar] != nullptr) {
        llvm::Value *curOuterIv = builder_.CreateLoad(i64Ty, wCounterAlloca, "par.2d.cur.i");
        builder_.CreateStore(curOuterIv, localAllocas_[cert.inductionVar]);
    }
    const size_t blocksBeforeBody = workerFn->size();
    (void)emitExpr(workerBodyExpr);
    llvm::Instruction *wBackedge = nullptr;
    if (isCollapsed) {
        if (!isTerminated()) {
            builder_.CreateBr(wWrapBB);
        }
        builder_.SetInsertPoint(wWrapBB);
        llvm::Value *curInIdx = builder_.CreateLoad(i64Ty, wInnerIdxAlloca, "par.2d.jidx");
        llvm::Value *nextInIdx =
            builder_.CreateAdd(curInIdx, llvm::ConstantInt::get(i64Ty, 1), "par.2d.jnext");
        llvm::Value *wrapped = builder_.CreateICmpEQ(nextInIdx, workerInnerTrips, "par.2d.wrap");
        builder_.CreateStore(
            builder_.CreateSelect(wrapped, llvm::ConstantInt::get(i64Ty, 0), nextInIdx,
                                  "par.2d.jidx.upd"),
            wInnerIdxAlloca);
        llvm::Value *curInCnt = builder_.CreateLoad(i64Ty, wInnerCounterAlloca, "par.2d.jcnt");
        builder_.CreateStore(
            builder_.CreateSelect(wrapped, workerInnerStart, curInCnt, "par.2d.jcnt.upd"),
            wInnerCounterAlloca);
        llvm::Value *curOutCnt = builder_.CreateLoad(i64Ty, wCounterAlloca, "par.2d.icnt");
        llvm::Value *nextOutCnt =
            builder_.CreateAdd(curOutCnt, llvm::ConstantInt::get(i64Ty, 1), "par.2d.inext");
        builder_.CreateStore(
            builder_.CreateSelect(wrapped, nextOutCnt, curOutCnt, "par.2d.icnt.upd"),
            wCounterAlloca);
        wBackedge = builder_.CreateBr(wCondBB);
    } else if (!isTerminated()) {
        wBackedge = builder_.CreateBr(wCondBB);
    }

    // Tag chunk loop with LLVM parallel_accesses + @vectorize/@unroll hints so each worker
    // auto-vectorizes at full native SIMD width!
    if (wBackedge != nullptr) {
        llvm::SmallVector<llvm::Metadata *, 6> mdOps;
        mdOps.push_back(nullptr);
        llvm::MDNode *accessGroup = nullptr;
        if (cert.kind == hir::ParallelKind::Independent) {
            accessGroup = llvm::MDNode::getDistinct(ctx_, {});
            mdOps.push_back(llvm::MDNode::get(
                ctx_, {llvm::MDString::get(ctx_, "llvm.loop.parallel_accesses"), accessGroup}));
        }
        if (!inCriticalCodeGen_ && loopExpr.hints.vecHint == hir::VecHintKind::Vectorize &&
            loopExpr.hints.vecSource == hir::HintSource::Manual) {
            mdOps.push_back(llvm::MDNode::get(
                ctx_,
                {llvm::MDString::get(ctx_, "llvm.loop.vectorize.enable"),
                 llvm::ConstantAsMetadata::get(llvm::ConstantInt::getTrue(ctx_))}));
        } else if (loopExpr.hints.vecHint == hir::VecHintKind::NoVectorize) {
            mdOps.push_back(llvm::MDNode::get(
                ctx_,
                {llvm::MDString::get(ctx_, "llvm.loop.vectorize.enable"),
                 llvm::ConstantAsMetadata::get(llvm::ConstantInt::getFalse(ctx_))}));
        }
        if (!inCriticalCodeGen_ && loopExpr.hints.unrollSource == hir::HintSource::Manual) {
            if (loopExpr.hints.unrollHint == hir::UnrollHintKind::Full) {
                mdOps.push_back(llvm::MDNode::get(
                    ctx_, {llvm::MDString::get(ctx_, "llvm.loop.unroll.full")}));
            } else if (loopExpr.hints.unrollHint == hir::UnrollHintKind::Count &&
                       loopExpr.hints.unrollCount > 0) {
                const uint32_t cappedCount =
                    static_cast<uint32_t>(std::min<int64_t>(loopExpr.hints.unrollCount, 64));
                mdOps.push_back(llvm::MDNode::get(
                    ctx_,
                    {llvm::MDString::get(ctx_, "llvm.loop.unroll.count"),
                     llvm::ConstantAsMetadata::get(llvm::ConstantInt::get(
                         llvm::Type::getInt32Ty(ctx_), cappedCount))}));
            } else if (loopExpr.hints.unrollHint == hir::UnrollHintKind::Disable) {
                mdOps.push_back(llvm::MDNode::get(
                    ctx_, {llvm::MDString::get(ctx_, "llvm.loop.unroll.disable")}));
            }
        }
        if (mdOps.size() > 1) {
            llvm::MDNode *loopMd = llvm::MDNode::getDistinct(ctx_, mdOps);
            loopMd->replaceOperandWith(0, loopMd);
            wBackedge->setMetadata(llvm::LLVMContext::MD_loop, loopMd);
        }
        if (accessGroup != nullptr) {
            size_t bbIdx = 0;
            for (llvm::BasicBlock &bb : *workerFn) {
                if (bbIdx + 1 >= blocksBeforeBody) {
                    for (llvm::Instruction &inst : bb) {
                        if (auto *ld = llvm::dyn_cast<llvm::LoadInst>(&inst)) {
                            if (!llvm::isa<llvm::AllocaInst>(ld->getPointerOperand())) {
                                ld->setMetadata(llvm::LLVMContext::MD_access_group, accessGroup);
                            }
                        } else if (auto *st = llvm::dyn_cast<llvm::StoreInst>(&inst)) {
                            if (!llvm::isa<llvm::AllocaInst>(st->getPointerOperand())) {
                                st->setMetadata(llvm::LLVMContext::MD_access_group, accessGroup);
                            }
                        }
                    }
                }
                ++bbIdx;
            }
        }
    }

    loopTargets_.pop_back();

    // 4f. Worker exit: publish per-worker partial reduction values into reduce_out[0..k-1]
    builder_.SetInsertPoint(wExitBB);
    for (size_t rIdx = 0; rIdx < cert.reductions.size(); ++rIdx) {
        const auto &r = cert.reductions[rIdx];
        llvm::Type *rTy = toLlvmType(r.type);
        llvm::Value *partVal = builder_.CreateLoad(rTy, localAllocas_[r.local], "par.red.part");
        llvm::Value *part64 = partVal;
        if (rTy->getIntegerBitWidth() < 64) {
            part64 = types().isSignedInt(r.type) ? builder_.CreateSExt(partVal, i64Ty, "par.sext")
                                                 : builder_.CreateZExt(partVal, i64Ty, "par.zext");
        }
        llvm::Value *outSlot = builder_.CreateInBoundsGEP(
            i64Ty, reduceOutArg, llvm::ConstantInt::get(i64Ty, rIdx), "par.red.out");
        builder_.CreateStore(part64, outSlot);
    }
    emitDefersDownTo(0);
    builder_.CreateRetVoid();

    // 5. Restore caller CodeGen state
    currentLlvmFn_ = savedLlvmFn;
    localAllocas_ = std::move(savedAllocas);
    localDropFlags_ = std::move(savedDropFlags);
    loopTargets_ = std::move(savedLoopTargets);
    deferStack_ = std::move(savedDeferStack);
    currentSRetPtr_ = savedSRetPtr;
    inParallelWorker_ = savedInParWorker;
    currentDIScope_ = savedDIScope;
    builder_.SetInsertPoint(savedInsertBlock);
    builder_.SetCurrentDebugLocation(savedDebugLoc);

    // 6. Dispatch via __stag_par_for in caller
    int32_t modeCode = 1; // Auto
    if (options_.parMode == hir::ParMode::Force) {
        modeCode = 2;
    } else if (options_.parMode == hir::ParMode::Autotune) {
        modeCode = 3;
    }
    const int32_t parFlags = cert.isIrregular ? 1 : 0; // bit0 = STAG_PAR_FLAG_GUIDED

    llvm::Function *parForFn = getOrDeclareParForFn();
    llvm::Value *numWorkers = builder_.CreateCall(
        parForFn,
        {dispatchStart, dispatchEnd,
         llvm::ConstantInt::get(i64Ty, cert.minTripsThreshold),
         llvm::ConstantInt::getSigned(i32Ty, modeCode),
         llvm::ConstantInt::get(i32Ty, static_cast<uint64_t>(cert.parSiteId)),
         llvm::ConstantInt::getSigned(i32Ty, options_.parThreads),
         llvm::ConstantInt::getSigned(i32Ty, parFlags), workerFn, envPtr, reduceBufPtr,
         llvm::ConstantInt::get(i32Ty, static_cast<uint64_t>(cert.reductions.size()))},
        "par.nworkers");

    // 7. Update caller counterVar to match exact post-loop sequential value
    if (needNormalize) {
        llvm::Value *adv64 =
            hasStride ? builder_.CreateMul(outerTrips, stepConst, "par.iv.adv") : outerTrips;
        llvm::Value *advCnt =
            (cntBits < 64) ? builder_.CreateTrunc(adv64, cntLlvmTy, "par.iv.adv.t") : adv64;
        llvm::Value *finalIv = cert.isDescending
                                   ? builder_.CreateSub(rawStart, advCnt, "par.iv.final")
                                   : builder_.CreateAdd(rawStart, advCnt, "par.iv.final");
        builder_.CreateStore(finalIv, localAllocas_[cert.counterVar]);
        if (hasInclusiveDone && cert.inclusiveDoneVar < localAllocas_.size() &&
            localAllocas_[cert.inclusiveDoneVar] != nullptr) {
            builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_),
                                 localAllocas_[cert.inclusiveDoneVar]);
        }
    } else {
        llvm::Value *ranAny = builder_.CreateICmpSLT(rawStart, dispatchEnd, "par.ran");
        llvm::Value *finalIv =
            builder_.CreateSelect(ranAny, dispatchEnd, rawStart, "par.iv.final");
        builder_.CreateStore(finalIv, localAllocas_[cert.counterVar]);
    }

    // 8. Deterministically fold per-worker partial reductions in ascending worker order 0..W-1
    if (!cert.reductions.empty()) {
        llvm::BasicBlock *foldFromBB = builder_.GetInsertBlock();
        llvm::BasicBlock *foldCondBB =
            llvm::BasicBlock::Create(ctx_, "par.fold.cond", currentLlvmFn_);
        llvm::BasicBlock *foldBodyBB =
            llvm::BasicBlock::Create(ctx_, "par.fold.body", currentLlvmFn_);
        llvm::BasicBlock *foldExitBB =
            llvm::BasicBlock::Create(ctx_, "par.fold.exit", currentLlvmFn_);

        builder_.CreateBr(foldCondBB);

        builder_.SetInsertPoint(foldCondBB);
        llvm::PHINode *wIdx = builder_.CreatePHI(i32Ty, 2, "par.fold.w");
        wIdx->addIncoming(llvm::ConstantInt::get(i32Ty, 0), foldFromBB);
        llvm::Value *foldMore = builder_.CreateICmpSLT(wIdx, numWorkers, "par.fold.more");
        builder_.CreateCondBr(foldMore, foldBodyBB, foldExitBB);

        builder_.SetInsertPoint(foldBodyBB);
        llvm::Value *wIdx64 = builder_.CreateSExt(wIdx, i64Ty, "par.fold.w64");
        llvm::Value *baseIdx = builder_.CreateMul(
            wIdx64, llvm::ConstantInt::get(i64Ty, kReduceStride), "par.fold.base");

        for (size_t rIdx = 0; rIdx < cert.reductions.size(); ++rIdx) {
            const auto &r = cert.reductions[rIdx];
            llvm::Type *rTy = toLlvmType(r.type);
            const bool isSigned = types().isSignedInt(r.type);
            llvm::Value *slotIdx =
                builder_.CreateAdd(baseIdx, llvm::ConstantInt::get(i64Ty, rIdx), "par.fold.idx");
            llvm::Value *slotPtr =
                builder_.CreateInBoundsGEP(i64Ty, reduceBufPtr, slotIdx, "par.fold.ptr");
            llvm::Value *part64 = builder_.CreateLoad(i64Ty, slotPtr, "par.fold.part64");
            llvm::Value *part = (rTy->getIntegerBitWidth() < 64)
                                    ? builder_.CreateTrunc(part64, rTy, "par.fold.trunc")
                                    : part64;
            llvm::Value *curVal = builder_.CreateLoad(rTy, localAllocas_[r.local], "par.fold.cur");
            llvm::Value *combined = curVal;
            switch (r.op) {
            case hir::ReductionOpKind::Add:
                combined = builder_.CreateAdd(curVal, part, "par.fold.add");
                break;
            case hir::ReductionOpKind::Mul:
                combined = builder_.CreateMul(curVal, part, "par.fold.mul");
                break;
            case hir::ReductionOpKind::BitAnd:
            case hir::ReductionOpKind::BoolAnd:
                combined = builder_.CreateAnd(curVal, part, "par.fold.and");
                break;
            case hir::ReductionOpKind::BitOr:
            case hir::ReductionOpKind::BoolOr:
                combined = builder_.CreateOr(curVal, part, "par.fold.or");
                break;
            case hir::ReductionOpKind::BitXor:
                combined = builder_.CreateXor(curVal, part, "par.fold.xor");
                break;
            case hir::ReductionOpKind::Min: {
                llvm::Value *lt = isSigned
                                      ? builder_.CreateICmpSLT(part, curVal, "par.fold.min.cmp")
                                      : builder_.CreateICmpULT(part, curVal, "par.fold.min.cmp");
                combined = builder_.CreateSelect(lt, part, curVal, "par.fold.min");
                break;
            }
            case hir::ReductionOpKind::Max: {
                llvm::Value *gt = isSigned
                                      ? builder_.CreateICmpSGT(part, curVal, "par.fold.max.cmp")
                                      : builder_.CreateICmpUGT(part, curVal, "par.fold.max.cmp");
                combined = builder_.CreateSelect(gt, part, curVal, "par.fold.max");
                break;
            }
            }
            builder_.CreateStore(combined, localAllocas_[r.local]);
        }

        llvm::Value *wNext =
            builder_.CreateAdd(wIdx, llvm::ConstantInt::get(i32Ty, 1), "par.fold.next");
        wIdx->addIncoming(wNext, foldBodyBB);
        builder_.CreateBr(foldCondBB);

        builder_.SetInsertPoint(foldExitBB);
    }

    return true;
}

} // namespace stag
