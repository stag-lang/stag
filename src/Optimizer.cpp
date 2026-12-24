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

#include "stag/Optimizer.hpp"

#include <llvm/Analysis/CGSCCPassManager.h>
#include <llvm/Analysis/LoopAnalysisManager.h>
#include <llvm/Analysis/TargetTransformInfo.h>
#include <llvm/IR/PassManager.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/raw_ostream.h>

namespace stag {

bool optimizeModule(llvm::Module &module, OptLevel level, DiagnosticEngine &diags,
                    llvm::TargetMachine *tm) {
    if (level == OptLevel::O0) {
        return true;
    }

    llvm::OptimizationLevel llvmLevel = llvm::OptimizationLevel::O2;
    switch (level) {
    case OptLevel::O0: return true;
    case OptLevel::O1: llvmLevel = llvm::OptimizationLevel::O1; break;
    case OptLevel::O2: llvmLevel = llvm::OptimizationLevel::O2; break;
    case OptLevel::O3: llvmLevel = llvm::OptimizationLevel::O3; break;
    case OptLevel::Os:
        // LLVM 23 removed OptimizationLevel::Os/Oz; size optimization is driven by O2 + optsize/minsize.
        // Functions marked `@critical` carry `optnone`, which is incompatible with `optsize`/`minsize`.
        llvmLevel = llvm::OptimizationLevel::O2;
        for (llvm::Function &fn : module) {
            if (!fn.isDeclaration() && !fn.hasFnAttribute(llvm::Attribute::OptimizeNone)) {
                fn.addFnAttr(llvm::Attribute::OptimizeForSize);
            }
        }
        break;
    case OptLevel::Oz:
        llvmLevel = llvm::OptimizationLevel::O2;
        for (llvm::Function &fn : module) {
            if (!fn.isDeclaration() && !fn.hasFnAttribute(llvm::Attribute::OptimizeNone)) {
                fn.addFnAttr(llvm::Attribute::OptimizeForSize);
                fn.addFnAttr(llvm::Attribute::MinSize);
            }
        }
        break;
    }

    llvm::LoopAnalysisManager lam;
    llvm::FunctionAnalysisManager fam;
    llvm::CGSCCAnalysisManager cgam;
    llvm::ModuleAnalysisManager mam;

    llvm::PipelineTuningOptions pto;
    pto.LoopVectorization = (level != OptLevel::Oz);
    pto.SLPVectorization = (level != OptLevel::Oz);
    pto.LoopInterleaving = (level == OptLevel::O2 || level == OptLevel::O3);
    pto.LoopUnrolling = (level != OptLevel::Os && level != OptLevel::Oz);

    llvm::PassBuilder pb(tm, pto);
    if (tm != nullptr) {
        fam.registerPass([&] { return tm->getTargetIRAnalysis(); });
    }
    pb.registerModuleAnalyses(mam);
    pb.registerCGSCCAnalyses(cgam);
    pb.registerFunctionAnalyses(fam);
    pb.registerLoopAnalyses(lam);
    pb.crossRegisterProxies(lam, fam, cgam, mam);

    llvm::ModulePassManager mpm = pb.buildPerModuleDefaultPipeline(llvmLevel);
    mpm.run(module, mam);

    std::string verifyErr;
    llvm::raw_string_ostream verifyOs(verifyErr);
    if (llvm::verifyModule(module, &verifyOs)) {
        verifyOs.flush();
        diags.error("E9002", "internal compiler error: LLVM IR failed verification after optimization:\n" +
                                 verifyErr,
                    Span{});
        return false;
    }

    return true;
}

} // namespace stag
