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

#include "stag/Backend.hpp"

#include <llvm/ADT/StringMap.h>
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Support/CodeGen.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/Program.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>
#include <llvm/TargetParser/Host.h>
#include <llvm/TargetParser/Triple.h>

#include <algorithm>
#include <memory>
#include <mutex>
#include <optional>
#include <unordered_map>
#include <utility>
#include <vector>

namespace stag {

namespace {

void initializeLlvmTargetsOnce() {
    static std::once_flag flag;
    std::call_once(flag, []() {
        llvm::InitializeAllTargetInfos();
        llvm::InitializeAllTargets();
        llvm::InitializeAllTargetMCs();
        llvm::InitializeAllAsmParsers();
        llvm::InitializeAllAsmPrinters();
    });
}

llvm::CodeGenOptLevel toCodeGenOptLevel(OptLevel level) noexcept {
    switch (level) {
    case OptLevel::O0: return llvm::CodeGenOptLevel::None;
    case OptLevel::O1: return llvm::CodeGenOptLevel::Less;
    case OptLevel::O2:
    case OptLevel::Os:
    case OptLevel::Oz: return llvm::CodeGenOptLevel::Default;
    case OptLevel::O3: return llvm::CodeGenOptLevel::Aggressive;
    }
    return llvm::CodeGenOptLevel::Default;
}

void resolveCpuAndFeatures(const llvm::Triple &triple, const std::string &requestedCpu,
                           const std::string &requestedFeatures, std::string &outCpu,
                           std::string &outFeatures) {
    outCpu = "generic";
    outFeatures.clear();

    if (requestedCpu == "native") {
        const llvm::StringRef hostCpu = llvm::sys::getHostCPUName();
        if (!hostCpu.empty()) {
            outCpu = hostCpu.str();
        }
#if LLVM_VERSION_MAJOR >= 19
        const auto hostFeats = llvm::sys::getHostCPUFeatures();
#else
        llvm::StringMap<bool> hostFeats;
        (void)llvm::sys::getHostCPUFeatures(hostFeats);
#endif
        std::vector<std::string> featList;
        featList.reserve(hostFeats.size());
        for (const auto &entry : hostFeats) {
            std::string f;
            f.reserve(entry.getKey().size() + 1);
            f.push_back(entry.getValue() ? '+' : '-');
            f.append(entry.getKey().data(), entry.getKey().size());
            featList.push_back(std::move(f));
        }
        std::sort(featList.begin(), featList.end());
        for (size_t i = 0; i < featList.size(); ++i) {
            if (i > 0) outFeatures.push_back(',');
            outFeatures += featList[i];
        }
    } else if (!requestedCpu.empty()) {
        outCpu = requestedCpu;
    } else {
        if (triple.isRISCV64()) {
            outCpu = "generic-rv64";
            outFeatures = "+m,+a,+f,+d,+c";
        } else if (triple.isARM() &&
                   (triple.getEnvironment() == llvm::Triple::GNUEABIHF ||
                    triple.getEnvironment() == llvm::Triple::EABIHF ||
                    triple.getEnvironment() == llvm::Triple::MuslEABIHF)) {
            outFeatures = "+vfp3";
        }
    }

    if (!requestedFeatures.empty()) {
        if (!outFeatures.empty()) outFeatures.push_back(',');
        outFeatures += requestedFeatures;
    }
}

std::unique_ptr<llvm::TargetMachine> createTargetMachine(const std::string &targetTriple,
                                                         OptLevel optLevel,
                                                         const std::string &targetCpu,
                                                         const std::string &targetFeatures,
                                                         llvm::Triple &outTriple,
                                                         DiagnosticEngine &diags) {
    initializeLlvmTargetsOnce();

    const std::string tripleStr =
        targetTriple.empty() ? llvm::sys::getDefaultTargetTriple() : targetTriple;
    outTriple = llvm::Triple(tripleStr);

    std::string lookupErr;
#if LLVM_VERSION_MAJOR >= 21
    const llvm::Target *target = llvm::TargetRegistry::lookupTarget(outTriple, lookupErr);
#else
    const llvm::Target *target = llvm::TargetRegistry::lookupTarget(tripleStr, lookupErr);
#endif
    if (!target) {
        diags.error("E8001", "target lookup failed for '" + tripleStr + "': " + lookupErr, Span{});
        return nullptr;
    }

    llvm::TargetOptions opts;
    std::string cpu;
    std::string features;
    resolveCpuAndFeatures(outTriple, targetCpu, targetFeatures, cpu, features);
    const std::optional<llvm::Reloc::Model> relocModel =
        (outTriple.isOSWindows() || outTriple.isWasm())
            ? std::nullopt
            : std::optional<llvm::Reloc::Model>(llvm::Reloc::PIC_);
#if LLVM_VERSION_MAJOR >= 21
    std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
        outTriple, cpu, features, opts, relocModel, std::nullopt, toCodeGenOptLevel(optLevel)));
#else
    std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
        tripleStr, cpu, features, opts, relocModel, std::nullopt, toCodeGenOptLevel(optLevel)));
#endif
    if (!tm) {
        diags.error("E8002", "failed to create target machine for '" + tripleStr + "'", Span{});
        return nullptr;
    }
    return tm;
}

} // namespace

bool resolveTargetLayout(const std::string &targetTriple, llvm::Triple &outTriple,
                         std::string &outDataLayoutStr, DiagnosticEngine &diags) {
    struct CachedTargetLayout {
        llvm::Triple triple;
        std::string dataLayoutStr;
    };
    static std::mutex cacheMutex;
    static std::unordered_map<std::string, CachedTargetLayout> cache;

    {
        std::lock_guard<std::mutex> lock(cacheMutex);
        if (auto it = cache.find(targetTriple); it != cache.end()) {
            outTriple = it->second.triple;
            outDataLayoutStr = it->second.dataLayoutStr;
            return true;
        }
    }

    llvm::Triple triple;
    auto tm = createTargetMachine(targetTriple, OptLevel::O0, "", "", triple, diags);
    if (!tm) {
        return false;
    }
    const llvm::DataLayout dl = tm->createDataLayout();
    const std::string dlStr = dl.getStringRepresentation();
    {
        std::lock_guard<std::mutex> lock(cacheMutex);
        cache.emplace(targetTriple, CachedTargetLayout{triple, dlStr});
    }
    outTriple = triple;
    outDataLayoutStr = dlStr;
    return true;
}

bool configureModuleTarget(llvm::Module &module, const std::string &targetTriple,
                           DiagnosticEngine &diags) {
    llvm::Triple triple;
    std::string dlStr;
    if (!resolveTargetLayout(targetTriple, triple, dlStr, diags)) {
        return false;
    }
#if LLVM_VERSION_MAJOR >= 21
    module.setTargetTriple(triple);
#else
    module.setTargetTriple(triple.str());
#endif
    module.setDataLayout(dlStr);
    return true;
}

std::unique_ptr<llvm::TargetMachine> createTargetMachineForOptions(
    const std::string &targetTriple, OptLevel optLevel, const std::string &targetCpu,
    const std::string &targetFeatures, DiagnosticEngine &diags) {
    llvm::Triple triple;
    return createTargetMachine(targetTriple, optLevel, targetCpu, targetFeatures, triple, diags);
}

void applyTargetAttributes(llvm::Module &module, const llvm::TargetMachine &tm) {
    const llvm::StringRef cpu = tm.getTargetCPU();
    const llvm::StringRef feats = tm.getTargetFeatureString();
    if (cpu.empty() && feats.empty()) {
        return;
    }
    for (llvm::Function &fn : module) {
        if (fn.isDeclaration()) continue;
        if (!cpu.empty()) {
            fn.addFnAttr("target-cpu", cpu);
        }
        if (!feats.empty()) {
            fn.addFnAttr("target-features", feats);
        }
    }
}

bool emitTargetFile(llvm::Module &module, const std::string &targetTriple, OptLevel optLevel,
                    OutputKind kind, const std::string &outputPath, DiagnosticEngine &diags,
                    const std::string &targetCpu, const std::string &targetFeatures) {
    llvm::Triple triple;
    auto tm = createTargetMachine(targetTriple, optLevel, targetCpu, targetFeatures, triple, diags);
    if (!tm) {
        return false;
    }

#if LLVM_VERSION_MAJOR >= 21
    module.setTargetTriple(triple);
#else
    module.setTargetTriple(triple.str());
#endif
    module.setDataLayout(tm->createDataLayout());
    applyTargetAttributes(module, *tm);

    std::error_code ec;
    llvm::raw_fd_ostream dest(outputPath, ec, llvm::sys::fs::OF_None);
    if (ec) {
        diags.error("E8003", "cannot open output file '" + outputPath + "': " + ec.message(),
                    Span{});
        return false;
    }

    const llvm::CodeGenFileType ft = (kind == OutputKind::ObjectFile)
                                         ? llvm::CodeGenFileType::ObjectFile
                                         : llvm::CodeGenFileType::AssemblyFile;

    llvm::legacy::PassManager pm;
    if (tm->addPassesToEmitFile(pm, dest, nullptr, ft)) {
        diags.error("E8004", "target machine cannot emit requested file type", Span{});
        return false;
    }

    pm.run(module);
    dest.flush();
    if (dest.has_error()) {
        diags.error("E8005", "I/O error writing output file '" + outputPath + "'", Span{});
        return false;
    }
    return true;
}

bool linkExecutable(const std::string &objectPath, const std::string &outputPath,
                    DiagnosticEngine &diags, const std::vector<std::string> &extraInputs,
                    const std::vector<std::string> &libDirs,
                    const std::vector<std::string> &libs, const std::string &targetTriple,
                    bool debugInfo) {
    auto clangPath = llvm::sys::findProgramByName("clang");
    if (!clangPath) {
        clangPath = llvm::sys::findProgramByName("gcc");
    }
    if (!clangPath) {
        diags.error("E8006", "could not locate 'clang' or 'gcc' on PATH to link executable",
                    Span{});
        return false;
    }

    std::vector<std::string> ownedFlags;
    ownedFlags.reserve(libDirs.size() + libs.size() + 2);
    if (!targetTriple.empty()) {
        ownedFlags.push_back("--target=" + targetTriple);
    }
    for (const auto &d : libDirs) {
        ownedFlags.push_back("-L" + d);
    }
    for (const auto &l : libs) {
        ownedFlags.push_back("-l" + l);
    }
#if !defined(_WIN32) && !defined(__APPLE__)
    if (targetTriple.empty() ||
        (targetTriple.find("windows") == std::string::npos &&
         targetTriple.find("apple") == std::string::npos &&
         targetTriple.find("darwin") == std::string::npos)) {
        ownedFlags.push_back("-lm");
    }
#endif

    std::vector<llvm::StringRef> args;
    args.push_back(*clangPath);
    if (!targetTriple.empty()) {
        args.push_back(ownedFlags[0]);
    }
    if (debugInfo) {
        args.push_back("-g");
    }
    args.push_back(objectPath);
    for (const auto &in : extraInputs) {
        args.push_back(in);
    }
    const size_t flagStart = targetTriple.empty() ? 0 : 1;
    for (size_t i = flagStart; i < ownedFlags.size(); ++i) {
        args.push_back(ownedFlags[i]);
    }
    args.push_back("-o");
    args.push_back(outputPath);

    std::string errMsg;
    const int rc = llvm::sys::ExecuteAndWait(*clangPath, args, std::nullopt, {}, 0, 0, &errMsg);
    if (rc != 0) {
        std::string msg = "linker failed with exit code " + std::to_string(rc);
        if (!errMsg.empty()) {
            msg += ": " + errMsg;
        }
        diags.error("E8007", std::move(msg), Span{});
        return false;
    }
    return true;
}

} // namespace stag
