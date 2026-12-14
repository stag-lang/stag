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

#include "stag/BuildCache.hpp"

#include <llvm/ADT/SmallVector.h>
#include <llvm/ADT/StringMap.h>
#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Support/CodeGen.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/Program.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>
#include <llvm/TargetParser/Host.h>
#include <llvm/TargetParser/Triple.h>
#include <llvm/Transforms/Utils/SplitModule.h>

#include <algorithm>
#include <atomic>
#include <memory>
#include <mutex>
#include <optional>
#include <thread>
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
                                                         DiagnosticEngine &diags,
                                                         bool fastISel = false) {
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
    if (fastISel) {
        opts.EnableFastISel = true;
    }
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

void resolveTargetCpuAndFeatures(const std::string &targetTriple, const std::string &requestedCpu,
                                 const std::string &requestedFeatures, std::string &outTripleStr,
                                 std::string &outCpu, std::string &outFeatures) {
    outTripleStr = targetTriple.empty() ? llvm::sys::getDefaultTargetTriple() : targetTriple;
    const llvm::Triple triple(outTripleStr);
    resolveCpuAndFeatures(triple, requestedCpu, requestedFeatures, outCpu, outFeatures);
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
    const std::string &targetFeatures, DiagnosticEngine &diags, bool fastISel) {
    llvm::Triple triple;
    return createTargetMachine(targetTriple, optLevel, targetCpu, targetFeatures, triple, diags,
                               fastISel);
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
                    const std::string &targetCpu, const std::string &targetFeatures,
                    bool fastISel, llvm::TargetMachine *existingTm) {
    std::unique_ptr<llvm::TargetMachine> ownedTm;
    llvm::TargetMachine *tm = existingTm;
    if (tm == nullptr) {
        llvm::Triple triple;
        ownedTm = createTargetMachine(targetTriple, optLevel, targetCpu, targetFeatures, triple,
                                      diags, fastISel);
        if (!ownedTm) {
            return false;
        }
        tm = ownedTm.get();
#if LLVM_VERSION_MAJOR >= 21
        module.setTargetTriple(triple);
#else
        module.setTargetTriple(triple.str());
#endif
        module.setDataLayout(tm->createDataLayout());
        applyTargetAttributes(module, *tm);
    }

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

SplitEmitResult emitSplitObjectFiles(llvm::Module &module, const std::string &targetTriple,
                                     OptLevel optLevel, const std::string &targetCpu,
                                     const std::string &targetFeatures, bool fastISel,
                                     const std::filesystem::path &cacheDir,
                                     const std::filesystem::path &tempDir,
                                     const std::string &tempStem, DiagnosticEngine &diags,
                                     unsigned requestedJobs) {
    namespace fs = std::filesystem;
    SplitEmitResult res;
    initializeLlvmTargetsOnce();

    size_t definedFunctions = 0;
    for (const llvm::Function &fn : module) {
        if (!fn.isDeclaration()) {
            ++definedFunctions;
        }
    }

    unsigned hwThreads = requestedJobs > 0 ? requestedJobs : std::thread::hardware_concurrency();
    if (hwThreads == 0) {
        hwThreads = 4;
    }
    const unsigned maxByFuncs =
        (definedFunctions >= 16) ? static_cast<unsigned>(std::min<size_t>(definedFunctions / 4, 16))
                                 : 1U;
    const unsigned numPartitions = std::max(1U, std::min({hwThreads, maxByFuncs, 16U}));

    std::string resolvedTriple;
    std::string resolvedCpu;
    std::string resolvedFeatures;
    resolveTargetCpuAndFeatures(targetTriple, targetCpu, targetFeatures, resolvedTriple,
                                resolvedCpu, resolvedFeatures);
    const std::string compilerFp = compilerBuildFingerprint();

    const bool useCache = !cacheDir.empty();
    const fs::path partCacheDir = useCache ? (cacheDir / "part") : fs::path();
    if (useCache) {
        std::error_code ec;
        fs::create_directories(partCacheDir, ec);
    }

    // Small module: single partition without SplitModule overhead.
    if (numPartitions == 1U) {
        llvm::SmallVector<char, 0> bcBuf;
        llvm::raw_svector_ostream bcOs(bcBuf);
        llvm::WriteBitcodeToFile(module, bcOs);

        Sha256 h;
        h.updateField("compiler", compilerFp);
        h.updateField("triple", resolvedTriple);
        h.updateField("cpu", resolvedCpu);
        h.updateField("features", resolvedFeatures);
        h.updateU64(static_cast<uint64_t>(optLevel));
        h.updateU64(fastISel ? 1ULL : 0ULL);
        h.update(bcBuf.data(), bcBuf.size());
        const std::string pHash = h.finalHex();

        fs::path objPath = useCache ? (partCacheDir / (pHash + ".o"))
                                    : (tempDir / (tempStem + ".p0.o"));
        res.objectsAreTemporary = !useCache;
        res.partitionHashes.push_back(pHash);
        res.objectPaths.push_back(objPath.string());

        if (useCache && cachedFileExists(objPath)) {
            res.cacheHits = 1;
            res.success = true;
            return res;
        }

        fs::path writeTarget = useCache ? fs::path(objPath.string() + ".build.tmp") : objPath;
        if (!emitTargetFile(module, targetTriple, optLevel, OutputKind::ObjectFile,
                            writeTarget.string(), diags, targetCpu, targetFeatures, fastISel)) {
            return res;
        }
        if (useCache) {
            if (!publishTempFileAtomic(writeTarget, objPath)) {
                diags.error("E8005", "failed publishing cached object '" + objPath.string() + "'",
                            Span{});
                return res;
            }
        }
        res.cacheMisses = 1;
        res.success = true;
        return res;
    }

    // Promote local definitions to hidden external linkage with stable, symbol-local names
    // (independent of the rest of the module) so SplitModule does not rename unrelated symbols
    // using a module-wide hash when a single file is edited.
    for (llvm::Function &fn : module) {
        if (!fn.isDeclaration() && fn.hasLocalLinkage()) {
            fn.setLinkage(llvm::GlobalValue::ExternalLinkage);
            fn.setVisibility(llvm::GlobalValue::HiddenVisibility);
            fn.setName("__stag_loc_" + fn.getName().str());
        }
    }
    for (llvm::GlobalVariable &gv : module.globals()) {
        if (!gv.isDeclaration() && gv.hasLocalLinkage() && !gv.getName().starts_with("llvm.")) {
            gv.setLinkage(llvm::GlobalValue::ExternalLinkage);
            gv.setVisibility(llvm::GlobalValue::HiddenVisibility);
            std::string gname = gv.getName().str();
            if (!gname.empty() && gname[0] == '.') {
                gname[0] = '_';
            }
            gv.setName("__stag_loc_" + gname);
        }
    }

    struct PartitionJob {
        size_t index = 0;
        std::string hash;
        fs::path dstPath;
        llvm::SmallVector<char, 0> bitcode;
        bool cacheHit = false;
    };

    std::vector<PartitionJob> jobs;
    jobs.reserve(numPartitions);
    size_t partIdx = 0;
    llvm::SplitModule(
        module, numPartitions,
        [&](std::unique_ptr<llvm::Module> partMod) {
            // Strip unused external declarations so adding an unrelated symbol in one module
            // does not change the bitcode hash of other partitions.
            for (auto it = partMod->begin(); it != partMod->end();) {
                llvm::Function &f = *it++;
                if (f.isDeclaration() && f.use_empty()) {
                    f.eraseFromParent();
                }
            }
            for (auto it = partMod->global_begin(); it != partMod->global_end();) {
                llvm::GlobalVariable &g = *it++;
                if (g.isDeclaration() && g.use_empty()) {
                    g.eraseFromParent();
                }
            }

            PartitionJob job;
            job.index = partIdx++;
            llvm::raw_svector_ostream bcOs(job.bitcode);
            llvm::WriteBitcodeToFile(*partMod, bcOs);

            Sha256 h;
            h.updateField("compiler", compilerFp);
            h.updateField("triple", resolvedTriple);
            h.updateField("cpu", resolvedCpu);
            h.updateField("features", resolvedFeatures);
            h.updateU64(static_cast<uint64_t>(optLevel));
            h.updateU64(fastISel ? 1ULL : 0ULL);
            h.update(job.bitcode.data(), job.bitcode.size());
            job.hash = h.finalHex();

            if (useCache) {
                job.dstPath = partCacheDir / (job.hash + ".o");
                job.cacheHit = cachedFileExists(job.dstPath);
            } else {
                job.dstPath = tempDir / (tempStem + ".p" + std::to_string(job.index) + ".o");
                job.cacheHit = false;
            }
            jobs.push_back(std::move(job));
        },
        /*PreserveLocals=*/false, /*RoundRobin=*/false);

    std::vector<size_t> dirtyIndices;
    dirtyIndices.reserve(jobs.size());
    for (size_t i = 0; i < jobs.size(); ++i) {
        if (jobs[i].cacheHit) {
            ++res.cacheHits;
        } else {
            ++res.cacheMisses;
            dirtyIndices.push_back(i);
        }
    }

    std::mutex errMutex;
    std::string firstError;
    std::atomic<size_t> nextDirty{0};

    auto workerFn = [&]() {
        while (true) {
            const size_t slot = nextDirty.fetch_add(1, std::memory_order_relaxed);
            if (slot >= dirtyIndices.size()) {
                break;
            }
            const PartitionJob &job = jobs[dirtyIndices[slot]];

            llvm::LLVMContext localCtx;
            auto memBuf = llvm::MemoryBuffer::getMemBuffer(
                llvm::StringRef(job.bitcode.data(), job.bitcode.size()), "", false);
            llvm::Expected<std::unique_ptr<llvm::Module>> modOrErr =
                llvm::parseBitcodeFile(memBuf->getMemBufferRef(), localCtx);
            if (!modOrErr) {
                std::string msg = llvm::toString(modOrErr.takeError());
                std::lock_guard<std::mutex> lock(errMutex);
                if (firstError.empty()) {
                    firstError = "failed to deserialize IR partition: " + msg;
                }
                return;
            }
            std::unique_ptr<llvm::Module> localMod = std::move(*modOrErr);

            DiagnosticEngine localDiags;
            fs::path emitPath =
                useCache ? fs::path(job.dstPath.string() + ".p" + std::to_string(job.index) +
                                    ".build.tmp")
                         : job.dstPath;
            if (!emitTargetFile(*localMod, targetTriple, optLevel, OutputKind::ObjectFile,
                                emitPath.string(), localDiags, targetCpu, targetFeatures,
                                fastISel)) {
                std::lock_guard<std::mutex> lock(errMutex);
                if (firstError.empty()) {
                    if (!localDiags.diagnostics().empty()) {
                        firstError = localDiags.diagnostics().front().message;
                    } else {
                        firstError = "backend codegen failed for partition " +
                                     std::to_string(job.index);
                    }
                }
                return;
            }
            if (useCache) {
                if (!publishTempFileAtomic(emitPath, job.dstPath)) {
                    std::lock_guard<std::mutex> lock(errMutex);
                    if (firstError.empty()) {
                        firstError =
                            "failed publishing cached partition '" + job.dstPath.string() + "'";
                    }
                    return;
                }
            }
        }
    };

    const size_t workerCount =
        std::min<size_t>(dirtyIndices.size(), static_cast<size_t>(hwThreads));
    if (workerCount == 1U) {
        workerFn();
    } else if (workerCount > 1U) {
        std::vector<std::thread> threads;
        threads.reserve(workerCount);
        for (size_t t = 0; t < workerCount; ++t) {
            threads.emplace_back(workerFn);
        }
        for (auto &th : threads) {
            th.join();
        }
    }

    if (!firstError.empty()) {
        diags.error("E8005", firstError, Span{});
        return res;
    }

    res.objectsAreTemporary = !useCache;
    res.objectPaths.reserve(jobs.size());
    res.partitionHashes.reserve(jobs.size());
    for (const auto &job : jobs) {
        res.objectPaths.push_back(job.dstPath.string());
        res.partitionHashes.push_back(job.hash);
    }
    res.success = true;
    return res;
}

bool linkExecutableObjects(const std::vector<std::string> &objectPaths,
                           const std::string &outputPath, DiagnosticEngine &diags,
                           const std::vector<std::string> &extraInputs,
                           const std::vector<std::string> &libDirs,
                           const std::vector<std::string> &libs, const std::string &targetTriple,
                           bool debugInfo) {
    bool isClang = false;
    auto clangPath = llvm::sys::findProgramByName("clang");
    if (clangPath) {
        isClang = true;
    } else {
        clangPath = llvm::sys::findProgramByName("gcc");
    }
    if (!clangPath) {
        diags.error("E8006", "could not locate 'clang' or 'gcc' on PATH to link executable",
                    Span{});
        return false;
    }

    const std::string effectiveTripleStr =
        targetTriple.empty() ? llvm::sys::getDefaultTargetTriple() : targetTriple;
    const llvm::Triple effectiveTriple(effectiveTripleStr);

    std::vector<std::string> ownedFlags;
    ownedFlags.reserve(libDirs.size() + libs.size() + 4);
    if (!targetTriple.empty()) {
        ownedFlags.push_back("--target=" + targetTriple);
    }
    if (isClang && !effectiveTriple.isOSDarwin() && llvm::sys::findProgramByName("ld.lld")) {
        ownedFlags.push_back("-fuse-ld=lld");
    }
    if (effectiveTriple.isOSCygMing()) {
        // Produce deterministic PE/COFF executables across cold and cached builds.
        ownedFlags.push_back("-Wl,--no-insert-timestamp");
    }
    for (const auto &d : libDirs) {
        ownedFlags.push_back("-L" + d);
    }
    for (const auto &l : libs) {
        ownedFlags.push_back("-l" + l);
    }
#if !defined(_WIN32) && !defined(__APPLE__)
    if (!effectiveTriple.isOSWindows() && !effectiveTriple.isOSDarwin()) {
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
    for (const auto &obj : objectPaths) {
        args.push_back(obj);
    }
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

bool linkExecutable(const std::string &objectPath, const std::string &outputPath,
                    DiagnosticEngine &diags, const std::vector<std::string> &extraInputs,
                    const std::vector<std::string> &libDirs,
                    const std::vector<std::string> &libs, const std::string &targetTriple,
                    bool debugInfo) {
    return linkExecutableObjects({objectPath}, outputPath, diags, extraInputs, libDirs, libs,
                                 targetTriple, debugInfo);
}

} // namespace stag
