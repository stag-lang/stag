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

// Shared in-process multi-oracle compiler verification harness.
// Invoked identically by all 6 fuzzing engines:
//   1) LLVM libFuzzer
//   2) Google Honggfuzz
//   3) AFL++ (AFLplusplus)
//   4) AFL++ MOpt-Adaptive + RedQueen
//   5) AutoTokens (Token-Level)
//   6) HexHive Gramatron PDA + AST-Subtree Splicer
#pragma once

#include "stag/Ast.hpp"
#include "stag/Backend.hpp"
#include "stag/CodeGen.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Formatter.hpp"
#include "stag/HintAnalysis.hpp"
#include "stag/Hir.hpp"
#include "stag/Lexer.hpp"
#include "stag/MemoryAnalysis.hpp"
#include "stag/ModuleLoader.hpp"
#include "stag/Optimizer.hpp"
#include "stag/Parser.hpp"
#include "stag/Sema.hpp"
#include "stag/SourceManager.hpp"
#include "stag_fuzz_synth.hpp"

#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/raw_ostream.h>

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <ostream>
#include <sstream>
#include <streambuf>
#include <string>
#include <string_view>
#include <unordered_set>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <fcntl.h>
#include <sys/file.h>
#include <unistd.h>
#endif

extern "C" int __llvm_profile_write_file(void);

namespace stag::fuzz {

// Zero-allocation counting sink so Ast/Hir/Mem/Par/Hint dumpers run at full speed
// without heap churn while achieving full code coverage over all dumpers.
class NullCountBuf final : public std::streambuf {
public:
    size_t bytes = 0;
protected:
    int overflow(int c) override {
        if (c != EOF) ++bytes;
        return c;
    }
    std::streamsize xsputn(const char * /*s*/, std::streamsize n) override {
        bytes += static_cast<size_t>(n);
        return n;
    }
};

struct OracleConfig {
    std::string engineName = "LIBFUZZER";
    std::string huntedPath = "Hunted.txt";
    std::string regressionDir;
    uint64_t profFlushEvery = 1000;
};

inline OracleConfig gOracleCfg;
inline std::atomic<uint64_t> gOracleExecs{0};
inline std::unordered_set<uint64_t> gSeenBugSigs;

inline uint64_t fnv1a64(std::string_view s) noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (unsigned char c : s) {
        h ^= static_cast<uint64_t>(c);
        h *= 1099511628211ULL;
    }
    return h;
}

inline std::string utcTimestampNow() {
    std::time_t now = std::time(nullptr);
    std::tm tmBuf{};
#ifdef _WIN32
    gmtime_s(&tmBuf, &now);
#else
    gmtime_r(&now, &tmBuf);
#endif
    char buf[32];
    std::snprintf(buf, sizeof(buf), "%04d-%02d-%02dT%02d:%02d:%02dZ",
                  tmBuf.tm_year + 1900, tmBuf.tm_mon + 1, tmBuf.tm_mday,
                  tmBuf.tm_hour, tmBuf.tm_min, tmBuf.tm_sec);
    return buf;
}

inline void initOracleFromEnv(const char *engineName) {
    gOracleCfg.engineName = engineName;
    if (const char *hp = std::getenv("STAG_FUZZ_HUNTED_FILE"); hp && *hp) {
        gOracleCfg.huntedPath = hp;
    }
    if (const char *rd = std::getenv("STAG_FUZZ_REGRESSION_DIR"); rd && *rd) {
        gOracleCfg.regressionDir = rd;
    }
    if (const char *pf = std::getenv("STAG_FUZZ_PROF_FLUSH_EVERY"); pf && *pf) {
        const long long v = std::atoll(pf);
        if (v > 0) gOracleCfg.profFlushEvery = static_cast<uint64_t>(v);
    }
}

inline std::string sanitizeFileToken(std::string_view in) {
    std::string out;
    out.reserve(in.size());
    for (unsigned char c : in) {
        if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) out.push_back(static_cast<char>(c));
        else if (c >= 'A' && c <= 'Z') out.push_back(static_cast<char>(c - 'A' + 'a'));
        else out.push_back('_');
    }
    return out;
}

inline void exportRegressionFixture(const std::string &category, uint64_t sigHash,
                                    const std::string &sourceCode) {
    if (gOracleCfg.regressionDir.empty() || sourceCode.empty()) return;
    std::error_code ec;
    std::filesystem::create_directories(gOracleCfg.regressionDir, ec);
    char hexSig[20];
    std::snprintf(hexSig, sizeof(hexSig), "%016llx", static_cast<unsigned long long>(sigHash));
    const std::filesystem::path regPath =
        std::filesystem::path(gOracleCfg.regressionDir) /
        ("fuzz_" + sanitizeFileToken(category) + "_" + std::string(hexSig) + ".stag");
    if (std::filesystem::exists(regPath, ec)) return;
    std::ofstream ofs(regPath, std::ios::binary | std::ios::trunc);
    if (!ofs) return;
    ofs << "# auto-exported fuzzer regression | kind=" << category
        << " | engine=" << gOracleCfg.engineName
        << " | sig=0x" << hexSig << "\n";
    ofs << sourceCode;
    if (sourceCode.back() != '\n') ofs << "\n";
}

inline void recordHuntedBug(const std::string &category, const std::string &detail,
                            const std::string &sourceCode) {
    std::string sig = category + "|" + detail.substr(0, 160);
    const uint64_t sigHash = fnv1a64(sig);
    if (!gSeenBugSigs.insert(sigHash).second) {
        return;
    }

    std::ostringstream oss;
    oss << "================================================================================\n";
    oss << "[HUNTED BUG] " << category << " (engine=" << gOracleCfg.engineName << ")\n";
    oss << "Timestamp : " << utcTimestampNow() << "\n";
    oss << "Signature : 0x" << std::hex << sigHash << std::dec << "\n";
    oss << "Detail    : " << detail << "\n";
    oss << "--- Reproducer Source (" << sourceCode.size() << " bytes) ---\n";
    oss << sourceCode;
    if (sourceCode.empty() || sourceCode.back() != '\n') oss << "\n";
    oss << "--- End Reproducer ---\n\n";
    const std::string payload = oss.str();

#ifdef _WIN32
    HANDLE h = CreateFileA(gOracleCfg.huntedPath.c_str(), FILE_APPEND_DATA,
                           FILE_SHARE_READ | FILE_SHARE_WRITE, nullptr, OPEN_ALWAYS,
                           FILE_ATTRIBUTE_NORMAL, nullptr);
    if (h != INVALID_HANDLE_VALUE) {
        DWORD written = 0;
        WriteFile(h, payload.data(), static_cast<DWORD>(payload.size()), &written, nullptr);
        CloseHandle(h);
    }
#else
    int fd = ::open(gOracleCfg.huntedPath.c_str(), O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd >= 0) {
        (void)::flock(fd, LOCK_EX);
        (void)::write(fd, payload.data(), payload.size());
        (void)::flock(fd, LOCK_UN);
        ::close(fd);
    }
#endif

    exportRegressionFixture(category, sigHash, sourceCode);

    std::fprintf(stderr, "STAG_HUNTED_BUG:%s:%s:0x%llx\n", gOracleCfg.engineName.c_str(),
                 category.c_str(), static_cast<unsigned long long>(sigHash));
    std::fflush(stderr);
}

inline std::string findInternalCompilerError(const stag::DiagnosticEngine &diags) {
    for (const auto &d : diags.diagnostics()) {
        if (d.severity == stag::Severity::Error && d.code.size() >= 2 && d.code[0] == 'E' &&
            d.code[1] == '9') {
            return d.code + ": " + d.message;
        }
    }
    return {};
}

// Run the complete, strict Stag compiler verification pipeline on one input buffer.
inline void executeStrictCompilerOracle(const uint8_t *data, size_t size) {
    const uint64_t nExec = gOracleExecs.fetch_add(1, std::memory_order_relaxed) + 1;
    if (gOracleCfg.profFlushEvery > 0 && (nExec % gOracleCfg.profFlushEvery) == 0) {
        (void)__llvm_profile_write_file();
    }

    if (size == 0 || size > 32768) {
        return;
    }

    std::string source;
    if (data[0] == 0x01) {
        source = synthesizeStagProgram(data, size);
    } else {
        source.assign(reinterpret_cast<const char *>(data), size);
    }

    // Fast-path: only enable embedded kit when input actually uses `use`!
    // Eliminates 10x-20x unnecessary kit loading on standalone inputs.
    const bool needsKit = (source.find("use") != std::string::npos);

    // ------------------------------------------------------------------------
    // Stage 1: Single-Pass Load (Lexer + Parser + ModuleLoader) + Ast Dump
    // ------------------------------------------------------------------------
    stag::SourceManager sm;
    stag::DiagnosticEngine diags;
    stag::ModuleLoader loader(sm, diags, {}, {}, "", /*enableEmbeddedKit=*/needsKit);
    stag::ModuleGraph graph = loader.loadFromRootBuffer("<fuzz.stag>", source);

    if (diags.hasErrors()) {
        if (auto ice = findInternalCompilerError(diags); !ice.empty()) {
            recordHuntedBug("LOADER_OR_PARSER_ICE", ice, source);
        }
        // Also exercise diagnostic rendering on sampled error inputs (Diagnostics.cpp coverage!)
        if ((nExec & 15) == 0) {
            NullCountBuf ncb;
            std::ostream nos(&ncb);
            diags.render(nos, sm, false);
        }
        return;
    }

    // Exercise Ast.cpp pretty-dumper on valid parsed ASTs (sampled 1-in-4 for speed)
    if (!graph.modules.empty() && (nExec & 3) == 0) {
        NullCountBuf ncb;
        std::ostream nos(&ncb);
        stag::ast::dumpAst(graph.modules[0].ast, nos);
    }

    // ------------------------------------------------------------------------
    // Stage 2: Strict Formatter Round-Trip + Idempotence Oracle
    // (Tests all 3 BlockStyle policies + all 3 Semicolon policies!)
    // ------------------------------------------------------------------------
    std::string formattedForSemaCheck;
    if (source.size() <= 4096 && (nExec & 1) == 0) {
        stag::DiagnosticEngine fmtDiags;
        stag::FormatOptions fOpts;
        const uint32_t styleSel = static_cast<uint32_t>(nExec % 3);
        if (styleSel == 0) fOpts.blockStyle = stag::BlockStylePolicy::Indent;
        else if (styleSel == 1) fOpts.blockStyle = stag::BlockStylePolicy::Braces;
        else fOpts.blockStyle = stag::BlockStylePolicy::End;

        const uint32_t semiSel = static_cast<uint32_t>((nExec / 3) % 3);
        if (semiSel == 0) fOpts.semicolons = stag::SemicolonPolicy::Optional;
        else if (semiSel == 1) fOpts.semicolons = stag::SemicolonPolicy::Required;
        else fOpts.semicolons = stag::SemicolonPolicy::Forbidden;

        auto fmtRes = stag::formatSource(source, "<fuzz.stag>", fmtDiags, fOpts);
        if (!fmtRes.success || fmtDiags.hasErrors()) {
            std::string errDetail = fmtDiags.diagnostics().empty()
                                        ? "formatSource failed on parse-clean input"
                                        : ("formatSource failed: " + fmtDiags.diagnostics()[0].code +
                                           ": " + fmtDiags.diagnostics()[0].message);
            recordHuntedBug("FORMATTER_FAILURE", errDetail, source);
        } else {
            // 2a. Round-trip parse check
            stag::SourceManager sm2;
            stag::DiagnosticEngine d2;
            const stag::FileId fid2 = sm2.addBuffer("<fuzz_fmt.stag>", fmtRes.formatted);
            stag::Lexer lex2(fid2, sm2.getFile(fid2)->content, d2);
            auto toks2 = lex2.tokenize();
            if (!d2.hasErrors()) {
                stag::Parser p2(std::move(toks2), d2);
                (void)p2.parseProgram();
            }
            if (d2.hasErrors()) {
                std::string errMsg = d2.diagnostics().empty()
                                         ? "re-parse failed"
                                         : (d2.diagnostics()[0].code + ": " +
                                            d2.diagnostics()[0].message);
                recordHuntedBug("FORMATTER_ROUNDTRIP_BROKEN",
                                "Formatted output failed to re-parse: " + errMsg +
                                    "\nFormatted:\n" + fmtRes.formatted,
                                source);
            } else {
                if ((nExec & 3) == 0) {
                    // 2b. Strict idempotence check: fmt(fmt(src)) == fmt(src)
                    stag::DiagnosticEngine fmtDiags2;
                    auto fmtRes2 = stag::formatSource(fmtRes.formatted, "<fuzz_fmt.stag>", fmtDiags2, fOpts);
                    if (!fmtRes2.success || fmtDiags2.hasErrors()) {
                        recordHuntedBug("FORMATTER_IDEMPOTENCE_FAIL",
                                        "Second pass formatSource failed", source);
                    } else if (fmtRes2.formatted != fmtRes.formatted) {
                        recordHuntedBug("FORMATTER_NOT_IDEMPOTENT",
                                        "formatSource(formatSource(src)) != formatSource(src)\n"
                                        "--- Pass 1 ---\n" + fmtRes.formatted +
                                        "\n--- Pass 2 ---\n" + fmtRes2.formatted,
                                        source);
                    }
                }
                if ((nExec & 3) == 0) {
                    formattedForSemaCheck = std::move(fmtRes.formatted);
                }
            }
        }
    }

    // Detect opt-in low-level extensions so the fuzzer exercises BOTH gated rejection
    // (E7001) and full Sema/Formatter/MemoryAnalysis/CodeGen/Optimizer verification!
    const bool looksLowLevel =
        (source.find("dispatch") != std::string::npos || source.find("vec[") != std::string::npos ||
         source.find("simd_") != std::string::npos || source.find("bit_") != std::string::npos ||
         source.find("atomic_") != std::string::npos || source.find("@noalias") != std::string::npos ||
         source.find("@restrict") != std::string::npos || source.find("@musttail") != std::string::npos ||
         source.find("ptr_read_unaligned") != std::string::npos ||
         source.find("ptr_write_unaligned") != std::string::npos ||
         source.find("ptr_read_volatile") != std::string::npos ||
         source.find("ptr_write_volatile") != std::string::npos ||
         source.find("ptr_read_nontemporal") != std::string::npos ||
         source.find("ptr_write_nontemporal") != std::string::npos ||
         source.find("mem_zero_secure") != std::string::npos ||
         source.find("prefetch_") != std::string::npos ||
         source.find("assume") != std::string::npos ||
         source.find("ct_select") != std::string::npos ||
         source.find("select_branchless") != std::string::npos ||
         source.find("black_box") != std::string::npos ||
         source.find("inout(") != std::string::npos);
    // 7/8 of low-level inputs run with --allow-unsafe-lowlevel; 1/8 test the E7001 gate.
    const bool allowLowLevel = looksLowLevel ? ((nExec & 7) != 0) : ((nExec & 31) == 0);

    // ------------------------------------------------------------------------
    // Stage 3: Sema + ConstEval + Post-Format Sema Equivalence + Hir Dump
    // ------------------------------------------------------------------------
    stag::SemanticAnalyzer sema(diags, allowLowLevel);
    stag::hir::Program hirProg = sema.analyze(graph);
    if (diags.hasErrors()) {
        if (auto ice = findInternalCompilerError(diags); !ice.empty()) {
            recordHuntedBug("SEMA_OR_CONSTEVAL_ICE", ice, source);
        }
        return;
    }

    // Post-Format Semantic Equivalence Oracle:
    // If `source` passed Sema cleanly, `formatSource(source)` MUST ALSO pass Sema cleanly!
    if (!formattedForSemaCheck.empty()) {
        stag::SourceManager smFmt;
        stag::DiagnosticEngine dFmt;
        stag::ModuleLoader ldFmt(smFmt, dFmt, {}, {}, "", /*enableEmbeddedKit=*/needsKit);
        stag::ModuleGraph gFmt = ldFmt.loadFromRootBuffer("<fuzz_fmt.stag>", formattedForSemaCheck);
        if (!dFmt.hasErrors()) {
            stag::SemanticAnalyzer semaFmt(dFmt, allowLowLevel);
            (void)semaFmt.analyze(gFmt);
        }
        if (dFmt.hasErrors()) {
            std::string errMsg = dFmt.diagnostics().empty()
                                     ? "sema failed after formatting"
                                     : (dFmt.diagnostics()[0].code + ": " +
                                        dFmt.diagnostics()[0].message);
            recordHuntedBug("FORMATTER_BROKE_SEMA",
                            "Formatting altered semantics on a Sema-clean program: " + errMsg +
                                "\nFormatted:\n" + formattedForSemaCheck,
                            source);
        }
    }

    if ((nExec & 3) == 0) {
        NullCountBuf ncb;
        std::ostream nos(&ncb);
        stag::hir::dumpHir(hirProg, nos);
    }

    // ------------------------------------------------------------------------
    // Stage 4: SZSM MemoryAnalysis (Differential Off vs Force) + HintAnalysis
    // ------------------------------------------------------------------------
    stag::MemoryAnalyzer memOff(diags);
    memOff.analyze(hirProg, stag::hir::ParMode::Off);
    if (diags.hasErrors()) {
        if (auto ice = findInternalCompilerError(diags); !ice.empty()) {
            recordHuntedBug("MEMORY_ANALYSIS_ICE", ice, source);
        }
        return;
    }

    // Differential check: enabling --par=auto or --par=force on a memory-safe program
    // must NEVER emit new errors!
    if ((nExec & 3) == 0) {
        stag::DiagnosticEngine autoDiags;
        stag::MemoryAnalyzer memAuto(autoDiags);
        memAuto.analyze(hirProg, stag::hir::ParMode::Auto);
        if (autoDiags.hasErrors()) {
            std::string errMsg = autoDiags.diagnostics().empty()
                                     ? "ParMode::Auto error"
                                     : (autoDiags.diagnostics()[0].code + ": " +
                                        autoDiags.diagnostics()[0].message);
            recordHuntedBug("PAR_AUTO_DIFFERENTIAL_ERROR", errMsg, source);
            return;
        }
    }

    stag::DiagnosticEngine parDiags;
    stag::MemoryAnalyzer memForce(parDiags);
    memForce.analyze(hirProg, stag::hir::ParMode::Force);
    if (parDiags.hasErrors()) {
        std::string errMsg = parDiags.diagnostics().empty()
                                 ? "ParMode::Force error"
                                 : (parDiags.diagnostics()[0].code + ": " +
                                    parDiags.diagnostics()[0].message);
        recordHuntedBug("PAR_DIFFERENTIAL_ERROR", errMsg, source);
        return;
    }

    stag::HintAnalyzer hintAnalyzer(diags);
    hintAnalyzer.analyze(hirProg);
    if (diags.hasErrors()) {
        if (auto ice = findInternalCompilerError(diags); !ice.empty()) {
            recordHuntedBug("HINT_ANALYSIS_ICE", ice, source);
        }
        return;
    }

    if ((nExec & 7) == 0) {
        NullCountBuf ncb;
        std::ostream nos(&ncb);
        stag::dumpMemoryReport(hirProg, nos);
        stag::dumpParallelReport(hirProg, nos);
        stag::dumpHintReport(hirProg, nos);
        if (!diags.diagnostics().empty()) {
            diags.render(nos, sm, false);
        }
    }

    bool anyParallelized = false;
    for (const auto &fs : hirProg.fnMemorySummaries) {
        for (const auto &lc : fs.loops) {
            if (lc.willParallelize) {
                anyParallelized = true;
                break;
            }
        }
        if (anyParallelized) break;
    }

    // ------------------------------------------------------------------------
    // Stage 5: LLVM CodeGen (incl. DWARF DebugInfo + 7-Target CAbi) + Verifier + O2/O3 + Backend
    // ------------------------------------------------------------------------
    const bool hasExternC = (source.find("extern \"C\"") != std::string::npos);

    auto runCodeGenAndVerify = [&](stag::hir::ParMode mode, const char *modeLabel,
                                   const std::string &targetTriple = "") {
        llvm::LLVMContext llvmCtx;
        stag::DiagnosticEngine cgDiags;
        stag::CodeGen cg(llvmCtx, cgDiags);
        stag::CodeGenOptions cgOpts;
        cgOpts.runtimeChecks = ((nExec & 15) != 1);
        cgOpts.debugInfo = (targetTriple.empty() && (nExec & 15) == 0); // Fuzz DWARF DIBuilder!
        cgOpts.wholeProgramExecutable = (targetTriple.empty() && (nExec & 7) == 0);
        cgOpts.parMode = mode;
        cgOpts.parThreads = 4;

        auto mod = cg.emitModule(hirProg, "fuzz_mod", targetTriple, cgOpts, &sm);
        if (cgDiags.hasErrors() || !mod) {
            // Cross-target runs may legitimately reject target-specific calling conventions
            // (e.g. win64 on wasm32); only flag ICEs on foreign triples, flag all errors on host.
            if (!targetTriple.empty()) {
                if (auto ice = findInternalCompilerError(cgDiags); !ice.empty()) {
                    recordHuntedBug(std::string("CODEGEN_CROSS_ICE_") + targetTriple, ice, source);
                }
                return;
            }
            std::string errMsg = cgDiags.diagnostics().empty()
                                     ? "emitModule returned null"
                                     : (cgDiags.diagnostics()[0].code + ": " +
                                        cgDiags.diagnostics()[0].message);
            recordHuntedBug(std::string("CODEGEN_FAILURE_") + modeLabel, errMsg, source);
            return;
        }

        std::string verifyErr;
        llvm::raw_string_ostream vos(verifyErr);
        if (llvm::verifyModule(*mod, &vos)) {
            vos.flush();
            recordHuntedBug(std::string("LLVM_IR_VERIFIER_") + modeLabel +
                                (targetTriple.empty() ? "" : ("_" + targetTriple)),
                            verifyErr, source);
            return;
        }

        if (!targetTriple.empty()) {
            return;
        }

        // Smart sampling for heavy LLVM O2/O3 optimization & Backend machine codegen:
        // Keeps throughput 5x-10x higher while still thoroughly fuzzing Optimizer + Backend!
        const bool runOpt = (!needsKit && ((mode == stag::hir::ParMode::Force && (nExec & 15) == 0) ||
                                           (nExec & 31) == 0)) ||
                            (needsKit && (nExec & 127) == 0);
        if (runOpt) {
            stag::DiagnosticEngine optDiags;
            static constexpr stag::OptLevel kOptLevels[6] = {
                stag::OptLevel::O0, stag::OptLevel::O1, stag::OptLevel::O2,
                stag::OptLevel::O3, stag::OptLevel::Os, stag::OptLevel::Oz,
            };
            const stag::OptLevel optLvl = kOptLevels[(nExec / 16) % 6];
            if (!stag::optimizeModule(*mod, optLvl, optDiags) || optDiags.hasErrors()) {
                std::string errMsg = optDiags.diagnostics().empty()
                                         ? "optimizeModule returned false"
                                         : (optDiags.diagnostics()[0].code + ": " +
                                            optDiags.diagnostics()[0].message);
                recordHuntedBug(std::string("LLVM_OPT_FAILURE_") + modeLabel, errMsg, source);
                return;
            }
            std::string postVerifyErr;
            llvm::raw_string_ostream pvos(postVerifyErr);
            if (llvm::verifyModule(*mod, &pvos)) {
                pvos.flush();
                recordHuntedBug(std::string("LLVM_POST_OPT_VERIFIER_") + modeLabel, postVerifyErr,
                                source);
                return;
            }

            // Sampled Backend machine-code / assembly lowering in memory using cached TargetMachine!
            if (!needsKit && (nExec & 63) == 0) {
                static thread_local std::unique_ptr<llvm::TargetMachine> cachedTmDefault;
                static thread_local std::unique_ptr<llvm::TargetMachine> cachedTmNative;
                static thread_local bool tmTried = false;
                if (!tmTried) {
                    tmTried = true;
                    stag::DiagnosticEngine beDiags;
                    cachedTmDefault =
                        stag::createTargetMachineForOptions("", stag::OptLevel::O2, "", "", beDiags);
                    cachedTmNative = stag::createTargetMachineForOptions(
                        "", stag::OptLevel::O3, "native", "", beDiags);
                }
                llvm::TargetMachine *tm =
                    ((nExec & 128) != 0 && cachedTmNative) ? cachedTmNative.get() : cachedTmDefault.get();
                if (tm) {
                    stag::applyTargetAttributes(*mod, *tm);
                    llvm::SmallVector<char, 0> asmBuf;
                    llvm::raw_svector_ostream asmOs(asmBuf);
                    llvm::legacy::PassManager pm;
                    if (!tm->addPassesToEmitFile(pm, asmOs, nullptr,
                                                 llvm::CodeGenFileType::AssemblyFile)) {
                        pm.run(*mod);
                    }
                }
            }
        }
    };

    runCodeGenAndVerify(stag::hir::ParMode::Off, "SEQ");
    if (anyParallelized) {
        runCodeGenAndVerify(stag::hir::ParMode::Force, "PAR_FORCE");
    }
    // Cross-target C ABI fuzzing across all 6 additional supported target ABIs!
    if (hasExternC) {
        static constexpr const char *kCrossTriples[6] = {
            "x86_64-unknown-linux-gnu",      // SysV64
            "aarch64-unknown-linux-gnu",     // AArch64
            "riscv64-unknown-linux-gnu",     // RiscV64 LP64D
            "i686-pc-windows-msvc",          // X86_32
            "armv7-unknown-linux-gnueabihf", // Arm32Hf
            "wasm32-unknown-unknown",        // Wasm32
        };
        runCodeGenAndVerify(stag::hir::ParMode::Off, "CROSS_ABI", kCrossTriples[nExec % 6]);
    }
}

} // namespace stag::fuzz
