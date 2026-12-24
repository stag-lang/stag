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
// Invoked identically by all 7 fuzzing engines:
//   1) LLVM libFuzzer
//   2) Google Honggfuzz
//   3) AFL++ (AFLplusplus)
//   4) AFL++ MOpt-Adaptive + RedQueen
//   5) AutoTokens (Token-Level)
//   6) HexHive Gramatron PDA + AST-Subtree Splicer
//   7) DiagSoundness (Error-Path & Diagnostic Soundness)
#pragma once

#include "stag/Ast.hpp"
#include "stag/Backend.hpp"
#include "stag/CodeGen.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Driver.hpp"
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
#include "stag/Z3MemoryVerifier.hpp"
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
    ofs << "// auto-exported fuzzer regression | kind=" << category
        << " | engine=" << gOracleCfg.engineName
        << " | sig=0x" << hexSig << "\n";
    ofs << sourceCode;
    if (sourceCode.back() != '\n') ofs << "\n";
}

struct FindingMeta {
    const char *severity = "MEDIUM";   // CRITICAL, HIGH, MEDIUM, LOW
    const char *component = "runtime"; // lexer, parser, sema, szsm, z3, hints, unsafe, codegen, opt, formatter, runtime
};

inline FindingMeta classifyFinding(std::string_view cat) noexcept {
    if (cat.find("LLVM_IR_VERIFIER") != std::string_view::npos) return {"CRITICAL", "codegen"};
    if (cat.find("LLVM_POST_OPT_VERIFIER") != std::string_view::npos) return {"CRITICAL", "opt"};
    if (cat.find("LLVM_OPT_FAILURE") != std::string_view::npos) return {"CRITICAL", "opt"};
    if (cat.find("CODEGEN_") != std::string_view::npos) return {"CRITICAL", "codegen"};
    if (cat.find("CRITICAL_OPTNONE_VIOLATION") != std::string_view::npos) return {"HIGH", "codegen"};
    if (cat.find("LOADER_OR_PARSER_ICE") != std::string_view::npos) return {"CRITICAL", "parser"};
    if (cat.find("SEMA_OR_CONSTEVAL_ICE") != std::string_view::npos) return {"CRITICAL", "sema"};
    if (cat.find("MEMORY_ANALYSIS_ICE") != std::string_view::npos) return {"CRITICAL", "szsm"};
    if (cat.find("HINT_ANALYSIS_ICE") != std::string_view::npos) return {"CRITICAL", "hints"};
    if (cat.find("Z3_") != std::string_view::npos) return {"HIGH", "z3"};
    if (cat.find("DIAG_FALSE_POSITIVE_Z3") != std::string_view::npos ||
        cat.find("DIAG_FALSE_NEGATIVE_Z3") != std::string_view::npos) {
        return {"HIGH", "z3"};
    }
    if (cat.find("DIAG_FALSE_POSITIVE_PARSER") != std::string_view::npos ||
        cat.find("DIAG_FALSE_NEGATIVE_PARSER") != std::string_view::npos) {
        return {"HIGH", "parser"};
    }
    if (cat.find("DIAG_FALSE_POSITIVE_LEXER") != std::string_view::npos ||
        cat.find("DIAG_FALSE_NEGATIVE_LEXER") != std::string_view::npos) {
        return {"HIGH", "lexer"};
    }
    if (cat.find("DIAG_FALSE_POSITIVE_SZSM") != std::string_view::npos ||
        cat.find("DIAG_FALSE_NEGATIVE_SZSM") != std::string_view::npos) {
        return {"HIGH", "szsm"};
    }
    if (cat.find("DIAG_FALSE_NEGATIVE_UNSAFE") != std::string_view::npos ||
        cat.find("DIAG_FALSE_POSITIVE_UNSAFE") != std::string_view::npos) {
        return {"HIGH", "unsafe"};
    }
    if (cat.find("DIAG_FALSE_NEGATIVE_HINTS") != std::string_view::npos ||
        cat.find("DIAG_FALSE_POSITIVE_HINTS") != std::string_view::npos) {
        return {"HIGH", "hints"};
    }
    if (cat.find("DIAG_FALSE_NEGATIVE_FORMAT") != std::string_view::npos ||
        cat.find("DIAG_FALSE_POSITIVE_FORMAT") != std::string_view::npos) {
        return {"MEDIUM", "formatter"};
    }
    if (cat.find("DIAG_FALSE_") != std::string_view::npos) return {"HIGH", "sema"};
    if (cat.find("DIAG_INVALID_ERROR_QUALITY") != std::string_view::npos) {
        return {"MEDIUM", "sema"};
    }
    if (cat.find("UNSAFE_") != std::string_view::npos) return {"HIGH", "unsafe"};
    if (cat.find("PAR_") != std::string_view::npos) return {"HIGH", "szsm"};
    if (cat.find("FORMATTER_BROKE_SEMA") != std::string_view::npos ||
        cat.find("FORMATTER_ROUNDTRIP_BROKEN") != std::string_view::npos ||
        cat.find("FORMATTER_FAILURE") != std::string_view::npos) {
        return {"MEDIUM", "formatter"};
    }
    if (cat.find("FORMATTER_") != std::string_view::npos) return {"LOW", "formatter"};
    if (cat.find("FATAL_CRASH") != std::string_view::npos ||
        cat.find("UBSAN_") != std::string_view::npos ||
        cat.find("OUT_OF_MEMORY") != std::string_view::npos) {
        return {"CRITICAL", "runtime"};
    }
    if (cat.find("HANG_TIMEOUT") != std::string_view::npos) return {"HIGH", "runtime"};
    return {"MEDIUM", "runtime"};
}

inline void recordHuntedBug(const std::string &category, const std::string &detail,
                            const std::string &sourceCode) {
    std::string sig = category + "|" + detail.substr(0, 160);
    const uint64_t sigHash = fnv1a64(sig);
    if (!gSeenBugSigs.insert(sigHash).second) {
        return;
    }

    const FindingMeta meta = classifyFinding(category);
    std::ostringstream oss;
    oss << "================================================================================\n";
    oss << "[HUNTED BUG] " << category << " (engine=" << gOracleCfg.engineName << ")\n";
    oss << "Severity  : " << meta.severity << "\n";
    oss << "Component : " << meta.component << "\n";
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

    std::fprintf(stderr, "STAG_HUNTED_BUG:%s:%s:%s:%s:0x%llx\n", gOracleCfg.engineName.c_str(),
                 meta.severity, meta.component, category.c_str(),
                 static_cast<unsigned long long>(sigHash));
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

// Single-pass O(N) source feature scanner replacing ~28 linear `std::string::find` calls per run.
struct SourceFeatures {
    bool needsKit = false;
    bool looksLowLevel = false;
    bool hasContractsOrTrusted = false;
    bool hasExternC = false;
};

inline SourceFeatures scanSourceFeatures(std::string_view src) noexcept {
    SourceFeatures f;
    const size_t n = src.size();
    auto startsAt = [&](size_t i, std::string_view lit) noexcept -> bool {
        return i + lit.size() <= n && std::memcmp(src.data() + i, lit.data(), lit.size()) == 0;
    };
    for (size_t i = 0; i < n; ++i) {
        const char ch = src[i];
        switch (ch) {
        case '@':
            if (!f.hasContractsOrTrusted &&
                (startsAt(i, "@requires") || startsAt(i, "@ensures") ||
                 startsAt(i, "@invariant") || startsAt(i, "@decreases") ||
                 startsAt(i, "@trusted"))) {
                f.hasContractsOrTrusted = true;
            }
            if (!f.looksLowLevel &&
                (startsAt(i, "@noalias") || startsAt(i, "@restrict") ||
                 startsAt(i, "@musttail"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'u':
            if (!f.needsKit && startsAt(i, "use")) f.needsKit = true;
            if (!f.looksLowLevel &&
                (startsAt(i, "unlikely(") || startsAt(i, "unreachable_unchecked"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'e':
            if (!f.hasExternC && startsAt(i, "extern \"C\"")) f.hasExternC = true;
            break;
        case 'a':
            if (!f.looksLowLevel && (startsAt(i, "atomic_") || startsAt(i, "assume"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'b':
            if (!f.looksLowLevel && (startsAt(i, "bit_") || startsAt(i, "black_box"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'c':
            if (!f.looksLowLevel &&
                (startsAt(i, "cpu_pause") || startsAt(i, "compiler_fence") ||
                 startsAt(i, "ct_select"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'd':
            if (!f.looksLowLevel && startsAt(i, "dispatch")) f.looksLowLevel = true;
            break;
        case 'i':
            if (!f.looksLowLevel && startsAt(i, "inout(")) f.looksLowLevel = true;
            break;
        case 'l':
            if (!f.looksLowLevel && startsAt(i, "likely(")) f.looksLowLevel = true;
            break;
        case 'm':
            if (!f.looksLowLevel &&
                (startsAt(i, "mem_zero_secure") || startsAt(i, "memory_fence"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'p':
            if (!f.looksLowLevel &&
                (startsAt(i, "prefetch_") || startsAt(i, "ptr_read_unaligned") ||
                 startsAt(i, "ptr_write_unaligned") || startsAt(i, "ptr_read_volatile") ||
                 startsAt(i, "ptr_write_volatile") || startsAt(i, "ptr_read_nontemporal") ||
                 startsAt(i, "ptr_write_nontemporal"))) {
                f.looksLowLevel = true;
            }
            break;
        case 's':
            if (!f.looksLowLevel &&
                (startsAt(i, "simd_") || startsAt(i, "select_branchless"))) {
                f.looksLowLevel = true;
            }
            break;
        case 'v':
            if (!f.looksLowLevel && startsAt(i, "vec[")) f.looksLowLevel = true;
            break;
        default:
            break;
        }
    }
    return f;
}

// Validate Z3 counterexample note quality (zero duplicate variable keys, zero undecoded raw
// SMT bitvector `#x` / `#b` literals). Returns error detail or empty string if clean.
inline std::string validateZ3CounterexampleNote(std::string_view noteMsg) {
    constexpr std::string_view kPrefix = "counterexample: ";
    if (noteMsg.rfind(kPrefix, 0) != 0) return {};
    std::string_view body = noteMsg.substr(kPrefix.size());
    if (body.empty()) return "empty Z3 counterexample note";
    if (body.find("#x") != std::string_view::npos || body.find("#b") != std::string_view::npos) {
        return std::string("undecoded SMT bitvector literal in counterexample: ") +
               std::string(body);
    }
    std::unordered_set<std::string_view> seenVars;
    size_t pos = 0;
    while (pos < body.size()) {
        size_t comma = body.find(", ", pos);
        std::string_view item =
            (comma == std::string_view::npos) ? body.substr(pos) : body.substr(pos, comma - pos);
        size_t eq = item.find(" = ");
        if (eq != std::string_view::npos) {
            std::string_view vname = item.substr(0, eq);
            if (!seenVars.insert(vname).second) {
                return std::string("duplicate variable '") + std::string(vname) +
                       "' in counterexample: " + std::string(body);
            }
        }
        if (comma == std::string_view::npos) break;
        pos = comma + 2;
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

    // Single-pass scan for kit imports, low-level extensions, contracts, and extern "C".
    const SourceFeatures feat = scanSourceFeatures(source);
    const bool needsKit = feat.needsKit;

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

    // 7/8 of low-level inputs run with --unsafe; 1/8 test the E7001 gate.
    const bool looksLowLevel = feat.looksLowLevel;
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

    bool hasAnyLoop = false;
    for (const auto &fs : hirProg.fnMemorySummaries) {
        if (!fs.loops.empty()) {
            hasAnyLoop = true;
            break;
        }
    }

    // Differential check: enabling --par=auto on a memory-safe program must NEVER emit new errors!
    if ((hasAnyLoop && (nExec & 3) == 0) || (!hasAnyLoop && (nExec & 15) == 0)) {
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

    // Periodic Z3 Formal Memory Verifier Oracle (leveraging persistent thread-local Z3Session):
    // Exercises unified Z3 + `--unsafe`, standard AND `--z3-deep` modes, AND `--z3-fallback-szsm`,
    // verifying zero crashes, zero E4011/ICEs, and valid counterexample formatting.
    const bool hasContractsOrTrusted = feat.hasContractsOrTrusted;
    const bool runZ3Sample =
        hasContractsOrTrusted ? ((nExec & 7) == 0) : ((nExec & 23) == 0);
    if (runZ3Sample) {
        static const bool kHasZ3 = stag::findZ3Executable().has_value();
        if (kHasZ3) {
            stag::DiagnosticEngine z3Diags;
            stag::MemoryAnalysisOptions z3Opts;
            z3Opts.mode = stag::MemoryVerifyMode::Z3;
            const bool deepSample = ((nExec & 255) == 128);
            z3Opts.z3.deepMode = deepSample;
            z3Opts.z3.fallbackSzsm = (allowLowLevel && ((nExec & 1) == 0));
            z3Opts.z3.vcTimeoutMs = deepSample ? 250U : 150U;
            z3Opts.z3.vcRlimit = deepSample ? 200000U : 60000U;
            z3Opts.z3.totalBudgetMs = deepSample ? 1200U : 800U;
            z3Opts.z3.proveTermination = ((nExec & 64) != 0);
            z3Opts.z3.checkAllOverflow = ((nExec & 128) != 0);
            z3Opts.z3.recordSmtTranscript = ((nExec & 255) == 0);
            stag::MemoryAnalyzer z3Mem(z3Diags);
            z3Mem.analyze(hirProg, stag::hir::ParMode::Off, z3Opts, &sm);
            for (const auto &d : z3Diags.diagnostics()) {
                if (d.code == "E4011" || d.code == "E9001" || d.code == "E9002") {
                    recordHuntedBug("Z3_VERIFIER_INTERNAL_FAILURE", d.code + ": " + d.message,
                                    source);
                    return;
                }
                if (d.severity == stag::Severity::Error && d.message.empty()) {
                    recordHuntedBug("Z3_DIAG_QUALITY_EMPTY", d.code + " emitted empty message",
                                    source);
                    return;
                }
                for (const auto &nt : d.notes) {
                    if (auto badCe = validateZ3CounterexampleNote(nt.message); !badCe.empty()) {
                        recordHuntedBug("Z3_COUNTEREXAMPLE_MALFORMED", badCe, source);
                        return;
                    }
                }
            }
            NullCountBuf z3Buf;
            std::ostream z3Os(&z3Buf);
            stag::dumpZ3MemoryReport(hirProg, z3Os);
            if (z3Opts.z3.recordSmtTranscript) {
                stag::dumpZ3SmtReport(hirProg, z3Os);
            }
            // Restore clean SZSM summary for subsequent CodeGen differential stages.
            stag::DiagnosticEngine restoreDiags;
            stag::MemoryAnalyzer restoreMem(restoreDiags);
            restoreMem.analyze(hirProg, stag::hir::ParMode::Off);
        }
    }

    if (hasAnyLoop || (nExec & 7) == 0) {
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
    const bool hasExternC = feat.hasExternC;

    auto runCodeGenAndVerify = [&](stag::hir::ParMode mode, const char *modeLabel,
                                   const std::string &targetTriple = "") {
        // Pool thread-local LLVMContext (reset every 128 runs to cap memory while eliminating
        // per-execution context allocation overhead).
        static thread_local std::unique_ptr<llvm::LLVMContext> pooledCtx;
        static thread_local uint32_t ctxUses = 0;
        if (!pooledCtx || ++ctxUses >= 128U) {
            pooledCtx = std::make_unique<llvm::LLVMContext>();
            ctxUses = 0;
        }
        llvm::LLVMContext &llvmCtx = *pooledCtx;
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

        // Strict `@critical` LLVM IR contract oracle: every `@critical` HIR function MUST retain
        // `optnone`, `noinline`, and `nomerge` attributes!
        for (const auto &hfn : hirProg.functions) {
            if (!hfn.hasBody || hfn.isExtern || !hfn.hints.criticalHint) continue;
            if (llvm::Function *lf = mod->getFunction(hfn.irName)) {
                if (!lf->hasFnAttribute(llvm::Attribute::OptimizeNone) ||
                    !lf->hasFnAttribute(llvm::Attribute::NoInline) ||
                    !lf->hasFnAttribute(llvm::Attribute::NoMerge)) {
                    recordHuntedBug("CRITICAL_OPTNONE_VIOLATION",
                                    "Function '" + hfn.name +
                                        "' marked @critical is missing LLVM optnone/noinline/nomerge",
                                    source);
                    return;
                }
            }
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
