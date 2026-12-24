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

#include "stag/Driver.hpp"

#include "stag/Ast.hpp"
#include "stag/BuildCache.hpp"
#include "stag/CHeaderGen.hpp"
#include "stag/CImporter.hpp"
#include "stag/CodeGen.hpp"
#include "stag/FormatConfig.hpp"
#include "stag/Hir.hpp"
#include "stag/HintAnalysis.hpp"
#include "stag/Lexer.hpp"
#include "stag/MemoryAnalysis.hpp"
#include "stag/ModuleLoader.hpp"
#include "stag/ParRuntime.hpp"
#include "stag/Parser.hpp"
#include "stag/Sema.hpp"
#include "stag/Z3MemoryVerifier.hpp"

#include <llvm/Support/Program.h>
#include <llvm/Support/raw_ostream.h>

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <unordered_set>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#endif

namespace stag {

namespace {

std::string defaultOutputPath(const std::string &inputPath, EmitKind emit) {
    namespace fs = std::filesystem;
    fs::path p(inputPath);
    std::string stem = p.stem().string();
    if (stem.empty()) {
        stem = "a";
    }
    switch (emit) {
    case EmitKind::Executable:
#ifdef _WIN32
        return stem + ".exe";
#else
        return stem;
#endif
    case EmitKind::Object:
#ifdef _WIN32
        return stem + ".obj";
#else
        return stem + ".o";
#endif
    case EmitKind::Assembly: return stem + ".s";
    case EmitKind::LlvmIr: return stem + ".ll";
    case EmitKind::Ast: return stem + ".ast";
    case EmitKind::Hir: return stem + ".hir";
    case EmitKind::Mem: return stem + ".mem";
    case EmitKind::Smt: return stem + ".smt2";
    case EmitKind::Par: return stem + ".par";
    case EmitKind::Hints: return stem + ".hints";
    case EmitKind::Tokens: return stem + ".tokens";
    case EmitKind::CHeader: return stem + ".h";
    }
    return stem;
}

bool writeTextFile(const std::string &path, const std::string &content, DiagnosticEngine &diags) {
    std::ofstream ofs(path, std::ios::binary);
    if (!ofs) {
        diags.error("E8003", "cannot open output file '" + path + "' for writing", Span{});
        return false;
    }
    ofs.write(content.data(), static_cast<std::streamsize>(content.size()));
    if (!ofs) {
        diags.error("E8005", "failed writing output file '" + path + "'", Span{});
        return false;
    }
    return true;
}

std::string formatTokens(const std::vector<Token> &tokens, const SourceManager &sources) {
    std::ostringstream oss;
    for (const auto &tok : tokens) {
        const LineCol lc = sources.getLineCol(tok.span.fileId, tok.span.begin);
        oss << lc.line << ":" << lc.column << "\t" << tokenKindName(tok.kind);
        if (!tok.text.empty()) {
            oss << "\t" << tok.text;
        }
        oss << "\n";
    }
    return oss.str();
}

double elapsedMsSince(std::chrono::steady_clock::time_point t0) noexcept {
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
}

std::string normalizePathForKey(const std::string &p) {
    namespace fs = std::filesystem;
    std::error_code ec;
    fs::path absP = fs::weakly_canonical(fs::path(p), ec);
    if (ec) {
        absP = fs::absolute(fs::path(p), ec);
    }
    return ec ? p : absP.generic_string();
}

std::string computeBuildFlagsHash(const CompileOptions &options,
                                  const std::optional<std::string> &discoveredFormatCfg) {
    Sha256 h;
    h.updateField("compiler", compilerBuildFingerprint());
    h.updateField("input", normalizePathForKey(options.inputPath));
    h.updateU64(static_cast<uint64_t>(options.emit));
    h.updateU64(static_cast<uint64_t>(options.optLevel));
    h.updateU64(options.debugFast ? 1ULL : 0ULL);
    h.updateU64(options.debugInfo ? 1ULL : 0ULL);
    h.updateU64(options.allowUnsafeLowLevel ? 1ULL : 0ULL);
    h.updateU64(options.allowLegacyBlocks ? 1ULL : 0ULL);
    h.updateU64(options.verifyMemoryZ3 ? 1ULL : 0ULL);
    h.updateField("z3_path", options.z3Path);
    h.updateU64(options.z3TimeoutMs);
    h.updateU64(options.z3StrictOverflow ? 1ULL : 0ULL);
    h.updateU64(options.z3ProveTermination ? 1ULL : 0ULL);
    h.updateU64(options.z3Deep ? 1ULL : 0ULL);
    h.updateU64(options.z3FallbackSzsm ? 1ULL : 0ULL);
    h.updateU64(options.runtimeChecks ? 1ULL : 0ULL);
    h.updateU64(options.warningsAsErrors ? 1ULL : 0ULL);
    h.updateU64(static_cast<uint64_t>(options.parMode));
    h.updateU64(static_cast<uint64_t>(options.parThreads));
    h.updateU64(options.enableEmbeddedKit ? 1ULL : 0ULL);
    h.updateU64(options.testMode ? 1ULL : 0ULL);
    h.updateU64(options.useColor ? 1ULL : 0ULL);
    h.updateField("kit_path", options.kitPath.empty() ? "" : normalizePathForKey(options.kitPath));

    std::string resolvedTriple;
    std::string resolvedCpu;
    std::string resolvedFeatures;
    resolveTargetCpuAndFeatures(options.targetTriple, options.targetCpu, options.targetFeatures,
                                resolvedTriple, resolvedCpu, resolvedFeatures);
    h.updateField("triple", resolvedTriple);
    h.updateField("cpu", resolvedCpu);
    h.updateField("features", resolvedFeatures);

    h.updateU64(options.importPaths.size());
    for (const std::string &ip : options.importPaths) {
        h.updateField("imp", normalizePathForKey(ip));
    }
    h.updateU64(options.cIncludeDirs.size());
    for (const std::string &ci : options.cIncludeDirs) {
        h.updateField("cinc", normalizePathForKey(ci));
    }
    h.updateU64(options.cDefines.size());
    for (const std::string &cd : options.cDefines) {
        h.updateField("cdef", cd);
    }
    h.updateU64(options.extraCFlags.size());
    for (const std::string &cf : options.extraCFlags) {
        h.updateField("cflg", cf);
    }

    if (!options.formatConfigPath.empty()) {
        h.updateField("fmt_cfg", normalizePathForKey(options.formatConfigPath));
        if (auto fHash = Sha256::hashFile(options.formatConfigPath)) {
            h.updateField("fmt_cfg_sha", *fHash);
        }
    } else if (discoveredFormatCfg.has_value()) {
        h.updateField("fmt_cfg_auto", normalizePathForKey(*discoveredFormatCfg));
        if (auto fHash = Sha256::hashFile(*discoveredFormatCfg)) {
            h.updateField("fmt_cfg_sha", *fHash);
        }
    } else {
        h.updateField("fmt_cfg", "<none>");
    }

    return h.finalHex();
}

std::string computeFullBuildContentKey(const std::string &flagsHash,
                                       const std::vector<CachedSourceFileEntry> &files) {
    Sha256 h;
    h.updateField("flags", flagsHash);
    h.updateU64(files.size());
    for (const auto &f : files) {
        h.updateField("p", f.path);
        h.updateU64(f.size);
        h.updateField("s", f.sha256);
    }
    return h.finalHex();
}

void printPassTimings(std::ostream &err, const CompileTimings &t, double totalMs,
                      bool fullCacheHit, size_t partHits, size_t partMisses) {
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(1);
    if (fullCacheHit) {
        oss << "timing: cache=hit link=" << t.linkMs << " ms total=" << totalMs << " ms\n";
    } else {
        oss << "timing: parse=" << t.parseMs << " ms sema=" << t.semaMs << " ms mem=" << t.memMs
            << " ms hints=" << t.hintsMs << " ms codegen=" << t.codegenMs
            << " ms opt=" << t.optMs << " ms backend=" << t.backendMs << " ms";
        if (partHits + partMisses > 0) {
            oss << " (partitions: " << partHits << " hit, " << partMisses << " miss)";
        }
        if (t.linkMs > 0.0) {
            oss << " link=" << t.linkMs << " ms";
        }
        oss << " total=" << totalMs << " ms\n";
    }
    err << oss.str();
}

} // namespace

CompileResult Driver::compileBuffer(const std::string &virtualPath, std::string source,
                                    const CompileOptions &options, llvm::LLVMContext &llvmCtx,
                                    SourceManager &sources, DiagnosticEngine &diags) const {
    if (options.warningsAsErrors) {
        diags.setWarningsAsErrors(true);
    }
    CompileResult result;
    const bool effectiveZ3Mode = options.verifyMemoryZ3 || (options.emit == EmitKind::Smt);
    if (options.emit == EmitKind::Tokens) {
        const FileId fid = sources.addBuffer(virtualPath, std::move(source));
        const SourceFile *file = sources.getFile(fid);
        Lexer lexer(fid, file->content, diags);
        std::vector<Token> tokens = lexer.tokenize();
        result.textOutput = formatTokens(tokens, sources);
        result.success = !diags.hasErrors();
        return result;
    }

    const auto tParse0 = std::chrono::steady_clock::now();
    CImportOptions cImportOpts;
    cImportOpts.targetTriple = options.targetTriple;
    cImportOpts.includeDirs = options.cIncludeDirs;
    cImportOpts.defines = options.cDefines;
    cImportOpts.extraCFlags = options.extraCFlags;
    ModuleLoader loader(sources, diags, options.importPaths, options.virtualFiles, options.kitPath,
                        options.enableEmbeddedKit, std::move(cImportOpts),
                        options.allowLegacyBlocks);
    ModuleGraph graph = loader.loadFromRootBuffer(virtualPath, std::move(source));
    result.timings.parseMs = elapsedMsSince(tParse0);

    if (options.emit == EmitKind::Ast) {
        std::ostringstream oss;
        if (!graph.modules.empty()) {
            ast::dumpAst(graph.modules[0].ast, oss);
        }
        result.textOutput = oss.str();
        result.success = !diags.hasErrors();
        return result;
    }

    if (diags.hasErrors() || graph.modules.empty()) {
        return result;
    }

    // Load and enforce `format.json` policy if explicitly provided or auto-discovered with enforce=true.
    std::optional<FormatConfig> activeFormatConfig;
    std::string activeFormatConfigDiskPath;
    if (options.inlineFormatConfig.has_value()) {
        activeFormatConfig = *options.inlineFormatConfig;
    } else if (!options.formatConfigPath.empty()) {
        FormatConfig cfg;
        if (!loadFormatConfigFile(options.formatConfigPath, cfg, diags)) {
            return result;
        }
        activeFormatConfig = cfg;
        activeFormatConfigDiskPath = options.formatConfigPath;
    } else if (auto discovered = discoverFormatConfig(virtualPath)) {
        FormatConfig cfg;
        if (!loadFormatConfigFile(*discovered, cfg, diags)) {
            return result;
        }
        activeFormatConfigDiskPath = *discovered;
        if (cfg.enforce) {
            activeFormatConfig = cfg;
        }
    }

    // Record exact content digests of all loaded on-disk files for incremental caching.
    {
        std::unordered_set<std::string> seenPaths;
        for (const auto &mod : graph.modules) {
            if (mod.cModule != nullptr) {
                for (const std::string &hdrPath : mod.cModule->includedDiskFiles) {
                    if (hdrPath.empty() || !seenPaths.insert(hdrPath).second) {
                        continue;
                    }
                    uint64_t hSz = 0;
                    if (auto hHash = Sha256::hashFile(hdrPath, &hSz)) {
                        result.loadedFiles.push_back(
                            CachedSourceFileEntry{hdrPath, hSz, std::move(*hHash)});
                    }
                }
                continue;
            }
            const SourceFile *sf = sources.getFile(mod.fileId);
            if (!sf || sf->path.empty() || sf->path.front() == '<') {
                continue;
            }
            if (!seenPaths.insert(sf->path).second) {
                continue;
            }
            CachedSourceFileEntry entry;
            entry.path = sf->path;
            entry.size = static_cast<uint64_t>(sf->content.size());
            entry.sha256 = Sha256::hashString(sf->content);
            result.loadedFiles.push_back(std::move(entry));
        }
        if (!activeFormatConfigDiskPath.empty() && seenPaths.insert(activeFormatConfigDiskPath).second) {
            uint64_t cfgSz = 0;
            if (auto cfgHash = Sha256::hashFile(activeFormatConfigDiskPath, &cfgSz)) {
                result.loadedFiles.push_back(
                    CachedSourceFileEntry{activeFormatConfigDiskPath, cfgSz, std::move(*cfgHash)});
            }
        }
        std::sort(result.loadedFiles.begin(), result.loadedFiles.end(),
                  [](const CachedSourceFileEntry &a, const CachedSourceFileEntry &b) {
                      return a.path < b.path;
                  });
    }

    if (activeFormatConfig.has_value() && activeFormatConfig->enforce) {
        const auto &rootMod = graph.modules[0];
        if (const SourceFile *rootFile = sources.getFile(rootMod.fileId)) {
            validateProgramStyle(rootMod.ast, rootFile->content, rootMod.fileId,
                                 *activeFormatConfig, options.runtimeChecks, diags);
        }
        if (diags.hasErrors()) {
            return result;
        }
    }

    const auto tSema0 = std::chrono::steady_clock::now();
    SemanticAnalyzer sema(diags, options.allowUnsafeLowLevel);
    hir::Program hirProgram = sema.analyze(graph, options.targetTriple);
    result.timings.semaMs = elapsedMsSince(tSema0);

    if (activeFormatConfig.has_value() && activeFormatConfig->enforce &&
        activeFormatConfig->forbidUnusedWarnings && !diags.hasErrors()) {
        for (const auto &d : diags.diagnostics()) {
            if (d.severity == Severity::Warning) {
                diags.error("E5012",
                            "compiler warnings are forbidden by format.json "
                            "(forbid_unused_warnings: true): " +
                                d.message,
                            d.span);
                break;
            }
        }
    }

    if (options.emit == EmitKind::Hir) {
        std::ostringstream oss;
        hir::dumpHir(hirProgram, oss);
        result.textOutput = oss.str();
        result.success = !diags.hasErrors();
        return result;
    }

    if (diags.hasErrors()) {
        return result;
    }

    // If user requests `--emit=par` with `--par=off`, default to `ParMode::Auto` for analysis!
    const hir::ParMode effectiveParMode =
        (options.emit == EmitKind::Par && options.parMode == hir::ParMode::Off)
            ? hir::ParMode::Auto
            : options.parMode;

    const auto tMem0 = std::chrono::steady_clock::now();
    MemoryAnalyzer memAnalyzer(diags);
    MemoryAnalysisOptions memOpts;
    if (effectiveZ3Mode) {
        memOpts.mode = MemoryVerifyMode::Z3;
        memOpts.z3.z3Path = options.z3Path;
        memOpts.z3.deepMode = options.z3Deep;
        if (options.z3Deep && !options.z3TimeoutExplicit) {
            memOpts.z3.vcTimeoutMs = 15000U;
            memOpts.z3.vcRlimit = 8000000U;
        } else {
            memOpts.z3.vcTimeoutMs = options.z3TimeoutMs;
            if (options.z3Deep) memOpts.z3.vcRlimit = 8000000U;
        }
        memOpts.z3.recordSmtTranscript = (options.emit == EmitKind::Smt);
        memOpts.z3.strictMode = true;
        memOpts.z3.checkAllOverflow = options.z3StrictOverflow;
        memOpts.z3.proveTermination = options.z3ProveTermination;
        memOpts.z3.fallbackSzsm = options.z3FallbackSzsm;
    }
    memAnalyzer.analyze(hirProgram, effectiveParMode, memOpts, &sources);
    result.timings.memMs = elapsedMsSince(tMem0);

    if (!options.debugFast || options.emit == EmitKind::Hints) {
        const auto tHints0 = std::chrono::steady_clock::now();
        HintAnalyzer hintAnalyzer(diags);
        hintAnalyzer.analyze(hirProgram);
        result.timings.hintsMs = elapsedMsSince(tHints0);
    }

    if (options.emit == EmitKind::Mem) {
        std::ostringstream oss;
        dumpMemoryReport(hirProgram, oss);
        result.textOutput = oss.str();
        result.success = !diags.hasErrors();
        return result;
    }

    if (options.emit == EmitKind::Smt) {
        std::ostringstream oss;
        dumpZ3SmtReport(hirProgram, oss);
        result.textOutput = oss.str();
        result.success = !diags.hasErrors();
        return result;
    }

    if (options.emit == EmitKind::Par) {
        std::ostringstream oss;
        dumpParallelReport(hirProgram, oss);
        result.textOutput = oss.str();
        result.success = !diags.hasErrors();
        return result;
    }

    if (options.emit == EmitKind::Hints) {
        std::ostringstream oss;
        dumpHintReport(hirProgram, oss);
        result.textOutput = oss.str();
        result.success = !diags.hasErrors();
        return result;
    }

    if (diags.hasErrors()) {
        return result;
    }

    if (options.emit == EmitKind::CHeader || !options.emitCHeaderPath.empty()) {
        llvm::Triple hdrTriple;
        std::string hdrDlStr;
        if (!resolveTargetLayout(options.targetTriple, hdrTriple, hdrDlStr, diags)) {
            return result;
        }
        llvm::DataLayout hdrDl(hdrDlStr);
        CHeaderGenOptions hdrOpts;
        hdrOpts.inputPath = virtualPath;
        hdrOpts.targetTriple = hdrTriple.str();
        hdrOpts.guardPrefix = options.cHeaderPrefix;
        hdrOpts.cppNamespace = options.cHeaderNamespace;
        hdrOpts.z3Verified = effectiveZ3Mode;
        std::string hdrText;
        if (!generateCHeader(hirProgram, hdrDl, llvmCtx, hdrOpts, hdrText, diags)) {
            return result;
        }
        if (options.emit == EmitKind::CHeader) {
            result.textOutput = std::move(hdrText);
            result.success = !diags.hasErrors();
            return result;
        }
        result.cHeaderOutput = std::move(hdrText);
    }

    result.testNames.reserve(hirProgram.tests.size());
    for (const auto &t : hirProgram.tests) {
        result.testNames.push_back(t.name);
    }

    if (options.emit == EmitKind::Executable && !options.verifyOnly && !options.testMode &&
        hirProgram.mainFn == hir::kInvalidFnId) {
        diags.error("E2009", "cannot build executable: no 'main' function defined", Span{});
        return result;
    }

    const auto tCg0 = std::chrono::steady_clock::now();
    CodeGen codegen(llvmCtx, diags);
    CodeGenOptions cgOpts;
    cgOpts.debugInfo = options.debugInfo;
    cgOpts.allowUnsafeLowLevel = options.allowUnsafeLowLevel;
    cgOpts.runtimeChecks = options.runtimeChecks;
    cgOpts.testMode = options.testMode;
    cgOpts.wholeProgramExecutable =
        (options.emit == EmitKind::Executable && !options.verifyOnly && !options.dumpIr);
    cgOpts.parMode = options.parMode;
    cgOpts.parThreads = options.parThreads;
    std::unique_ptr<llvm::Module> module =
        codegen.emitModule(hirProgram, virtualPath, options.targetTriple, cgOpts, &sources);
    result.timings.codegenMs = elapsedMsSince(tCg0);
    if (!module || diags.hasErrors()) {
        return result;
    }

    if (!hirProgram.cInlineUnits.empty()) {
        if (!linkCInlineUnitsIntoModule(*module, llvmCtx, hirProgram.cInlineUnits,
                                        options.targetTriple, diags) ||
            diags.hasErrors()) {
            return result;
        }
    }

    std::unique_ptr<llvm::TargetMachine> tm;
    if (options.optLevel != OptLevel::O0 || !options.targetCpu.empty() ||
        !options.targetFeatures.empty()) {
        tm = createTargetMachineForOptions(options.targetTriple, options.optLevel,
                                           options.targetCpu, options.targetFeatures, diags,
                                           options.debugFast);
        if (!tm || diags.hasErrors()) {
            return result;
        }
        applyTargetAttributes(*module, *tm);
    }

    const auto tOpt0 = std::chrono::steady_clock::now();
    if (!optimizeModule(*module, options.optLevel, diags, tm.get())) {
        return result;
    }
    result.timings.optMs = elapsedMsSince(tOpt0);

    if (options.emit == EmitKind::LlvmIr || options.dumpIr) {
        std::string irStr;
        llvm::raw_string_ostream irOs(irStr);
        module->print(irOs, nullptr);
        irOs.flush();
        result.textOutput = std::move(irStr);
    }

    result.module = std::move(module);
    result.targetMachine = std::move(tm);
    result.success = !diags.hasErrors();
    return result;
}

int Driver::runCli(const CompileOptions &options, std::ostream &out, std::ostream &err) const {
    namespace fs = std::filesystem;
    const auto cliStart = std::chrono::steady_clock::now();

    const std::string outPath =
        options.outputPath.empty() ? defaultOutputPath(options.inputPath, options.emit)
                                   : options.outputPath;

    const bool canUseCache = !options.noCache && !options.verifyOnly && !options.dumpIr &&
                             !options.testMode && options.emitCHeaderPath.empty() &&
                             (options.emit == EmitKind::Executable || options.emit == EmitKind::Object);

    fs::path cacheDir;
    fs::path manifestPath;
    std::string flagsHash;

    if (canUseCache) {
        cacheDir = resolveCacheDirectory(outPath, options.cacheDir);
        const std::optional<std::string> discoveredFmt =
            options.formatConfigPath.empty() ? discoverFormatConfig(options.inputPath) : std::nullopt;
        flagsHash = computeBuildFlagsHash(options, discoveredFmt);
        manifestPath = cacheDir / "manifests" / (flagsHash + ".manifest");

        if (auto manifest = loadBuildManifest(manifestPath)) {
            if (manifest->flagsHash == flagsHash && verifyManifestFiles(*manifest)) {
                const bool useSplitParts =
                    options.debugFast && options.emit == EmitKind::Executable &&
                    !manifest->partitionHashes.empty();
                if (useSplitParts) {
                    std::vector<std::string> partObjs;
                    partObjs.reserve(manifest->partitionHashes.size());
                    bool allPresent = true;
                    for (const std::string &ph : manifest->partitionHashes) {
                        fs::path pObj = cacheDir / "part" / (ph + ".o");
                        if (!cachedFileExists(pObj)) {
                            allPresent = false;
                            break;
                        }
                        partObjs.push_back(pObj.string());
                    }
                    if (allPresent) {
                        if (!manifest->diagnosticsText.empty()) {
                            err << manifest->diagnosticsText;
                        }
                        DiagnosticEngine linkDiags;
                        SourceManager emptySm;
                        std::vector<std::string> linkInputs = options.extraLinkInputs;
                        std::vector<std::string> linkLibs = options.linkLibraries;
                        if (manifest->needsParRuntime) {
                            auto rtObj = ensureParRuntimeObject(options.targetTriple, linkDiags);
                            if (!rtObj.has_value()) {
                                linkDiags.render(err, emptySm, options.useColor);
                                return 1;
                            }
                            linkInputs.push_back(*rtObj);
#ifndef _WIN32
                            linkLibs.push_back("pthread");
#endif
                        }
                        const auto tLink0 = std::chrono::steady_clock::now();
                        const bool linked = linkExecutableObjects(
                            partObjs, outPath, linkDiags, linkInputs, options.linkLibraryDirs,
                            linkLibs, options.targetTriple, options.debugInfo);
                        CompileTimings hitTimings;
                        hitTimings.linkMs = elapsedMsSince(tLink0);
                        if (!linked) {
                            linkDiags.render(err, emptySm, options.useColor);
                            return 1;
                        }
                        if (options.timePasses) {
                            printPassTimings(err, hitTimings, elapsedMsSince(cliStart), true,
                                             partObjs.size(), 0);
                        }
                        return 0;
                    }
                } else if (!manifest->objectHash.empty()) {
                    const fs::path cachedObj = cacheDir / "obj" / (manifest->objectHash + ".o");
                    if (cachedFileExists(cachedObj)) {
                        if (!manifest->diagnosticsText.empty()) {
                            err << manifest->diagnosticsText;
                        }
                        if (options.emit == EmitKind::Object) {
                            if (!copyFileAtomic(cachedObj, outPath)) {
                                err << "error: failed writing cached object to '" << outPath
                                    << "'\n";
                                return 1;
                            }
                            if (options.timePasses) {
                                CompileTimings hitTimings;
                                printPassTimings(err, hitTimings, elapsedMsSince(cliStart), true,
                                                 0, 0);
                            }
                            return 0;
                        }
                        DiagnosticEngine linkDiags;
                        SourceManager emptySm;
                        std::vector<std::string> linkInputs = options.extraLinkInputs;
                        std::vector<std::string> linkLibs = options.linkLibraries;
                        if (manifest->needsParRuntime) {
                            auto rtObj = ensureParRuntimeObject(options.targetTriple, linkDiags);
                            if (!rtObj.has_value()) {
                                linkDiags.render(err, emptySm, options.useColor);
                                return 1;
                            }
                            linkInputs.push_back(*rtObj);
#ifndef _WIN32
                            linkLibs.push_back("pthread");
#endif
                        }
                        const auto tLink0 = std::chrono::steady_clock::now();
                        const bool linked = linkExecutable(
                            cachedObj.string(), outPath, linkDiags, linkInputs,
                            options.linkLibraryDirs, linkLibs, options.targetTriple,
                            options.debugInfo);
                        CompileTimings hitTimings;
                        hitTimings.linkMs = elapsedMsSince(tLink0);
                        if (!linked) {
                            linkDiags.render(err, emptySm, options.useColor);
                            return 1;
                        }
                        if (options.timePasses) {
                            printPassTimings(err, hitTimings, elapsedMsSince(cliStart), true, 0,
                                             0);
                        }
                        return 0;
                    }
                }
            }
        }
    }

    SourceManager sources;
    DiagnosticEngine diags;

    std::string ioErr;
    auto fidOpt = sources.loadFile(options.inputPath, ioErr);
    if (!fidOpt.has_value()) {
        err << "error: " << ioErr << "\n";
        return 1;
    }
    const std::string content = sources.getFile(*fidOpt)->content;

    SourceManager cleanSources;
    llvm::LLVMContext llvmCtx;
    CompileResult res =
        compileBuffer(options.inputPath, content, options, llvmCtx, cleanSources, diags);

    std::string renderedDiags;
    if (!diags.diagnostics().empty()) {
        std::ostringstream diagOss;
        diags.render(diagOss, cleanSources, options.useColor);
        renderedDiags = diagOss.str();
        err << renderedDiags;
    }

    if (!res.success) {
        return 1;
    }

    if (options.dumpIr && !res.textOutput.empty() && options.emit != EmitKind::LlvmIr) {
        out << res.textOutput;
    }

    if (!options.emitCHeaderPath.empty() && !res.cHeaderOutput.empty()) {
        if (options.emitCHeaderPath == "-") {
            out << res.cHeaderOutput;
        } else if (!writeTextFile(options.emitCHeaderPath, res.cHeaderOutput, diags)) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }
    }

    if (options.verifyOnly) {
        if (options.timePasses) {
            printPassTimings(err, res.timings, elapsedMsSince(cliStart), false, 0, 0);
        }
        return 0;
    }

    if (options.testMode && options.testListOnly) {
        for (const auto &name : res.testNames) {
            if (options.testFilter.empty() || name.find(options.testFilter) != std::string::npos) {
                out << name << "\n";
            }
        }
        return 0;
    }

    switch (options.emit) {
    case EmitKind::Tokens:
    case EmitKind::Ast:
    case EmitKind::Hir:
    case EmitKind::Mem:
    case EmitKind::Smt:
    case EmitKind::Par:
    case EmitKind::Hints:
    case EmitKind::LlvmIr:
    case EmitKind::CHeader:
        if (options.outputPath.empty() && options.emit != EmitKind::LlvmIr &&
            options.emit != EmitKind::CHeader) {
            out << res.textOutput;
            return 0;
        }
        if (options.outputPath == "-") {
            out << res.textOutput;
            return 0;
        }
        if (!writeTextFile(outPath, res.textOutput, diags)) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }
        return 0;

    case EmitKind::Assembly: {
        const auto tBe0 = std::chrono::steady_clock::now();
        if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                            OutputKind::AssemblyFile, outPath, diags, options.targetCpu,
                            options.targetFeatures, options.debugFast, res.targetMachine.get())) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }
        res.timings.backendMs = elapsedMsSince(tBe0);
        if (options.timePasses) {
            printPassTimings(err, res.timings, elapsedMsSince(cliStart), false, 0, 0);
        }
        return 0;
    }

    case EmitKind::Object: {
        const auto tBe0 = std::chrono::steady_clock::now();
        if (canUseCache) {
            const std::string fullKey = computeFullBuildContentKey(flagsHash, res.loadedFiles);
            const fs::path cachedObj = cacheDir / "obj" / (fullKey + ".o");
            std::error_code ec;
            fs::create_directories(cachedObj.parent_path(), ec);
            if (!ec) {
                fs::path tmpObj = cachedObj;
                tmpObj += ".build.tmp";
                if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                                    OutputKind::ObjectFile, tmpObj.string(), diags,
                                    options.targetCpu, options.targetFeatures, options.debugFast,
                                    res.targetMachine.get())) {
                    fs::remove(tmpObj, ec);
                    diags.render(err, cleanSources, options.useColor);
                    return 1;
                }
                res.timings.backendMs = elapsedMsSince(tBe0);
                if (publishTempFileAtomic(tmpObj, cachedObj) && copyFileAtomic(cachedObj, outPath)) {
                    BuildManifest m;
                    m.flagsHash = flagsHash;
                    m.objectHash = fullKey;
                    m.needsParRuntime =
                        (res.module && res.module->getFunction("__stag_par_for") != nullptr);
                    m.files = res.loadedFiles;
                    m.diagnosticsText = renderedDiags;
                    (void)saveBuildManifest(manifestPath, m);
                    if (options.timePasses) {
                        printPassTimings(err, res.timings, elapsedMsSince(cliStart), false, 0, 0);
                    }
                    return 0;
                }
                fs::remove(tmpObj, ec);
            }
        }
        if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                            OutputKind::ObjectFile, outPath, diags, options.targetCpu,
                            options.targetFeatures, options.debugFast, res.targetMachine.get())) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }
        res.timings.backendMs = elapsedMsSince(tBe0);
        if (options.timePasses) {
            printPassTimings(err, res.timings, elapsedMsSince(cliStart), false, 0, 0);
        }
        return 0;
    }

    case EmitKind::Executable: {
        const bool autoRunTests = options.testMode && options.outputPath.empty();
        std::string exePath = outPath;
        if (autoRunTests) {
            const auto stamp =
                std::chrono::steady_clock::now().time_since_epoch().count();
            std::string stem = fs::path(options.inputPath).stem().string();
            if (stem.empty()) stem = "stag";
#ifdef _WIN32
            const std::string ext = ".exe";
#else
            const std::string ext;
#endif
            exePath = (fs::temp_directory_path() /
                       ("stag_test_" + stem + "_" + std::to_string(stamp) + ext))
                          .string();
        }

        const bool needsParRuntime =
            (res.module && res.module->getFunction("__stag_par_for") != nullptr);
        std::vector<std::string> linkInputs = options.extraLinkInputs;
        std::vector<std::string> linkLibs = options.linkLibraries;
        if (needsParRuntime) {
            auto rtObj = ensureParRuntimeObject(options.targetTriple, diags);
            if (!rtObj.has_value()) {
                diags.render(err, cleanSources, options.useColor);
                return 1;
            }
            linkInputs.push_back(*rtObj);
#ifndef _WIN32
            linkLibs.push_back("pthread");
#endif
        }

        size_t partHits = 0;
        size_t partMisses = 0;
        bool linked = false;

        if (options.debugFast && !autoRunTests) {
            const auto tBe0 = std::chrono::steady_clock::now();
            fs::path exeParent = fs::path(exePath).parent_path();
            if (exeParent.empty()) {
                exeParent = ".";
            }
            const unsigned jobs =
                (options.parThreads > 0) ? static_cast<unsigned>(options.parThreads) : 0U;
            SplitEmitResult splitRes = emitSplitObjectFiles(
                *res.module, options.targetTriple, options.optLevel, options.targetCpu,
                options.targetFeatures, /*fastISel=*/true, canUseCache ? cacheDir : fs::path(),
                exeParent, fs::path(exePath).filename().string(), diags, jobs);
            res.timings.backendMs = elapsedMsSince(tBe0);
            if (!splitRes.success) {
                diags.render(err, cleanSources, options.useColor);
                return 1;
            }
            partHits = splitRes.cacheHits;
            partMisses = splitRes.cacheMisses;

            const auto tLink0 = std::chrono::steady_clock::now();
            linked = linkExecutableObjects(splitRes.objectPaths, exePath, diags, linkInputs,
                                           options.linkLibraryDirs, linkLibs, options.targetTriple,
                                           options.debugInfo);
            res.timings.linkMs = elapsedMsSince(tLink0);

            if (splitRes.objectsAreTemporary) {
                std::error_code ec;
                for (const auto &p : splitRes.objectPaths) {
                    fs::remove(p, ec);
                }
            } else if (linked && canUseCache) {
                BuildManifest m;
                m.flagsHash = flagsHash;
                m.partitionHashes = splitRes.partitionHashes;
                m.needsParRuntime = needsParRuntime;
                m.files = res.loadedFiles;
                m.diagnosticsText = renderedDiags;
                (void)saveBuildManifest(manifestPath, m);
            }
        } else {
            const auto tBe0 = std::chrono::steady_clock::now();
            std::string objToLink;
            bool removeObjAfterLink = false;
            std::string savedFullKey;

            if (canUseCache) {
                savedFullKey = computeFullBuildContentKey(flagsHash, res.loadedFiles);
                const fs::path cachedObj = cacheDir / "obj" / (savedFullKey + ".o");
                std::error_code ec;
                fs::create_directories(cachedObj.parent_path(), ec);
                if (!ec) {
                    if (cachedFileExists(cachedObj)) {
                        objToLink = cachedObj.string();
                    } else {
                        fs::path tmpObj = cachedObj;
                        tmpObj += ".build.tmp";
                        if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                                            OutputKind::ObjectFile, tmpObj.string(), diags,
                                            options.targetCpu, options.targetFeatures,
                                            options.debugFast, res.targetMachine.get())) {
                            fs::remove(tmpObj, ec);
                            diags.render(err, cleanSources, options.useColor);
                            return 1;
                        }
                        if (publishTempFileAtomic(tmpObj, cachedObj)) {
                            objToLink = cachedObj.string();
                        } else {
                            fs::remove(tmpObj, ec);
                        }
                    }
                }
            }

            if (objToLink.empty()) {
                const fs::path tempObj = fs::path(exePath).concat(".tmp.o");
                objToLink = tempObj.string();
                removeObjAfterLink = true;
                if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                                    OutputKind::ObjectFile, objToLink, diags, options.targetCpu,
                                    options.targetFeatures, options.debugFast,
                                    res.targetMachine.get())) {
                    std::error_code ec;
                    fs::remove(tempObj, ec);
                    diags.render(err, cleanSources, options.useColor);
                    return 1;
                }
            }
            res.timings.backendMs = elapsedMsSince(tBe0);

            const auto tLink0 = std::chrono::steady_clock::now();
            linked = linkExecutable(objToLink, exePath, diags, linkInputs, options.linkLibraryDirs,
                                    linkLibs, options.targetTriple, options.debugInfo);
            res.timings.linkMs = elapsedMsSince(tLink0);

            if (removeObjAfterLink) {
                std::error_code ec;
                fs::remove(objToLink, ec);
            } else if (linked && canUseCache && !savedFullKey.empty()) {
                BuildManifest m;
                m.flagsHash = flagsHash;
                m.objectHash = savedFullKey;
                m.needsParRuntime = needsParRuntime;
                m.files = res.loadedFiles;
                m.diagnosticsText = renderedDiags;
                (void)saveBuildManifest(manifestPath, m);
            }
        }

        if (!linked) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }

        if (options.timePasses) {
            printPassTimings(err, res.timings, elapsedMsSince(cliStart), false, partHits,
                             partMisses);
        }

        std::error_code ec;

        if (autoRunTests) {
#ifdef _WIN32
            // Suppress Windows Error Reporting (WerFault) UI/dump stalls on intentional trap tests.
            SetErrorMode(SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX | SEM_NOOPENFILEERRORBOX);
#endif
            std::vector<size_t> selected;
            size_t filteredOut = 0;
            for (size_t i = 0; i < res.testNames.size(); ++i) {
                if (options.testFilter.empty() ||
                    res.testNames[i].find(options.testFilter) != std::string::npos) {
                    selected.push_back(i);
                } else {
                    ++filteredOut;
                }
            }

            out << "Running " << selected.size() << " Stag test(s)...\n";
            out.flush();

            const auto suiteStart = std::chrono::steady_clock::now();
            size_t passed = 0;
            size_t failed = 0;
            const auto stamp = suiteStart.time_since_epoch().count();
            const fs::path capPath =
                fs::temp_directory_path() / ("stag_test_cap_" + std::to_string(stamp) + ".log");
            const std::string capPathStr = capPath.string();

            for (size_t idx : selected) {
                const std::string &tName = res.testNames[idx];
                const std::string idxStr = std::to_string(idx);
                const std::vector<llvm::StringRef> argv = {exePath, "--stag-test-index", idxStr};
                const std::optional<llvm::StringRef> redirects[3] = {
                    std::nullopt,
                    llvm::StringRef(capPathStr),
                    llvm::StringRef(capPathStr),
                };

                const auto t0 = std::chrono::steady_clock::now();
                std::string execErr;
                const int rc = llvm::sys::ExecuteAndWait(
                    exePath, argv, /*Env=*/std::nullopt, redirects,
                    /*SecondsToWait=*/0, /*MemoryLimit=*/0, &execErr);
                const auto t1 = std::chrono::steady_clock::now();
                const double elapsedMs =
                    std::chrono::duration<double, std::milli>(t1 - t0).count();

                std::string captured;
                {
                    std::ifstream ifs(capPath, std::ios::binary);
                    if (ifs) {
                        std::ostringstream ss;
                        ss << ifs.rdbuf();
                        captured = ss.str();
                    }
                }
                fs::remove(capPath, ec);

                std::ostringstream msFmt;
                msFmt << std::fixed << std::setprecision(1) << elapsedMs;

                if (rc == 0 && execErr.empty()) {
                    ++passed;
                    out << "  [PASS] " << tName << " (" << msFmt.str() << " ms)\n";
                } else {
                    ++failed;
                    out << "  [FAIL] " << tName << " (" << msFmt.str() << " ms)";
                    if (!execErr.empty()) {
                        out << " [" << execErr << "]\n";
                    } else {
                        out << " [exit=" << rc << "]\n";
                    }
                    if (!captured.empty()) {
                        std::istringstream lines(captured);
                        std::string line;
                        while (std::getline(lines, line)) {
                            if (!line.empty() && line.back() == '\r') {
                                line.pop_back();
                            }
                            out << "         " << line << "\n";
                        }
                    } else if (execErr.empty()) {
                        out << "         (test terminated abnormally / runtime trap)\n";
                    }
                    if (options.testFailFast) {
                        break;
                    }
                }
                out.flush();
            }

            const auto suiteEnd = std::chrono::steady_clock::now();
            const double totalMs =
                std::chrono::duration<double, std::milli>(suiteEnd - suiteStart).count();
            std::ostringstream totalFmt;
            totalFmt << std::fixed << std::setprecision(1) << totalMs;

            fs::remove(exePath, ec);
            out << "Summary: " << passed << " passed, " << failed << " failed";
            if (filteredOut > 0) {
                out << ", " << filteredOut << " filtered";
            }
            out << " (total " << res.testNames.size() << ") in " << totalFmt.str() << " ms.\n";
            return (failed == 0) ? 0 : 1;
        }
        return 0;
    }
    }

    return 0;
}

} // namespace stag
