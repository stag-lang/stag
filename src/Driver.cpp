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

#include <llvm/Support/Program.h>
#include <llvm/Support/raw_ostream.h>

#include <chrono>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <sstream>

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
    case EmitKind::Par: return stem + ".par";
    case EmitKind::Hints: return stem + ".hints";
    case EmitKind::Tokens: return stem + ".tokens";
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

} // namespace

CompileResult Driver::compileBuffer(const std::string &virtualPath, std::string source,
                                    const CompileOptions &options, llvm::LLVMContext &llvmCtx,
                                    SourceManager &sources, DiagnosticEngine &diags) const {
    if (options.warningsAsErrors) {
        diags.setWarningsAsErrors(true);
    }
    CompileResult result;
    if (options.emit == EmitKind::Tokens) {
        const FileId fid = sources.addBuffer(virtualPath, std::move(source));
        const SourceFile *file = sources.getFile(fid);
        Lexer lexer(fid, file->content, diags);
        std::vector<Token> tokens = lexer.tokenize();
        result.textOutput = formatTokens(tokens, sources);
        result.success = !diags.hasErrors();
        return result;
    }

    ModuleLoader loader(sources, diags, options.importPaths, options.virtualFiles, options.kitPath,
                        options.enableEmbeddedKit);
    ModuleGraph graph = loader.loadFromRootBuffer(virtualPath, std::move(source));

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
    if (options.inlineFormatConfig.has_value()) {
        activeFormatConfig = *options.inlineFormatConfig;
    } else if (!options.formatConfigPath.empty()) {
        FormatConfig cfg;
        if (!loadFormatConfigFile(options.formatConfigPath, cfg, diags)) {
            return result;
        }
        activeFormatConfig = cfg;
    } else if (auto discovered = discoverFormatConfig(virtualPath)) {
        FormatConfig cfg;
        if (!loadFormatConfigFile(*discovered, cfg, diags)) {
            return result;
        }
        if (cfg.enforce) {
            activeFormatConfig = cfg;
        }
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

    SemanticAnalyzer sema(diags);
    hir::Program hirProgram = sema.analyze(graph, options.targetTriple);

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

    MemoryAnalyzer memAnalyzer(diags);
    memAnalyzer.analyze(hirProgram, effectiveParMode);

    HintAnalyzer hintAnalyzer(diags);
    hintAnalyzer.analyze(hirProgram);

    if (options.emit == EmitKind::Mem) {
        std::ostringstream oss;
        dumpMemoryReport(hirProgram, oss);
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

    result.testNames.reserve(hirProgram.tests.size());
    for (const auto &t : hirProgram.tests) {
        result.testNames.push_back(t.name);
    }

    if (options.emit == EmitKind::Executable && !options.verifyOnly && !options.testMode &&
        hirProgram.mainFn == hir::kInvalidFnId) {
        diags.error("E2009", "cannot build executable: no 'main' function defined", Span{});
        return result;
    }

    CodeGen codegen(llvmCtx, diags);
    CodeGenOptions cgOpts;
    cgOpts.debugInfo = options.debugInfo;
    cgOpts.runtimeChecks = options.runtimeChecks;
    cgOpts.testMode = options.testMode;
    cgOpts.parMode = options.parMode;
    cgOpts.parThreads = options.parThreads;
    std::unique_ptr<llvm::Module> module =
        codegen.emitModule(hirProgram, virtualPath, options.targetTriple, cgOpts, &sources);
    if (!module || diags.hasErrors()) {
        return result;
    }

    std::unique_ptr<llvm::TargetMachine> tm;
    if (options.optLevel != OptLevel::O0 || !options.targetCpu.empty() ||
        !options.targetFeatures.empty()) {
        tm = createTargetMachineForOptions(options.targetTriple, options.optLevel,
                                           options.targetCpu, options.targetFeatures, diags);
        if (!tm || diags.hasErrors()) {
            return result;
        }
        applyTargetAttributes(*module, *tm);
    }

    if (!optimizeModule(*module, options.optLevel, diags, tm.get())) {
        return result;
    }

    if (options.emit == EmitKind::LlvmIr || options.dumpIr) {
        std::string irStr;
        llvm::raw_string_ostream irOs(irStr);
        module->print(irOs, nullptr);
        irOs.flush();
        result.textOutput = std::move(irStr);
    }

    result.module = std::move(module);
    result.success = !diags.hasErrors();
    return result;
}

int Driver::runCli(const CompileOptions &options, std::ostream &out, std::ostream &err) const {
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

    if (!diags.diagnostics().empty()) {
        diags.render(err, cleanSources, options.useColor);
    }

    if (!res.success) {
        return 1;
    }

    if (options.dumpIr && !res.textOutput.empty() && options.emit != EmitKind::LlvmIr) {
        out << res.textOutput;
    }

    if (options.verifyOnly) {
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

    const std::string outPath =
        options.outputPath.empty() ? defaultOutputPath(options.inputPath, options.emit)
                                   : options.outputPath;

    switch (options.emit) {
    case EmitKind::Tokens:
    case EmitKind::Ast:
    case EmitKind::Hir:
    case EmitKind::Mem:
    case EmitKind::Par:
    case EmitKind::Hints:
    case EmitKind::LlvmIr:
        if (options.outputPath.empty() && options.emit != EmitKind::LlvmIr) {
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

    case EmitKind::Assembly:
        if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                            OutputKind::AssemblyFile, outPath, diags, options.targetCpu,
                            options.targetFeatures)) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }
        return 0;

    case EmitKind::Object:
        if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                            OutputKind::ObjectFile, outPath, diags, options.targetCpu,
                            options.targetFeatures)) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }
        return 0;

    case EmitKind::Executable: {
        namespace fs = std::filesystem;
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

        const fs::path tempObj = fs::path(exePath).concat(".tmp.o");
        const std::string tempObjStr = tempObj.string();

        if (!emitTargetFile(*res.module, options.targetTriple, options.optLevel,
                            OutputKind::ObjectFile, tempObjStr, diags, options.targetCpu,
                            options.targetFeatures)) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }

        std::vector<std::string> linkInputs = options.extraLinkInputs;
        std::vector<std::string> linkLibs = options.linkLibraries;
        if (res.module && res.module->getFunction("__stag_par_for") != nullptr) {
            auto rtObj = ensureParRuntimeObject(options.targetTriple, diags);
            if (!rtObj.has_value()) {
                std::error_code ec2;
                fs::remove(tempObj, ec2);
                diags.render(err, cleanSources, options.useColor);
                return 1;
            }
            linkInputs.push_back(*rtObj);
#ifndef _WIN32
            linkLibs.push_back("pthread");
#endif
        }

        const bool linked =
            linkExecutable(tempObjStr, exePath, diags, linkInputs,
                           options.linkLibraryDirs, linkLibs, options.targetTriple,
                           options.debugInfo);
        std::error_code ec;
        fs::remove(tempObj, ec);

        if (!linked) {
            diags.render(err, cleanSources, options.useColor);
            return 1;
        }

        if (autoRunTests) {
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
