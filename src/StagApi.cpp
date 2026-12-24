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

#include "stag/Stag.hpp"

#include <algorithm>
#include <fstream>
#include <sstream>
#include <utility>

#ifndef STAG_VERSION_STRING
#define STAG_VERSION_STRING "0.2.0"
#endif
#ifndef STAG_VERSION_MAJOR
#define STAG_VERSION_MAJOR 0
#endif
#ifndef STAG_VERSION_MINOR
#define STAG_VERSION_MINOR 2
#endif
#ifndef STAG_VERSION_PATCH
#define STAG_VERSION_PATCH 0
#endif

namespace stag::api {

namespace {

bool readFileContents(const std::string &path, std::string &out, std::string &errOut) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        errOut = "failed to open file '" + path + "'";
        return false;
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    if (ifs.bad()) {
        errOut = "failed to read file '" + path + "'";
        return false;
    }
    out = oss.str();
    return true;
}

std::string joinImportPath(const std::vector<std::string> &segments) {
    std::string out;
    for (size_t i = 0; i < segments.size(); ++i) {
        if (i > 0) out.push_back('.');
        out += segments[i];
    }
    return out;
}

} // namespace

std::string_view version() noexcept { return STAG_VERSION_STRING; }
int versionMajor() noexcept { return STAG_VERSION_MAJOR; }
int versionMinor() noexcept { return STAG_VERSION_MINOR; }
int versionPatch() noexcept { return STAG_VERSION_PATCH; }

ResolvedLocation resolveSpan(const SourceManager &sources, Span span) {
    ResolvedLocation loc;
    if (!span.isValid()) {
        return loc;
    }
    const SourceFile *file = sources.getFile(span.fileId);
    if (!file) {
        return loc;
    }
    const LineCol startLc = sources.getLineCol(span.fileId, span.begin);
    const LineCol endLc = sources.getLineCol(span.fileId, span.end);
    loc.filePath = file->path;
    loc.startLine = startLc.line;
    loc.startColumn = startLc.column;
    loc.endLine = endLc.line;
    loc.endColumn = endLc.column;
    loc.valid = true;
    return loc;
}

std::string_view symbolKindName(SymbolKind kind) noexcept {
    switch (kind) {
    case SymbolKind::Import: return "import";
    case SymbolKind::Constant: return "constant";
    case SymbolKind::Static: return "static";
    case SymbolKind::ExternGlobal: return "extern_global";
    case SymbolKind::Record: return "record";
    case SymbolKind::Union: return "union";
    case SymbolKind::Choice: return "choice";
    case SymbolKind::Trait: return "trait";
    case SymbolKind::Attach: return "attach";
    case SymbolKind::Function: return "function";
    case SymbolKind::Test: return "test";
    }
    return "unknown";
}

std::vector<SymbolSummary> collectTopLevelSymbols(const ast::Program &program,
                                                  const SourceManager &sources) {
    std::vector<SymbolSummary> symbols;
    auto push = [&](SymbolKind kind, std::string name, bool isPub, bool isExt, bool isConst,
                    Span span) {
        SymbolSummary s;
        s.kind = kind;
        s.name = std::move(name);
        s.isPublic = isPub;
        s.isExtern = isExt;
        s.isConst = isConst;
        s.span = span;
        s.location = resolveSpan(sources, span);
        symbols.push_back(std::move(s));
    };

    for (const auto &imp : program.imports) {
        push(SymbolKind::Import, joinImportPath(imp.path), false, false, false, imp.span);
    }
    for (const auto &c : program.constants) {
        push(SymbolKind::Constant, c.name, c.isPub, false, true, c.span);
    }
    for (const auto &st : program.statics) {
        push(SymbolKind::Static, st.name, st.isPub, false, !st.isMutable, st.span);
    }
    for (const auto &eg : program.externGlobals) {
        push(SymbolKind::ExternGlobal, eg.name, eg.isPub, true, !eg.isMutable, eg.span);
    }
    for (const auto &rec : program.records) {
        push(rec.isUnion ? SymbolKind::Union : SymbolKind::Record, rec.name, rec.isPub,
             rec.isExtern, false, rec.span);
    }
    for (const auto &ch : program.choices) {
        push(SymbolKind::Choice, ch.name, ch.isPub, false, false, ch.span);
    }
    for (const auto &tr : program.traits) {
        push(SymbolKind::Trait, tr.name, tr.isPub, false, false, tr.span);
    }
    for (const auto &on : program.onBlocks) {
        if (on.wasInline) continue;
        std::string name = on.targetType;
        if (on.forTrait.has_value()) {
            name += " : ";
            if (on.forTrait->moduleAlias.has_value()) {
                name += *on.forTrait->moduleAlias + ".";
            }
            name += on.forTrait->name;
        }
        push(SymbolKind::Attach, std::move(name), false, false, false, on.span);
    }
    for (const auto &fn : program.functions) {
        push(SymbolKind::Function, fn.name, fn.isPub, fn.isExtern, fn.isConst, fn.span);
    }
    for (const auto &td : program.tests) {
        push(SymbolKind::Test, td.name, false, false, false, td.span);
    }

    std::stable_sort(symbols.begin(), symbols.end(),
                     [](const SymbolSummary &a, const SymbolSummary &b) {
                         return a.span.begin < b.span.begin;
                     });
    return symbols;
}

std::string LexOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

LexOutput lex(std::string_view source, std::string virtualPath, const LexOptions &options) {
    LexOutput out;
    out.diagnostics = DiagnosticEngine(options.maxErrors);
    out.fileId = out.sources.addBuffer(std::move(virtualPath), std::string(source));
    const SourceFile *file = out.sources.getFile(out.fileId);
    Lexer lexer(out.fileId, file->content, out.diagnostics, 0, options.trackIndentation,
                options.captureComments ? &out.comments : nullptr);
    out.tokens = lexer.tokenize();
    return out;
}

std::string ParseOutput::dumpAst() const {
    std::ostringstream oss;
    ast::dumpAst(program, oss);
    return oss.str();
}

std::string ParseOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

ParseOutput parse(std::string_view source, std::string virtualPath, const ParseOptions &options) {
    ParseOutput out;
    out.diagnostics = DiagnosticEngine(options.maxErrors);
    out.fileId = out.sources.addBuffer(std::move(virtualPath), std::string(source));
    const SourceFile *file = out.sources.getFile(out.fileId);
    Lexer lexer(out.fileId, file->content, out.diagnostics, 0, true,
                options.captureComments ? &out.comments : nullptr);
    out.tokens = lexer.tokenize();
    if (!out.diagnostics.hasErrors()) {
        Parser parser(out.tokens, out.diagnostics, 0, options.allowLegacyBlocks);
        out.program = parser.parseProgram();
    }
    return out;
}

ParseOutput parseFile(const std::string &filePath, const ParseOptions &options) {
    std::string content;
    std::string ioErr;
    if (!readFileContents(filePath, content, ioErr)) {
        ParseOutput out;
        out.diagnostics = DiagnosticEngine(options.maxErrors);
        out.diagnostics.error("E0000", ioErr, Span{});
        return out;
    }
    return parse(content, filePath, options);
}

std::string FormatOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

FormatOutput format(std::string_view source, std::string virtualPath, const FormatOptions &options) {
    FormatOutput out;
    (void)out.sources.addBuffer(virtualPath, std::string(source));
    FormatResult res = formatSource(source, virtualPath, out.diagnostics, options);
    out.success = res.success;
    out.formatted = std::move(res.formatted);
    return out;
}

std::optional<FormatConfig> parseFormatConfig(std::string_view jsonText, std::string &errorOut) {
    FormatConfig cfg;
    if (!parseFormatConfigJson(jsonText, cfg, errorOut)) {
        return std::nullopt;
    }
    return cfg;
}

std::optional<FormatConfig> loadFormatConfig(const std::string &configPath, std::string &errorOut) {
    DiagnosticEngine diags;
    FormatConfig cfg;
    if (!loadFormatConfigFile(configPath, cfg, diags)) {
        if (!diags.diagnostics().empty()) {
            errorOut = diags.diagnostics()[0].message;
        } else {
            errorOut = "failed to load format config '" + configPath + "'";
        }
        return std::nullopt;
    }
    return cfg;
}

std::optional<std::string> findFormatConfig(const std::string &sourcePath) {
    return discoverFormatConfig(sourcePath);
}

std::string StyleCheckOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

StyleCheckOutput checkStyle(std::string_view source, const FormatConfig &config,
                            std::string virtualPath, bool runtimeChecksEnabled) {
    StyleCheckOutput out;
    const FileId fid = out.sources.addBuffer(std::move(virtualPath), std::string(source));
    const SourceFile *file = out.sources.getFile(fid);
    Lexer lexer(fid, file->content, out.diagnostics);
    auto tokens = lexer.tokenize();
    if (out.diagnostics.hasErrors()) {
        return out;
    }
    Parser parser(tokens, out.diagnostics);
    ast::Program prog = parser.parseProgram();
    if (out.diagnostics.hasErrors()) {
        return out;
    }
    validateProgramStyle(prog, file->content, fid, config, runtimeChecksEnabled, out.diagnostics);
    return out;
}

std::string ModuleLoadOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

ModuleLoadOutput loadModules(std::string_view rootSource, std::string rootPath,
                             const LoadOptions &options) {
    ModuleLoadOutput out;
    out.diagnostics = DiagnosticEngine(options.maxErrors);
    ModuleLoader loader(out.sources, out.diagnostics, options.importPaths, options.virtualFiles,
                        options.kitPath, options.enableEmbeddedKit, CImportOptions{},
                        options.allowLegacyBlocks);
    out.graph = loader.loadFromRootBuffer(rootPath, std::string(rootSource));
    return out;
}

ModuleLoadOutput loadModulesFromFile(const std::string &rootFilePath, const LoadOptions &options) {
    std::string content;
    std::string ioErr;
    if (!readFileContents(rootFilePath, content, ioErr)) {
        ModuleLoadOutput out;
        out.diagnostics = DiagnosticEngine(options.maxErrors);
        out.diagnostics.error("E0000", ioErr, Span{});
        return out;
    }
    return loadModules(content, rootFilePath, options);
}

std::string AnalysisOutput::dumpHir() const {
    std::ostringstream oss;
    hir::dumpHir(hir, oss);
    return oss.str();
}

std::string AnalysisOutput::dumpMemoryReport() const {
    if (!memoryAnalyzed) return {};
    std::ostringstream oss;
    stag::dumpMemoryReport(hir, oss);
    return oss.str();
}

std::string AnalysisOutput::dumpParallelReport() const {
    if (!memoryAnalyzed) return {};
    std::ostringstream oss;
    stag::dumpParallelReport(hir, oss);
    return oss.str();
}

std::string AnalysisOutput::dumpHintReport() const {
    if (!hintsAnalyzed) return {};
    std::ostringstream oss;
    stag::dumpHintReport(hir, oss);
    return oss.str();
}

std::string AnalysisOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

AnalysisOutput analyze(std::string_view rootSource, std::string rootPath,
                       const AnalyzeOptions &options) {
    AnalysisOutput out;
    out.diagnostics = DiagnosticEngine(options.load.maxErrors);
    out.diagnostics.setWarningsAsErrors(options.warningsAsErrors);

    ModuleLoader loader(out.sources, out.diagnostics, options.load.importPaths,
                        options.load.virtualFiles, options.load.kitPath,
                        options.load.enableEmbeddedKit, CImportOptions{},
                        options.load.allowLegacyBlocks);
    out.graph = loader.loadFromRootBuffer(rootPath, std::string(rootSource));
    if (out.diagnostics.hasErrors()) {
        return out;
    }

    SemanticAnalyzer sema(out.diagnostics);
    out.hir = sema.analyze(out.graph);
    if (out.diagnostics.hasErrors()) {
        return out;
    }

    if (options.runMemoryAnalysis) {
        MemoryAnalyzer mem(out.diagnostics);
        mem.analyze(out.hir, options.parMode);
        out.memoryAnalyzed = true;
        if (out.diagnostics.hasErrors()) {
            return out;
        }
    }

    if (options.runHintAnalysis) {
        HintAnalyzer hints(out.diagnostics);
        hints.analyze(out.hir);
        out.hintsAnalyzed = true;
    }

    return out;
}

AnalysisOutput analyzeFile(const std::string &rootFilePath, const AnalyzeOptions &options) {
    std::string content;
    std::string ioErr;
    if (!readFileContents(rootFilePath, content, ioErr)) {
        AnalysisOutput out;
        out.diagnostics = DiagnosticEngine(options.load.maxErrors);
        out.diagnostics.error("E0000", ioErr, Span{});
        return out;
    }
    return analyze(content, rootFilePath, options);
}

std::string CompileIrOutput::renderDiagnostics(bool useColor) const {
    return diagnostics.renderToString(sources, useColor);
}

CompileIrOutput compileToLlvmIr(std::string_view rootSource, std::string rootPath,
                                const CompileIrOptions &options) {
    CompileIrOutput out;
    out.diagnostics = DiagnosticEngine(options.load.maxErrors);
    out.diagnostics.setWarningsAsErrors(options.warningsAsErrors);

    CompileOptions copts;
    copts.emit = EmitKind::LlvmIr;
    copts.optLevel = options.optLevel;
    copts.parMode = options.parMode;
    copts.parThreads = options.parThreads;
    copts.targetTriple = options.targetTriple;
    copts.targetCpu = options.targetCpu;
    copts.targetFeatures = options.targetFeatures;
    copts.importPaths = options.load.importPaths;
    copts.virtualFiles = options.load.virtualFiles;
    copts.kitPath = options.load.kitPath;
    copts.enableEmbeddedKit = options.load.enableEmbeddedKit;
    copts.debugInfo = options.debugInfo;
    copts.runtimeChecks = options.runtimeChecks;
    copts.warningsAsErrors = options.warningsAsErrors;
    copts.testMode = options.testMode;

    llvm::LLVMContext llvmCtx;
    Driver driver;
    CompileResult cres =
        driver.compileBuffer(rootPath, std::string(rootSource), copts, llvmCtx, out.sources,
                             out.diagnostics);
    out.success = cres.success;
    out.llvmIr = std::move(cres.textOutput);
    out.testNames = std::move(cres.testNames);
    return out;
}

CompileIrOutput compileFileToLlvmIr(const std::string &rootFilePath,
                                    const CompileIrOptions &options) {
    std::string content;
    std::string ioErr;
    if (!readFileContents(rootFilePath, content, ioErr)) {
        CompileIrOutput out;
        out.diagnostics = DiagnosticEngine(options.load.maxErrors);
        out.diagnostics.error("E0000", ioErr, Span{});
        return out;
    }
    return compileToLlvmIr(content, rootFilePath, options);
}

std::vector<std::string_view> listEmbeddedKitModules() {
    const auto &entries = allEmbeddedKitFiles();
    std::vector<std::string_view> paths;
    paths.reserve(entries.size());
    for (const auto &entry : entries) {
        paths.push_back(entry.path);
    }
    return paths;
}

std::optional<std::string_view> getEmbeddedKitSource(std::string_view relPath) noexcept {
    return lookupEmbeddedKitFile(relPath);
}

} // namespace stag::api
