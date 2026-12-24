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

/// @file Stag.hpp
/// @brief Public single-include C++20 API for embedding the Stag compiler frontend,
///        static analyzers, formatter, and LLVM IR backend in external tools.
///
/// External tool authors (linters, IDEs, documentation generators, static analyzers,
/// refactoring tools, custom backends, and test harnesses) only need to include
/// `<stag/Stag.hpp>` and link against the `stag_lib` library target.
///
/// Error handling model:
///   The Stag compiler library is built with `-fno-exceptions`. All API functions
///   report errors through `DiagnosticEngine` (accessible on each result struct)
///   and boolean `ok()` helpers rather than throwing C++ exceptions.
///
/// Thread safety:
///   Each API call creates isolated `SourceManager`, `DiagnosticEngine`, and
///   (where applicable) `llvm::LLVMContext` instances. Concurrent calls to
///   independent `stag::api::*` functions across threads are safe.

#pragma once

#include "stag/Ast.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Driver.hpp"
#include "stag/EmbeddedKit.hpp"
#include "stag/FormatConfig.hpp"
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
#include "stag/Token.hpp"
#include "stag/Type.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace stag::api {

// ============================================================================
// Version Metadata
// ============================================================================

/// Returns the semantic version string configured at build time (e.g. "0.1.0").
[[nodiscard]] std::string_view version() noexcept;

/// Returns the major version number configured at build time.
[[nodiscard]] int versionMajor() noexcept;

/// Returns the minor version number configured at build time.
[[nodiscard]] int versionMinor() noexcept;

/// Returns the patch version number configured at build time.
[[nodiscard]] int versionPatch() noexcept;

// ============================================================================
// Source Span Resolution & Top-Level Symbol Inspection
// ============================================================================

/// Human-readable 1-based source location resolved from a byte-offset `Span`.
struct ResolvedLocation {
    std::string filePath;
    uint32_t startLine = 0;
    uint32_t startColumn = 0;
    uint32_t endLine = 0;
    uint32_t endColumn = 0;
    bool valid = false;
};

/// Resolves a byte-offset `Span` into file path and 1-based start/end line and column numbers.
[[nodiscard]] ResolvedLocation resolveSpan(const SourceManager &sources, Span span);

/// Kind of a top-level declaration returned by `collectTopLevelSymbols`.
enum class SymbolKind : uint8_t {
    Import,
    Constant,
    Static,
    ExternGlobal,
    Record,
    Union,
    Choice,
    Trait,
    Attach,
    Function,
    Test,
};

/// Returns a stable lowercase string name for a `SymbolKind` (e.g. "function", "record").
[[nodiscard]] std::string_view symbolKindName(SymbolKind kind) noexcept;

/// Lightweight summary of a top-level declaration for outline views, indexers, and doc tools.
struct SymbolSummary {
    SymbolKind kind = SymbolKind::Function;
    std::string name;
    bool isPublic = false;
    bool isExtern = false;
    bool isConst = false;
    Span span;
    ResolvedLocation location;
};

/// Collects all top-level declarations from a parsed AST in source order.
[[nodiscard]] std::vector<SymbolSummary> collectTopLevelSymbols(const ast::Program &program,
                                                                const SourceManager &sources);

// ============================================================================
// Stage 1: Lexical Analysis
// ============================================================================

/// Configuration options for lexical analysis (`lex`).
struct LexOptions {
    /// Emit indentation tokens (`Indent`/`Dedent`) for off-side rule blocks.
    bool trackIndentation = true;
    /// Capture line and block comments into `LexOutput::comments`.
    bool captureComments = true;
    /// Maximum number of errors recorded before stopping diagnostic accumulation.
    size_t maxErrors = 64;
};

/// Output of `lex()`. Owns the `SourceManager` and `DiagnosticEngine` referenced by token spans.
struct LexOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;
    FileId fileId = kInvalidFileId;
    std::vector<Token> tokens;
    std::vector<Comment> comments;

    /// Returns true if lexing produced zero errors.
    [[nodiscard]] bool ok() const noexcept { return !diagnostics.hasErrors(); }

    /// Renders all diagnostics with source excerpts into a formatted string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Tokenizes a UTF-8 Stag source buffer.
/// @param source      UTF-8 Stag source text.
/// @param virtualPath Display path attached to diagnostics and spans.
/// @param options     Lexer configuration.
[[nodiscard]] LexOutput lex(std::string_view source, std::string virtualPath = "<memory.stag>",
                            const LexOptions &options = {});

// ============================================================================
// Stage 2: Parsing & AST Construction
// ============================================================================

/// Configuration options for single-file parsing (`parse`, `parseFile`).
struct ParseOptions {
    /// Capture comments alongside the token stream (useful for formatters and doc tools).
    bool captureComments = true;
    /// Permit legacy indentation and `end` block syntax (deprecated; emits W1001).
    bool allowLegacyBlocks = false;
    /// Maximum number of errors recorded before stopping diagnostic accumulation.
    size_t maxErrors = 64;
};

/// Output of `parse()` and `parseFile()`. Owns the parsed AST, tokens, sources, and diagnostics.
struct ParseOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;
    FileId fileId = kInvalidFileId;
    std::vector<Token> tokens;
    std::vector<Comment> comments;
    ast::Program program;

    /// Returns true if lexing and parsing produced zero errors.
    [[nodiscard]] bool ok() const noexcept { return !diagnostics.hasErrors(); }

    /// Serializes the parsed AST into a human-readable indented tree representation.
    [[nodiscard]] std::string dumpAst() const;

    /// Renders all diagnostics with source excerpts into a formatted string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Lexes and parses a UTF-8 Stag source buffer into an `ast::Program`.
/// @param source      UTF-8 Stag source text.
/// @param virtualPath Display path attached to diagnostics and spans.
/// @param options     Parser configuration.
[[nodiscard]] ParseOutput parse(std::string_view source, std::string virtualPath = "<memory.stag>",
                                const ParseOptions &options = {});

/// Reads a `.stag` source file from disk and parses it into an `ast::Program`.
/// If reading the file fails, an `E0000` diagnostic is recorded and `ok()` returns false.
[[nodiscard]] ParseOutput parseFile(const std::string &filePath, const ParseOptions &options = {});

// ============================================================================
// Stage 3: Source Formatting & Style Policy Validation
// ============================================================================

/// Output of `format()`.
struct FormatOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;
    bool success = false;
    std::string formatted;

    /// Returns true if formatting succeeded and re-parse verification passed with zero errors.
    [[nodiscard]] bool ok() const noexcept { return success && !diagnostics.hasErrors(); }

    /// Renders any formatting or parse diagnostics into a string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Formats a Stag source buffer into canonical layout according to `options`.
/// The formatter includes an internal re-parse verification pass (`E1999`) so a parse-clean
/// input is never silently corrupted.
/// @note The formatter is currently marked beta.
[[nodiscard]] FormatOutput format(std::string_view source,
                                  std::string virtualPath = "<memory.stag>",
                                  const FormatOptions &options = {});

/// Parses a `format.json` string into a `FormatConfig`.
/// Returns `std::nullopt` and populates `errorOut` on invalid JSON or unknown keys/values.
[[nodiscard]] std::optional<FormatConfig> parseFormatConfig(std::string_view jsonText,
                                                            std::string &errorOut);

/// Loads and parses a `format.json` file from disk.
/// Returns `std::nullopt` and populates `errorOut` if the file cannot be read or parsed.
[[nodiscard]] std::optional<FormatConfig> loadFormatConfig(const std::string &configPath,
                                                           std::string &errorOut);

/// Searches for a `format.json` file alongside `sourcePath`.
[[nodiscard]] std::optional<std::string> findFormatConfig(const std::string &sourcePath);

/// Output of `checkStyle()`.
struct StyleCheckOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;

    /// Returns true if parsing succeeded and zero style policy errors were emitted.
    [[nodiscard]] bool ok() const noexcept { return !diagnostics.hasErrors(); }

    /// Renders all parse and style diagnostics into a string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Parses a Stag source buffer and validates it against a `FormatConfig` policy (`E5001..E5012`).
[[nodiscard]] StyleCheckOutput checkStyle(std::string_view source, const FormatConfig &config,
                                          std::string virtualPath = "<memory.stag>",
                                          bool runtimeChecksEnabled = true);

// ============================================================================
// Stage 4: Multi-Module Loading
// ============================================================================

/// Options controlling module resolution for `loadModules` and `analyze`.
struct LoadOptions {
    /// Additional filesystem directories searched for `use` module imports.
    std::vector<std::string> importPaths;
    /// In-memory virtual files keyed by path (override or supplement disk files).
    std::unordered_map<std::string, std::string> virtualFiles;
    /// Optional filesystem override for the Standard Kit (`kit.*`) directory.
    std::string kitPath;
    /// Enable resolution of embedded `kit.*` Standard Kit modules.
    bool enableEmbeddedKit = true;
    /// Permit legacy indentation and `end` block syntax across loaded modules.
    bool allowLegacyBlocks = false;
    /// Maximum number of errors recorded before stopping diagnostic accumulation.
    size_t maxErrors = 64;
};

/// Output of `loadModules()` and `loadModulesFromFile()`.
struct ModuleLoadOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;
    ModuleGraph graph;

    /// Returns true if all reachable modules loaded and parsed with zero errors.
    [[nodiscard]] bool ok() const noexcept { return !diagnostics.hasErrors(); }

    /// Renders all diagnostics with source excerpts into a formatted string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Loads a root Stag source buffer and recursively resolves all transitive `use` imports.
[[nodiscard]] ModuleLoadOutput loadModules(std::string_view rootSource,
                                           std::string rootPath = "<memory.stag>",
                                           const LoadOptions &options = {});

/// Loads a root `.stag` file from disk and recursively resolves all transitive `use` imports.
[[nodiscard]] ModuleLoadOutput loadModulesFromFile(const std::string &rootFilePath,
                                                   const LoadOptions &options = {});

// ============================================================================
// Stage 5: Semantic Analysis, HIR, Memory/Parallelism, and Optimization Hints
// ============================================================================

/// Configuration options for full static analysis (`analyze`, `analyzeFile`).
struct AnalyzeOptions {
    /// Module loading options (`importPaths`, `virtualFiles`, `kitPath`, `enableEmbeddedKit`).
    LoadOptions load;
    /// Run the Sealed Zone & Separation Memory Model (SZSM) and auto-parallelizer pass.
    bool runMemoryAnalysis = true;
    /// Auto-parallelizer mode passed to `MemoryAnalyzer` when `runMemoryAnalysis` is true.
    hir::ParMode parMode = hir::ParMode::Off;
    /// Run the optimization hint inference and validation pass (`HintAnalyzer`).
    bool runHintAnalysis = true;
    /// Promote all compiler warnings to errors.
    bool warningsAsErrors = false;
};

/// Output of `analyze()` and `analyzeFile()`.
struct AnalysisOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;
    ModuleGraph graph;
    hir::Program hir;
    bool memoryAnalyzed = false;
    bool hintsAnalyzed = false;

    /// Returns true if loading, semantic analysis, memory analysis, and hint analysis succeeded.
    [[nodiscard]] bool ok() const noexcept { return !diagnostics.hasErrors(); }

    /// Serializes the typed HIR program into a human-readable dump.
    [[nodiscard]] std::string dumpHir() const;

    /// Serializes the SZSM memory analysis proof report (empty if `runMemoryAnalysis` was false).
    [[nodiscard]] std::string dumpMemoryReport() const;

    /// Serializes the auto-parallelization analysis report (empty if `runMemoryAnalysis` was false).
    [[nodiscard]] std::string dumpParallelReport() const;

    /// Serializes the optimization hint analysis report (empty if `runHintAnalysis` was false).
    [[nodiscard]] std::string dumpHintReport() const;

    /// Renders all diagnostics with source excerpts into a formatted string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Runs module loading, type checking / HIR lowering, SZSM memory/parallel analysis,
/// and optimization hint analysis on an in-memory Stag source buffer.
[[nodiscard]] AnalysisOutput analyze(std::string_view rootSource,
                                     std::string rootPath = "<memory.stag>",
                                     const AnalyzeOptions &options = {});

/// Runs the full static analysis pipeline on a `.stag` file on disk.
[[nodiscard]] AnalysisOutput analyzeFile(const std::string &rootFilePath,
                                         const AnalyzeOptions &options = {});

// ============================================================================
// Stage 6: Code Generation & Optimization (LLVM IR)
// ============================================================================

/// Configuration options for compiling Stag source to verified LLVM IR text.
struct CompileIrOptions {
    /// Module loading options.
    LoadOptions load;
    /// LLVM optimization level (`O0`, `O1`, `O2`, `O3`, `Os`, `Oz`).
    OptLevel optLevel = OptLevel::O0;
    /// Auto-parallelizer mode (`Off`, `Auto`, `Force`, `Autotune`).
    hir::ParMode parMode = hir::ParMode::Off;
    /// Worker thread count for `--par` (0 = hardware core count).
    int32_t parThreads = 0;
    /// Optional target triple (empty = host target).
    std::string targetTriple;
    /// Optional target CPU (`""`, `"native"`, or explicit LLVM CPU name).
    std::string targetCpu;
    /// Optional target feature list (e.g. `"+avx2,+fma"`).
    std::string targetFeatures;
    /// Emit DWARF/CodeView debug metadata.
    bool debugInfo = false;
    /// Enable runtime bounds, division-by-zero, and overflow checks.
    bool runtimeChecks = true;
    /// Promote all compiler warnings to errors.
    bool warningsAsErrors = false;
    /// Compile `test "..."` blocks into the test harness entry point.
    bool testMode = false;
};

/// Output of `compileToLlvmIr()` and `compileFileToLlvmIr()`.
struct CompileIrOutput {
    SourceManager sources;
    DiagnosticEngine diagnostics;
    bool success = false;
    std::string llvmIr;
    std::vector<std::string> testNames;

    /// Returns true if compilation, LLVM IR verification, and optimization succeeded.
    [[nodiscard]] bool ok() const noexcept { return success && !diagnostics.hasErrors(); }

    /// Renders all diagnostics with source excerpts into a formatted string.
    [[nodiscard]] std::string renderDiagnostics(bool useColor = false) const;
};

/// Compiles a Stag source buffer through the full compiler pipeline and returns verified LLVM IR.
[[nodiscard]] CompileIrOutput compileToLlvmIr(std::string_view rootSource,
                                              std::string rootPath = "<memory.stag>",
                                              const CompileIrOptions &options = {});

/// Compiles a `.stag` file from disk through the full compiler pipeline and returns verified LLVM IR.
[[nodiscard]] CompileIrOutput compileFileToLlvmIr(const std::string &rootFilePath,
                                                  const CompileIrOptions &options = {});

// ============================================================================
// Embedded Standard Kit Inspection
// ============================================================================

/// Lists all relative paths of Standard Kit modules embedded in `stag_lib` (e.g. "kit/io.stag").
[[nodiscard]] std::vector<std::string_view> listEmbeddedKitModules();

/// Returns the UTF-8 source text of an embedded Standard Kit file, or `std::nullopt` if absent.
[[nodiscard]] std::optional<std::string_view> getEmbeddedKitSource(std::string_view relPath) noexcept;

} // namespace stag::api
