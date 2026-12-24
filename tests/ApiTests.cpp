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

#include "TestFramework.hpp"
#include "stag/Stag.hpp"

#include <filesystem>
#include <fstream>
#include <string>

namespace {

using namespace stag::api;

STAG_TEST(api_version_and_embedded_kit_inspection) {
    STAG_CHECK(!version().empty());
    STAG_CHECK(versionMajor() >= 0);
    STAG_CHECK(versionMinor() >= 0);
    STAG_CHECK(versionPatch() >= 0);

    const auto modules = listEmbeddedKitModules();
    STAG_REQUIRE(!modules.empty());

    bool foundIo = false;
    for (std::string_view path : modules) {
        if (path == "kit/io.stag") {
            foundIo = true;
            break;
        }
    }
    STAG_CHECK(foundIo);

    const auto ioSrc = getEmbeddedKitSource("kit/io.stag");
    STAG_REQUIRE(ioSrc.has_value());
    STAG_CHECK(!ioSrc->empty());
    STAG_CHECK(!getEmbeddedKitSource("kit/does_not_exist.stag").has_value());
}

STAG_TEST(api_lex_parse_symbols_and_span_resolution) {
    const std::string src = R"(// Sample module
const LIMIT: i64 = 10

pub record Vec2 {
    x: i64
    y: i64
}

pub func add(a: i64, b: i64) -> i64 = a + b

test "basic" {
    _ := add(1, 2)
}
)";

    const auto lexOut = lex(src, "sample.stag");
    STAG_REQUIRE(lexOut.ok());
    STAG_CHECK(!lexOut.tokens.empty());
    STAG_CHECK_EQ(lexOut.comments.size(), 1u);

    const auto parseOut = parse(src, "sample.stag");
    STAG_REQUIRE(parseOut.ok());
    STAG_CHECK(!parseOut.dumpAst().empty());

    // Legacy indentation and `end` blocks are unconditionally rejected with E1090.
    const std::string legacySrc = "func f() -> i64:\n    return 1\n";
    const auto rejectedLegacy = parse(legacySrc, "legacy.stag");
    STAG_CHECK(!rejectedLegacy.ok());
    STAG_CHECK(rejectedLegacy.renderDiagnostics(false).find("E1090") != std::string::npos);

    // One-way legacy migration translates indentation/end syntax to canonical braces.
    const auto migrated = migrateLegacy(legacySrc, "legacy.stag");
    STAG_REQUIRE(migrated.ok());
    STAG_CHECK(migrated.formatted.find('{') != std::string::npos);
    const auto parsedMigrated = parse(migrated.formatted, "legacy.stag");
    STAG_CHECK(parsedMigrated.ok());

    const auto symbols = collectTopLevelSymbols(parseOut.program, parseOut.sources);
    STAG_REQUIRE(symbols.size() == 4u);
    STAG_CHECK_EQ(symbolKindName(symbols[0].kind), std::string_view("constant"));
    STAG_CHECK_EQ(symbols[0].name, std::string("LIMIT"));
    STAG_CHECK(symbols[0].isConst);
    STAG_CHECK(symbols[0].location.valid);
    STAG_CHECK_EQ(symbols[0].location.filePath, std::string("sample.stag"));
    STAG_CHECK_EQ(symbols[0].location.startLine, 2u);

    STAG_CHECK_EQ(symbolKindName(symbols[1].kind), std::string_view("record"));
    STAG_CHECK_EQ(symbols[1].name, std::string("Vec2"));
    STAG_CHECK(symbols[1].isPublic);

    STAG_CHECK_EQ(symbolKindName(symbols[2].kind), std::string_view("function"));
    STAG_CHECK_EQ(symbols[2].name, std::string("add"));
    STAG_CHECK(symbols[2].isPublic);

    STAG_CHECK_EQ(symbolKindName(symbols[3].kind), std::string_view("test"));
    STAG_CHECK_EQ(symbols[3].name, std::string("basic"));
}

STAG_TEST(api_format_and_legacy_migration) {
    const std::string messy = "func  add( a:i64,b:i64 ) -> i64 = a+b\n";
    const auto fmtOut = stag::api::format(messy, "messy.stag");
    STAG_REQUIRE(fmtOut.ok());
    STAG_CHECK_EQ(fmtOut.formatted, std::string("func add(a: i64, b: i64) -> i64 = a + b\n"));

    const std::string legacyEnd = "func double_val(x: i64) -> i64:\n    return x * 2\nend\n";
    const auto migOut = stag::api::migrateLegacy(legacyEnd, "legacy.stag");
    STAG_REQUIRE(migOut.ok());
    STAG_CHECK(migOut.formatted.find("func double_val(x: i64) -> i64 {\n") != std::string::npos);
    STAG_CHECK(migOut.formatted.find("end") == std::string::npos);
}

STAG_TEST(api_load_modules_analyze_and_compile_llvm_ir) {
    const std::string helperSrc = R"(pub func scale(x: i64) -> i64 = x * 2
)";
    const std::string mainSrc = R"(use helper (scale)

func sum_scaled(xs: []mut i64) {
    for i in 0..xs.len {
        xs[i] = scale(xs[i])
    }
}

func main() -> i32 {
    var a: [4]i64 = [1, 2, 3, 4]
    sum_scaled(a[..])
    return a[3] as i32
}
)";

    LoadOptions loadOpts;
    loadOpts.virtualFiles["helper.stag"] = helperSrc;
    loadOpts.enableEmbeddedKit = false;

    const auto modOut = loadModules(mainSrc, "main.stag", loadOpts);
    STAG_REQUIRE(modOut.ok());
    STAG_CHECK_EQ(modOut.graph.modules.size(), 2u);

    AnalyzeOptions anaOpts;
    anaOpts.load = loadOpts;
    anaOpts.runMemoryAnalysis = true;
    anaOpts.parMode = stag::hir::ParMode::Auto;
    anaOpts.runHintAnalysis = true;

    const auto anaOut = analyze(mainSrc, "main.stag", anaOpts);
    STAG_REQUIRE(anaOut.ok());
    STAG_CHECK(anaOut.memoryAnalyzed);
    STAG_CHECK(anaOut.hintsAnalyzed);
    STAG_CHECK(!anaOut.dumpHir().empty());
    STAG_CHECK(!anaOut.dumpMemoryReport().empty());
    STAG_CHECK(!anaOut.dumpParallelReport().empty());
    STAG_CHECK(!anaOut.dumpHintReport().empty());

    CompileIrOptions irOpts;
    irOpts.load = loadOpts;
    irOpts.optLevel = stag::OptLevel::O2;
    irOpts.parMode = stag::hir::ParMode::Off;

    const auto irOut = compileToLlvmIr(mainSrc, "main.stag", irOpts);
    STAG_REQUIRE(irOut.ok());
    STAG_CHECK(irOut.llvmIr.find("define") != std::string::npos);
    STAG_CHECK(irOut.llvmIr.find("main") != std::string::npos);
}

STAG_TEST(api_file_helpers_and_error_reporting) {
    const auto missing = parseFile("nonexistent_stag_api_test_file_xyz.stag");
    STAG_CHECK(!missing.ok());
    STAG_CHECK(!missing.renderDiagnostics().empty());

    namespace fs = std::filesystem;
    const fs::path tmpPath = fs::temp_directory_path() / "stag_api_test_sample.stag";
    {
        std::ofstream ofs(tmpPath, std::ios::binary | std::ios::trunc);
        STAG_REQUIRE(ofs.good());
        ofs << "func main() -> i32 = 0\n";
    }

    const auto parsed = parseFile(tmpPath.string());
    STAG_CHECK(parsed.ok());

    const auto analyzed = analyzeFile(tmpPath.string());
    STAG_CHECK(analyzed.ok());

    const auto compiled = compileFileToLlvmIr(tmpPath.string());
    STAG_CHECK(compiled.ok());
    STAG_CHECK(compiled.llvmIr.find("main") != std::string::npos);

    std::error_code ec;
    fs::remove(tmpPath, ec);
}

STAG_TEST(api_migrate_legacy_complex_real_world_edge_cases) {
    // Covers real-world edge cases discovered during migration of large legacy codebases:
    //  1. Multi-line record literals inside function call parentheses `push(Rec { ... })`
    //  2. Multi-statement semicolon lines with trailing inline `if cond: return`
    //  3. Single-line `case PAT: if cond: stmt` inside `match`
    //  4. Inline `if !(if c then a else b): continue` (nested `then` inside parens)
    //  5. F-strings containing nested double quotes and brackets inside `{ ... }`
    const std::string legacySrc = R"(record Item:
    x: i64

func ansi(s: str) -> str:
    return s

func helper(v: i64) -> (bool, i64):
    return (v > 0, v)

func test_all(flag: bool, n: i64) -> i64:
    var acc: i64 = 0
    for i in 0..n:
        if !(if flag then i > 1 else i > 2): continue
        (ok, val) := helper(i); if !ok: return 0
        s := f"{ansi("[1;36m")}{val}{ansi("[0m")}"
        _ := s
        match val:
            case 1: if flag: acc += 10
            case _: acc += val
    _ := helper(Item {
        x: acc
    }.x)
    return acc

func main() -> i32:
    return test_all(true, 5) as i32
)";

    const auto mig = migrateLegacy(legacySrc, "legacy_complex.stag");
    STAG_REQUIRE(mig.ok());
    STAG_CHECK(mig.formatted.find('{') != std::string::npos);

    // Must re-parse cleanly in strict brace-only mode with zero errors.
    const auto reparsed = parse(mig.formatted, "legacy_complex.stag");
    STAG_CHECK(reparsed.ok());
}

} // namespace
