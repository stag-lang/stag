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

#pragma once

#include "stag/Ast.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/SourceManager.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

namespace stag {

enum class BlockStylePolicy : uint8_t {
    Any = 0,
    Indent,
    Braces,
    End,
};

enum class SemicolonPolicy : uint8_t {
    Optional = 0,
    Required,
    Forbidden,
};

enum class IndentStylePolicy : uint8_t {
    Spaces = 0,
    Tabs,
};

enum class NamingPolicy : uint8_t {
    Any = 0,
    SnakeCase,
    CamelCase,
    PascalCase,
    UpperSnake,
};

struct FormatConfig {
    // Official Stag block syntax is brace-delimited `{ ... }`.
    // Legacy enum values remain for compatibility, but format.json cannot select or enforce block styles.
    BlockStylePolicy blockStyle = BlockStylePolicy::Braces;
    SemicolonPolicy semicolons = SemicolonPolicy::Optional;
    IndentStylePolicy indentStyle = IndentStylePolicy::Spaces;
    int indentWidth = 4;

    int maxLineLength = 0;    // 0 = unlimited
    int maxFnStatements = 0;  // 0 = unlimited
    int maxFnParams = 0;      // 0 = unlimited
    int maxNestingDepth = 0;  // 0 = unlimited
    int maxFileLines = 0;     // 0 = unlimited

    bool requireReturnType = false;
    bool noTrailingWhitespace = false;
    bool requireFinalNewline = false;

    NamingPolicy namingFunctions = NamingPolicy::Any;
    NamingPolicy namingTypes = NamingPolicy::Any;
    NamingPolicy namingConstants = NamingPolicy::Any;

    bool disallowUnchecked = false;
    bool forbidUnusedWarnings = false;
    bool enforce = true;
};

// Parse JSON text directly into a FormatConfig. Returns false and sets `errorOut` on invalid JSON or unknown keys/values.
[[nodiscard]] bool parseFormatConfigJson(std::string_view json, FormatConfig &out,
                                         std::string &errorOut);

// Load and parse a `format.json` file from disk, reporting errors via `diags`.
[[nodiscard]] bool loadFormatConfigFile(const std::string &path, FormatConfig &out,
                                        DiagnosticEngine &diags);

// Search the directory of `sourcePath` for a sibling `format.json` file.
[[nodiscard]] std::optional<std::string> discoverFormatConfig(const std::string &sourcePath);

// Validate an AST + raw source buffer against `config`, emitting E5001..E5012 diagnostics on violations.
void validateProgramStyle(const ast::Program &program, std::string_view source, FileId fileId,
                          const FormatConfig &config, bool runtimeChecksEnabled,
                          DiagnosticEngine &diags);

} // namespace stag
