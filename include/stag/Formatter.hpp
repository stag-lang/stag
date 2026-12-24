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
#include "stag/FormatConfig.hpp"
#include "stag/SourceManager.hpp"

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace stag {

struct Comment {
    uint32_t startOffset = 0;
    uint32_t endOffset = 0;
    bool isTrailing = false;
    std::string text;
};

struct FormatOptions {
    int indentWidth = 4;
    IndentStylePolicy indentStyle = IndentStylePolicy::Spaces;
    BlockStylePolicy blockStyle = BlockStylePolicy::Braces;
    SemicolonPolicy semicolons = SemicolonPolicy::Optional;

    [[nodiscard]] static FormatOptions fromConfig(const FormatConfig &cfg) noexcept {
        FormatOptions opts;
        opts.indentWidth = cfg.indentWidth;
        opts.indentStyle = cfg.indentStyle;
        // Official Stag block syntax is always brace-delimited `{ ... }`.
        opts.blockStyle = BlockStylePolicy::Braces;
        opts.semicolons = cfg.semicolons;
        return opts;
    }
};

struct FormatResult {
    bool success = false;
    std::string formatted;
};

// Format a Stag source buffer into canonical style (or style matching `options`) without changing semantics.
[[nodiscard]] FormatResult formatSource(std::string_view source, const std::string &virtualPath,
                                        DiagnosticEngine &diags,
                                        const FormatOptions &options = {});

// Canonical pretty-printer from AST + captured comments to Stag source.
[[nodiscard]] std::string formatProgram(const ast::Program &program,
                                        const std::vector<Comment> &comments,
                                        std::string_view originalSource,
                                        const FormatOptions &options = {});

} // namespace stag
