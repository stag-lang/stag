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

#include "stag/SourceManager.hpp"

#include <cstddef>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

namespace stag {

enum class Severity : uint8_t {
    Error,
    Warning,
    Note,
    Help,
};

struct DiagnosticNote {
    std::string message;
    Span span;
};

struct Diagnostic {
    Severity severity = Severity::Error;
    std::string code;
    std::string message;
    Span span;
    std::vector<DiagnosticNote> notes;
    std::vector<std::string> helps;
};

class DiagnosticEngine {
public:
    explicit DiagnosticEngine(size_t maxErrors = 64) noexcept : maxErrors_(maxErrors) {}

    void setWarningsAsErrors(bool enabled) noexcept { warningsAsErrors_ = enabled; }
    [[nodiscard]] bool warningsAsErrors() const noexcept { return warningsAsErrors_; }

    void report(Severity severity, std::string code, std::string message, Span span,
                std::vector<DiagnosticNote> notes = {}, std::vector<std::string> helps = {});

    void error(std::string code, std::string message, Span span,
               std::vector<DiagnosticNote> notes = {}, std::vector<std::string> helps = {});
    void warning(std::string code, std::string message, Span span,
                 std::vector<DiagnosticNote> notes = {}, std::vector<std::string> helps = {});

    [[nodiscard]] bool hasErrors() const noexcept { return errorCount_ > 0; }
    [[nodiscard]] size_t errorCount() const noexcept { return errorCount_; }
    [[nodiscard]] size_t warningCount() const noexcept { return warningCount_; }
    [[nodiscard]] bool limitReached() const noexcept { return errorCount_ >= maxErrors_; }

    [[nodiscard]] const std::vector<Diagnostic> &diagnostics() const noexcept {
        return diagnostics_;
    }

    void render(std::ostream &os, const SourceManager &sources, bool useColor = false) const;
    [[nodiscard]] std::string renderToString(const SourceManager &sources,
                                             bool useColor = false) const;

    void clear() noexcept {
        diagnostics_.clear();
        errorCount_ = 0;
        warningCount_ = 0;
    }

private:
    std::vector<Diagnostic> diagnostics_;
    size_t errorCount_ = 0;
    size_t warningCount_ = 0;
    size_t maxErrors_ = 64;
    bool warningsAsErrors_ = false;
};

// Returns the closest candidate by Levenshtein edit distance within a conservative threshold.
[[nodiscard]] std::optional<std::string> findClosestMatch(
    std::string_view needle, const std::vector<std::string> &candidates);

} // namespace stag
