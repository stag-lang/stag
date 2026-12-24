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

#include "stag/Diagnostics.hpp"

#include <algorithm>
#include <sstream>

namespace stag {

namespace {

const char *severityName(Severity s) noexcept {
    switch (s) {
    case Severity::Error: return "ERROR";
    case Severity::Warning: return "WARN";
    case Severity::Note: return "note";
    case Severity::Help: return "help";
    }
    return "ERROR";
}

const char *severityColor(Severity s) noexcept {
    switch (s) {
    case Severity::Error: return "\x1b[1;31m";
    case Severity::Warning: return "\x1b[1;33m";
    case Severity::Note: return "\x1b[1;36m";
    case Severity::Help: return "\x1b[1;32m";
    }
    return "";
}

size_t levenshteinDistance(std::string_view a, std::string_view b) {
    const size_t n = a.size();
    const size_t m = b.size();
    if (n == 0) return m;
    if (m == 0) return n;

    std::vector<size_t> prev(m + 1);
    std::vector<size_t> curr(m + 1);
    for (size_t j = 0; j <= m; ++j) {
        prev[j] = j;
    }

    for (size_t i = 1; i <= n; ++i) {
        curr[0] = i;
        for (size_t j = 1; j <= m; ++j) {
            const size_t cost = (a[i - 1] == b[j - 1]) ? 0 : 1;
            curr[j] = std::min({prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + cost});
        }
        std::swap(prev, curr);
    }
    return prev[m];
}

void renderSnippet(std::ostream &os, const SourceManager &sources, Span span, Severity severity,
                   bool useColor, const char *indent = "  ") {
    const SourceFile *file = sources.getFile(span.fileId);
    if (!file || !span.isValid()) {
        return;
    }
    const LineCol startLc = sources.getLineCol(span.fileId, span.begin);
    const std::string_view lineText = sources.getLineText(span.fileId, startLc.line);

    const std::string lineNumStr = std::to_string(startLc.line);
    const std::string pad(lineNumStr.size(), ' ');

    const char *dim = useColor ? "\x1b[2;37m" : "";
    const char *accent = useColor ? severityColor(severity) : "";
    const char *reset = useColor ? "\x1b[0m" : "";

    os << indent << dim << lineNumStr << " :" << reset << " " << lineText << "\n";
    os << indent << dim << pad << " :" << reset << " ";

    const size_t colZero = startLc.column > 0 ? static_cast<size_t>(startLc.column - 1) : 0;
    for (size_t i = 0; i < colZero && i < lineText.size(); ++i) {
        os << (lineText[i] == '\t' ? '\t' : ' ');
    }
    if (colZero > lineText.size()) {
        os << std::string(colZero - lineText.size(), ' ');
    }

    size_t caretLen = 1;
    if (span.end > span.begin) {
        const LineCol endLc = sources.getLineCol(span.fileId, span.end);
        if (endLc.line == startLc.line && endLc.column > startLc.column) {
            caretLen = static_cast<size_t>(endLc.column - startLc.column);
        } else if (colZero < lineText.size()) {
            caretLen = std::max<size_t>(1, lineText.size() - colZero);
        }
    }

    os << accent << std::string(caretLen, '^') << reset << "\n";
}

void renderLocation(std::ostream &os, const SourceManager &sources, Span span, bool useColor) {
    const SourceFile *file = sources.getFile(span.fileId);
    if (!file || !span.isValid()) {
        return;
    }
    const LineCol startLc = sources.getLineCol(span.fileId, span.begin);
    const char *locCol = useColor ? "\x1b[0;36m" : "";
    const char *reset = useColor ? "\x1b[0m" : "";
    os << " (" << locCol << file->path << ":" << startLc.line << ":" << startLc.column << reset
       << ")";
}

} // namespace

void DiagnosticEngine::report(Severity severity, std::string code, std::string message, Span span,
                              std::vector<DiagnosticNote> notes, std::vector<std::string> helps) {
    if (severity == Severity::Warning && warningsAsErrors_) {
        severity = Severity::Error;
        helps.push_back("warning promoted to error because '--Werror' is enabled");
    }
    if (severity == Severity::Error) {
        if (errorCount_ >= maxErrors_) {
            return;
        }
        ++errorCount_;
    } else if (severity == Severity::Warning) {
        ++warningCount_;
    }
    diagnostics_.push_back(Diagnostic{
        severity,
        std::move(code),
        std::move(message),
        span,
        std::move(notes),
        std::move(helps),
    });
}

void DiagnosticEngine::error(std::string code, std::string message, Span span,
                             std::vector<DiagnosticNote> notes, std::vector<std::string> helps) {
    report(Severity::Error, std::move(code), std::move(message), span, std::move(notes),
           std::move(helps));
}

void DiagnosticEngine::warning(std::string code, std::string message, Span span,
                               std::vector<DiagnosticNote> notes, std::vector<std::string> helps) {
    report(Severity::Warning, std::move(code), std::move(message), span, std::move(notes),
           std::move(helps));
}

void DiagnosticEngine::render(std::ostream &os, const SourceManager &sources, bool useColor) const {
    const char *bold = useColor ? "\x1b[1m" : "";
    const char *dim = useColor ? "\x1b[2;37m" : "";
    const char *reset = useColor ? "\x1b[0m" : "";

    for (const Diagnostic &diag : diagnostics_) {
        const char *sevCol = useColor ? severityColor(diag.severity) : "";
        os << sevCol << severityName(diag.severity);
        if (!diag.code.empty()) {
            os << " " << diag.code;
        }
        os << reset;
        if (diag.span.isValid()) {
            renderLocation(os, sources, diag.span, useColor);
        }
        os << bold << ": " << diag.message << reset << "\n";
        if (diag.span.isValid()) {
            renderSnippet(os, sources, diag.span, diag.severity, useColor, "  ");
        }
        for (const DiagnosticNote &note : diag.notes) {
            const char *noteCol = useColor ? severityColor(Severity::Note) : "";
            const bool sameSpanAsParent =
                note.span.isValid() && diag.span.isValid() &&
                note.span.fileId == diag.span.fileId && note.span.begin == diag.span.begin &&
                note.span.end == diag.span.end;
            os << "  " << noteCol << "note" << reset;
            if (note.span.isValid() && !sameSpanAsParent) {
                renderLocation(os, sources, note.span, useColor);
            }
            os << ": " << note.message << "\n";
            if (note.span.isValid() && !sameSpanAsParent) {
                renderSnippet(os, sources, note.span, Severity::Note, useColor, "    ");
            }
        }
        for (const std::string &help : diag.helps) {
            const char *helpCol = useColor ? severityColor(Severity::Help) : "";
            os << "  " << helpCol << "help" << reset << ": " << help << "\n";
        }
    }

    if (errorCount_ > 0 || warningCount_ > 0) {
        os << dim << "summary:" << reset;
        if (errorCount_ > 0) {
            os << " " << (useColor ? "\x1b[1;31m" : "") << errorCount_
               << (errorCount_ == 1 ? " error" : " errors") << reset;
        }
        if (errorCount_ > 0 && warningCount_ > 0) {
            os << ",";
        }
        if (warningCount_ > 0) {
            os << " " << (useColor ? "\x1b[1;33m" : "") << warningCount_
               << (warningCount_ == 1 ? " warning" : " warnings") << reset;
        }
        os << "\n";
    }
}

std::string DiagnosticEngine::renderToString(const SourceManager &sources, bool useColor) const {
    std::ostringstream oss;
    render(oss, sources, useColor);
    return oss.str();
}

std::optional<std::string> findClosestMatch(std::string_view needle,
                                            const std::vector<std::string> &candidates) {
    if (needle.empty() || candidates.empty()) {
        return std::nullopt;
    }
    const size_t maxDist = needle.size() <= 3 ? 1 : 2;
    size_t bestDist = maxDist + 1;
    std::optional<std::string> best;

    for (const std::string &cand : candidates) {
        if (cand == needle) {
            continue;
        }
        const size_t lenDiff =
            cand.size() > needle.size() ? (cand.size() - needle.size()) : (needle.size() - cand.size());
        if (lenDiff > maxDist) {
            continue;
        }
        const size_t d = levenshteinDistance(needle, cand);
        if (d < bestDist) {
            bestDist = d;
            best = cand;
        }
    }
    return best;
}

} // namespace stag
