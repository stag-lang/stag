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

#include "stag/Diagnostics.hpp"
#include "stag/Formatter.hpp"
#include "stag/SourceManager.hpp"
#include "stag/Token.hpp"

#include <string_view>
#include <vector>

namespace stag {

class Lexer {
public:
    Lexer(FileId fileId, std::string_view source, DiagnosticEngine &diags,
          uint32_t baseOffset = 0, bool trackIndentation = true,
          std::vector<Comment> *comments = nullptr) noexcept;

    [[nodiscard]] std::vector<Token> tokenize();

private:
    [[nodiscard]] bool isAtEnd() const noexcept { return pos_ >= source_.size(); }
    [[nodiscard]] char peek(size_t offset = 0) const noexcept;
    char advance() noexcept;
    bool match(char expected) noexcept;

    bool lexBlockComment(uint32_t startOffset);
    Token lexIdentifierOrKeyword(uint32_t startOffset);
    Token lexLabel(uint32_t startOffset);
    Token lexNumber(uint32_t startOffset);
    Token lexString(uint32_t startOffset);
    Token lexFString(uint32_t startOffset);
    Token lexOperatorOrPunct(uint32_t startOffset);

    [[nodiscard]] Span makeSpan(uint32_t begin, uint32_t end) const noexcept {
        return Span{fileId_, baseOffset_ + begin, baseOffset_ + end};
    }

    FileId fileId_;
    std::string_view source_;
    DiagnosticEngine &diags_;
    size_t pos_ = 0;
    size_t lineStartOffset_ = 0;
    uint32_t baseOffset_ = 0;
    bool trackIndentation_ = true;
    std::vector<Comment> *comments_ = nullptr;
};

} // namespace stag
