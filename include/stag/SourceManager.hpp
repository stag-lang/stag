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

#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace stag {

using FileId = uint32_t;
inline constexpr FileId kInvalidFileId = std::numeric_limits<uint32_t>::max();

struct Span {
    FileId fileId = kInvalidFileId;
    uint32_t begin = 0;
    uint32_t end = 0;

    [[nodiscard]] bool isValid() const noexcept {
        return fileId != kInvalidFileId && begin <= end;
    }

    [[nodiscard]] uint32_t length() const noexcept {
        return end >= begin ? (end - begin) : 0;
    }

    [[nodiscard]] static Span merge(Span a, Span b) noexcept {
        if (!a.isValid()) {
            return b;
        }
        if (!b.isValid()) {
            return a;
        }
        if (a.fileId != b.fileId) {
            return a;
        }
        return Span{
            a.fileId,
            a.begin < b.begin ? a.begin : b.begin,
            a.end > b.end ? a.end : b.end,
        };
    }
};

struct LineCol {
    uint32_t line = 1;
    uint32_t column = 1;
};

struct SourceFile {
    FileId id = kInvalidFileId;
    std::string path;
    std::string content;
    std::vector<uint32_t> lineStarts;
};

class SourceManager {
public:
    FileId addBuffer(std::string path, std::string content);
    std::optional<FileId> loadFile(const std::string &path, std::string &errorOut);

    [[nodiscard]] const SourceFile *getFile(FileId id) const noexcept;
    [[nodiscard]] LineCol getLineCol(FileId id, uint32_t offset) const noexcept;
    [[nodiscard]] std::string_view getLineText(FileId id, uint32_t line) const noexcept;
    [[nodiscard]] std::string_view slice(Span span) const noexcept;

private:
    std::vector<SourceFile> files_;
};

} // namespace stag
