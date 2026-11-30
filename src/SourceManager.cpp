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

#include "stag/SourceManager.hpp"

#include <algorithm>
#include <fstream>
#include <sstream>

namespace stag {

namespace {

std::vector<uint32_t> computeLineStarts(std::string_view text) {
    std::vector<uint32_t> starts;
    starts.push_back(0);
    const size_t n = text.size();
    for (size_t i = 0; i < n; ++i) {
        if (text[i] == '\n') {
            if (i + 1 <= static_cast<size_t>(std::numeric_limits<uint32_t>::max())) {
                starts.push_back(static_cast<uint32_t>(i + 1));
            }
        }
    }
    return starts;
}

} // namespace

FileId SourceManager::addBuffer(std::string path, std::string content) {
    const FileId id = static_cast<FileId>(files_.size());
    SourceFile file;
    file.id = id;
    file.path = std::move(path);
    file.content = std::move(content);
    file.lineStarts = computeLineStarts(file.content);
    files_.push_back(std::move(file));
    return id;
}

std::optional<FileId> SourceManager::loadFile(const std::string &path, std::string &errorOut) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        errorOut = "cannot open file: " + path;
        return std::nullopt;
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    if (ifs.bad()) {
        errorOut = "failed reading file: " + path;
        return std::nullopt;
    }
    return addBuffer(path, oss.str());
}

const SourceFile *SourceManager::getFile(FileId id) const noexcept {
    if (id >= files_.size()) {
        return nullptr;
    }
    return &files_[id];
}

LineCol SourceManager::getLineCol(FileId id, uint32_t offset) const noexcept {
    const SourceFile *file = getFile(id);
    if (!file || file->lineStarts.empty()) {
        return LineCol{1, 1};
    }
    const uint32_t maxOffset = static_cast<uint32_t>(file->content.size());
    const uint32_t clamped = offset > maxOffset ? maxOffset : offset;

    auto it = std::upper_bound(file->lineStarts.begin(), file->lineStarts.end(), clamped);
    const size_t lineIdx = static_cast<size_t>(it - file->lineStarts.begin()) - 1;
    const uint32_t lineStart = file->lineStarts[lineIdx];
    return LineCol{
        static_cast<uint32_t>(lineIdx + 1),
        (clamped - lineStart) + 1,
    };
}

std::string_view SourceManager::getLineText(FileId id, uint32_t line) const noexcept {
    const SourceFile *file = getFile(id);
    if (!file || line == 0 || line > file->lineStarts.size()) {
        return {};
    }
    const uint32_t start = file->lineStarts[line - 1];
    uint32_t end = static_cast<uint32_t>(file->content.size());
    if (line < file->lineStarts.size()) {
        end = file->lineStarts[line];
    }
    while (end > start && (file->content[end - 1] == '\n' || file->content[end - 1] == '\r')) {
        --end;
    }
    return std::string_view(file->content.data() + start, end - start);
}

std::string_view SourceManager::slice(Span span) const noexcept {
    const SourceFile *file = getFile(span.fileId);
    if (!file || !span.isValid()) {
        return {};
    }
    const size_t size = file->content.size();
    if (span.begin > size) {
        return {};
    }
    const size_t clampedEnd = span.end > size ? size : span.end;
    if (clampedEnd < span.begin) {
        return {};
    }
    return std::string_view(file->content.data() + span.begin, clampedEnd - span.begin);
}

} // namespace stag
