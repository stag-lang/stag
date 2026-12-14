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

#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace stag {

/// FIPS 180-4 SHA-256 incremental digest calculator (no external dependencies).
class Sha256 {
public:
    Sha256() noexcept;

    void update(const void *data, size_t len) noexcept;
    void update(std::string_view text) noexcept;
    void updateU64(uint64_t value) noexcept;
    /// Hashes a length-delimited tagged field to avoid boundary ambiguity.
    void updateField(std::string_view tag, std::string_view value) noexcept;

    [[nodiscard]] std::array<uint8_t, 32> finalBytes() noexcept;
    [[nodiscard]] std::string finalHex() noexcept;

    [[nodiscard]] static std::string hashBytes(const void *data, size_t len) noexcept;
    [[nodiscard]] static std::string hashString(std::string_view text) noexcept;
    [[nodiscard]] static std::optional<std::string> hashFile(const std::filesystem::path &path,
                                                             uint64_t *outSize = nullptr);

private:
    void transform(const uint8_t block[64]) noexcept;

    uint32_t state_[8];
    uint64_t bitCount_ = 0;
    uint8_t buffer_[64]{};
    size_t bufferLen_ = 0;
    bool finalized_ = false;
};

struct CachedSourceFileEntry {
    std::string path;
    uint64_t size = 0;
    std::string sha256;
};

struct BuildManifest {
    std::string flagsHash;
    std::string objectHash;
    std::vector<std::string> partitionHashes;
    bool needsParRuntime = false;
    std::vector<CachedSourceFileEntry> files;
    std::string diagnosticsText;
};

/// Returns a deterministic fingerprint for the current compiler binary and version.
[[nodiscard]] std::string compilerBuildFingerprint();

/// Resolves the incremental cache directory for an output path (or explicit override).
[[nodiscard]] std::filesystem::path resolveCacheDirectory(const std::string &outputPath,
                                                          const std::string &overrideDir);

/// Checks whether `path` exists as a regular non-empty file.
[[nodiscard]] bool cachedFileExists(const std::filesystem::path &path) noexcept;

/// Atomically writes `size` bytes to `dstPath` via a sibling temporary file and rename.
[[nodiscard]] bool writeBytesAtomic(const std::filesystem::path &dstPath, const void *data,
                                    size_t size);

/// Atomically copies `srcPath` to `dstPath` via a sibling temporary file and rename.
[[nodiscard]] bool copyFileAtomic(const std::filesystem::path &srcPath,
                                  const std::filesystem::path &dstPath);

/// Atomically publishes an existing temporary file into `dstPath` (removes temp on failure).
[[nodiscard]] bool publishTempFileAtomic(const std::filesystem::path &tmpPath,
                                         const std::filesystem::path &dstPath);

/// Loads a cached build manifest if present and syntactically valid.
[[nodiscard]] std::optional<BuildManifest> loadBuildManifest(const std::filesystem::path &path);

/// Saves a build manifest atomically to `path`.
[[nodiscard]] bool saveBuildManifest(const std::filesystem::path &path,
                                     const BuildManifest &manifest);

/// Verifies that every source/config file recorded in `manifest` still matches size and SHA-256.
[[nodiscard]] bool verifyManifestFiles(const BuildManifest &manifest);

} // namespace stag
