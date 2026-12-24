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
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <string>
#include <vector>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#endif

namespace stag_inst {

inline constexpr char kBundleMagic[8] = {'S', 'T', 'A', 'G', 'I', 'N', 'S', '1'};
inline constexpr size_t kFooterSize = 8 + 4 + 4 + 8; // payloadOffset(8) + count(4) + verLen(4) + magic(8)

struct BundleEntry {
    std::string relPath; // forward-slash relative path, e.g. "bin/stagc.exe"
    uint32_t mode = 0644;
    uint64_t dataOffset = 0; // absolute byte offset inside executable
    uint64_t dataSize = 0;
};

struct BundleIndex {
    std::string version;
    std::vector<BundleEntry> entries;
};

inline void writeU32LE(std::ostream &os, uint32_t v) {
    unsigned char b[4] = {
        static_cast<unsigned char>(v & 0xFFU),
        static_cast<unsigned char>((v >> 8) & 0xFFU),
        static_cast<unsigned char>((v >> 16) & 0xFFU),
        static_cast<unsigned char>((v >> 24) & 0xFFU),
    };
    os.write(reinterpret_cast<const char *>(b), 4);
}

inline void writeU64LE(std::ostream &os, uint64_t v) {
    unsigned char b[8];
    for (int i = 0; i < 8; ++i) {
        b[i] = static_cast<unsigned char>((v >> (i * 8)) & 0xFFULL);
    }
    os.write(reinterpret_cast<const char *>(b), 8);
}

inline bool readU32LE(std::istream &is, uint32_t &out) {
    unsigned char b[4];
    if (!is.read(reinterpret_cast<char *>(b), 4)) return false;
    out = static_cast<uint32_t>(b[0]) | (static_cast<uint32_t>(b[1]) << 8) |
          (static_cast<uint32_t>(b[2]) << 16) | (static_cast<uint32_t>(b[3]) << 24);
    return true;
}

inline bool readU64LE(std::istream &is, uint64_t &out) {
    unsigned char b[8];
    if (!is.read(reinterpret_cast<char *>(b), 8)) return false;
    out = 0;
    for (int i = 0; i < 8; ++i) {
        out |= static_cast<uint64_t>(b[i]) << (i * 8);
    }
    return true;
}

inline bool readBundleIndex(std::ifstream &ifs, BundleIndex &out, std::string &err) {
    ifs.seekg(0, std::ios::end);
    const std::streamoff fileSize = ifs.tellg();
    if (fileSize < static_cast<std::streamoff>(kFooterSize)) {
        err = "Installer archive footer missing.";
        return false;
    }

    ifs.seekg(fileSize - static_cast<std::streamoff>(kFooterSize), std::ios::beg);
    uint64_t payloadOffset = 0;
    uint32_t fileCount = 0;
    uint32_t versionLen = 0;
    char magic[8] = {};
    if (!readU64LE(ifs, payloadOffset) || !readU32LE(ifs, fileCount) ||
        !readU32LE(ifs, versionLen) || !ifs.read(magic, 8)) {
        err = "Failed to read installer archive footer.";
        return false;
    }
    if (std::memcmp(magic, kBundleMagic, 8) != 0) {
        err = "No embedded Stag payload found in this executable.";
        return false;
    }
    if (payloadOffset >= static_cast<uint64_t>(fileSize) || versionLen > 64 || fileCount > 4096) {
        err = "Corrupted installer archive metadata.";
        return false;
    }

    ifs.seekg(static_cast<std::streamoff>(payloadOffset), std::ios::beg);
    out.version.assign(versionLen, '\0');
    if (versionLen > 0 && !ifs.read(out.version.data(), static_cast<std::streamsize>(versionLen))) {
        err = "Failed to read version metadata.";
        return false;
    }

    out.entries.clear();
    out.entries.reserve(fileCount);
    for (uint32_t i = 0; i < fileCount; ++i) {
        uint32_t pathLen = 0;
        uint32_t mode = 0;
        uint64_t dataSize = 0;
        if (!readU32LE(ifs, pathLen) || pathLen == 0 || pathLen > 1024) {
            err = "Corrupted entry path length in archive.";
            return false;
        }
        std::string relPath(pathLen, '\0');
        if (!ifs.read(relPath.data(), static_cast<std::streamsize>(pathLen))) {
            err = "Failed to read entry path in archive.";
            return false;
        }
        if (!readU32LE(ifs, mode) || !readU64LE(ifs, dataSize)) {
            err = "Failed to read entry metadata in archive.";
            return false;
        }
        const std::streamoff dataOff = ifs.tellg();
        if (dataOff < 0 || static_cast<uint64_t>(dataOff) + dataSize > static_cast<uint64_t>(fileSize)) {
            err = "Entry extends past end of installer file.";
            return false;
        }
        out.entries.push_back(
            BundleEntry{std::move(relPath), mode, static_cast<uint64_t>(dataOff), dataSize});
        ifs.seekg(static_cast<std::streamoff>(dataSize), std::ios::cur);
    }
    return true;
}

inline bool extractBundleEntry(std::ifstream &ifs, const BundleEntry &entry,
                               const std::filesystem::path &destFile, std::string &err) {
    namespace fs = std::filesystem;
    std::error_code ec;
    fs::create_directories(destFile.parent_path(), ec);
    if (ec) {
        err = "Failed to create directory: " + destFile.parent_path().string();
        return false;
    }

    // Write to a sibling temp file then rename so upgrading an active binary stays atomic.
    const fs::path tmpFile = destFile.string() + ".stagnew";
    std::ofstream ofs(tmpFile, std::ios::binary | std::ios::trunc);
    if (!ofs) {
        err = "Cannot open file for writing: " + destFile.string();
        return false;
    }

    ifs.clear();
    ifs.seekg(static_cast<std::streamoff>(entry.dataOffset), std::ios::beg);
    std::vector<char> buf(262144); // 256 KB stream copy buffer
    uint64_t remaining = entry.dataSize;
    while (remaining > 0) {
        const size_t chunk = static_cast<size_t>(remaining < buf.size() ? remaining : buf.size());
        if (!ifs.read(buf.data(), static_cast<std::streamsize>(chunk))) {
            err = "Failed reading embedded file: " + entry.relPath;
            ofs.close();
            fs::remove(tmpFile, ec);
            return false;
        }
        if (!ofs.write(buf.data(), static_cast<std::streamsize>(chunk))) {
            err = "Failed writing file: " + destFile.string();
            ofs.close();
            fs::remove(tmpFile, ec);
            return false;
        }
        remaining -= chunk;
    }
    ofs.close();

    // Best-effort cleanup of any stale .stagold file left by a prior live upgrade.
    const fs::path oldFile = destFile.string() + ".stagold";
    fs::remove(oldFile, ec);
    ec.clear();

    fs::remove(destFile, ec);
    ec.clear();
#ifdef _WIN32
    // On Windows, running binaries/DLLs (e.g. stag-lsp.exe in VS Code) cannot be deleted,
    // but CAN be renamed in place while running; rename out of the way and schedule cleanup.
    if (fs::exists(destFile, ec)) {
        ec.clear();
        const std::wstring dstW = destFile.wstring();
        const std::wstring oldW = oldFile.wstring();
        const std::wstring tmpW = tmpFile.wstring();
        MoveFileExW(dstW.c_str(), oldW.c_str(), MOVEFILE_REPLACE_EXISTING);
        MoveFileExW(oldW.c_str(), nullptr, MOVEFILE_DELAY_UNTIL_REBOOT);
        if (MoveFileExW(tmpW.c_str(), dstW.c_str(), MOVEFILE_REPLACE_EXISTING)) {
            return true;
        }
    }
#endif
    fs::rename(tmpFile, destFile, ec);
    if (ec) {
        // Fallback: direct copy overwrite if rename failed across filesystems.
        fs::copy_file(tmpFile, destFile, fs::copy_options::overwrite_existing, ec);
        fs::remove(tmpFile, ec);
        if (ec) {
            err = "Failed replacing file (close any running stagc/stag-lsp and retry): " +
                  destFile.string();
            return false;
        }
    }
    return true;
}

} // namespace stag_inst
