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

#include "stag/BuildCache.hpp"

#include <atomic>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <sstream>
#include <thread>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif defined(__APPLE__)
#include <mach-o/dyld.h>
#include <unistd.h>
#else
#include <unistd.h>
#endif

namespace stag {

namespace {

constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U,
    0xab1c5ed5U, 0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU,
    0x9bdc06a7U, 0xc19bf174U, 0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU,
    0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU, 0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U, 0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU,
    0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U, 0xa2bfe8a1U, 0xa81a664bU,
    0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U, 0x19a4c116U,
    0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U,
    0xc67178f2U,
};

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

std::string hexEncode(std::string_view input) {
    static constexpr char kHex[] = "0123456789abcdef";
    std::string out;
    out.reserve(input.size() * 2);
    for (char raw : input) {
        const auto ch = static_cast<unsigned char>(raw);
        out.push_back(kHex[(ch >> 4U) & 0x0FU]);
        out.push_back(kHex[ch & 0x0FU]);
    }
    return out;
}

std::optional<std::string> hexDecode(std::string_view hex) {
    if ((hex.size() & 1U) != 0) {
        return std::nullopt;
    }
    auto nibble = [](char c) -> int {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return c - 'a' + 10;
        if (c >= 'A' && c <= 'F') return c - 'A' + 10;
        return -1;
    };
    std::string out;
    out.reserve(hex.size() / 2);
    for (size_t i = 0; i < hex.size(); i += 2) {
        const int hi = nibble(hex[i]);
        const int lo = nibble(hex[i + 1]);
        if (hi < 0 || lo < 0) {
            return std::nullopt;
        }
        out.push_back(static_cast<char>((hi << 4) | lo));
    }
    return out;
}

std::string uniqueTempSuffix() {
    static std::atomic<uint64_t> counter{0};
    const uint64_t seq = counter.fetch_add(1, std::memory_order_relaxed);
#ifdef _WIN32
    const uint64_t pid = static_cast<uint64_t>(GetCurrentProcessId());
#else
    const uint64_t pid = static_cast<uint64_t>(getpid());
#endif
    const size_t tid = std::hash<std::thread::id>{}(std::this_thread::get_id());
    std::ostringstream oss;
    oss << ".tmp." << pid << "." << (tid & 0xFFFFU) << "." << seq;
    return oss.str();
}

std::filesystem::path currentExecutablePath() {
#ifdef _WIN32
    wchar_t buf[MAX_PATH * 4];
    const DWORD len = GetModuleFileNameW(nullptr, buf, static_cast<DWORD>(std::size(buf)));
    if (len > 0 && len < std::size(buf)) {
        return std::filesystem::path(std::wstring(buf, len));
    }
#elif defined(__APPLE__)
    uint32_t size = 0;
    (void)_NSGetExecutablePath(nullptr, &size);
    if (size > 0) {
        std::string buf(size, '\0');
        if (_NSGetExecutablePath(buf.data(), &size) == 0) {
            return std::filesystem::path(buf.c_str());
        }
    }
#else
    std::error_code ec;
    auto p = std::filesystem::read_symlink("/proc/self/exe", ec);
    if (!ec && !p.empty()) {
        return p;
    }
#endif
    return {};
}

} // namespace

Sha256::Sha256() noexcept {
    state_[0] = 0x6a09e667U;
    state_[1] = 0xbb67ae85U;
    state_[2] = 0x3c6ef372U;
    state_[3] = 0xa54ff53aU;
    state_[4] = 0x510e527fU;
    state_[5] = 0x9b05688cU;
    state_[6] = 0x1f83d9abU;
    state_[7] = 0x5be0cd19U;
}

void Sha256::transform(const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (size_t i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4]) << 24U) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16U) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8U) |
               static_cast<uint32_t>(block[i * 4 + 3]);
    }
    for (size_t i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3U);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10U);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = state_[0];
    uint32_t b = state_[1];
    uint32_t c = state_[2];
    uint32_t d = state_[3];
    uint32_t e = state_[4];
    uint32_t f = state_[5];
    uint32_t g = state_[6];
    uint32_t h = state_[7];

    for (size_t i = 0; i < 64; ++i) {
        const uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t temp1 = h + S1 + ch + kSha256K[i] + w[i];
        const uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t temp2 = S0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    state_[0] += a;
    state_[1] += b;
    state_[2] += c;
    state_[3] += d;
    state_[4] += e;
    state_[5] += f;
    state_[6] += g;
    state_[7] += h;
}

void Sha256::update(const void *data, size_t len) noexcept {
    if (finalized_ || len == 0 || data == nullptr) {
        return;
    }
    const auto *bytes = static_cast<const uint8_t *>(data);
    bitCount_ += static_cast<uint64_t>(len) * 8ULL;

    size_t offset = 0;
    if (bufferLen_ > 0) {
        const size_t take = std::min(len, 64U - bufferLen_);
        std::memcpy(buffer_ + bufferLen_, bytes, take);
        bufferLen_ += take;
        offset += take;
        if (bufferLen_ == 64U) {
            transform(buffer_);
            bufferLen_ = 0;
        }
    }
    while (offset + 64U <= len) {
        transform(bytes + offset);
        offset += 64U;
    }
    if (offset < len) {
        bufferLen_ = len - offset;
        std::memcpy(buffer_, bytes + offset, bufferLen_);
    }
}

void Sha256::update(std::string_view text) noexcept {
    update(text.data(), text.size());
}

void Sha256::updateU64(uint64_t value) noexcept {
    uint8_t buf[8];
    for (size_t i = 0; i < 8; ++i) {
        buf[i] = static_cast<uint8_t>((value >> (i * 8U)) & 0xFFU);
    }
    update(buf, 8);
}

void Sha256::updateField(std::string_view tag, std::string_view value) noexcept {
    updateU64(tag.size());
    update(tag);
    updateU64(value.size());
    update(value);
}

std::array<uint8_t, 32> Sha256::finalBytes() noexcept {
    if (!finalized_) {
        finalized_ = true;
        buffer_[bufferLen_++] = 0x80U;
        if (bufferLen_ > 56U) {
            std::memset(buffer_ + bufferLen_, 0, 64U - bufferLen_);
            transform(buffer_);
            bufferLen_ = 0;
        }
        std::memset(buffer_ + bufferLen_, 0, 56U - bufferLen_);
        for (size_t i = 0; i < 8; ++i) {
            buffer_[56 + i] = static_cast<uint8_t>((bitCount_ >> ((7U - i) * 8U)) & 0xFFU);
        }
        transform(buffer_);
    }

    std::array<uint8_t, 32> out{};
    for (size_t i = 0; i < 8; ++i) {
        out[i * 4] = static_cast<uint8_t>((state_[i] >> 24U) & 0xFFU);
        out[i * 4 + 1] = static_cast<uint8_t>((state_[i] >> 16U) & 0xFFU);
        out[i * 4 + 2] = static_cast<uint8_t>((state_[i] >> 8U) & 0xFFU);
        out[i * 4 + 3] = static_cast<uint8_t>(state_[i] & 0xFFU);
    }
    return out;
}

std::string Sha256::finalHex() noexcept {
    static constexpr char kHex[] = "0123456789abcdef";
    const auto digest = finalBytes();
    std::string out;
    out.reserve(64);
    for (uint8_t b : digest) {
        out.push_back(kHex[(b >> 4U) & 0x0FU]);
        out.push_back(kHex[b & 0x0FU]);
    }
    return out;
}

std::string Sha256::hashBytes(const void *data, size_t len) noexcept {
    Sha256 h;
    h.update(data, len);
    return h.finalHex();
}

std::string Sha256::hashString(std::string_view text) noexcept {
    Sha256 h;
    h.update(text);
    return h.finalHex();
}

std::optional<std::string> Sha256::hashFile(const std::filesystem::path &path, uint64_t *outSize) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        return std::nullopt;
    }
    Sha256 h;
    uint64_t total = 0;
    char buf[16384];
    while (ifs) {
        ifs.read(buf, sizeof(buf));
        const std::streamsize n = ifs.gcount();
        if (n > 0) {
            h.update(buf, static_cast<size_t>(n));
            total += static_cast<uint64_t>(n);
        }
    }
    if (ifs.bad()) {
        return std::nullopt;
    }
    if (outSize != nullptr) {
        *outSize = total;
    }
    return h.finalHex();
}

std::string compilerBuildFingerprint() {
    static const std::string kCached = []() {
        Sha256 h;
#ifdef STAG_VERSION_STRING
        h.updateField("ver", STAG_VERSION_STRING);
#else
        h.updateField("ver", "0.2.1");
#endif
        h.updateField("cache_schema", "v1");
        const std::filesystem::path exe = currentExecutablePath();
        if (!exe.empty()) {
            std::error_code ec;
            const auto sz = std::filesystem::file_size(exe, ec);
            if (!ec) {
                h.updateU64(static_cast<uint64_t>(sz));
            }
            const auto wt = std::filesystem::last_write_time(exe, ec);
            if (!ec) {
                h.updateU64(static_cast<uint64_t>(wt.time_since_epoch().count()));
            }
        }
        return h.finalHex();
    }();
    return kCached;
}

std::filesystem::path resolveCacheDirectory(const std::string &outputPath,
                                            const std::string &overrideDir) {
    namespace fs = std::filesystem;
    if (!overrideDir.empty()) {
        return fs::path(overrideDir);
    }
    fs::path outP(outputPath);
    fs::path parent = outP.parent_path();
    if (parent.empty()) {
        return fs::path(".stag-cache");
    }
    return parent / ".stag-cache";
}

bool cachedFileExists(const std::filesystem::path &path) noexcept {
    std::error_code ec;
    if (!std::filesystem::is_regular_file(path, ec) || ec) {
        return false;
    }
    const auto sz = std::filesystem::file_size(path, ec);
    return !ec && sz > 0;
}

bool publishTempFileAtomic(const std::filesystem::path &tmpPath,
                           const std::filesystem::path &dstPath) {
    namespace fs = std::filesystem;
    std::error_code ec;
    if (!dstPath.parent_path().empty()) {
        fs::create_directories(dstPath.parent_path(), ec);
    }
#ifdef _WIN32
    if (MoveFileExW(tmpPath.c_str(), dstPath.c_str(),
                    MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH) != 0) {
        return true;
    }
    // Fallback if another reader briefly holds dstPath: if dstPath already exists and is non-empty,
    // treat content-addressed publication as succeeded and remove our temp file.
    if (cachedFileExists(dstPath)) {
        fs::remove(tmpPath, ec);
        return true;
    }
    fs::remove(tmpPath, ec);
    return false;
#else
    fs::rename(tmpPath, dstPath, ec);
    if (!ec) {
        return true;
    }
    fs::remove(tmpPath, ec);
    return false;
#endif
}

bool writeBytesAtomic(const std::filesystem::path &dstPath, const void *data, size_t size) {
    namespace fs = std::filesystem;
    std::error_code ec;
    if (!dstPath.parent_path().empty()) {
        fs::create_directories(dstPath.parent_path(), ec);
        if (ec) {
            return false;
        }
    }
    fs::path tmpPath = dstPath;
    tmpPath += uniqueTempSuffix();
    {
        std::ofstream ofs(tmpPath, std::ios::binary | std::ios::trunc);
        if (!ofs) {
            return false;
        }
        if (size > 0 && data != nullptr) {
            ofs.write(static_cast<const char *>(data), static_cast<std::streamsize>(size));
        }
        ofs.flush();
        if (!ofs) {
            ofs.close();
            fs::remove(tmpPath, ec);
            return false;
        }
    }
    return publishTempFileAtomic(tmpPath, dstPath);
}

bool copyFileAtomic(const std::filesystem::path &srcPath, const std::filesystem::path &dstPath) {
    namespace fs = std::filesystem;
    std::error_code ec;
    if (!dstPath.parent_path().empty()) {
        fs::create_directories(dstPath.parent_path(), ec);
        if (ec) {
            return false;
        }
    }
    fs::path tmpPath = dstPath;
    tmpPath += uniqueTempSuffix();
    fs::copy_file(srcPath, tmpPath, fs::copy_options::overwrite_existing, ec);
    if (ec) {
        fs::remove(tmpPath, ec);
        return false;
    }
    return publishTempFileAtomic(tmpPath, dstPath);
}

std::optional<BuildManifest> loadBuildManifest(const std::filesystem::path &path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        return std::nullopt;
    }

    std::string header;
    if (!std::getline(ifs, header)) {
        return std::nullopt;
    }
    if (!header.empty() && header.back() == '\r') header.pop_back();
    if (header != "STAG_CACHE_V1") {
        return std::nullopt;
    }

    BuildManifest m;
    std::string line;
    while (std::getline(ifs, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty()) continue;
        const size_t sp = line.find(' ');
        if (sp == std::string::npos) {
            return std::nullopt;
        }
        const std::string_view key(line.data(), sp);
        const std::string_view rest(line.data() + sp + 1, line.size() - sp - 1);
        if (key == "flags") {
            m.flagsHash = std::string(rest);
        } else if (key == "obj") {
            m.objectHash = std::string(rest);
        } else if (key == "part") {
            m.partitionHashes.emplace_back(rest);
        } else if (key == "par_rt") {
            m.needsParRuntime = (rest == "1");
        } else if (key == "diag") {
            auto decoded = hexDecode(rest);
            if (!decoded.has_value()) {
                return std::nullopt;
            }
            m.diagnosticsText = std::move(*decoded);
        } else if (key == "file") {
            // Format: file <sha256> <size> <hex_encoded_path>
            const size_t sp1 = rest.find(' ');
            if (sp1 == std::string_view::npos) return std::nullopt;
            const size_t sp2 = rest.find(' ', sp1 + 1);
            if (sp2 == std::string_view::npos) return std::nullopt;
            const std::string_view sha = rest.substr(0, sp1);
            const std::string_view szStr = rest.substr(sp1 + 1, sp2 - sp1 - 1);
            const std::string_view pathHex = rest.substr(sp2 + 1);
            uint64_t sz = 0;
            for (char c : szStr) {
                if (c < '0' || c > '9') return std::nullopt;
                sz = sz * 10ULL + static_cast<uint64_t>(c - '0');
            }
            auto decPath = hexDecode(pathHex);
            if (!decPath.has_value()) return std::nullopt;
            m.files.push_back(CachedSourceFileEntry{std::move(*decPath), sz, std::string(sha)});
        }
    }

    if (m.flagsHash.empty() || (m.objectHash.empty() && m.partitionHashes.empty())) {
        return std::nullopt;
    }
    return m;
}

bool saveBuildManifest(const std::filesystem::path &path, const BuildManifest &manifest) {
    std::ostringstream oss;
    oss << "STAG_CACHE_V1\n";
    oss << "flags " << manifest.flagsHash << "\n";
    if (!manifest.objectHash.empty()) {
        oss << "obj " << manifest.objectHash << "\n";
    }
    for (const std::string &ph : manifest.partitionHashes) {
        oss << "part " << ph << "\n";
    }
    oss << "par_rt " << (manifest.needsParRuntime ? "1" : "0") << "\n";
    if (!manifest.diagnosticsText.empty()) {
        oss << "diag " << hexEncode(manifest.diagnosticsText) << "\n";
    }
    for (const auto &f : manifest.files) {
        oss << "file " << f.sha256 << " " << f.size << " " << hexEncode(f.path) << "\n";
    }
    const std::string data = oss.str();
    return writeBytesAtomic(path, data.data(), data.size());
}

bool verifyManifestFiles(const BuildManifest &manifest) {
    for (const auto &entry : manifest.files) {
        std::error_code ec;
        const std::filesystem::path p(entry.path);
        const auto curSz = std::filesystem::file_size(p, ec);
        if (ec || static_cast<uint64_t>(curSz) != entry.size) {
            return false;
        }
        uint64_t actualSz = 0;
        const auto curHash = Sha256::hashFile(p, &actualSz);
        if (!curHash.has_value() || actualSz != entry.size || *curHash != entry.sha256) {
            return false;
        }
    }
    return true;
}

} // namespace stag
