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

#include "bundle_format.hpp"

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

bool copyStream(std::ifstream &in, std::ofstream &out) {
    std::vector<char> buf(262144);
    while (in) {
        in.read(buf.data(), static_cast<std::streamsize>(buf.size()));
        const std::streamsize got = in.gcount();
        if (got > 0) {
            if (!out.write(buf.data(), got)) return false;
        }
    }
    return !out.fail();
}

} // namespace

// Usage: stag_pack <stub-exe> <version> <payload-dir> <output-exe>
int main(int argc, char **argv) {
    if (argc != 5) {
        std::cerr << "Usage: stag_pack <stub-exe> <version> <payload-dir> <output-exe>\n";
        return 1;
    }
    const fs::path stubPath = argv[1];
    const std::string version = argv[2];
    const fs::path payloadDir = argv[3];
    const fs::path outPath = argv[4];

    if (!fs::exists(stubPath) || !fs::is_directory(payloadDir)) {
        std::cerr << "Invalid stub or payload directory.\n";
        return 1;
    }

    std::error_code ec;
    fs::create_directories(outPath.parent_path(), ec);

    std::ifstream stubIn(stubPath, std::ios::binary);
    std::ofstream out(outPath, std::ios::binary | std::ios::trunc);
    if (!stubIn || !out) {
        std::cerr << "Failed opening stub or output file.\n";
        return 1;
    }
    if (!copyStream(stubIn, out)) {
        std::cerr << "Failed copying installer stub.\n";
        return 1;
    }
    stubIn.close();

    const uint64_t payloadOffset = static_cast<uint64_t>(out.tellp());
    out.write(version.data(), static_cast<std::streamsize>(version.size()));

    std::vector<fs::path> files;
    for (const auto &entry : fs::recursive_directory_iterator(payloadDir)) {
        if (entry.is_regular_file()) {
            files.push_back(entry.path());
        }
    }
    std::sort(files.begin(), files.end());

    for (const auto &f : files) {
        std::string rel = fs::relative(f, payloadDir).generic_string();
        uint32_t mode = 0644;
        if (rel.rfind("bin/", 0) == 0 || rel.ends_with(".sh")) {
            mode = 0755;
        }
        const uint64_t fsize = fs::file_size(f, ec);
        stag_inst::writeU32LE(out, static_cast<uint32_t>(rel.size()));
        out.write(rel.data(), static_cast<std::streamsize>(rel.size()));
        stag_inst::writeU32LE(out, mode);
        stag_inst::writeU64LE(out, fsize);

        std::ifstream fin(f, std::ios::binary);
        if (!fin || !copyStream(fin, out)) {
            std::cerr << "Failed packing file: " << rel << "\n";
            return 1;
        }
    }

    stag_inst::writeU64LE(out, payloadOffset);
    stag_inst::writeU32LE(out, static_cast<uint32_t>(files.size()));
    stag_inst::writeU32LE(out, static_cast<uint32_t>(version.size()));
    out.write(stag_inst::kBundleMagic, 8);
    out.close();

    std::cout << "Packed " << files.size() << " files (version " << version << ") into "
              << outPath.string() << " (" << fs::file_size(outPath, ec) << " bytes)\n";
    return 0;
}
