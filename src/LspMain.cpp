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

#include "stag/LspServer.hpp"

#include <cstring>
#include <iostream>

#ifndef STAG_VERSION_STRING
#define STAG_VERSION_STRING "0.2.0"
#endif

int main(int argc, char **argv) {
    bool allowUnsafeLowLevel = false;
    bool allowLegacyBlocks = false;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--version") == 0 || std::strcmp(argv[i], "-v") == 0) {
            std::cout << "stag-lsp " << STAG_VERSION_STRING << "\n";
            return 0;
        }
        if (std::strcmp(argv[i], "--unsafe") == 0) {
            allowUnsafeLowLevel = true;
            continue;
        }
        if (std::strcmp(argv[i], "--allow-legacy-blocks") == 0) {
            allowLegacyBlocks = true;
            continue;
        }
        if (std::strcmp(argv[i], "--help") == 0 || std::strcmp(argv[i], "-h") == 0) {
            std::cout << "Usage: stag-lsp [--unsafe] [--allow-legacy-blocks] [--version | --help]\n"
                      << "Stag Language Server Protocol (LSP 3.17) server over stdio.\n";
            return 0;
        }
    }
    stag::LspServer server;
    server.setAllowUnsafeLowLevel(allowUnsafeLowLevel);
    server.setAllowLegacyBlocks(allowLegacyBlocks);
    return server.runStdio();
}
