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

#include "stag/Ast.hpp"
#include "stag/CImporter.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/SourceManager.hpp"

#include <cstdint>
#include <limits>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace stag {

using ModuleId = uint32_t;
inline constexpr ModuleId kInvalidModuleId = std::numeric_limits<uint32_t>::max();
inline constexpr ModuleId kRootModuleId = 0;

struct ResolvedImport {
    ModuleId targetModule = kInvalidModuleId;
    std::string alias; // Namespace alias for `import a::b [as alias];`, empty for selective imports
    Span aliasSpan;
    std::vector<ast::ImportItem> selectiveItems; // Non-empty for `import a::b::{x, y};`
    Span span;
};

struct LoadedModule {
    ModuleId id = kInvalidModuleId;
    std::string name;
    std::string manglePrefix;
    std::string filePath;
    FileId fileId = kInvalidFileId;
    ast::Program ast;
    std::shared_ptr<CImportedModule> cModule; // Non-null for direct C header modules (`use c`)
    std::vector<ResolvedImport> imports;
};

struct ModuleGraph {
    std::vector<LoadedModule> modules;
};

class ModuleLoader {
public:
    ModuleLoader(SourceManager &sources, DiagnosticEngine &diags,
                 std::vector<std::string> importPaths = {},
                 std::unordered_map<std::string, std::string> virtualFiles = {},
                 std::string kitPath = "", bool enableEmbeddedKit = true,
                 CImportOptions cImportOptions = {}, bool allowLegacyBlocks = false);

    [[nodiscard]] ModuleGraph loadFromRootBuffer(const std::string &rootPath,
                                                 std::string rootSource);

private:
    struct ResolvedSource {
        std::string canonicalKey;
        std::string displayPath;
        bool isVirtual = false;
        std::string virtualContent;
    };

    std::optional<ResolvedSource> resolveModuleFile(const std::string &importerPath,
                                                    const std::vector<std::string> &modPath,
                                                    std::vector<std::string> &triedPaths) const;

    ModuleId loadModuleRecursive(const ResolvedSource &src, const std::string &modDisplayName,
                                 bool isRoot, std::optional<std::string> preloadedContent);

    static std::string normalizeKey(const std::string &path);
    static std::string joinModName(const std::vector<std::string> &segments);
    static std::string sanitizeForMangle(const std::string &name);

    SourceManager &sources_;
    DiagnosticEngine &diags_;
    std::vector<std::string> importPaths_;
    std::unordered_map<std::string, std::string> virtualFiles_;
    std::string kitPath_;
    bool enableEmbeddedKit_ = true;
    CImportOptions cImportOptions_;
    bool allowLegacyBlocks_ = false;

    ModuleGraph graph_;
    std::unordered_map<std::string, ModuleId> loadedByKey_;
    std::vector<std::pair<std::string, std::string>> activeStack_; // (key, displayName)
};

} // namespace stag
