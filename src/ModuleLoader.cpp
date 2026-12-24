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

#include "stag/ModuleLoader.hpp"

#include "stag/EmbeddedKit.hpp"
#include "stag/Lexer.hpp"
#include "stag/Parser.hpp"

#include <algorithm>
#include <filesystem>

namespace stag {

namespace fs = std::filesystem;

ModuleLoader::ModuleLoader(SourceManager &sources, DiagnosticEngine &diags,
                           std::vector<std::string> importPaths,
                           std::unordered_map<std::string, std::string> virtualFiles,
                           std::string kitPath, bool enableEmbeddedKit,
                           CImportOptions cImportOptions, bool allowLegacyBlocks)
    : sources_(sources), diags_(diags), importPaths_(std::move(importPaths)),
      kitPath_(std::move(kitPath)), enableEmbeddedKit_(enableEmbeddedKit),
      cImportOptions_(std::move(cImportOptions)), allowLegacyBlocks_(allowLegacyBlocks) {
    for (auto &[k, v] : virtualFiles) {
        virtualFiles_.emplace(normalizeKey(k), std::move(v));
    }
}

std::string ModuleLoader::normalizeKey(const std::string &path) {
    std::string out = path;
    std::replace(out.begin(), out.end(), '\\', '/');
    while (out.size() >= 2 && out[0] == '.' && out[1] == '/') {
        out.erase(0, 2);
    }
    return out;
}

std::string ModuleLoader::joinModName(const std::vector<std::string> &segments) {
    std::string res;
    for (size_t i = 0; i < segments.size(); ++i) {
        if (i > 0) res += "::";
        res += segments[i];
    }
    return res;
}

std::string ModuleLoader::sanitizeForMangle(const std::string &name) {
    std::string out;
    out.reserve(name.size());
    for (char c : name) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
            c == '_') {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    return out;
}

std::optional<ModuleLoader::ResolvedSource> ModuleLoader::resolveModuleFile(
    const std::string &importerPath, const std::vector<std::string> &modPath,
    std::vector<std::string> &triedPaths) const {
    fs::path relFile;
    for (const auto &seg : modPath) {
        relFile /= seg;
    }
    fs::path relFileStag = relFile;
    relFileStag += ".stag";
    fs::path relModStag = relFile / "mod.stag";

    const fs::path importerDir =
        (!importerPath.empty() && importerPath[0] == '<') ? fs::path{}
                                                          : fs::path(importerPath).parent_path();

    // 0. Resolve `kit::...` standard library modules (custom `--kit-path`, virtual overrides, or
    //    the embedded Standard Kit compiled directly into `stagc`).
    if (!modPath.empty() && modPath[0] == "kit") {
        if (!kitPath_.empty()) {
            fs::path subFile;
            for (size_t i = 1; i < modPath.size(); ++i) {
                subFile /= modPath[i];
            }
            std::vector<fs::path> kitCands;
            if (!subFile.empty()) {
                fs::path subStag = subFile;
                subStag += ".stag";
                kitCands.push_back(fs::path(kitPath_) / subStag);
                kitCands.push_back(fs::path(kitPath_) / subFile / "mod.stag");
            }
            kitCands.push_back(fs::path(kitPath_) / relFileStag);
            kitCands.push_back(fs::path(kitPath_) / relModStag);
            for (const auto &cand : kitCands) {
                triedPaths.push_back(cand.string());
                std::error_code ec;
                if (fs::is_regular_file(cand, ec)) {
                    fs::path canon = fs::canonical(cand, ec);
                    if (ec) {
                        ec.clear();
                        canon = fs::weakly_canonical(cand, ec);
                    }
                    std::string key = normalizeKey(ec ? cand.string() : canon.string());
#ifdef _WIN32
                    std::transform(key.begin(), key.end(), key.begin(), [](unsigned char ch) {
                        return static_cast<char>(ch >= 'A' && ch <= 'Z' ? (ch - 'A' + 'a') : ch);
                    });
#endif
                    return ResolvedSource{key, cand.string(), false, ""};
                }
            }
        }
        if (!virtualFiles_.empty()) {
            for (const fs::path &rel : {relFileStag, relModStag}) {
                const std::string vKey = normalizeKey(rel.string());
                if (auto it = virtualFiles_.find(vKey); it != virtualFiles_.end()) {
                    return ResolvedSource{"virt:" + vKey, vKey, true, it->second};
                }
            }
        }
        if (enableEmbeddedKit_) {
            for (const fs::path &rel : {relFileStag, relModStag}) {
                const std::string kKey = normalizeKey(rel.string());
                if (auto content = lookupEmbeddedKitFile(kKey)) {
                    return ResolvedSource{"kit:" + kKey, "<" + kKey + ">", true,
                                          std::string(*content)};
                }
            }
        }
    }

    // 1. Check virtual in-memory files first (for unit/fuzz testing and embedded builds).
    if (!virtualFiles_.empty()) {
        std::vector<std::string> vCandidates;
        if (!importerDir.empty()) {
            vCandidates.push_back(normalizeKey((importerDir / relFileStag).string()));
            vCandidates.push_back(normalizeKey((importerDir / relModStag).string()));
        }
        vCandidates.push_back(normalizeKey(relFileStag.string()));
        vCandidates.push_back(normalizeKey(relModStag.string()));
        for (const auto &dir : importPaths_) {
            vCandidates.push_back(normalizeKey((fs::path(dir) / relFileStag).string()));
            vCandidates.push_back(normalizeKey((fs::path(dir) / relModStag).string()));
        }
        for (const auto &cand : vCandidates) {
            if (auto it = virtualFiles_.find(cand); it != virtualFiles_.end()) {
                return ResolvedSource{"virt:" + cand, cand, true, it->second};
            }
        }
    }

    // 2. Check filesystem paths: relative to importer directory, then `-I` search paths.
    std::vector<fs::path> searchRoots;
    if (!importerDir.empty()) {
        searchRoots.push_back(importerDir);
    } else {
        searchRoots.push_back(fs::path("."));
    }
    for (const auto &dir : importPaths_) {
        searchRoots.push_back(fs::path(dir));
    }

    for (const auto &root : searchRoots) {
        for (const fs::path &rel : {relFileStag, relModStag}) {
            const fs::path cand = root / rel;
            triedPaths.push_back(cand.string());
            std::error_code ec;
            if (fs::is_regular_file(cand, ec)) {
                fs::path canon = fs::canonical(cand, ec);
                if (ec) {
                    ec.clear();
                    canon = fs::weakly_canonical(cand, ec);
                }
                std::string key = normalizeKey(ec ? cand.string() : canon.string());
#ifdef _WIN32
                std::transform(key.begin(), key.end(), key.begin(), [](unsigned char ch) {
                    return static_cast<char>(ch >= 'A' && ch <= 'Z' ? (ch - 'A' + 'a') : ch);
                });
#endif
                return ResolvedSource{key, cand.string(), false, ""};
            }
        }
    }

    return std::nullopt;
}

ModuleId ModuleLoader::loadModuleRecursive(const ResolvedSource &src,
                                           const std::string &modDisplayName, bool isRoot,
                                           std::optional<std::string> preloadedContent) {
    if (auto it = loadedByKey_.find(src.canonicalKey); it != loadedByKey_.end()) {
        return it->second;
    }

    FileId fid = kInvalidFileId;
    if (preloadedContent.has_value()) {
        fid = sources_.addBuffer(src.displayPath, std::move(*preloadedContent));
    } else if (src.isVirtual) {
        fid = sources_.addBuffer(src.displayPath, src.virtualContent);
    } else {
        std::string ioErr;
        auto optFid = sources_.loadFile(src.displayPath, ioErr);
        if (!optFid.has_value()) {
            diags_.error("E2091", "failed to read module '" + modDisplayName + "': " + ioErr,
                         Span{});
            return kInvalidModuleId;
        }
        fid = *optFid;
    }

    const SourceFile *file = sources_.getFile(fid);
    const size_t lexErrBefore = diags_.errorCount();
    Lexer lexer(fid, file->content, diags_);
    std::vector<Token> tokens = lexer.tokenize();

    ast::Program parsedAst;
    if (diags_.errorCount() == lexErrBefore) {
        Parser parser(tokens, diags_, 0, allowLegacyBlocks_);
        parsedAst = parser.parseProgram();
    }

    const ModuleId mid = static_cast<ModuleId>(graph_.modules.size());
    loadedByKey_.emplace(src.canonicalKey, mid);

    LoadedModule mod;
    mod.id = mid;
    mod.name = modDisplayName;
    mod.manglePrefix =
        isRoot ? "" : ("m" + std::to_string(mid) + "_" + sanitizeForMangle(modDisplayName));
    mod.filePath = src.displayPath;
    mod.fileId = fid;
    mod.ast = std::move(parsedAst);
    graph_.modules.push_back(std::move(mod));

    activeStack_.emplace_back(src.canonicalKey, modDisplayName);

    // Copy import declarations so recursive pushes to `graph_.modules` never invalidate references.
    const std::vector<ast::ImportDecl> importsCopy = graph_.modules[mid].ast.imports;
    const bool modUsesFString = graph_.modules[mid].ast.usesFString;
    std::vector<ResolvedImport> resolvedImports;
    resolvedImports.reserve(importsCopy.size());

    // If this module uses formatted strings (`f"..."`), automatically ensure `kit::text` and
    // `kit::scribe` are loaded into the module graph (unless `--no-kit` disables embedded kit).
    if (modUsesFString && enableEmbeddedKit_) {
        for (const std::vector<std::string> &kitMod :
             std::vector<std::vector<std::string>>{{"kit", "text"}, {"kit", "scribe"}}) {
            std::vector<std::string> tried;
            if (auto found = resolveModuleFile(src.displayPath, kitMod, tried)) {
                bool onStack = false;
                for (const auto &[k, _] : activeStack_) {
                    if (k == found->canonicalKey) {
                        onStack = true;
                        break;
                    }
                }
                if (!onStack) {
                    (void)loadModuleRecursive(*found, joinModName(kitMod), false, std::nullopt);
                }
            }
        }
    }

    for (const auto &imp : importsCopy) {
        if (imp.isCImport) {
            const fs::path impDir =
                (!src.displayPath.empty() && src.displayPath[0] == '<')
                    ? fs::path{}
                    : fs::path(src.displayPath).parent_path();
            const std::string importerDirStr = impDir.empty() ? "" : impDir.generic_string();

            CImportOptions cOpts = cImportOptions_;
            cOpts.virtualFiles = &virtualFiles_;
            for (const auto &ip : importPaths_) {
                cOpts.includeDirs.push_back(ip);
            }

            std::shared_ptr<CImportedModule> cMod =
                importCHeader(imp.cHeaderPath, imp.cIsSystemHeader, importerDirStr, cOpts,
                              imp.span, diags_);
            if (!cMod) {
                continue;
            }

            const std::string cKey = "c:" + cMod->unitHash;
            ModuleId targetId = kInvalidModuleId;
            if (auto it = loadedByKey_.find(cKey); it != loadedByKey_.end()) {
                targetId = it->second;
            } else {
                targetId = static_cast<ModuleId>(graph_.modules.size());
                loadedByKey_.emplace(cKey, targetId);

                LoadedModule cm;
                cm.id = targetId;
                cm.name = imp.cIsSystemHeader ? ("c<" + imp.cHeaderPath + ">")
                                              : ("c\"" + imp.cHeaderPath + "\"");
                cm.manglePrefix = "c_" + cMod->unitHash.substr(0, 12);
                cm.filePath = cMod->resolvedDiskPath;
                cm.fileId = kInvalidFileId;
                cm.cModule = std::move(cMod);
                graph_.modules.push_back(std::move(cm));
            }

            ResolvedImport res;
            res.targetModule = targetId;
            res.span = imp.span;
            if (!imp.items.empty()) {
                res.selectiveItems = imp.items;
            } else if (imp.alias.has_value()) {
                res.alias = *imp.alias;
                res.aliasSpan = imp.aliasSpan;
            } else {
                res.alias = defaultCImportAlias(imp.cHeaderPath);
                res.aliasSpan = imp.span;
            }
            resolvedImports.push_back(std::move(res));
            continue;
        }

        const std::string targetModName = joinModName(imp.path);
        std::vector<std::string> tried;
        auto found = resolveModuleFile(src.displayPath, imp.path, tried);
        if (!found.has_value()) {
            std::vector<std::string> helps;
            if (!tried.empty()) {
                helps.push_back("searched: " + tried.front());
            }
            helps.push_back("use '-I <dir>' to add module search directories");
            diags_.error("E2091", "cannot find module '" + targetModName + "'", imp.span, {},
                         std::move(helps));
            continue;
        }

        // Check for import cycle.
        bool isCycle = false;
        size_t cycleStart = 0;
        for (size_t i = 0; i < activeStack_.size(); ++i) {
            if (activeStack_[i].first == found->canonicalKey) {
                isCycle = true;
                cycleStart = i;
                break;
            }
        }
        if (isCycle) {
            std::string chain;
            for (size_t i = cycleStart; i < activeStack_.size(); ++i) {
                if (i > cycleStart) chain += " -> ";
                chain += activeStack_[i].second;
            }
            chain += " -> " + targetModName;
            diags_.error("E2090", "import cycle detected: " + chain, imp.span);
            continue;
        }

        const ModuleId targetId =
            loadModuleRecursive(*found, targetModName, false, std::nullopt);
        if (targetId == kInvalidModuleId) {
            continue;
        }

        ResolvedImport res;
        res.targetModule = targetId;
        res.span = imp.span;
        if (!imp.items.empty()) {
            res.selectiveItems = imp.items;
        } else if (imp.alias.has_value()) {
            res.alias = *imp.alias;
            res.aliasSpan = imp.aliasSpan;
        } else {
            res.alias = imp.path.back();
            res.aliasSpan = imp.span;
        }
        resolvedImports.push_back(std::move(res));
    }

    activeStack_.pop_back();
    graph_.modules[mid].imports = std::move(resolvedImports);
    return mid;
}

ModuleGraph ModuleLoader::loadFromRootBuffer(const std::string &rootPath, std::string rootSource) {
    graph_.modules.clear();
    loadedByKey_.clear();
    activeStack_.clear();

    std::error_code ec;
    fs::path p(rootPath);
    std::string key;
    if (!rootPath.empty() && rootPath[0] != '<' && fs::exists(p, ec)) {
        fs::path canon = fs::canonical(p, ec);
        if (ec) {
            ec.clear();
            canon = fs::weakly_canonical(p, ec);
        }
        key = normalizeKey(ec ? rootPath : canon.string());
#ifdef _WIN32
        std::transform(key.begin(), key.end(), key.begin(), [](unsigned char ch) {
            return static_cast<char>(ch >= 'A' && ch <= 'Z' ? (ch - 'A' + 'a') : ch);
        });
#endif
    } else {
        key = "root:" + normalizeKey(rootPath);
    }

    std::string rootName = p.stem().string();
    if (rootName.empty()) {
        rootName = "root";
    }

    ResolvedSource rootSrc{key, rootPath, true, ""};
    (void)loadModuleRecursive(rootSrc, rootName, true, std::move(rootSource));
    return std::move(graph_);
}

} // namespace stag
