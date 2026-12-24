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

#include "stag/CImporter.hpp"

#include "stag/BuildCache.hpp"
#include "stag/Hir.hpp"
#include "stag/Token.hpp"

#include <llvm/Bitcode/BitcodeReader.h>
#include <llvm/IR/Attributes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/GlobalValue.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>
#include <llvm/Linker/Linker.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/Process.h>
#include <llvm/Support/Program.h>
#include <llvm/TargetParser/Host.h>

#if STAG_HAS_LIBCLANG
#include <clang-c/Index.h>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <dlfcn.h>
#endif
#endif

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <mutex>
#include <optional>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace stag {

namespace fs = std::filesystem;

namespace {

constexpr int kMaxCTypeDepth = 48;
constexpr size_t kMaxMacroProbeCount = 4096;

std::string normalizePathSlashes(std::string p) {
    std::replace(p.begin(), p.end(), '\\', '/');
    while (p.size() >= 2 && p[0] == '.' && p[1] == '/') {
        p.erase(0, 2);
    }
    return p;
}

std::string findClangExecutable() {
    static std::mutex mu;
    static bool searched = false;
    static std::string cachedPath;
    std::lock_guard<std::mutex> lock(mu);
    if (searched) {
        return cachedPath;
    }
    searched = true;

#ifdef __APPLE__
    const char *appleUpstream[] = {
        "/opt/homebrew/opt/llvm/bin/clang",
        "/usr/local/opt/llvm/bin/clang",
    };
    for (const char *p : appleUpstream) {
        std::error_code ec;
        if (fs::is_regular_file(p, ec)) {
            cachedPath = p;
            return cachedPath;
        }
    }
#endif
    const char *candidates[] = {
        "clang",    "clang-23", "clang-22", "clang-21",
        "clang-20", "clang-19", "clang-18",
    };
    for (const char *cand : candidates) {
        if (auto found = llvm::sys::findProgramByName(cand)) {
            cachedPath = *found;
            return cachedPath;
        }
    }
    return cachedPath;
}

struct ClangToolchainProbe {
    bool probed = false;
    std::string clangExe;
    std::string resourceDir;
    std::vector<std::string> systemIncludeDirs;
};

const ClangToolchainProbe &probeClangToolchain() {
    static std::mutex mu;
    static ClangToolchainProbe probe;
    std::lock_guard<std::mutex> lock(mu);
    if (probe.probed) {
        return probe;
    }
    probe.probed = true;
    probe.clangExe = findClangExecutable();
    if (probe.clangExe.empty()) {
        return probe;
    }

    std::error_code ec;
    const fs::path tmpDir = fs::temp_directory_path(ec);
    if (ec) {
        return probe;
    }
    static std::atomic<uint64_t> counter{0};
    const uint64_t id = ++counter;
    const uint64_t pid = static_cast<uint64_t>(llvm::sys::Process::getProcessId());
    const std::string tag = std::to_string(pid) + "_" + std::to_string(id);
    const fs::path emptyC = tmpDir / ("stag_clang_probe_" + tag + ".c");
    const fs::path outFile = tmpDir / ("stag_clang_probe_" + tag + ".out");
    const fs::path errFile = tmpDir / ("stag_clang_probe_" + tag + ".err");

    {
        std::ofstream ofs(emptyC, std::ios::binary);
        ofs << "/* stag probe */\n";
    }

    const std::string emptyCStr = emptyC.string();
    const std::string outFileStr = outFile.string();
    const std::string errFileStr = errFile.string();

    // 1) Query -print-resource-dir
    {
        std::vector<llvm::StringRef> args = {probe.clangExe, "-print-resource-dir"};
        std::optional<llvm::StringRef> redirects[3] = {std::nullopt, llvm::StringRef(outFileStr),
                                                       llvm::StringRef(errFileStr)};
        std::string execErr;
        if (llvm::sys::ExecuteAndWait(probe.clangExe, args, std::nullopt, redirects, 0, 0,
                                      &execErr) == 0) {
            std::ifstream ifs(outFile);
            std::string line;
            if (std::getline(ifs, line)) {
                while (!line.empty() && (line.back() == '\r' || line.back() == '\n' ||
                                         line.back() == ' ' || line.back() == '\t')) {
                    line.pop_back();
                }
                if (!line.empty()) {
                    probe.resourceDir = line;
                }
            }
        }
    }

    // 2) Query default system include search directories (`clang -E -x c -v <empty.c>`)
    {
        std::vector<llvm::StringRef> args = {probe.clangExe, "-E", "-x", "c", "-v", emptyCStr};
        std::optional<llvm::StringRef> redirects[3] = {std::nullopt, llvm::StringRef(outFileStr),
                                                       llvm::StringRef(errFileStr)};
        std::string execErr;
        if (llvm::sys::ExecuteAndWait(probe.clangExe, args, std::nullopt, redirects, 0, 0,
                                      &execErr) == 0) {
            std::ifstream ifs(errFile);
            std::string line;
            bool inSearchList = false;
            while (std::getline(ifs, line)) {
                while (!line.empty() && (line.back() == '\r' || line.back() == '\n')) {
                    line.pop_back();
                }
                if (line.find("#include <...> search starts here:") != std::string::npos) {
                    inSearchList = true;
                    continue;
                }
                if (inSearchList) {
                    if (line.find("End of search list.") != std::string::npos) {
                        break;
                    }
                    size_t start = 0;
                    while (start < line.size() && (line[start] == ' ' || line[start] == '\t')) {
                        ++start;
                    }
                    std::string dir = line.substr(start);
                    if (dir.find(" (framework directory)") != std::string::npos) {
                        continue;
                    }
                    if (!dir.empty() && fs::is_directory(dir, ec)) {
                        probe.systemIncludeDirs.push_back(dir);
                    }
                }
            }
        }
    }

    fs::remove(emptyC, ec);
    fs::remove(outFile, ec);
    fs::remove(errFile, ec);
    return probe;
}

bool isValidStagIdentStart(char c) noexcept {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

bool isValidStagIdentChar(char c) noexcept {
    return isValidStagIdentStart(c) || (c >= '0' && c <= '9');
}

bool isValidStagIdent(const std::string &s) noexcept {
    if (s.empty() || !isValidStagIdentStart(s[0])) return false;
    for (size_t i = 1; i < s.size(); ++i) {
        if (!isValidStagIdentChar(s[i])) return false;
    }
    return true;
}

bool isReservedCompilerIdent(const std::string &name) noexcept {
    if (name.empty()) {
        return true;
    }
    if (name.size() >= 2 && name[0] == '_' && name[1] == '_') {
        return true;
    }
    return false;
}

bool isStagKeyword(const std::string &name) noexcept {
    return lookupKeyword(name) != TokenKind::Ident;
}

bool isPowerOfTwoU32(uint32_t v) noexcept {
    return v >= 2U && (v & (v - 1U)) == 0U;
}

// Fast-path C string literal unescaping.
std::string unescapeCStringLiteral(const std::string &raw) {
    std::string out;
    if (raw.size() < 2) return out;
    out.reserve(raw.size() - 2);
    for (size_t i = 1; i + 1 < raw.size(); ++i) {
        if (raw[i] == '\\' && i + 2 < raw.size()) {
            ++i;
            switch (raw[i]) {
            case 'n': out.push_back('\n'); break;
            case 'r': out.push_back('\r'); break;
            case 't': out.push_back('\t'); break;
            case '\\': out.push_back('\\'); break;
            case '"': out.push_back('"'); break;
            case '\'': out.push_back('\''); break;
            case '0': out.push_back('\0'); break;
            case 'a': out.push_back('\a'); break;
            case 'b': out.push_back('\b'); break;
            case 'f': out.push_back('\f'); break;
            case 'v': out.push_back('\v'); break;
            case 'x': {
                unsigned val = 0;
                int digits = 0;
                while (i + 2 < raw.size() && digits < 2 &&
                       std::isxdigit(static_cast<unsigned char>(raw[i + 1]))) {
                    ++i;
                    char c = raw[i];
                    val <<= 4;
                    if (c >= '0' && c <= '9') val |= static_cast<unsigned>(c - '0');
                    else if (c >= 'a' && c <= 'f') val |= static_cast<unsigned>(10 + c - 'a');
                    else val |= static_cast<unsigned>(10 + c - 'A');
                    ++digits;
                }
                out.push_back(static_cast<char>(val & 0xFFU));
                break;
            }
            default: out.push_back(raw[i]); break;
            }
        } else {
            out.push_back(raw[i]);
        }
    }
    return out;
}

// Fast-path evaluation of simple C object-like `#define` literals without invoking a probe TU.
// Supports parenthesized literals `((-1))`, unary `+`/`-`/`~`, decimal/hex/octal/binary ints
// with C/MSVC suffixes (`U`, `L`, `LL`, `UL`, `ULL`, `i64`, `ui64`), floats, char literals, and
// adjacent concatenated string literals (`"a" "b"`).
std::optional<CMacroConstDecl> tryParseSimpleMacroLiteral(const std::string &name,
                                                          const std::vector<std::string> &toks) {
    if (toks.empty()) return std::nullopt;
    size_t lo = 0;
    size_t hi = toks.size();

    // Strip balanced outer parentheses.
    while (lo + 2 <= hi && toks[lo] == "(" && toks[hi - 1] == ")") {
        int depth = 0;
        bool wrapsAll = true;
        for (size_t i = lo; i < hi; ++i) {
            if (toks[i] == "(") ++depth;
            else if (toks[i] == ")") --depth;
            if (depth == 0 && i + 1 < hi) {
                wrapsAll = false;
                break;
            }
        }
        if (!wrapsAll) break;
        ++lo;
        --hi;
    }
    if (lo >= hi) return std::nullopt;

    // 1) Single or adjacent concatenated string literals (`"foo" "bar"`).
    bool allStrings = true;
    for (size_t i = lo; i < hi; ++i) {
        if (toks[i].size() < 2 || toks[i].front() != '"' || toks[i].back() != '"') {
            allStrings = false;
            break;
        }
    }
    if (allStrings) {
        CMacroConstDecl mc;
        mc.name = name;
        mc.kind = CMacroConstDecl::ValueKind::String;
        for (size_t i = lo; i < hi; ++i) {
            mc.strVal += unescapeCStringLiteral(toks[i]);
        }
        return mc;
    }

    // 2) Single character literal (`'A'`, `'\n'`, `'\0'`).
    if (hi - lo == 1 && toks[lo].size() >= 3 && toks[lo].front() == '\'' &&
        toks[lo].back() == '\'') {
        std::string inner = unescapeCStringLiteral(toks[lo]);
        if (inner.size() == 1) {
            CMacroConstDecl mc;
            mc.name = name;
            mc.kind = CMacroConstDecl::ValueKind::SignedInt;
            mc.signedVal = static_cast<int64_t>(static_cast<signed char>(inner[0]));
            return mc;
        }
    }

    // 3) Optional unary `+`, `-`, `~` followed by a numeric literal.
    char unaryOp = 0;
    if (hi - lo == 2 && (toks[lo] == "-" || toks[lo] == "+" || toks[lo] == "~")) {
        unaryOp = toks[lo][0];
        ++lo;
    }
    if (hi - lo != 1) return std::nullopt;

    const std::string &lit = toks[lo];
    if (lit.empty() || !std::isdigit(static_cast<unsigned char>(lit[0]))) {
        if (!(lit.size() >= 2 && lit[0] == '.' && std::isdigit(static_cast<unsigned char>(lit[1])))) {
            return std::nullopt;
        }
    }

    const bool isHex = (lit.size() >= 2 && lit[0] == '0' && (lit[1] == 'x' || lit[1] == 'X'));
    const bool isBin = (lit.size() >= 2 && lit[0] == '0' && (lit[1] == 'b' || lit[1] == 'B'));
    const bool looksFloat =
        (!isHex && !isBin &&
         (lit.find('.') != std::string::npos || lit.find('e') != std::string::npos ||
          lit.find('E') != std::string::npos)) ||
        (isHex && (lit.find('p') != std::string::npos || lit.find('P') != std::string::npos));

    if (looksFloat) {
        if (unaryOp == '~') return std::nullopt;
        char *endp = nullptr;
        errno = 0;
        double d = std::strtod(lit.c_str(), &endp);
        if (endp == lit.c_str() || errno == ERANGE || std::isnan(d) || std::isinf(d)) {
            return std::nullopt;
        }
        // Only allow standard float suffixes (`f`, `F`, `l`, `L`).
        while (*endp != '\0') {
            if (*endp != 'f' && *endp != 'F' && *endp != 'l' && *endp != 'L') {
                return std::nullopt;
            }
            ++endp;
        }
        if (unaryOp == '-') d = -d;
        CMacroConstDecl mc;
        mc.name = name;
        mc.kind = CMacroConstDecl::ValueKind::Float64;
        mc.floatVal = d;
        return mc;
    }

    // Integer literal.
    uint64_t val = 0;
    const char *suffix = nullptr;
    if (isBin) {
        size_t p = 2;
        if (p >= lit.size() || (lit[p] != '0' && lit[p] != '1')) return std::nullopt;
        while (p < lit.size() && (lit[p] == '0' || lit[p] == '1' || lit[p] == '\'')) {
            if (lit[p] != '\'') {
                if (val > (UINT64_MAX >> 1)) return std::nullopt;
                val = (val << 1) | static_cast<uint64_t>(lit[p] - '0');
            }
            ++p;
        }
        suffix = lit.c_str() + p;
    } else {
        // Strip C23 digit separators `'` if present.
        std::string clean;
        clean.reserve(lit.size());
        for (char c : lit) {
            if (c != '\'') clean.push_back(c);
        }
        char *endp = nullptr;
        errno = 0;
        const int base = isHex ? 16 : (clean.size() > 1 && clean[0] == '0' ? 8 : 10);
        val = std::strtoull(clean.c_str(), &endp, base);
        if (endp == clean.c_str() || errno == ERANGE) {
            return std::nullopt;
        }
        std::string sufStr(endp);
        bool isUnsigned = false;
        size_t sp = 0;
        while (sp < sufStr.size()) {
            const char sc = sufStr[sp];
            if (sc == 'u' || sc == 'U') {
                isUnsigned = true;
                ++sp;
            } else if (sc == 'l' || sc == 'L') {
                ++sp;
            } else if ((sc == 'i' || sc == 'I') && sp + 2 < sufStr.size() &&
                       sufStr[sp + 1] == '6' && sufStr[sp + 2] == '4') {
                sp += 3;
            } else {
                return std::nullopt;
            }
        }
        CMacroConstDecl mc;
        mc.name = name;
        if (unaryOp == '~') {
            if (isUnsigned) {
                mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
                mc.unsignedVal = ~val;
            } else {
                mc.kind = CMacroConstDecl::ValueKind::SignedInt;
                mc.signedVal = ~static_cast<int64_t>(val);
            }
            return mc;
        }
        if (unaryOp == '-') {
            if (isUnsigned) {
                mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
                mc.unsignedVal = 0ULL - val;
            } else if (val <= static_cast<uint64_t>(INT64_MAX)) {
                mc.kind = CMacroConstDecl::ValueKind::SignedInt;
                mc.signedVal = -static_cast<int64_t>(val);
            } else if (val == (static_cast<uint64_t>(INT64_MAX) + 1ULL)) {
                mc.kind = CMacroConstDecl::ValueKind::SignedInt;
                mc.signedVal = INT64_MIN;
            } else {
                return std::nullopt;
            }
            return mc;
        }
        if (isUnsigned || val > static_cast<uint64_t>(INT64_MAX)) {
            mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
            mc.unsignedVal = val;
        } else {
            mc.kind = CMacroConstDecl::ValueKind::SignedInt;
            mc.signedVal = static_cast<int64_t>(val);
        }
        return mc;
    }

    // Binary literal suffix check.
    bool isUnsigned = false;
    for (const char *p = suffix; p && *p != '\0'; ++p) {
        if (*p == 'u' || *p == 'U') isUnsigned = true;
        else if (*p == 'l' || *p == 'L') continue;
        else return std::nullopt;
    }
    CMacroConstDecl mc;
    mc.name = name;
    if (unaryOp == '~') {
        if (isUnsigned) {
            mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
            mc.unsignedVal = ~val;
        } else {
            mc.kind = CMacroConstDecl::ValueKind::SignedInt;
            mc.signedVal = ~static_cast<int64_t>(val);
        }
    } else if (unaryOp == '-') {
        if (isUnsigned) {
            mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
            mc.unsignedVal = 0ULL - val;
        } else if (val <= static_cast<uint64_t>(INT64_MAX)) {
            mc.kind = CMacroConstDecl::ValueKind::SignedInt;
            mc.signedVal = -static_cast<int64_t>(val);
        } else {
            return std::nullopt;
        }
    } else if (isUnsigned || val > static_cast<uint64_t>(INT64_MAX)) {
        mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
        mc.unsignedVal = val;
    } else {
        mc.kind = CMacroConstDecl::ValueKind::SignedInt;
        mc.signedVal = static_cast<int64_t>(val);
    }
    return mc;
}

#if STAG_HAS_LIBCLANG

#define STAG_LIBCLANG_SYMBOLS(X)                          \
    X(clang_createIndex)                                  \
    X(clang_Cursor_Evaluate)                              \
    X(clang_Cursor_getArgument)                           \
    X(clang_Cursor_getNumArguments)                       \
    X(clang_Cursor_getOffsetOfField)                      \
    X(clang_Cursor_isAnonymousRecordDecl)                 \
    X(clang_Cursor_isFunctionInlined)                     \
    X(clang_Cursor_isMacroBuiltin)                        \
    X(clang_Cursor_isMacroFunctionLike)                   \
    X(clang_Cursor_isNull)                                \
    X(clang_disposeDiagnostic)                            \
    X(clang_disposeIndex)                                 \
    X(clang_disposeString)                                \
    X(clang_disposeTokens)                                \
    X(clang_disposeTranslationUnit)                       \
    X(clang_EvalResult_dispose)                           \
    X(clang_EvalResult_getAsDouble)                       \
    X(clang_EvalResult_getAsLongLong)                     \
    X(clang_EvalResult_getAsStr)                          \
    X(clang_EvalResult_getAsUnsigned)                     \
    X(clang_EvalResult_getKind)                           \
    X(clang_EvalResult_isUnsignedInt)                     \
    X(clang_formatDiagnostic)                             \
    X(clang_getArgType)                                   \
    X(clang_getArrayElementType)                          \
    X(clang_getArraySize)                                 \
    X(clang_getCanonicalType)                             \
    X(clang_getCString)                                   \
    X(clang_getCursorDefinition)                          \
    X(clang_getCursorExtent)                              \
    X(clang_getCursorKind)                                \
    X(clang_getCursorLinkage)                             \
    X(clang_getCursorLocation)                            \
    X(clang_getCursorResultType)                          \
    X(clang_getCursorSpelling)                            \
    X(clang_getCursorType)                                \
    X(clang_getCursorUSR)                                 \
    X(clang_getDiagnostic)                                \
    X(clang_getDiagnosticSeverity)                        \
    X(clang_getElementType)                               \
    X(clang_getEnumConstantDeclUnsignedValue)             \
    X(clang_getEnumConstantDeclValue)                     \
    X(clang_getEnumDeclIntegerType)                       \
    X(clang_getFieldDeclBitWidth)                         \
    X(clang_getFileName)                                  \
    X(clang_getFunctionTypeCallingConv)                   \
    X(clang_getInclusions)                                \
    X(clang_getNumArgTypes)                               \
    X(clang_getNumDiagnostics)                            \
    X(clang_getNumElements)                               \
    X(clang_getPointeeType)                               \
    X(clang_getResultType)                                \
    X(clang_getSpellingLocation)                          \
    X(clang_getTokenSpelling)                             \
    X(clang_getTranslationUnitCursor)                     \
    X(clang_getTypeDeclaration)                           \
    X(clang_getTypedefDeclUnderlyingType)                 \
    X(clang_getTypeSpelling)                              \
    X(clang_isConstQualifiedType)                         \
    X(clang_isCursorDefinition)                           \
    X(clang_isFunctionTypeVariadic)                       \
    X(clang_isInvalid)                                    \
    X(clang_isRestrictQualifiedType)                      \
    X(clang_parseTranslationUnit2)                        \
    X(clang_tokenize)                                     \
    X(clang_Type_getAlignOf)                              \
    X(clang_Type_getOffsetOf)                             \
    X(clang_Type_getSizeOf)                               \
    X(clang_Type_getValueType)                            \
    X(clang_visitChildren)

struct LibClangApi {
#ifdef _WIN32
    using Handle = HMODULE;
#else
    using Handle = void *;
#endif
    Handle handle = nullptr;
    bool loaded = false;
    std::string loadedPath;

#define STAG_DECL_LC_FN(name) decltype(&::name) fn_##name = nullptr;
    STAG_LIBCLANG_SYMBOLS(STAG_DECL_LC_FN)
#undef STAG_DECL_LC_FN
};

template <typename FnPtr>
bool loadLibClangSym(LibClangApi::Handle h, const char *symName, FnPtr &outFn) {
#ifdef _WIN32
    FARPROC raw = GetProcAddress(h, symName);
    if (!raw) {
        return false;
    }
    static_assert(sizeof(raw) == sizeof(outFn));
    std::memcpy(&outFn, &raw, sizeof(outFn));
    return true;
#else
    void *raw = dlsym(h, symName);
    if (!raw) {
        return false;
    }
    static_assert(sizeof(raw) == sizeof(outFn));
    std::memcpy(&outFn, &raw, sizeof(outFn));
    return true;
#endif
}

bool tryBindLibClangLibrary(const std::string &candidate, LibClangApi &api) {
#ifdef _WIN32
    HMODULE h = LoadLibraryA(candidate.c_str());
#else
    void *h = dlopen(candidate.c_str(), RTLD_LAZY | RTLD_LOCAL);
#endif
    if (!h) {
        return false;
    }

    LibClangApi tmp;
    tmp.handle = h;
    bool allOk = true;
#define STAG_LOAD_LC_FN(name)                                      \
    if (allOk && !loadLibClangSym(h, #name, tmp.fn_##name)) {      \
        allOk = false;                                             \
    }
    STAG_LIBCLANG_SYMBOLS(STAG_LOAD_LC_FN)
#undef STAG_LOAD_LC_FN

    if (!allOk) {
#ifdef _WIN32
        FreeLibrary(h);
#else
        dlclose(h);
#endif
        return false;
    }
    tmp.loaded = true;
    tmp.loadedPath = candidate;
    api = tmp;
    return true;
}

LibClangApi &libclangApiStorage() {
    static LibClangApi api;
    return api;
}

const LibClangApi *ensureLibClangLoaded(const std::string &clangExeHint, std::string &errorOut) {
    static std::mutex mu;
    static bool attempted = false;
    static std::string cachedError;
    std::lock_guard<std::mutex> lock(mu);

    LibClangApi &api = libclangApiStorage();
    if (api.loaded) {
        return &api;
    }
    if (attempted) {
        errorOut = cachedError;
        return nullptr;
    }
    attempted = true;

    std::vector<std::string> candidates;
    if (const char *envPath = std::getenv("STAG_LIBCLANG_PATH"); envPath && *envPath) {
        candidates.push_back(envPath);
    }

#ifdef _WIN32
    candidates.push_back("libclang.dll");
    if (!clangExeHint.empty()) {
        fs::path binDir = fs::path(clangExeHint).parent_path();
        if (!binDir.empty()) {
            candidates.push_back((binDir / "libclang.dll").string());
            candidates.push_back((binDir.parent_path() / "bin" / "libclang.dll").string());
        }
    }
    candidates.push_back("C:\\msys64\\ucrt64\\bin\\libclang.dll");
    candidates.push_back("C:\\msys64\\mingw64\\bin\\libclang.dll");
    candidates.push_back("C:\\Program Files\\LLVM\\bin\\libclang.dll");
#elif defined(__APPLE__)
    candidates.push_back("libclang.dylib");
    if (!clangExeHint.empty()) {
        fs::path binDir = fs::path(clangExeHint).parent_path();
        if (!binDir.empty()) {
            candidates.push_back((binDir.parent_path() / "lib" / "libclang.dylib").string());
        }
    }
    candidates.push_back("/opt/homebrew/opt/llvm/lib/libclang.dylib");
    candidates.push_back("/usr/local/opt/llvm/lib/libclang.dylib");
    candidates.push_back("/Library/Developer/CommandLineTools/usr/lib/libclang.dylib");
    candidates.push_back(
        "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/libclang.dylib");
#else
    const char *soNames[] = {
        "libclang.so",       "libclang.so.23",   "libclang.so.22",   "libclang.so.21",
        "libclang.so.20",    "libclang.so.19",   "libclang.so.18",   "libclang-23.so",
        "libclang-22.so",    "libclang-21.so",   "libclang-20.so",   "libclang-19.so",
        "libclang-18.so",    "libclang-23.so.1", "libclang-22.so.1", "libclang-21.so.1",
        "libclang-20.so.1",  "libclang-19.so.1", "libclang-18.so.1",
    };
    for (const char *n : soNames) {
        candidates.push_back(n);
    }
    if (!clangExeHint.empty()) {
        fs::path libDir = fs::path(clangExeHint).parent_path().parent_path() / "lib";
        for (const char *n : soNames) {
            candidates.push_back((libDir / n).string());
        }
    }
    for (int ver = 23; ver >= 18; --ver) {
        candidates.push_back("/usr/lib/llvm-" + std::to_string(ver) + "/lib/libclang.so");
        candidates.push_back("/usr/lib/llvm-" + std::to_string(ver) + "/lib/libclang.so.1");
        candidates.push_back("/usr/lib/x86_64-linux-gnu/libclang-" + std::to_string(ver) + ".so.1");
        candidates.push_back("/usr/lib/aarch64-linux-gnu/libclang-" + std::to_string(ver) + ".so.1");
    }
    candidates.push_back("/usr/lib64/libclang.so");
    candidates.push_back("/usr/lib/libclang.so");
#endif

    std::unordered_set<std::string> tried;
    for (const std::string &cand : candidates) {
        if (cand.empty() || !tried.insert(cand).second) {
            continue;
        }
        if (tryBindLibClangLibrary(cand, api)) {
            return &api;
        }
    }

    cachedError =
        "could not dynamically load libclang (install LLVM/Clang runtime or set STAG_LIBCLANG_PATH)";
    errorOut = cachedError;
    return nullptr;
}

inline const LibClangApi &lcApi() { return libclangApiStorage(); }

#define clang_createIndex (lcApi().fn_clang_createIndex)
#define clang_Cursor_Evaluate (lcApi().fn_clang_Cursor_Evaluate)
#define clang_Cursor_getArgument (lcApi().fn_clang_Cursor_getArgument)
#define clang_Cursor_getNumArguments (lcApi().fn_clang_Cursor_getNumArguments)
#define clang_Cursor_getOffsetOfField (lcApi().fn_clang_Cursor_getOffsetOfField)
#define clang_Cursor_isAnonymousRecordDecl (lcApi().fn_clang_Cursor_isAnonymousRecordDecl)
#define clang_Cursor_isFunctionInlined (lcApi().fn_clang_Cursor_isFunctionInlined)
#define clang_Cursor_isMacroBuiltin (lcApi().fn_clang_Cursor_isMacroBuiltin)
#define clang_Cursor_isMacroFunctionLike (lcApi().fn_clang_Cursor_isMacroFunctionLike)
#define clang_Cursor_isNull (lcApi().fn_clang_Cursor_isNull)
#define clang_disposeDiagnostic (lcApi().fn_clang_disposeDiagnostic)
#define clang_disposeIndex (lcApi().fn_clang_disposeIndex)
#define clang_disposeString (lcApi().fn_clang_disposeString)
#define clang_disposeTokens (lcApi().fn_clang_disposeTokens)
#define clang_disposeTranslationUnit (lcApi().fn_clang_disposeTranslationUnit)
#define clang_EvalResult_dispose (lcApi().fn_clang_EvalResult_dispose)
#define clang_EvalResult_getAsDouble (lcApi().fn_clang_EvalResult_getAsDouble)
#define clang_EvalResult_getAsLongLong (lcApi().fn_clang_EvalResult_getAsLongLong)
#define clang_EvalResult_getAsStr (lcApi().fn_clang_EvalResult_getAsStr)
#define clang_EvalResult_getAsUnsigned (lcApi().fn_clang_EvalResult_getAsUnsigned)
#define clang_EvalResult_getKind (lcApi().fn_clang_EvalResult_getKind)
#define clang_EvalResult_isUnsignedInt (lcApi().fn_clang_EvalResult_isUnsignedInt)
#define clang_formatDiagnostic (lcApi().fn_clang_formatDiagnostic)
#define clang_getArgType (lcApi().fn_clang_getArgType)
#define clang_getArrayElementType (lcApi().fn_clang_getArrayElementType)
#define clang_getArraySize (lcApi().fn_clang_getArraySize)
#define clang_getCanonicalType (lcApi().fn_clang_getCanonicalType)
#define clang_getCString (lcApi().fn_clang_getCString)
#define clang_getCursorDefinition (lcApi().fn_clang_getCursorDefinition)
#define clang_getCursorExtent (lcApi().fn_clang_getCursorExtent)
#define clang_getCursorKind (lcApi().fn_clang_getCursorKind)
#define clang_getCursorLinkage (lcApi().fn_clang_getCursorLinkage)
#define clang_getCursorLocation (lcApi().fn_clang_getCursorLocation)
#define clang_getCursorResultType (lcApi().fn_clang_getCursorResultType)
#define clang_getCursorSpelling (lcApi().fn_clang_getCursorSpelling)
#define clang_getCursorType (lcApi().fn_clang_getCursorType)
#define clang_getCursorUSR (lcApi().fn_clang_getCursorUSR)
#define clang_getDiagnostic (lcApi().fn_clang_getDiagnostic)
#define clang_getDiagnosticSeverity (lcApi().fn_clang_getDiagnosticSeverity)
#define clang_getElementType (lcApi().fn_clang_getElementType)
#define clang_getEnumConstantDeclUnsignedValue (lcApi().fn_clang_getEnumConstantDeclUnsignedValue)
#define clang_getEnumConstantDeclValue (lcApi().fn_clang_getEnumConstantDeclValue)
#define clang_getEnumDeclIntegerType (lcApi().fn_clang_getEnumDeclIntegerType)
#define clang_getFieldDeclBitWidth (lcApi().fn_clang_getFieldDeclBitWidth)
#define clang_getFileName (lcApi().fn_clang_getFileName)
#define clang_getFunctionTypeCallingConv (lcApi().fn_clang_getFunctionTypeCallingConv)
#define clang_getInclusions (lcApi().fn_clang_getInclusions)
#define clang_getNumArgTypes (lcApi().fn_clang_getNumArgTypes)
#define clang_getNumDiagnostics (lcApi().fn_clang_getNumDiagnostics)
#define clang_getNumElements (lcApi().fn_clang_getNumElements)
#define clang_getPointeeType (lcApi().fn_clang_getPointeeType)
#define clang_getResultType (lcApi().fn_clang_getResultType)
#define clang_getSpellingLocation (lcApi().fn_clang_getSpellingLocation)
#define clang_getTokenSpelling (lcApi().fn_clang_getTokenSpelling)
#define clang_getTranslationUnitCursor (lcApi().fn_clang_getTranslationUnitCursor)
#define clang_getTypeDeclaration (lcApi().fn_clang_getTypeDeclaration)
#define clang_getTypedefDeclUnderlyingType (lcApi().fn_clang_getTypedefDeclUnderlyingType)
#define clang_getTypeSpelling (lcApi().fn_clang_getTypeSpelling)
#define clang_isConstQualifiedType (lcApi().fn_clang_isConstQualifiedType)
#define clang_isCursorDefinition (lcApi().fn_clang_isCursorDefinition)
#define clang_isFunctionTypeVariadic (lcApi().fn_clang_isFunctionTypeVariadic)
#define clang_isInvalid (lcApi().fn_clang_isInvalid)
#define clang_isRestrictQualifiedType (lcApi().fn_clang_isRestrictQualifiedType)
#define clang_parseTranslationUnit2 (lcApi().fn_clang_parseTranslationUnit2)
#define clang_tokenize (lcApi().fn_clang_tokenize)
#define clang_Type_getAlignOf (lcApi().fn_clang_Type_getAlignOf)
#define clang_Type_getOffsetOf (lcApi().fn_clang_Type_getOffsetOf)
#define clang_Type_getSizeOf (lcApi().fn_clang_Type_getSizeOf)
#define clang_Type_getValueType (lcApi().fn_clang_Type_getValueType)
#define clang_visitChildren (lcApi().fn_clang_visitChildren)

std::string cxToString(CXString s) {
    const char *cstr = clang_getCString(s);
    std::string out = cstr ? std::string(cstr) : std::string();
    clang_disposeString(s);
    return out;
}

CallingConv mapCallingConv(CXCallingConv cc) noexcept {
    switch (cc) {
    case CXCallingConv_X86StdCall:
        return CallingConv::StdCall;
    case CXCallingConv_X86FastCall:
        return CallingConv::FastCall;
    case CXCallingConv_Win64:
        return CallingConv::Win64;
    case CXCallingConv_X86_64SysV:
        return CallingConv::SysV64;
    default:
        return CallingConv::C;
    }
}

struct CExtractContext {
    CXTranslationUnit tu = nullptr;
    CImportedModule &mod;
    std::string primaryHeaderFileName;
    std::unordered_map<std::string, uint32_t> usrToRecordIdx;
    std::unordered_set<std::string> seenRecordNames;
    std::unordered_set<std::string> seenTypeAliases;
    std::unordered_set<std::string> seenEnumConsts;
    std::unordered_set<std::string> seenGlobals;
    std::unordered_set<std::string> seenFunctions;
    std::unordered_map<std::string, size_t> fnNameToIndex;
    std::unordered_map<std::string, size_t> macroNameToIndex;
    std::unordered_map<std::string, size_t> enumNameToIndex;
    struct FuncLikeMacroSpec {
        std::string name;
        std::vector<std::string> params;
        std::vector<std::string> bodyToks;
    };

    std::vector<std::string> priorityMacros;
    std::vector<std::string> secondaryMacros;
    std::vector<std::pair<std::string, std::string>> identAliasMacros;
    std::vector<FuncLikeMacroSpec> funcLikeMacros;
    std::unordered_set<std::string> seenMacroNames;
    bool sawStdinMacro = false;
    bool sawStdoutMacro = false;
    bool sawStderrMacro = false;
    bool sawErrnoMacro = false;
    uint32_t anonRecordCounter = 0;

    explicit CExtractContext(CXTranslationUnit t, CImportedModule &m, std::string primaryName)
        : tu(t), mod(m), primaryHeaderFileName(std::move(primaryName)) {}

    std::optional<CTypeRef> mapIntegerSize(long long sz, bool isSigned) const {
        switch (sz) {
        case 1:
            return CTypeRef::prim(isSigned ? CTypeRef::Kind::I8 : CTypeRef::Kind::U8);
        case 2:
            return CTypeRef::prim(isSigned ? CTypeRef::Kind::I16 : CTypeRef::Kind::U16);
        case 4:
            return CTypeRef::prim(isSigned ? CTypeRef::Kind::I32 : CTypeRef::Kind::U32);
        case 8:
            return CTypeRef::prim(isSigned ? CTypeRef::Kind::I64 : CTypeRef::Kind::U64);
        case 16:
            return CTypeRef::arr(CTypeRef::prim(CTypeRef::Kind::U8), 16ULL);
        default:
            return std::nullopt;
        }
    }

    static std::string computeRecordCanonicalKey(const CRecordDecl &rec) {
        if (!rec.cTagName.empty()) {
            return std::string(rec.isUnion ? "union:" : "struct:") + rec.cTagName;
        }
        Sha256 h;
        h.updateField("kind", rec.isUnion ? "anon_union" : "anon_struct");
        h.updateField("name", rec.name);
        h.updateU64(rec.sizeBytes);
        h.updateU64(rec.alignBytes);
        h.updateU64(rec.isOpaque ? 1ULL : 0ULL);
        h.updateU64(rec.fields.size());
        for (const auto &f : rec.fields) {
            h.updateField("fn", f.name);
            h.updateU64(static_cast<uint64_t>(f.type.kind));
            h.updateU64(f.totalBitOffset);
            h.updateU64(f.bitWidth);
        }
        return "anon:" + rec.name + ":" + h.finalHex().substr(0, 16);
    }

    uint32_t ensureRecord(CXCursor declCursor, const std::string &preferredName = "",
                          int depth = 0) {
        CXCursor defCursor = clang_getCursorDefinition(declCursor);
        CXCursor canonCursor = (!clang_Cursor_isNull(defCursor) &&
                                !clang_isInvalid(clang_getCursorKind(defCursor)))
                                   ? defCursor
                                   : declCursor;
        const std::string usr = cxToString(clang_getCursorUSR(canonCursor));
        if (!usr.empty()) {
            if (auto it = usrToRecordIdx.find(usr); it != usrToRecordIdx.end()) {
                uint32_t idx = it->second;
                if (!preferredName.empty() &&
                    (mod.records[idx].name.empty() ||
                     mod.records[idx].name.rfind("__c_anon_", 0) == 0)) {
                    mod.records[idx].name = preferredName;
                    mod.records[idx].canonicalKey = computeRecordCanonicalKey(mod.records[idx]);
                    seenRecordNames.insert(preferredName);
                }
                return idx;
            }
        }

        const uint32_t idx = static_cast<uint32_t>(mod.records.size());
        if (!usr.empty()) {
            usrToRecordIdx.emplace(usr, idx);
        }

        CRecordDecl rec;
        rec.cTagName = cxToString(clang_getCursorSpelling(canonCursor));
        if (!preferredName.empty()) {
            rec.name = preferredName;
        } else if (!rec.cTagName.empty()) {
            rec.name = rec.cTagName;
        } else {
            rec.name = "__c_anon_" + std::to_string(++anonRecordCounter);
        }
        rec.isUnion = (clang_getCursorKind(canonCursor) == CXCursor_UnionDecl);

        const CXType recType = clang_getCursorType(canonCursor);
        const long long sz = clang_Type_getSizeOf(recType);
        const long long al = clang_Type_getAlignOf(recType);
        const bool isDefined = (clang_isCursorDefinition(canonCursor) != 0) && (sz >= 0);

        if (!isDefined || depth > kMaxCTypeDepth) {
            rec.isOpaque = true;
            rec.sizeBytes = 0;
            rec.alignBytes = 1;
            rec.canonicalKey = computeRecordCanonicalKey(rec);
            mod.records.push_back(std::move(rec));
            if (!mod.records[idx].name.empty()) {
                seenRecordNames.insert(mod.records[idx].name);
            }
            return idx;
        }

        rec.sizeBytes = static_cast<uint64_t>(sz);
        rec.alignBytes = (al > 0) ? static_cast<uint64_t>(al) : 1ULL;
        mod.records.push_back(std::move(rec));
        if (!mod.records[idx].name.empty()) {
            seenRecordNames.insert(mod.records[idx].name);
        }

        struct FieldVisitorState {
            CExtractContext *self = nullptr;
            uint32_t recIdx = 0;
            int depth = 0;
            bool hasPackedAttr = false;
            bool hasAlignedAttr = false;
            bool hasBitfields = false;
            bool hasFlattenedAnon = false;
            bool unsupportedField = false;
            std::unordered_set<std::string> fieldNames;
        };

        FieldVisitorState fv;
        fv.self = this;
        fv.recIdx = idx;
        fv.depth = depth + 1;

        auto visitAggregate = [](CXCursor c, CXCursor parent, CXClientData data) -> CXChildVisitResult {
            auto *st = static_cast<FieldVisitorState *>(data);
            const CXCursorKind k = clang_getCursorKind(c);

            if (k == CXCursor_PackedAttr) {
                st->hasPackedAttr = true;
                return CXChildVisit_Continue;
            }
            if (k == CXCursor_AlignedAttr) {
                st->hasAlignedAttr = true;
                return CXChildVisit_Continue;
            }
            if (k == CXCursor_UnexposedAttr) {
                CXSourceRange rng = clang_getCursorExtent(c);
                CXToken *toks = nullptr;
                unsigned numToks = 0;
                clang_tokenize(st->self->tu, rng, &toks, &numToks);
                for (unsigned i = 0; i < numToks; ++i) {
                    const std::string sp = cxToString(clang_getTokenSpelling(st->self->tu, toks[i]));
                    if (sp == "packed" || sp == "__packed__") {
                        st->hasPackedAttr = true;
                    } else if (sp == "aligned" || sp == "__aligned__") {
                        st->hasAlignedAttr = true;
                    }
                }
                if (toks) {
                    clang_disposeTokens(st->self->tu, toks, numToks);
                }
                return CXChildVisit_Continue;
            }

            if (k == CXCursor_StructDecl || k == CXCursor_UnionDecl) {
                if (clang_Cursor_isAnonymousRecordDecl(c)) {
                    st->hasFlattenedAnon = true;
                    struct AnonWalk {
                        FieldVisitorState *outer;
                        CXType outerRecType;
                    };
                    AnonWalk aw{st, clang_getCursorType(parent)};
                    auto walkAnon = [](CXCursor ac, CXCursor /*ap*/,
                                       CXClientData adata) -> CXChildVisitResult {
                        auto *w = static_cast<AnonWalk *>(adata);
                        const CXCursorKind ak = clang_getCursorKind(ac);
                        if (ak == CXCursor_FieldDecl) {
                            const std::string origFname = cxToString(clang_getCursorSpelling(ac));
                            if (origFname.empty()) {
                                if (clang_getFieldDeclBitWidth(ac) >= 0) {
                                    w->outer->hasBitfields = true;
                                }
                                return CXChildVisit_Continue;
                            }
                            const std::string fname =
                                isStagKeyword(origFname) ? ("c_" + origFname) : origFname;
                            if (!w->outer->fieldNames.insert(fname).second) {
                                return CXChildVisit_Continue;
                            }
                            const CXType fty = clang_getCursorType(ac);
                            auto mapped = w->outer->self->convertType(
                                fty, /*allowVoid=*/false, /*inStructField=*/true,
                                w->outer->depth + 1);
                            if (!mapped.has_value()) {
                                w->outer->unsupportedField = true;
                                return CXChildVisit_Continue;
                            }
                            long long bitOff =
                                clang_Type_getOffsetOf(w->outerRecType, origFname.c_str());
                            if (bitOff < 0) {
                                bitOff = clang_Cursor_getOffsetOfField(ac);
                            }
                            if (bitOff < 0) {
                                bitOff = 0;
                            }
                            const int bw = clang_getFieldDeclBitWidth(ac);
                            CRecordField fld;
                            fld.name = fname;
                            fld.type = std::move(*mapped);
                            fld.totalBitOffset = static_cast<uint64_t>(bitOff);
                            fld.byteOffset = fld.totalBitOffset / 8ULL;
                            fld.isConst = (clang_isConstQualifiedType(fty) != 0);
                            if (bw > 0 && bw <= 64) {
                                fld.isBitfield = true;
                                fld.bitWidth = static_cast<uint32_t>(bw);
                                w->outer->hasBitfields = true;
                            } else if (bw > 64) {
                                w->outer->unsupportedField = true;
                                return CXChildVisit_Continue;
                            }
                            w->outer->self->mod.records[w->outer->recIdx].fields.push_back(
                                std::move(fld));
                            return CXChildVisit_Continue;
                        }
                        if ((ak == CXCursor_StructDecl || ak == CXCursor_UnionDecl) &&
                            clang_Cursor_isAnonymousRecordDecl(ac)) {
                            return CXChildVisit_Recurse;
                        }
                        return CXChildVisit_Continue;
                    };
                    clang_visitChildren(c, walkAnon, &aw);
                }
                return CXChildVisit_Continue;
            }

            if (k == CXCursor_FieldDecl) {
                const std::string origFname = cxToString(clang_getCursorSpelling(c));
                if (origFname.empty()) {
                    if (clang_getFieldDeclBitWidth(c) >= 0) {
                        st->hasBitfields = true;
                    }
                    return CXChildVisit_Continue;
                }
                const std::string fname =
                    isStagKeyword(origFname) ? ("c_" + origFname) : origFname;
                if (!st->fieldNames.insert(fname).second) {
                    return CXChildVisit_Continue;
                }
                const CXType fty = clang_getCursorType(c);
                auto mapped = st->self->convertType(fty, /*allowVoid=*/false,
                                                    /*inStructField=*/true, st->depth + 1);
                if (!mapped.has_value()) {
                    st->unsupportedField = true;
                    return CXChildVisit_Continue;
                }
                long long bitOff = clang_Cursor_getOffsetOfField(c);
                if (bitOff < 0) {
                    bitOff = 0;
                }
                const int bw = clang_getFieldDeclBitWidth(c);
                CRecordField fld;
                fld.name = fname;
                fld.type = std::move(*mapped);
                fld.totalBitOffset = static_cast<uint64_t>(bitOff);
                fld.byteOffset = fld.totalBitOffset / 8ULL;
                fld.isConst = (clang_isConstQualifiedType(fty) != 0);
                if (bw > 0 && bw <= 64) {
                    fld.isBitfield = true;
                    fld.bitWidth = static_cast<uint32_t>(bw);
                    st->hasBitfields = true;
                } else if (bw > 64) {
                    st->unsupportedField = true;
                    return CXChildVisit_Continue;
                }
                st->self->mod.records[st->recIdx].fields.push_back(std::move(fld));
                return CXChildVisit_Continue;
            }

            return CXChildVisit_Continue;
        };

        clang_visitChildren(canonCursor, visitAggregate, &fv);

        CRecordDecl &finalRec = mod.records[idx];
        finalRec.isPacked = fv.hasPackedAttr;
        if (finalRec.sizeBytes > 0) {
            // Always use Clang's exact byte size, alignment, and field offsets for complete C
            // records so `#pragma pack`, `_Alignas`, bitfields, anonymous aggregates, and
            // flexible array members match Clang's ABI bit-for-bit on every target.
            finalRec.hasExplicitLayout = true;
        }
        finalRec.canonicalKey = computeRecordCanonicalKey(finalRec);
        return idx;
    }

    std::optional<CTypeRef> convertType(CXType ty, bool allowVoid, bool inStructField = false,
                                        int depth = 0) {
        if (ty.kind == CXType_Invalid || depth > kMaxCTypeDepth) {
            return std::nullopt;
        }
        const CXType canon = clang_getCanonicalType(ty);
        switch (canon.kind) {
        case CXType_Void:
            if (allowVoid) {
                return CTypeRef::prim(CTypeRef::Kind::Void);
            }
            return std::nullopt;
        case CXType_Bool:
            return CTypeRef::prim(CTypeRef::Kind::Bool);
        case CXType_SChar:
            return CTypeRef::prim(CTypeRef::Kind::I8);
        case CXType_UChar:
        case CXType_Char_U:
        case CXType_Char_S:
            return CTypeRef::prim(CTypeRef::Kind::U8);
        case CXType_Char16:
            return CTypeRef::prim(CTypeRef::Kind::U16);
        case CXType_Char32:
            return CTypeRef::prim(CTypeRef::Kind::U32);
        case CXType_WChar: {
            const long long wsz = clang_Type_getSizeOf(canon);
            if (wsz == 2) return CTypeRef::prim(CTypeRef::Kind::U16);
            if (wsz == 4) return CTypeRef::prim(CTypeRef::Kind::I32);
            return mapIntegerSize(wsz, /*isSigned=*/false);
        }
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
            return mapIntegerSize(clang_Type_getSizeOf(canon), /*isSigned=*/true);
        case CXType_Int128: {
            const long long sz = clang_Type_getSizeOf(canon);
            if (sz == 16 && inStructField) {
                return CTypeRef::arr(CTypeRef::prim(CTypeRef::Kind::U8), 16ULL);
            }
            return mapIntegerSize(sz, /*isSigned=*/true);
        }
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
            return mapIntegerSize(clang_Type_getSizeOf(canon), /*isSigned=*/false);
        case CXType_UInt128: {
            const long long sz = clang_Type_getSizeOf(canon);
            if (sz == 16 && inStructField) {
                return CTypeRef::arr(CTypeRef::prim(CTypeRef::Kind::U8), 16ULL);
            }
            return mapIntegerSize(sz, /*isSigned=*/false);
        }
        case CXType_Float:
            return CTypeRef::prim(CTypeRef::Kind::F32);
        case CXType_Double:
            return CTypeRef::prim(CTypeRef::Kind::F64);
        case CXType_Half:
        case CXType_Float16:
            if (inStructField) {
                return CTypeRef::prim(CTypeRef::Kind::U16);
            }
            return std::nullopt;
        case CXType_Complex: {
            const CXType elem = clang_getCanonicalType(clang_getElementType(canon));
            if (elem.kind == CXType_Float) {
                return CTypeRef::arr(CTypeRef::prim(CTypeRef::Kind::F32), 2ULL);
            }
            if (elem.kind == CXType_Double) {
                return CTypeRef::arr(CTypeRef::prim(CTypeRef::Kind::F64), 2ULL);
            }
            return std::nullopt;
        }
        case CXType_Atomic:
            return convertType(clang_Type_getValueType(canon), allowVoid, inStructField,
                               depth + 1);
        case CXType_LongDouble: {
            const long long ldsz = clang_Type_getSizeOf(canon);
            if (ldsz == 8) return CTypeRef::prim(CTypeRef::Kind::F64);
            if (ldsz == 16 && inStructField) {
                return CTypeRef::arr(CTypeRef::prim(CTypeRef::Kind::U8), 16ULL);
            }
            return std::nullopt;
        }
        case CXType_Enum: {
            CXCursor enumDecl = clang_getTypeDeclaration(canon);
            CXType under = clang_getEnumDeclIntegerType(enumDecl);
            if (under.kind != CXType_Invalid) {
                return convertType(under, /*allowVoid=*/false, inStructField, depth + 1);
            }
            return mapIntegerSize(clang_Type_getSizeOf(canon), /*isSigned=*/true);
        }
        case CXType_Pointer: {
            const CXType pointee = clang_getPointeeType(canon);
            const CXType pointeeCanon = clang_getCanonicalType(pointee);
            if (pointeeCanon.kind == CXType_FunctionProto ||
                pointeeCanon.kind == CXType_FunctionNoProto) {
                return convertFnProto(pointeeCanon, depth + 1);
            }
            const bool isConst = (clang_isConstQualifiedType(pointee) != 0);
            if (pointeeCanon.kind == CXType_Void) {
                return CTypeRef::ptr(CTypeRef::prim(CTypeRef::Kind::U8), !isConst);
            }
            auto inner = convertType(pointee, /*allowVoid=*/false, /*inStructField=*/false,
                                     depth + 1);
            if (!inner.has_value()) {
                return CTypeRef::ptr(CTypeRef::prim(CTypeRef::Kind::U8), !isConst);
            }
            return CTypeRef::ptr(std::move(*inner), !isConst);
        }
        case CXType_IncompleteArray: {
            const CXType elem = clang_getArrayElementType(canon);
            auto inner = convertType(elem, /*allowVoid=*/false, inStructField, depth + 1);
            if (inStructField) {
                // C99 flexible array member `T data[];`: zero-length tail array at exact offset.
                if (!inner.has_value()) return std::nullopt;
                return CTypeRef::arr(std::move(*inner), 0ULL);
            }
            const bool isConst = (clang_isConstQualifiedType(elem) != 0);
            if (!inner.has_value()) {
                return CTypeRef::ptr(CTypeRef::prim(CTypeRef::Kind::U8), !isConst);
            }
            return CTypeRef::ptr(std::move(*inner), !isConst);
        }
        case CXType_ConstantArray: {
            const long long arrSz = clang_getArraySize(canon);
            if (arrSz < 0 || static_cast<uint64_t>(arrSz) > kMaxArrayLength) {
                return std::nullopt;
            }
            auto inner = convertType(clang_getArrayElementType(canon), /*allowVoid=*/false,
                                     inStructField, depth + 1);
            if (!inner.has_value()) {
                return std::nullopt;
            }
            return CTypeRef::arr(std::move(*inner), static_cast<uint64_t>(arrSz));
        }
        case CXType_Vector:
        case CXType_ExtVector: {
            const long long lanes = clang_getNumElements(canon);
            if (lanes < 2 || lanes > 64 || !isPowerOfTwoU32(static_cast<uint32_t>(lanes))) {
                return std::nullopt;
            }
            auto elem = convertType(clang_getElementType(canon), /*allowVoid=*/false, false,
                                    depth + 1);
            if (!elem.has_value()) return std::nullopt;
            switch (elem->kind) {
            case CTypeRef::Kind::I8:
            case CTypeRef::Kind::I16:
            case CTypeRef::Kind::I32:
            case CTypeRef::Kind::I64:
            case CTypeRef::Kind::U8:
            case CTypeRef::Kind::U16:
            case CTypeRef::Kind::U32:
            case CTypeRef::Kind::U64:
            case CTypeRef::Kind::F32:
            case CTypeRef::Kind::F64:
                return CTypeRef::vec(std::move(*elem), static_cast<uint32_t>(lanes));
            default:
                return std::nullopt;
            }
        }
        case CXType_Record: {
            CXCursor recDecl = clang_getTypeDeclaration(canon);
            if (clang_Cursor_isNull(recDecl)) {
                return std::nullopt;
            }
            const uint32_t recIdx = ensureRecord(recDecl, "", depth + 1);
            return CTypeRef::rec(recIdx);
        }
        case CXType_FunctionProto:
        case CXType_FunctionNoProto:
            return convertFnProto(canon, depth + 1);
        default:
            return std::nullopt;
        }
    }

    std::optional<CTypeRef> convertFnProto(CXType fnType, int depth = 0) {
        if (depth > kMaxCTypeDepth) return std::nullopt;
        auto ret = convertType(clang_getResultType(fnType), /*allowVoid=*/true, false, depth + 1);
        if (!ret.has_value()) {
            return std::nullopt;
        }
        CTypeRef fnPtr;
        fnPtr.kind = CTypeRef::Kind::FnPtr;
        fnPtr.inner = std::make_shared<CTypeRef>(std::move(*ret));
        fnPtr.isVariadic = (clang_isFunctionTypeVariadic(fnType) != 0);
        fnPtr.callingConv = mapCallingConv(clang_getFunctionTypeCallingConv(fnType));
        const int numArgs = clang_getNumArgTypes(fnType);
        if (numArgs > 0) {
            fnPtr.params.reserve(static_cast<size_t>(numArgs));
            for (int i = 0; i < numArgs; ++i) {
                auto pt = convertType(clang_getArgType(fnType, static_cast<unsigned>(i)),
                                      /*allowVoid=*/false, false, depth + 1);
                if (!pt.has_value()) {
                    return std::nullopt;
                }
                fnPtr.params.push_back(std::move(*pt));
            }
        }
        return fnPtr;
    }

    void extractFunctionAttrs(CXCursor fnCursor, CFunctionDecl &fn) {
        struct AttrState {
            CXTranslationUnit tu = nullptr;
            CFunctionDecl *fn = nullptr;
        };
        AttrState as{tu, &fn};
        auto visitAttr = [](CXCursor c, CXCursor /*p*/, CXClientData data) -> CXChildVisitResult {
            auto *st = static_cast<AttrState *>(data);
            const CXCursorKind k = clang_getCursorKind(c);
            if (k == CXCursor_ConstAttr) {
                st->fn->attrConst = true;
                return CXChildVisit_Continue;
            }
            if (k == CXCursor_PureAttr) {
                st->fn->attrPure = true;
                return CXChildVisit_Continue;
            }
            if (k == CXCursor_UnexposedAttr) {
                CXSourceRange rng = clang_getCursorExtent(c);
                CXToken *toks = nullptr;
                unsigned numToks = 0;
                clang_tokenize(st->tu, rng, &toks, &numToks);
                for (unsigned i = 0; i < numToks; ++i) {
                    const std::string sp = cxToString(clang_getTokenSpelling(st->tu, toks[i]));
                    if (sp == "noreturn" || sp == "__noreturn__" || sp == "_Noreturn") {
                        st->fn->attrNoReturn = true;
                    } else if (sp == "always_inline" || sp == "__always_inline__") {
                        st->fn->attrAlwaysInline = true;
                    } else if (sp == "const" || sp == "__const__") {
                        st->fn->attrConst = true;
                    } else if (sp == "pure" || sp == "__pure__") {
                        st->fn->attrPure = true;
                    } else if (sp == "nonnull" || sp == "__nonnull__") {
                        bool hasExplicitList = false;
                        if (i + 1 < numToks &&
                            cxToString(clang_getTokenSpelling(st->tu, toks[i + 1])) == "(") {
                            unsigned j = i + 2;
                            while (j < numToks) {
                                const std::string t =
                                    cxToString(clang_getTokenSpelling(st->tu, toks[j]));
                                if (t == ")") {
                                    break;
                                }
                                if (!t.empty() && std::isdigit(static_cast<unsigned char>(t[0]))) {
                                    hasExplicitList = true;
                                    const unsigned long idx1 = std::strtoul(t.c_str(), nullptr, 10);
                                    if (idx1 >= 1 && idx1 <= st->fn->paramNonNull.size()) {
                                        st->fn->paramNonNull[idx1 - 1] = true;
                                    }
                                }
                                ++j;
                            }
                        }
                        if (!hasExplicitList) {
                            for (size_t p = 0; p < st->fn->paramTypes.size(); ++p) {
                                if (st->fn->paramTypes[p].kind == CTypeRef::Kind::Pointer) {
                                    st->fn->paramNonNull[p] = true;
                                }
                            }
                        }
                    }
                }
                if (toks) {
                    clang_disposeTokens(st->tu, toks, numToks);
                }
            }
            return CXChildVisit_Continue;
        };
        clang_visitChildren(fnCursor, visitAttr, &as);
    }

    void handleFunctionDecl(CXCursor cursor) {
        const std::string name = cxToString(clang_getCursorSpelling(cursor));
        if (name.empty() || isReservedCompilerIdent(name) || isStagKeyword(name)) {
            return;
        }

        const CXType fnType = clang_getCursorType(cursor);
        const CXType retType = clang_getCursorResultType(cursor);
        auto mappedRet = convertType(retType, /*allowVoid=*/true);
        if (!mappedRet.has_value()) {
            return;
        }
        // Reject returning opaque/incomplete structs by value (malformed C).
        if (mappedRet->kind == CTypeRef::Kind::Record &&
            mappedRet->recordIndex < mod.records.size() &&
            mod.records[mappedRet->recordIndex].isOpaque) {
            return;
        }

        const int numArgs = clang_Cursor_getNumArguments(cursor);
        if (numArgs < 0) {
            return;
        }

        CFunctionDecl fn;
        fn.name = name;
        fn.linkSymbol = name;
        fn.returnType = std::move(*mappedRet);
        fn.isVariadic = (clang_isFunctionTypeVariadic(fnType) != 0);
        fn.callingConv = mapCallingConv(clang_getFunctionTypeCallingConv(fnType));
        fn.cReturnIsVoid = (clang_getCanonicalType(retType).kind == CXType_Void);
        fn.cReturnSpelling = cxToString(clang_getTypeSpelling(retType));

        fn.paramNames.reserve(static_cast<size_t>(numArgs));
        fn.paramTypes.reserve(static_cast<size_t>(numArgs));
        fn.paramNoAlias.reserve(static_cast<size_t>(numArgs));
        fn.paramNonNull.assign(static_cast<size_t>(numArgs), false);
        fn.paramIsVoidPtr.assign(static_cast<size_t>(numArgs), false);
        fn.cParamSpellings.reserve(static_cast<size_t>(numArgs));

        for (int i = 0; i < numArgs; ++i) {
            CXCursor argCur = clang_Cursor_getArgument(cursor, static_cast<unsigned>(i));
            const CXType argTy = clang_getCursorType(argCur);
            const CXType argCanon = clang_getCanonicalType(argTy);
            std::optional<CTypeRef> mappedArg;
            bool isVoidPtr = false;
            if (argCanon.kind == CXType_ConstantArray || argCanon.kind == CXType_IncompleteArray) {
                const CXType elem = clang_getArrayElementType(argCanon);
                const bool isConst = (clang_isConstQualifiedType(elem) != 0);
                auto inner = convertType(elem, /*allowVoid=*/false);
                if (!inner.has_value()) {
                    return;
                }
                mappedArg = CTypeRef::ptr(std::move(*inner), !isConst);
            } else {
                if (argCanon.kind == CXType_Pointer) {
                    const CXType ptCanon = clang_getCanonicalType(clang_getPointeeType(argCanon));
                    if (ptCanon.kind == CXType_Void) {
                        isVoidPtr = true;
                    }
                }
                mappedArg = convertType(argTy, /*allowVoid=*/false);
            }
            if (!mappedArg.has_value()) {
                return;
            }
            if (mappedArg->kind == CTypeRef::Kind::Record &&
                mappedArg->recordIndex < mod.records.size() &&
                mod.records[mappedArg->recordIndex].isOpaque) {
                return;
            }
            std::string pName = cxToString(clang_getCursorSpelling(argCur));
            if (pName.empty() || isStagKeyword(pName)) {
                pName = "_p" + std::to_string(i);
            }
            fn.paramNames.push_back(std::move(pName));
            fn.paramTypes.push_back(std::move(*mappedArg));
            fn.paramNoAlias.push_back(clang_isRestrictQualifiedType(argTy) != 0);
            fn.paramIsVoidPtr[static_cast<size_t>(i)] = isVoidPtr;
            fn.cParamSpellings.push_back(cxToString(clang_getTypeSpelling(argTy)));
        }

        extractFunctionAttrs(cursor, fn);

        const CXCursor defCur = clang_getCursorDefinition(cursor);
        const bool hasDef = !clang_Cursor_isNull(defCur) && (clang_isCursorDefinition(defCur) != 0);
        const CXLinkageKind linkage = clang_getCursorLinkage(cursor);
        const bool isInlined = (clang_Cursor_isFunctionInlined(cursor) != 0);
        if (hasDef && !fn.isVariadic &&
            (linkage == CXLinkage_Internal || linkage == CXLinkage_UniqueExternal || isInlined)) {
            bool hasAnonSpelling = (fn.cReturnSpelling.find("(unnamed") != std::string::npos ||
                                    fn.cReturnSpelling.find("(anonymous") != std::string::npos);
            for (const auto &ps : fn.cParamSpellings) {
                if (ps.find("(unnamed") != std::string::npos ||
                    ps.find("(anonymous") != std::string::npos) {
                    hasAnonSpelling = true;
                    break;
                }
            }
            if (!hasAnonSpelling) {
                fn.isStaticInline = true;
                fn.linkSymbol = "__stag_c_inline_" + mod.unitHash.substr(0, 12) + "_" + fn.name;
            }
        }

        if (auto it = fnNameToIndex.find(name); it != fnNameToIndex.end()) {
            CFunctionDecl &prev = mod.functions[it->second];
            prev.attrConst = prev.attrConst || fn.attrConst;
            prev.attrPure = prev.attrPure || fn.attrPure;
            prev.attrNoReturn = prev.attrNoReturn || fn.attrNoReturn;
            prev.attrAlwaysInline = prev.attrAlwaysInline || fn.attrAlwaysInline;
            if (prev.paramNonNull.size() == fn.paramNonNull.size()) {
                for (size_t i = 0; i < prev.paramNonNull.size(); ++i) {
                    prev.paramNonNull[i] = prev.paramNonNull[i] || fn.paramNonNull[i];
                    prev.paramNoAlias[i] = prev.paramNoAlias[i] || fn.paramNoAlias[i];
                }
            }
            if (!prev.isStaticInline && fn.isStaticInline) {
                prev.isStaticInline = true;
                prev.linkSymbol = fn.linkSymbol;
                prev.cReturnIsVoid = fn.cReturnIsVoid;
                prev.cReturnSpelling = fn.cReturnSpelling;
                prev.cParamSpellings = fn.cParamSpellings;
            }
            return;
        }

        fnNameToIndex.emplace(name, mod.functions.size());
        seenFunctions.insert(name);
        mod.functions.push_back(std::move(fn));
    }

    void handleEnumDecl(CXCursor cursor) {
        const std::string enumName = cxToString(clang_getCursorSpelling(cursor));
        CXType underTy = clang_getEnumDeclIntegerType(cursor);
        auto mappedUnder = convertType(underTy, /*allowVoid=*/false);
        CTypeRef underRef = mappedUnder.value_or(CTypeRef::prim(CTypeRef::Kind::I32));
        const bool isUnsigned =
            (underRef.kind == CTypeRef::Kind::U8 || underRef.kind == CTypeRef::Kind::U16 ||
             underRef.kind == CTypeRef::Kind::U32 || underRef.kind == CTypeRef::Kind::U64);

        if (!enumName.empty() && !isReservedCompilerIdent(enumName) && !isStagKeyword(enumName)) {
            if (seenTypeAliases.insert(enumName).second) {
                mod.typeAliases.push_back(CTypeAliasDecl{enumName, underRef});
            }
        }

        struct EnumVisitorState {
            CExtractContext *self = nullptr;
            CTypeRef underRef;
            bool isUnsigned = false;
        };
        EnumVisitorState ev{this, underRef, isUnsigned};
        auto visitEnum = [](CXCursor c, CXCursor /*p*/, CXClientData data) -> CXChildVisitResult {
            if (clang_getCursorKind(c) != CXCursor_EnumConstantDecl) {
                return CXChildVisit_Continue;
            }
            auto *st = static_cast<EnumVisitorState *>(data);
            const std::string cname = cxToString(clang_getCursorSpelling(c));
            if (cname.empty() || isReservedCompilerIdent(cname) || isStagKeyword(cname)) {
                return CXChildVisit_Continue;
            }
            if (!st->self->seenEnumConsts.insert(cname).second) {
                return CXChildVisit_Continue;
            }
            CEnumConstDecl ec;
            ec.name = cname;
            ec.isUnsigned = st->isUnsigned;
            ec.underlyingType = st->underRef;
            if (st->isUnsigned) {
                ec.unsignedValue = static_cast<uint64_t>(clang_getEnumConstantDeclUnsignedValue(c));
            } else {
                ec.signedValue = static_cast<int64_t>(clang_getEnumConstantDeclValue(c));
            }
            st->self->enumNameToIndex.emplace(cname, st->self->mod.enumConsts.size());
            st->self->mod.enumConsts.push_back(std::move(ec));
            return CXChildVisit_Continue;
        };
        clang_visitChildren(cursor, visitEnum, &ev);
    }

    void handleTypedefDecl(CXCursor cursor) {
        const std::string name = cxToString(clang_getCursorSpelling(cursor));
        if (name.empty() || isReservedCompilerIdent(name) || isStagKeyword(name)) {
            return;
        }
        const CXType under = clang_getTypedefDeclUnderlyingType(cursor);
        const CXType canon = clang_getCanonicalType(under);

        if (canon.kind == CXType_Record) {
            CXCursor recDecl = clang_getTypeDeclaration(canon);
            if (!clang_Cursor_isNull(recDecl)) {
                const uint32_t recIdx = ensureRecord(recDecl, name);
                if (mod.records[recIdx].name != name && seenTypeAliases.insert(name).second) {
                    mod.typeAliases.push_back(CTypeAliasDecl{name, CTypeRef::rec(recIdx)});
                }
                return;
            }
        }

        auto mapped = convertType(under, /*allowVoid=*/false);
        if (!mapped.has_value()) {
            return;
        }
        if (seenTypeAliases.insert(name).second) {
            mod.typeAliases.push_back(CTypeAliasDecl{name, std::move(*mapped)});
        }
    }

    void handleVarDecl(CXCursor cursor) {
        const CXLinkageKind linkage = clang_getCursorLinkage(cursor);
        if (linkage != CXLinkage_External) {
            return;
        }
        const std::string name = cxToString(clang_getCursorSpelling(cursor));
        if (name.empty() || isReservedCompilerIdent(name) || isStagKeyword(name)) {
            return;
        }
        if (!seenGlobals.insert(name).second) {
            return;
        }
        const CXType ty = clang_getCursorType(cursor);
        auto mapped = convertType(ty, /*allowVoid=*/false);
        if (!mapped.has_value()) {
            return;
        }
        if (mapped->kind == CTypeRef::Kind::Record &&
            mapped->recordIndex < mod.records.size() &&
            mod.records[mapped->recordIndex].isOpaque) {
            return;
        }
        CGlobalDecl g;
        g.name = name;
        g.type = std::move(*mapped);
        g.isMutable = (clang_isConstQualifiedType(ty) == 0);
        mod.globals.push_back(std::move(g));
    }

    void handleMacroDef(CXCursor cursor) {
        if (clang_Cursor_isMacroBuiltin(cursor)) {
            return;
        }
        const std::string name = cxToString(clang_getCursorSpelling(cursor));
        if (name.empty() || isReservedCompilerIdent(name) || isStagKeyword(name)) {
            return;
        }
        CXSourceLocation loc = clang_getCursorLocation(cursor);
        CXFile file = nullptr;
        unsigned line = 0, col = 0, off = 0;
        clang_getSpellingLocation(loc, &file, &line, &col, &off);
        if (!file) {
            return;
        }
        if (name == "stdin") sawStdinMacro = true;
        else if (name == "stdout") sawStdoutMacro = true;
        else if (name == "stderr") sawStderrMacro = true;
        else if (name == "errno") sawErrnoMacro = true;

        if (!seenMacroNames.insert(name).second) {
            return;
        }

        CXSourceRange rng = clang_getCursorExtent(cursor);
        CXToken *toks = nullptr;
        unsigned numToks = 0;
        clang_tokenize(tu, rng, &toks, &numToks);
        if (numToks <= 1) {
            if (toks) clang_disposeTokens(tu, toks, numToks);
            return;
        }

        if (clang_Cursor_isMacroFunctionLike(cursor) != 0) {
            // Parse `#define NAME(p0, p1, ...) body...` for zero-overhead inline wrapper synthesis
            // (covers real-world macros like zlib `deflateInit`/`inflateInit`, OpenSSL
            // `EVP_MD_CTX_create`/`BIO_reset`/`SSL_CTX_set_mode`, etc.).
            unsigned idx = 1;
            std::vector<std::string> mParams;
            bool ok = false;
            if (idx < numToks && cxToString(clang_getTokenSpelling(tu, toks[idx])) == "(") {
                ++idx;
                ok = true;
                while (idx < numToks) {
                    const std::string sp = cxToString(clang_getTokenSpelling(tu, toks[idx]));
                    ++idx;
                    if (sp == ")") {
                        break;
                    }
                    if (sp == ",") {
                        continue;
                    }
                    if (sp == "..." || !isValidStagIdent(sp) || mParams.size() >= 12U) {
                        ok = false;
                        break;
                    }
                    mParams.push_back(sp);
                }
            }
            std::vector<std::string> bodyToks;
            if (ok && idx < numToks) {
                bodyToks.reserve(numToks - idx);
                for (; idx < numToks; ++idx) {
                    const std::string sp = cxToString(clang_getTokenSpelling(tu, toks[idx]));
                    if (sp == ";" || sp == "{" || sp == "}" || sp == "#" || sp == "##" ||
                        sp == "extern" || sp == "static" || sp == "typedef" || sp == "return" ||
                        sp == "if" || sp == "for" || sp == "while" || sp == "do" ||
                        sp == "switch" || sp == "__extension__" || sp == "__asm__" ||
                        sp == "asm") {
                        ok = false;
                        break;
                    }
                    bodyToks.push_back(sp);
                }
            } else {
                ok = false;
            }
            if (toks) clang_disposeTokens(tu, toks, numToks);
            if (ok && !bodyToks.empty() && funcLikeMacros.size() < 4096U) {
                funcLikeMacros.push_back(
                    FuncLikeMacroSpec{name, std::move(mParams), std::move(bodyToks)});
            }
            return;
        }

        bool reject = false;
        std::vector<std::string> bodyToks;
        bodyToks.reserve(numToks - 1);
        for (unsigned i = 1; i < numToks; ++i) {
            const std::string sp = cxToString(clang_getTokenSpelling(tu, toks[i]));
            if (sp == ";" || sp == "{" || sp == "}" || sp == "extern" || sp == "static" ||
                sp == "inline" || sp == "__inline" || sp == "__inline__" || sp == "typedef" ||
                sp == "struct" || sp == "union" || sp == "enum" || sp == "return" || sp == "if" ||
                sp == "for" || sp == "while" || sp == "do" || sp == "switch" ||
                sp == "volatile" || sp == "__attribute__" || sp == "__declspec" ||
                sp == "__extension__" || sp == "__asm__" || sp == "asm" || sp == "#") {
                reject = true;
                break;
            }
            bodyToks.push_back(sp);
        }
        if (toks) {
            clang_disposeTokens(tu, toks, numToks);
        }
        if (reject || bodyToks.empty()) {
            return;
        }

        // Fast-path: resolve numeric, char, and string literals directly with ZERO cap!
        if (auto parsed = tryParseSimpleMacroLiteral(name, bodyToks)) {
            macroNameToIndex.emplace(name, mod.macroConsts.size());
            mod.macroConsts.push_back(std::move(*parsed));
            return;
        }

        // Track single-identifier macro aliases (`#define ALIAS real_fn_or_const`).
        if (bodyToks.size() == 1 && isValidStagIdent(bodyToks[0]) && bodyToks[0] != name) {
            identAliasMacros.emplace_back(name, bodyToks[0]);
            return;
        }

        // Prioritize macros defined in the target header itself over deep CRT headers.
        const std::string fileStr = normalizePathSlashes(cxToString(clang_getFileName(file)));
        const bool isPrimary =
            !primaryHeaderFileName.empty() &&
            fileStr.find(primaryHeaderFileName) != std::string::npos;
        if (isPrimary) {
            priorityMacros.push_back(name);
        } else if (secondaryMacros.size() < kMaxMacroProbeCount) {
            secondaryMacros.push_back(name);
        }
    }

    void synthesizeForwardingMacroWrappers() {
        auto hasAnonSpelling = [](const CFunctionDecl &fn) -> bool {
            if (fn.cReturnSpelling.find("(unnamed") != std::string::npos ||
                fn.cReturnSpelling.find("(anonymous") != std::string::npos) {
                return true;
            }
            for (const auto &ps : fn.cParamSpellings) {
                if (ps.find("(unnamed") != std::string::npos ||
                    ps.find("(anonymous") != std::string::npos) {
                    return true;
                }
            }
            return false;
        };

        for (const auto &fm : funcLikeMacros) {
            if (fnNameToIndex.find(fm.name) != fnNameToIndex.end()) {
                continue;
            }
            // Strip balanced outer parentheses `( ... )` from body.
            size_t b = 0;
            size_t e = fm.bodyToks.size();
            while (e - b >= 2 && fm.bodyToks[b] == "(" && fm.bodyToks[e - 1] == ")") {
                int depth = 0;
                bool wrapsAll = true;
                for (size_t i = b; i < e; ++i) {
                    if (fm.bodyToks[i] == "(") ++depth;
                    else if (fm.bodyToks[i] == ")") {
                        --depth;
                        if (depth == 0 && i + 1 < e) {
                            wrapsAll = false;
                            break;
                        }
                    }
                }
                if (wrapsAll && depth == 0) {
                    ++b;
                    --e;
                } else {
                    break;
                }
            }
            // Allow an optional leading C cast `(type_name [*])` before the forwarded call,
            // common in OpenSSL, zlib, and POSIX wrapper macros (e.g. `(int)BIO_ctrl(...)`).
            if (b < e && fm.bodyToks[b] == "(") {
                size_t closeCast = b + 1;
                int cDepth = 1;
                while (closeCast < e && cDepth > 0) {
                    if (fm.bodyToks[closeCast] == "(") ++cDepth;
                    else if (fm.bodyToks[closeCast] == ")") --cDepth;
                    if (cDepth > 0) ++closeCast;
                }
                if (cDepth == 0 && closeCast + 3 < e && fm.bodyToks[closeCast + 2] == "(" &&
                    fm.bodyToks[e - 1] == ")") {
                    bool looksLikeCast = (closeCast > b + 1);
                    for (size_t ci = b + 1; ci < closeCast; ++ci) {
                        const std::string &ct = fm.bodyToks[ci];
                        if (ct != "*" && ct != "const" && ct != "unsigned" && ct != "signed" &&
                            ct != "long" && ct != "short" && ct != "struct" && ct != "enum" &&
                            !isValidStagIdent(ct)) {
                            looksLikeCast = false;
                            break;
                        }
                    }
                    if (looksLikeCast) {
                        b = closeCast + 1;
                    }
                }
            }
            if (e - b < 3 || fm.bodyToks[b + 1] != "(" || fm.bodyToks[e - 1] != ")") {
                continue;
            }
            const std::string &targetName = fm.bodyToks[b];
            auto fit = fnNameToIndex.find(targetName);
            if (fit == fnNameToIndex.end()) {
                continue;
            }
            const CFunctionDecl target = mod.functions[fit->second];
            if (target.isVariadic || hasAnonSpelling(target)) {
                continue;
            }

            // Ensure the `(` at `b + 1` matches the final `)` at `e - 1` (single call expression).
            std::vector<std::vector<std::string>> argLists;
            int depth = 0;
            bool singleCall = true;
            std::vector<std::string> curArg;
            for (size_t i = b + 2; i < e - 1; ++i) {
                const std::string &t = fm.bodyToks[i];
                if (t == "(" || t == "[" || t == "{") {
                    ++depth;
                    curArg.push_back(t);
                } else if (t == ")" || t == "]" || t == "}") {
                    --depth;
                    if (depth < 0) {
                        singleCall = false;
                        break;
                    }
                    curArg.push_back(t);
                } else if (t == "," && depth == 0) {
                    argLists.push_back(std::move(curArg));
                    curArg.clear();
                } else {
                    curArg.push_back(t);
                }
            }
            if (!singleCall || depth != 0) {
                continue;
            }
            if (!curArg.empty() || !argLists.empty()) {
                argLists.push_back(std::move(curArg));
            }
            if (argLists.size() != target.paramTypes.size()) {
                continue;
            }

            // Map each macro parameter `p_k` to a target parameter slot `j` in `target`.
            std::vector<int> paramToTargetSlot(fm.params.size(), -1);
            bool allMapped = true;
            for (size_t k = 0; k < fm.params.size(); ++k) {
                const std::string &mp = fm.params[k];
                int matchedSlot = -1;
                for (size_t j = 0; j < argLists.size(); ++j) {
                    const auto &atoks = argLists[j];
                    // Strip balanced outer parens and optional leading C cast `(type *)(mp)` around param.
                    auto stripOuterBalanced = [&](size_t &lo, size_t &hi) {
                        while (hi - lo >= 2 && atoks[lo] == "(" && atoks[hi - 1] == ")") {
                            int d = 0;
                            bool wraps = true;
                            for (size_t idx = lo; idx < hi; ++idx) {
                                if (atoks[idx] == "(") ++d;
                                else if (atoks[idx] == ")") {
                                    --d;
                                    if (d == 0 && idx + 1 < hi) {
                                        wraps = false;
                                        break;
                                    }
                                }
                            }
                            if (wraps && d == 0) {
                                ++lo;
                                --hi;
                            } else {
                                break;
                            }
                        }
                    };
                    size_t ab = 0, ae = atoks.size();
                    stripOuterBalanced(ab, ae);
                    if (ab < ae && atoks[ab] == "(") {
                        size_t cc = ab + 1;
                        int cd = 1;
                        while (cc < ae && cd > 0) {
                            if (atoks[cc] == "(") ++cd;
                            else if (atoks[cc] == ")") --cd;
                            if (cd > 0) ++cc;
                        }
                        if (cd == 0 && cc + 1 < ae) {
                            ab = cc + 1;
                            stripOuterBalanced(ab, ae);
                        }
                    }
                    if (ae - ab == 1 && atoks[ab] == mp) {
                        matchedSlot = static_cast<int>(j);
                        break;
                    }
                }
                if (matchedSlot < 0) {
                    allMapped = false;
                    break;
                }
                paramToTargetSlot[k] = matchedSlot;
            }
            if (!allMapped) {
                continue;
            }

            // Synthesize zero-overhead `static inline` wrapper expanding the real C macro!
            CFunctionDecl fn;
            fn.name = fm.name;
            fn.linkSymbol = "__stag_c_inline_" + mod.unitHash.substr(0, 12) + "_" + fm.name;
            fn.returnType = target.returnType;
            fn.isStaticInline = true;
            fn.attrAlwaysInline = true;
            fn.cReturnIsVoid = target.cReturnIsVoid;
            fn.cReturnSpelling = target.cReturnSpelling;

            std::string callArgs;
            for (size_t k = 0; k < fm.params.size(); ++k) {
                const size_t slot = static_cast<size_t>(paramToTargetSlot[k]);
                const std::string pName =
                    isStagKeyword(fm.params[k]) ? ("_p" + std::to_string(k)) : fm.params[k];
                fn.paramNames.push_back(pName);
                fn.paramTypes.push_back(target.paramTypes[slot]);
                fn.paramNoAlias.push_back(target.paramNoAlias[slot]);
                fn.paramNonNull.push_back(target.paramNonNull[slot]);
                fn.paramIsVoidPtr.push_back(target.paramIsVoidPtr[slot]);
                fn.cParamSpellings.push_back(target.cParamSpellings[slot]);
                if (k > 0) callArgs += ", ";
                callArgs += "_p" + std::to_string(k);
            }
            fn.customInlineBody =
                (fn.cReturnIsVoid ? "" : "return ") + fm.name + "(" + callArgs + ");";
            fnNameToIndex.emplace(fm.name, mod.functions.size());
            seenFunctions.insert(fm.name);
            mod.functions.push_back(std::move(fn));
        }
    }

    void resolvePostPassAliasesAndStdio() {
        // Resolve single-identifier aliases to functions, enums, or already-evaluated macros
        // using multi-pass fixed-point resolution (handles chained `#define A B`, `#define B C`).
        std::vector<std::pair<std::string, std::string>> pending = identAliasMacros;
        for (int pass = 0; pass < 4 && !pending.empty(); ++pass) {
            std::vector<std::pair<std::string, std::string>> nextPending;
            bool progressed = false;
            for (const auto &[aliasName, targetName] : pending) {
                if (auto fit = fnNameToIndex.find(targetName); fit != fnNameToIndex.end()) {
                    if (fnNameToIndex.find(aliasName) == fnNameToIndex.end()) {
                        CFunctionDecl copy = mod.functions[fit->second];
                        copy.name = aliasName;
                        fnNameToIndex.emplace(aliasName, mod.functions.size());
                        seenFunctions.insert(aliasName);
                        mod.functions.push_back(std::move(copy));
                    }
                    progressed = true;
                    continue;
                }
                if (auto mit = macroNameToIndex.find(targetName); mit != macroNameToIndex.end()) {
                    if (macroNameToIndex.find(aliasName) == macroNameToIndex.end()) {
                        CMacroConstDecl copy = mod.macroConsts[mit->second];
                        copy.name = aliasName;
                        macroNameToIndex.emplace(aliasName, mod.macroConsts.size());
                        mod.macroConsts.push_back(std::move(copy));
                    }
                    progressed = true;
                    continue;
                }
                if (auto eit = enumNameToIndex.find(targetName); eit != enumNameToIndex.end()) {
                    if (enumNameToIndex.find(aliasName) == enumNameToIndex.end()) {
                        CEnumConstDecl copy = mod.enumConsts[eit->second];
                        copy.name = aliasName;
                        enumNameToIndex.emplace(aliasName, mod.enumConsts.size());
                        mod.enumConsts.push_back(std::move(copy));
                    }
                    progressed = true;
                    continue;
                }
                nextPending.emplace_back(aliasName, targetName);
            }
            pending = std::move(nextPending);
            if (!progressed) break;
        }
        for (const auto &[aliasName, /*targetName*/ _unused] : pending) {
            priorityMacros.push_back(aliasName);
        }

        // Cross-platform `<stdio.h>` stream accessors (`c_stdin`, `c_stdout`, `c_stderr`):
        // Windows UCRT and macOS define `stdin`/`stdout`/`stderr` as macros, while POSIX/musl
        // may expose them as `extern FILE*` globals. Synthesizing zero-overhead inline accessors
        // lets Stag code access `stdio.c_stdout()` identically on Windows, Linux, and macOS.
        std::optional<uint32_t> fileRecIdx;
        for (uint32_t i = 0; i < mod.records.size(); ++i) {
            if (mod.records[i].name == "FILE") {
                fileRecIdx = i;
                break;
            }
        }
        if (!fileRecIdx.has_value()) {
            for (const auto &ta : mod.typeAliases) {
                if (ta.name == "FILE" && ta.target.kind == CTypeRef::Kind::Record) {
                    fileRecIdx = ta.target.recordIndex;
                    break;
                }
            }
        }
        const bool hasStdin = sawStdinMacro || (seenGlobals.count("stdin") != 0);
        const bool hasStdout = sawStdoutMacro || (seenGlobals.count("stdout") != 0);
        const bool hasStderr = sawStderrMacro || (seenGlobals.count("stderr") != 0);
        if (fileRecIdx.has_value() && (hasStdin || hasStdout || hasStderr)) {
            auto addStdStream = [&](const char *helperName, const char *cExpr) {
                if (fnNameToIndex.find(helperName) != fnNameToIndex.end()) return;
                CFunctionDecl fn;
                fn.name = helperName;
                fn.linkSymbol =
                    "__stag_c_inline_" + mod.unitHash.substr(0, 12) + "_" + helperName;
                fn.returnType = CTypeRef::ptr(CTypeRef::rec(*fileRecIdx), /*mut=*/true);
                fn.isStaticInline = true;
                fn.attrAlwaysInline = true;
                fn.cReturnIsVoid = false;
                fn.cReturnSpelling = "FILE *";
                fn.customInlineBody = std::string("return ") + cExpr + ";";
                fnNameToIndex.emplace(helperName, mod.functions.size());
                seenFunctions.insert(helperName);
                mod.functions.push_back(std::move(fn));
            };
            if (hasStdin) addStdStream("c_stdin", "stdin");
            if (hasStdout) addStdStream("c_stdout", "stdout");
            if (hasStderr) addStdStream("c_stderr", "stderr");
        }

        // Cross-platform `<errno.h>` accessors (`c_errno() -> i32`, `c_set_errno(v: i32)`).
        if (sawErrnoMacro) {
            if (fnNameToIndex.find("c_errno") == fnNameToIndex.end()) {
                CFunctionDecl fn;
                fn.name = "c_errno";
                fn.linkSymbol = "__stag_c_inline_" + mod.unitHash.substr(0, 12) + "_c_errno";
                fn.returnType = CTypeRef::prim(CTypeRef::Kind::I32);
                fn.isStaticInline = true;
                fn.attrAlwaysInline = true;
                fn.cReturnIsVoid = false;
                fn.cReturnSpelling = "int";
                fn.customInlineBody = "return (int)errno;";
                fnNameToIndex.emplace("c_errno", mod.functions.size());
                seenFunctions.insert("c_errno");
                mod.functions.push_back(std::move(fn));
            }
            if (fnNameToIndex.find("c_set_errno") == fnNameToIndex.end()) {
                CFunctionDecl fn;
                fn.name = "c_set_errno";
                fn.linkSymbol = "__stag_c_inline_" + mod.unitHash.substr(0, 12) + "_c_set_errno";
                fn.returnType = CTypeRef::prim(CTypeRef::Kind::Void);
                fn.paramNames.push_back("v");
                fn.paramTypes.push_back(CTypeRef::prim(CTypeRef::Kind::I32));
                fn.paramNoAlias.push_back(false);
                fn.paramNonNull.push_back(false);
                fn.paramIsVoidPtr.push_back(false);
                fn.cParamSpellings.push_back("int");
                fn.isStaticInline = true;
                fn.attrAlwaysInline = true;
                fn.cReturnIsVoid = true;
                fn.cReturnSpelling = "void";
                fn.customInlineBody = "errno = _p0;";
                fnNameToIndex.emplace("c_set_errno", mod.functions.size());
                seenFunctions.insert("c_set_errno");
                mod.functions.push_back(std::move(fn));
            }
        }

        // Synthesize zero-overhead inline wrappers for function-like forwarding macros
        // (`deflateInit`, `inflateInit`, `EVP_MD_CTX_create`, `BIO_reset`, `SSL_CTX_set_mode`, ...).
        synthesizeForwardingMacroWrappers();
    }
};

void evaluateCandidateMacrosWithClang(CXIndex cxIndex, const std::string &probeVirtualPath,
                                      const std::string &headerIncludePrefix,
                                      const std::vector<CXUnsavedFile> &baseUnsaved,
                                      const std::vector<const char *> &clangArgPtrs,
                                      CExtractContext &ectx) {
    std::vector<std::string> probeList;
    probeList.reserve(std::min<size_t>(kMaxMacroProbeCount,
                                       ectx.priorityMacros.size() + ectx.secondaryMacros.size()));
    for (const auto &m : ectx.priorityMacros) {
        if (probeList.size() >= kMaxMacroProbeCount) break;
        probeList.push_back(m);
    }
    for (const auto &m : ectx.secondaryMacros) {
        if (probeList.size() >= kMaxMacroProbeCount) break;
        probeList.push_back(m);
    }
    if (probeList.empty()) {
        return;
    }

    std::ostringstream probeSrc;
    probeSrc << headerIncludePrefix << "\n";
    for (size_t i = 0; i < probeList.size(); ++i) {
        const std::string &m = probeList[i];
        probeSrc << "#ifdef " << m << "\n";
        probeSrc << "static const __typeof__((" << m << ")) __stag_m_" << i << " = (" << m
                 << ");\n";
        probeSrc << "#endif\n";
    }
    const std::string probeCode = probeSrc.str();

    std::vector<CXUnsavedFile> unsaved = baseUnsaved;
    CXUnsavedFile probeFile;
    probeFile.Filename = probeVirtualPath.c_str();
    probeFile.Contents = probeCode.c_str();
    probeFile.Length = static_cast<unsigned long>(probeCode.size());
    unsaved.push_back(probeFile);

    CXTranslationUnit probeTu = nullptr;
    const CXErrorCode err = clang_parseTranslationUnit2(
        cxIndex, probeVirtualPath.c_str(), clangArgPtrs.data(),
        static_cast<int>(clangArgPtrs.size()), unsaved.data(),
        static_cast<unsigned>(unsaved.size()), CXTranslationUnit_SkipFunctionBodies, &probeTu);
    if (err != CXError_Success || !probeTu) {
        return;
    }

    struct ProbeState {
        CExtractContext *ectx = nullptr;
        const std::vector<std::string> *probeList = nullptr;
    };
    ProbeState ps{&ectx, &probeList};

    auto visitProbe = [](CXCursor c, CXCursor /*p*/, CXClientData data) -> CXChildVisitResult {
        if (clang_getCursorKind(c) != CXCursor_VarDecl) {
            return CXChildVisit_Continue;
        }
        const std::string vname = cxToString(clang_getCursorSpelling(c));
        constexpr std::string_view kPrefix = "__stag_m_";
        if (vname.rfind(kPrefix, 0) != 0) {
            return CXChildVisit_Continue;
        }
        auto *st = static_cast<ProbeState *>(data);
        const size_t idx = std::strtoull(vname.c_str() + kPrefix.size(), nullptr, 10);
        if (idx >= st->probeList->size()) {
            return CXChildVisit_Continue;
        }
        const std::string &macroName = (*st->probeList)[idx];
        if (st->ectx->macroNameToIndex.find(macroName) != st->ectx->macroNameToIndex.end()) {
            return CXChildVisit_Continue;
        }

        const CXType vty = clang_getCanonicalType(clang_getCursorType(c));
        const bool isStringPtr =
            (vty.kind == CXType_Pointer || vty.kind == CXType_ConstantArray) &&
            (clang_getCanonicalType(vty.kind == CXType_Pointer ? clang_getPointeeType(vty)
                                                               : clang_getArrayElementType(vty))
                     .kind == CXType_Char_S ||
             clang_getCanonicalType(vty.kind == CXType_Pointer ? clang_getPointeeType(vty)
                                                               : clang_getArrayElementType(vty))
                     .kind == CXType_Char_U);

        if (vty.kind == CXType_Pointer && !isStringPtr) {
            // Typed pointer/fn-pointer sentinel macros (e.g. `SQLITE_TRANSIENT`,
            // `SQLITE_STATIC`, `MAP_FAILED`, `SIG_ERR`): Clang's `clang_Cursor_Evaluate`
            // returns `CXEval_UnExposed` on pointer-typed file-scope constants, so check
            // that the initializer contains no runtime calls or variable references and
            // synthesize a zero-overhead `static inline` typed accessor function!
            if (macroName != "NULL" &&
                st->ectx->fnNameToIndex.find(macroName) == st->ectx->fnNameToIndex.end()) {
                bool hasRuntimeOp = false;
                auto checkConstInit = [](CXCursor cc, CXCursor /*cp*/,
                                         CXClientData d) -> CXChildVisitResult {
                    const CXCursorKind ck = clang_getCursorKind(cc);
                    if (ck == CXCursor_CallExpr || ck == CXCursor_DeclRefExpr) {
                        *static_cast<bool *>(d) = true;
                        return CXChildVisit_Break;
                    }
                    return CXChildVisit_Recurse;
                };
                clang_visitChildren(c, checkConstInit, &hasRuntimeOp);
                if (!hasRuntimeOp) {
                    const std::string cSpell = cxToString(clang_getTypeSpelling(vty));
                    if (!cSpell.empty() && cSpell.find("(unnamed") == std::string::npos &&
                        cSpell.find("(anonymous") == std::string::npos) {
                        if (auto mappedPtr =
                                st->ectx->convertType(vty, /*allowVoid=*/false, false, 0)) {
                            CFunctionDecl fn;
                            fn.name = macroName;
                            fn.linkSymbol = "__stag_c_inline_" +
                                            st->ectx->mod.unitHash.substr(0, 12) + "_" + macroName;
                            fn.returnType = std::move(*mappedPtr);
                            fn.isStaticInline = true;
                            fn.attrAlwaysInline = true;
                            fn.cReturnIsVoid = false;
                            fn.cReturnSpelling = cSpell;
                            fn.customInlineBody = "return " + macroName + ";";
                            st->ectx->fnNameToIndex.emplace(macroName,
                                                            st->ectx->mod.functions.size());
                            st->ectx->seenFunctions.insert(macroName);
                            st->ectx->mod.functions.push_back(std::move(fn));
                        }
                    }
                }
            }
            return CXChildVisit_Continue;
        }

        CXEvalResult ev = clang_Cursor_Evaluate(c);
        if (!ev) {
            return CXChildVisit_Continue;
        }
        const CXEvalResultKind ek = clang_EvalResult_getKind(ev);
        if (ek == CXEval_Int) {
            CMacroConstDecl mc;
            mc.name = macroName;
            if (clang_EvalResult_isUnsignedInt(ev) != 0) {
                mc.kind = CMacroConstDecl::ValueKind::UnsignedInt;
                mc.unsignedVal = static_cast<uint64_t>(clang_EvalResult_getAsUnsigned(ev));
            } else {
                mc.kind = CMacroConstDecl::ValueKind::SignedInt;
                mc.signedVal = static_cast<int64_t>(clang_EvalResult_getAsLongLong(ev));
            }
            st->ectx->macroNameToIndex.emplace(macroName, st->ectx->mod.macroConsts.size());
            st->ectx->mod.macroConsts.push_back(std::move(mc));
        } else if (ek == CXEval_Float) {
            const double d = clang_EvalResult_getAsDouble(ev);
            if (!std::isnan(d) && !std::isinf(d)) {
                CMacroConstDecl mc;
                mc.name = macroName;
                mc.kind = CMacroConstDecl::ValueKind::Float64;
                mc.floatVal = d;
                st->ectx->macroNameToIndex.emplace(macroName, st->ectx->mod.macroConsts.size());
                st->ectx->mod.macroConsts.push_back(std::move(mc));
            }
        } else if (ek == CXEval_StrLiteral && isStringPtr) {
            const char *s = clang_EvalResult_getAsStr(ev);
            if (s != nullptr) {
                CMacroConstDecl mc;
                mc.name = macroName;
                mc.kind = CMacroConstDecl::ValueKind::String;
                mc.strVal = s;
                st->ectx->macroNameToIndex.emplace(macroName, st->ectx->mod.macroConsts.size());
                st->ectx->mod.macroConsts.push_back(std::move(mc));
            }
        }
        clang_EvalResult_dispose(ev);
        return CXChildVisit_Continue;
    };

    clang_visitChildren(clang_getTranslationUnitCursor(probeTu), visitProbe, &ps);
    clang_disposeTranslationUnit(probeTu);
}

#endif // STAG_HAS_LIBCLANG

std::mutex &cImportCacheMutex() {
    static std::mutex mu;
    return mu;
}

std::unordered_map<std::string, std::shared_ptr<CImportedModule>> &cImportCache() {
    static std::unordered_map<std::string, std::shared_ptr<CImportedModule>> cache;
    return cache;
}

std::mutex &bitcodeCacheMutex() {
    static std::mutex mu;
    return mu;
}

std::unordered_map<std::string, std::string> &bitcodeCache() {
    static std::unordered_map<std::string, std::string> cache;
    return cache;
}

} // namespace

std::string defaultCImportAlias(const std::string &headerPath) {
    fs::path p(headerPath);
    std::string stem = p.stem().string();
    std::string out;
    out.reserve(stem.size() + 2);
    for (char c : stem) {
        if (isValidStagIdentChar(c)) {
            out.push_back(c);
        } else {
            out.push_back('_');
        }
    }
    if (out.empty() || !isValidStagIdentStart(out[0]) || isStagKeyword(out)) {
        out = "c_" + out;
    }
    return out;
}

std::shared_ptr<CImportedModule> importCHeader(const std::string &headerPath, bool isSystemHeader,
                                               const std::string &importerDir,
                                               const CImportOptions &options, Span importSpan,
                                               DiagnosticEngine &diags) {
#if !STAG_HAS_LIBCLANG
    (void)isSystemHeader;
    (void)importerDir;
    (void)options;
    diags.error("E2095",
                "cannot import C header '" + headerPath +
                    "': this stagc build was compiled without libclang support",
                importSpan);
    return nullptr;
#else
    if (headerPath.empty()) {
        diags.error("E2095", "empty C header path in 'use c' declaration", importSpan);
        return nullptr;
    }

    const ClangToolchainProbe &probe = probeClangToolchain();
    std::string libclangErr;
    if (!ensureLibClangLoaded(probe.clangExe, libclangErr)) {
        diags.error("E2095",
                    "cannot import C header '" + headerPath + "': " + libclangErr,
                    importSpan);
        return nullptr;
    }
    const std::string normHeader = normalizePathSlashes(headerPath);

    // 1) Resolve local header from virtualFiles or filesystem.
    bool isVirtual = false;
    std::string virtualContent;
    std::string resolvedDiskPath;
    std::vector<std::pair<std::string, std::string>> virtualSiblings;

    if (!isSystemHeader && options.virtualFiles != nullptr && !options.virtualFiles->empty()) {
        std::vector<std::string> vCands;
        if (!importerDir.empty()) {
            vCands.push_back(normalizePathSlashes((fs::path(importerDir) / normHeader).string()));
        }
        vCands.push_back(normHeader);
        for (const auto &inc : options.includeDirs) {
            vCands.push_back(normalizePathSlashes((fs::path(inc) / normHeader).string()));
        }
        for (const auto &cand : vCands) {
            if (auto it = options.virtualFiles->find(cand); it != options.virtualFiles->end()) {
                isVirtual = true;
                virtualContent = it->second;
                break;
            }
        }
        for (const auto &[vk, vc] : *options.virtualFiles) {
            if (vk.size() >= 2 && vk.substr(vk.size() - 2) == ".h") {
                virtualSiblings.emplace_back(vk, vc);
            }
        }
        std::sort(virtualSiblings.begin(), virtualSiblings.end());
    }

    if (!isVirtual && !isSystemHeader) {
        std::vector<fs::path> searchRoots;
        if (!importerDir.empty()) {
            searchRoots.push_back(fs::path(importerDir));
        } else {
            searchRoots.push_back(fs::path("."));
        }
        for (const auto &inc : options.includeDirs) {
            searchRoots.push_back(fs::path(inc));
        }
        std::error_code ec;
        const fs::path rawP(headerPath);
        if (rawP.is_absolute() && fs::is_regular_file(rawP, ec)) {
            fs::path canon = fs::weakly_canonical(rawP, ec);
            resolvedDiskPath = ec ? rawP.generic_string() : canon.generic_string();
        } else {
            for (const auto &root : searchRoots) {
                const fs::path cand = root / rawP;
                if (fs::is_regular_file(cand, ec)) {
                    fs::path canon = fs::weakly_canonical(cand, ec);
                    resolvedDiskPath = ec ? cand.generic_string() : canon.generic_string();
                    break;
                }
            }
        }
        if (resolvedDiskPath.empty()) {
            diags.error("E2095", "cannot find C header '" + headerPath + "'", importSpan, {},
                        {"use '-I <dir>' or '--c-include <dir>' to add C header search paths"});
            return nullptr;
        }
    }

    // 2) Construct deterministic Clang command-line arguments.
    std::vector<std::string> clangArgs;
    clangArgs.push_back("-x");
    clangArgs.push_back("c");
    clangArgs.push_back("-std=gnu11");
    if (!options.targetTriple.empty()) {
        clangArgs.push_back("-target");
        clangArgs.push_back(options.targetTriple);
    }
    if (!probe.resourceDir.empty()) {
        clangArgs.push_back("-resource-dir");
        clangArgs.push_back(probe.resourceDir);
    }
    if (!importerDir.empty()) {
        clangArgs.push_back("-I");
        clangArgs.push_back(importerDir);
    }
    if (!resolvedDiskPath.empty()) {
        const fs::path parentDir = fs::path(resolvedDiskPath).parent_path();
        if (!parentDir.empty()) {
            clangArgs.push_back("-I");
            clangArgs.push_back(parentDir.generic_string());
        }
    }
    for (const auto &inc : options.includeDirs) {
        clangArgs.push_back("-I");
        clangArgs.push_back(inc);
    }
    for (const auto &sysInc : probe.systemIncludeDirs) {
        clangArgs.push_back("-isystem");
        clangArgs.push_back(sysInc);
    }
    for (const auto &def : options.defines) {
        clangArgs.push_back("-D" + def);
    }
    for (const auto &ef : options.extraCFlags) {
        clangArgs.push_back(ef);
    }

    // 3) Compute content-addressed cache key.
    Sha256 keyHash;
    keyHash.updateField("header", headerPath);
    keyHash.updateU64(isSystemHeader ? 1ULL : 0ULL);
    keyHash.updateField("disk", resolvedDiskPath);
    if (isVirtual) {
        keyHash.updateField("virt", virtualContent);
        for (const auto &[vk, vc] : virtualSiblings) {
            keyHash.updateField("vsib_k", vk);
            keyHash.updateField("vsib_v", vc);
        }
    } else if (!resolvedDiskPath.empty()) {
        if (auto fsha = Sha256::hashFile(resolvedDiskPath)) {
            keyHash.updateField("disk_sha", *fsha);
        }
    }
    for (const auto &a : clangArgs) {
        keyHash.updateField("arg", a);
    }
    const std::string unitHash = keyHash.finalHex();

    {
        std::lock_guard<std::mutex> lock(cImportCacheMutex());
        if (auto it = cImportCache().find(unitHash); it != cImportCache().end()) {
            bool valid = true;
            if (!isVirtual) {
                std::error_code ec;
                for (const auto &incPath : it->second->includedDiskFiles) {
                    if (!fs::is_regular_file(incPath, ec)) {
                        valid = false;
                        break;
                    }
                }
            }
            if (valid) {
                return it->second;
            }
        }
    }

    // 4) Prepare virtual files & root translation unit wrapper.
    std::error_code ec;
    const fs::path virtBaseDir = fs::temp_directory_path(ec);
    const std::string existingDir = (ec ? fs::path(".") : virtBaseDir).generic_string();

    std::vector<std::string> unsavedPaths;
    std::vector<std::string> unsavedContents;
    std::vector<CXUnsavedFile> baseUnsaved;
    std::string headerIncludePrefix;
    std::string rootFilePath;
    fs::path tempVirtDir;

    if (isVirtual) {
        if (!virtualSiblings.empty()) {
            // Materialize virtual header tree into an isolated temp dir so multi-header
            // `#include "sub/shared.h"` resolves identically through libclang on all OSes.
            static std::atomic<uint64_t> virtSeq{0};
            const uint64_t pid = static_cast<uint64_t>(llvm::sys::Process::getProcessId());
            tempVirtDir = (ec ? fs::path(".") : virtBaseDir) /
                          ("stag_vhdr_" + std::to_string(pid) + "_" + unitHash.substr(0, 12) + "_" +
                           std::to_string(++virtSeq));
            fs::create_directories(tempVirtDir, ec);
            for (const auto &[vk, vc] : virtualSiblings) {
                const fs::path relP = fs::path(vk).relative_path();
                const fs::path fullP = tempVirtDir / relP;
                if (fullP.has_parent_path()) {
                    fs::create_directories(fullP.parent_path(), ec);
                }
                std::ofstream vfs(fullP, std::ios::binary);
                vfs.write(vc.data(), static_cast<std::streamsize>(vc.size()));
            }
            clangArgs.push_back("-I");
            clangArgs.push_back(tempVirtDir.generic_string());
        }
        rootFilePath =
            (tempVirtDir.empty() ? existingDir : tempVirtDir.generic_string()) +
            "/__stag_c_root_" + unitHash.substr(0, 12) + ".c";
        headerIncludePrefix = virtualContent + "\n";
        unsavedPaths.push_back(rootFilePath);
        unsavedContents.push_back(headerIncludePrefix);
    } else if (isSystemHeader) {
        rootFilePath = existingDir + "/__stag_c_root_" + unitHash.substr(0, 12) + ".c";
        headerIncludePrefix = "#include <" + headerPath + ">\n";
        unsavedPaths.push_back(rootFilePath);
        unsavedContents.push_back(headerIncludePrefix);
    } else {
        rootFilePath = existingDir + "/__stag_c_root_" + unitHash.substr(0, 12) + ".c";
        headerIncludePrefix = "#include \"" + resolvedDiskPath + "\"\n";
        unsavedPaths.push_back(rootFilePath);
        unsavedContents.push_back(headerIncludePrefix);
    }

    baseUnsaved.reserve(unsavedPaths.size());
    for (size_t i = 0; i < unsavedPaths.size(); ++i) {
        CXUnsavedFile uf;
        uf.Filename = unsavedPaths[i].c_str();
        uf.Contents = unsavedContents[i].c_str();
        uf.Length = static_cast<unsigned long>(unsavedContents[i].size());
        baseUnsaved.push_back(uf);
    }

    std::vector<const char *> clangArgPtrs;
    clangArgPtrs.reserve(clangArgs.size());
    for (const auto &a : clangArgs) {
        clangArgPtrs.push_back(a.c_str());
    }

    CXIndex cxIndex = clang_createIndex(/*excludeDeclarationsFromPCH=*/0, /*displayDiagnostics=*/0);
    if (!cxIndex) {
        diags.error("E2095",
                    "libclang failed to initialize index while importing '" + headerPath + "'",
                    importSpan);
        return nullptr;
    }

    CXTranslationUnit tu = nullptr;
    const unsigned parseFlags = CXTranslationUnit_DetailedPreprocessingRecord;
    const CXErrorCode parseErr = clang_parseTranslationUnit2(
        cxIndex, rootFilePath.c_str(), clangArgPtrs.data(), static_cast<int>(clangArgPtrs.size()),
        baseUnsaved.data(), static_cast<unsigned>(baseUnsaved.size()), parseFlags, &tu);

    if (parseErr != CXError_Success || !tu) {
        clang_disposeIndex(cxIndex);
        if (!tempVirtDir.empty()) fs::remove_all(tempVirtDir, ec);
        diags.error("E2095", "libclang failed to parse C header '" + headerPath + "'", importSpan);
        return nullptr;
    }

    bool hadClangErrors = false;
    const unsigned numDiags = clang_getNumDiagnostics(tu);
    for (unsigned i = 0; i < numDiags; ++i) {
        CXDiagnostic d = clang_getDiagnostic(tu, i);
        const CXDiagnosticSeverity sev = clang_getDiagnosticSeverity(d);
        if (sev == CXDiagnostic_Error || sev == CXDiagnostic_Fatal) {
            hadClangErrors = true;
            const std::string msg = cxToString(clang_formatDiagnostic(
                d, CXDiagnostic_DisplaySourceLocation | CXDiagnostic_DisplayColumn));
            diags.error("E2096", "C header '" + headerPath + "': " + msg, importSpan);
        }
        clang_disposeDiagnostic(d);
    }

    if (hadClangErrors) {
        clang_disposeTranslationUnit(tu);
        clang_disposeIndex(cxIndex);
        if (!tempVirtDir.empty()) fs::remove_all(tempVirtDir, ec);
        return nullptr;
    }

    auto mod = std::make_shared<CImportedModule>();
    mod->headerPath = headerPath;
    mod->isSystemHeader = isSystemHeader;
    mod->resolvedDiskPath = resolvedDiskPath;
    mod->virtualContent = virtualContent;
    mod->virtualSiblings = std::move(virtualSiblings);
    mod->clangArgs = clangArgs;
    mod->unitHash = unitHash;

    {
        struct IncState {
            std::unordered_set<std::string> seen;
            std::vector<std::string> *out = nullptr;
        };
        IncState incSt;
        incSt.out = &mod->includedDiskFiles;
        auto onInclusion = [](CXFile includedFile, CXSourceLocation * /*stack*/,
                              unsigned /*includeLen*/, CXClientData clientData) {
            auto *st = static_cast<IncState *>(clientData);
            const std::string fname = cxToString(clang_getFileName(includedFile));
            if (fname.empty() || fname.find("__stag_c_root_") != std::string::npos) {
                return;
            }
            std::error_code fec;
            if (fs::is_regular_file(fname, fec)) {
                fs::path canon = fs::weakly_canonical(fname, fec);
                const std::string s = fec ? fname : canon.generic_string();
                if (st->seen.insert(s).second) {
                    st->out->push_back(s);
                }
            }
        };
        clang_getInclusions(tu, onInclusion, &incSt);
        std::sort(mod->includedDiskFiles.begin(), mod->includedDiskFiles.end());
    }

    const std::string primaryName = fs::path(normHeader).filename().generic_string();
    CExtractContext ectx(tu, *mod, primaryName);
    auto visitTop = [](CXCursor cursor, CXCursor /*parent*/,
                       CXClientData clientData) -> CXChildVisitResult {
        auto *ctx = static_cast<CExtractContext *>(clientData);
        const CXCursorKind kind = clang_getCursorKind(cursor);
        switch (kind) {
        case CXCursor_StructDecl:
        case CXCursor_UnionDecl: {
            const std::string tag = cxToString(clang_getCursorSpelling(cursor));
            if (!tag.empty() && !isReservedCompilerIdent(tag) && !isStagKeyword(tag)) {
                (void)ctx->ensureRecord(cursor, tag);
            }
            return CXChildVisit_Continue;
        }
        case CXCursor_TypedefDecl:
            ctx->handleTypedefDecl(cursor);
            return CXChildVisit_Continue;
        case CXCursor_EnumDecl:
            ctx->handleEnumDecl(cursor);
            return CXChildVisit_Continue;
        case CXCursor_FunctionDecl:
            ctx->handleFunctionDecl(cursor);
            return CXChildVisit_Continue;
        case CXCursor_VarDecl:
            ctx->handleVarDecl(cursor);
            return CXChildVisit_Continue;
        case CXCursor_MacroDefinition:
            ctx->handleMacroDef(cursor);
            return CXChildVisit_Continue;
        default:
            return CXChildVisit_Continue;
        }
    };
    clang_visitChildren(clang_getTranslationUnitCursor(tu), visitTop, &ectx);
    ectx.resolvePostPassAliasesAndStdio();

    if (!ectx.priorityMacros.empty() || !ectx.secondaryMacros.empty()) {
        std::vector<CXUnsavedFile> probeBaseUnsaved;
        if (isVirtual && baseUnsaved.size() > 1) {
            probeBaseUnsaved.assign(baseUnsaved.begin(), baseUnsaved.end() - 1);
        }
        const std::string probePath =
            existingDir + "/__stag_c_macros_" + unitHash.substr(0, 12) + ".c";
        evaluateCandidateMacrosWithClang(cxIndex, probePath, headerIncludePrefix, probeBaseUnsaved,
                                         clangArgPtrs, ectx);
    }

    clang_disposeTranslationUnit(tu);
    clang_disposeIndex(cxIndex);
    if (!tempVirtDir.empty()) {
        fs::remove_all(tempVirtDir, ec);
    }

    {
        std::lock_guard<std::mutex> lock(cImportCacheMutex());
        if (cImportCache().size() > 256) {
            cImportCache().clear();
        }
        cImportCache()[unitHash] = mod;
    }
    return mod;
#endif
}

bool linkCInlineUnitsIntoModule(llvm::Module &targetModule, llvm::LLVMContext &llvmCtx,
                                const std::vector<hir::CInlineUnit> &units,
                                const std::string &targetTriple, DiagnosticEngine &diags) {
    if (units.empty()) {
        return true;
    }

    const ClangToolchainProbe &probe = probeClangToolchain();
    if (probe.clangExe.empty()) {
        diags.error("E8020",
                    "cannot compile referenced 'static inline' C functions: 'clang' executable not "
                    "found in PATH",
                    Span{});
        return false;
    }

    std::error_code ec;
    const fs::path baseTmp = fs::temp_directory_path(ec);
    if (ec) {
        diags.error("E8020", "cannot resolve temporary directory for C inline bitcode bridge",
                    Span{});
        return false;
    }

    static std::atomic<uint64_t> tmpSeq{0};

    for (const auto &unit : units) {
        if (unit.functions.empty()) {
            continue;
        }

        std::ostringstream shim;
        if (!unit.headerContent.empty()) {
            shim << unit.headerContent << "\n";
        } else if (unit.isSystemHeader) {
            shim << "#include <" << unit.headerPath << ">\n";
        } else {
            const std::string incPath =
                unit.resolvedDiskPath.empty() ? unit.headerPath : unit.resolvedDiskPath;
            shim << "#include \"" << incPath << "\"\n";
        }
        shim << "\n/* Stag zero-overhead LLVM bitcode bridge for static inline C functions */\n";

        for (const auto &fn : unit.functions) {
            if (fn.cReturnIsVoid) {
                shim << "void ";
            } else {
                shim << "__typeof__(" << fn.cReturnSpelling << ") ";
            }
            shim << fn.linkSymbol << "(";
            if (fn.cParamSpellings.empty()) {
                shim << "void";
            } else {
                for (size_t i = 0; i < fn.cParamSpellings.size(); ++i) {
                    if (i > 0) shim << ", ";
                    shim << "__typeof__(" << fn.cParamSpellings[i] << ") _p" << i;
                }
            }
            shim << ") {\n    ";
            if (!fn.customBody.empty()) {
                shim << fn.customBody << "\n}\n";
            } else {
                if (!fn.cReturnIsVoid) {
                    shim << "return ";
                }
                shim << fn.cName << "(";
                for (size_t i = 0; i < fn.cParamSpellings.size(); ++i) {
                    if (i > 0) shim << ", ";
                    shim << "_p" << i;
                }
                shim << ");\n}\n";
            }
        }

        const std::string shimSource = shim.str();

        Sha256 bcKey;
        bcKey.updateField("unit", unit.unitHash);
        bcKey.updateField("shim", shimSource);
        bcKey.updateField("triple", targetTriple);
        for (const auto &a : unit.clangArgs) {
            bcKey.updateField("arg", a);
        }
        const std::string bcHash = bcKey.finalHex();

        std::string bitcodeBytes;
        {
            std::lock_guard<std::mutex> lock(bitcodeCacheMutex());
            if (auto it = bitcodeCache().find(bcHash); it != bitcodeCache().end()) {
                bitcodeBytes = it->second;
            }
        }

        if (bitcodeBytes.empty()) {
            const uint64_t seq = ++tmpSeq;
            const uint64_t pid = static_cast<uint64_t>(llvm::sys::Process::getProcessId());
            const fs::path workDir =
                baseTmp / ("stag_cinline_" + std::to_string(pid) + "_" + bcHash.substr(0, 12) +
                           "_" + std::to_string(seq));
            fs::create_directories(workDir, ec);

            for (const auto &[vk, vc] : unit.virtualSiblings) {
                const fs::path sibPath = workDir / fs::path(vk).filename();
                std::ofstream sibOut(sibPath, std::ios::binary);
                sibOut.write(vc.data(), static_cast<std::streamsize>(vc.size()));
            }

            const fs::path shimCPath = workDir / "shim.c";
            const fs::path shimBcPath = workDir / "shim.bc";
            const fs::path errLogPath = workDir / "clang.err";

            {
                std::ofstream ofs(shimCPath, std::ios::binary);
                ofs.write(shimSource.data(), static_cast<std::streamsize>(shimSource.size()));
            }

            std::vector<std::string> cmdStrings;
            cmdStrings.push_back(probe.clangExe);
            cmdStrings.push_back("-x");
            cmdStrings.push_back("c");
            cmdStrings.push_back("-std=gnu11");
            cmdStrings.push_back("-emit-llvm");
            cmdStrings.push_back("-c");
            cmdStrings.push_back("-O2");
            cmdStrings.push_back("-Wno-everything");
            cmdStrings.push_back("-I");
            cmdStrings.push_back(workDir.generic_string());
            if (!targetTriple.empty()) {
                cmdStrings.push_back("-target");
                cmdStrings.push_back(targetTriple);
            }
            for (size_t i = 0; i < unit.clangArgs.size(); ++i) {
                const std::string &a = unit.clangArgs[i];
                if (a == "-x" || a == "-target" || a == "-resource-dir") {
                    ++i;
                    continue;
                }
                if (a.rfind("-std=", 0) == 0) {
                    continue;
                }
                cmdStrings.push_back(a);
            }
            cmdStrings.push_back(shimCPath.string());
            cmdStrings.push_back("-o");
            cmdStrings.push_back(shimBcPath.string());

            std::vector<llvm::StringRef> cmdRefs;
            cmdRefs.reserve(cmdStrings.size());
            for (const auto &s : cmdStrings) {
                cmdRefs.push_back(s);
            }

            const std::string errLogStr = errLogPath.string();
            std::optional<llvm::StringRef> redirects[3] = {
                std::nullopt, std::nullopt, llvm::StringRef(errLogStr)};
            std::string execErr;
            const int rc = llvm::sys::ExecuteAndWait(probe.clangExe, cmdRefs, std::nullopt,
                                                     redirects, 0, 0, &execErr);
            if (rc != 0) {
                std::string clangStderr;
                if (std::ifstream ifs(errLogPath); ifs) {
                    std::ostringstream ss;
                    ss << ifs.rdbuf();
                    clangStderr = ss.str();
                }
                fs::remove_all(workDir, ec);
                diags.error("E8020",
                            "failed compiling static inline C functions from '" + unit.headerPath +
                                "' into LLVM bitcode" +
                                (clangStderr.empty() ? "" : (": " + clangStderr)),
                            Span{});
                return false;
            }

            {
                std::ifstream ifs(shimBcPath, std::ios::binary);
                std::ostringstream ss;
                ss << ifs.rdbuf();
                bitcodeBytes = ss.str();
            }
            fs::remove_all(workDir, ec);

            if (bitcodeBytes.empty()) {
                diags.error("E8020",
                            "clang produced empty LLVM bitcode for C header '" + unit.headerPath +
                                "'",
                            Span{});
                return false;
            }

            std::lock_guard<std::mutex> lock(bitcodeCacheMutex());
            if (bitcodeCache().size() > 256) {
                bitcodeCache().clear();
            }
            bitcodeCache()[bcHash] = bitcodeBytes;
        }

        auto memBuf = llvm::MemoryBuffer::getMemBufferCopy(bitcodeBytes, unit.headerPath);
        auto parsedOrErr = llvm::parseBitcodeFile(memBuf->getMemBufferRef(), llvmCtx);
        if (!parsedOrErr) {
            std::string errMsg = llvm::toString(parsedOrErr.takeError());
            diags.error("E8020",
                        "failed parsing LLVM bitcode for C header '" + unit.headerPath +
                            "': " + errMsg,
                        Span{});
            return false;
        }

        std::unique_ptr<llvm::Module> cMod = std::move(*parsedOrErr);
        cMod->setTargetTriple(targetModule.getTargetTriple());
        cMod->setDataLayout(targetModule.getDataLayout());

        std::unordered_map<std::string, bool> alwaysInlineMap;
        for (const auto &fn : unit.functions) {
            alwaysInlineMap.emplace(fn.linkSymbol, fn.attrAlwaysInline);
        }

        for (llvm::Function &f : *cMod) {
            // Strip vendor/host-specific attributes (e.g. Apple Clang's
            // "probe-stack"="___chkstk_darwin" and Apple-only "+zcm"/"+zcz" target-features)
            // so bitcode links cleanly into Stag's upstream LLVM TargetMachine on all OSes.
            f.removeFnAttr("probe-stack");
            f.removeFnAttr("stack-probe-size");
            f.removeFnAttr("target-cpu");
            f.removeFnAttr("target-features");
            f.removeFnAttr("tune-cpu");
            if (f.isDeclaration()) {
                continue;
            }
            if (auto it = alwaysInlineMap.find(f.getName().str()); it != alwaysInlineMap.end()) {
                f.setLinkage(llvm::GlobalValue::ExternalLinkage);
                f.removeFnAttr(llvm::Attribute::NoInline);
                f.removeFnAttr(llvm::Attribute::OptimizeNone);
                f.addFnAttr(it->second ? llvm::Attribute::AlwaysInline
                                       : llvm::Attribute::InlineHint);
            } else {
                f.setLinkage(llvm::GlobalValue::InternalLinkage);
            }
        }
        for (llvm::GlobalVariable &gv : cMod->globals()) {
            if (!gv.isDeclaration() && gv.hasExternalLinkage()) {
                gv.setLinkage(llvm::GlobalValue::InternalLinkage);
            }
        }

        if (llvm::Linker::linkModules(targetModule, std::move(cMod))) {
            diags.error("E8020",
                        "failed linking LLVM bitcode for static inline C functions from '" +
                            unit.headerPath + "'",
                        Span{});
            return false;
        }

        for (const auto &fn : unit.functions) {
            if (llvm::Function *linked = targetModule.getFunction(fn.linkSymbol)) {
                if (!linked->isDeclaration()) {
                    linked->setLinkage(llvm::GlobalValue::InternalLinkage);
                }
            }
        }
    }

    return true;
}

} // namespace stag
