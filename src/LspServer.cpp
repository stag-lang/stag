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

#include "stag/Ast.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/EmbeddedKit.hpp"
#include "stag/Formatter.hpp"
#include "stag/HintAnalysis.hpp"
#include "stag/Hir.hpp"
#include "stag/MemoryAnalysis.hpp"
#include "stag/ModuleLoader.hpp"
#include "stag/Sema.hpp"
#include "stag/SourceManager.hpp"
#include "stag/Type.hpp"

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <unordered_set>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

namespace stag {

// ============================================================================
// LspJson: self-contained RFC 8259 JSON parser & serializer (-fno-exceptions)
// ============================================================================

LspJson LspJson::makeNull() {
    LspJson j;
    j.kind = Kind::Null;
    return j;
}

LspJson LspJson::makeBool(bool v) {
    LspJson j;
    j.kind = Kind::Bool;
    j.boolVal = v;
    return j;
}

LspJson LspJson::makeInt(int64_t v) {
    LspJson j;
    j.kind = Kind::Int;
    j.intVal = v;
    return j;
}

LspJson LspJson::makeDouble(double v) {
    LspJson j;
    j.kind = Kind::Double;
    j.doubleVal = v;
    return j;
}

LspJson LspJson::makeString(std::string v) {
    LspJson j;
    j.kind = Kind::String;
    j.strVal = std::move(v);
    return j;
}

LspJson LspJson::makeArray() {
    LspJson j;
    j.kind = Kind::Array;
    return j;
}

LspJson LspJson::makeObject() {
    LspJson j;
    j.kind = Kind::Object;
    return j;
}

void LspJson::push(LspJson elem) {
    if (kind != Kind::Array) {
        kind = Kind::Array;
        arrVal.clear();
    }
    arrVal.push_back(std::move(elem));
}

void LspJson::set(std::string key, LspJson val) {
    if (kind != Kind::Object) {
        kind = Kind::Object;
        objKeys.clear();
        objVals.clear();
    }
    for (size_t i = 0; i < objKeys.size(); ++i) {
        if (objKeys[i] == key) {
            objVals[i] = std::move(val);
            return;
        }
    }
    objKeys.push_back(std::move(key));
    objVals.push_back(std::move(val));
}

const LspJson *LspJson::get(std::string_view key) const noexcept {
    if (kind != Kind::Object) return nullptr;
    for (size_t i = 0; i < objKeys.size(); ++i) {
        if (objKeys[i] == key) return &objVals[i];
    }
    return nullptr;
}

std::string LspJson::asString(std::string_view fallback) const {
    return (kind == Kind::String) ? strVal : std::string(fallback);
}

int64_t LspJson::asInt(int64_t fallback) const noexcept {
    if (kind == Kind::Int) return intVal;
    if (kind == Kind::Double && std::isfinite(doubleVal)) {
        return static_cast<int64_t>(doubleVal);
    }
    return fallback;
}

bool LspJson::asBool(bool fallback) const noexcept {
    return (kind == Kind::Bool) ? boolVal : fallback;
}

namespace {

void appendEscapedJson(std::string &out, std::string_view s) {
    out.push_back('"');
    for (char ch : s) {
        const unsigned char c = static_cast<unsigned char>(ch);
        switch (c) {
        case '"': out += "\\\""; break;
        case '\\': out += "\\\\"; break;
        case '\b': out += "\\b"; break;
        case '\f': out += "\\f"; break;
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        default:
            if (c < 0x20) {
                static constexpr char kHex[] = "0123456789abcdef";
                out += "\\u00";
                out.push_back(kHex[(c >> 4) & 0xF]);
                out.push_back(kHex[c & 0xF]);
            } else {
                out.push_back(static_cast<char>(c));
            }
            break;
        }
    }
    out.push_back('"');
}

void stringifyRec(const LspJson &j, std::string &out) {
    switch (j.kind) {
    case LspJson::Kind::Null: out += "null"; break;
    case LspJson::Kind::Bool: out += (j.boolVal ? "true" : "false"); break;
    case LspJson::Kind::Int: out += std::to_string(j.intVal); break;
    case LspJson::Kind::Double: {
        if (!std::isfinite(j.doubleVal)) {
            out += "null";
        } else {
            char buf[64];
            const int n = std::snprintf(buf, sizeof(buf), "%.15g", j.doubleVal);
            if (n > 0) {
                out.append(buf, static_cast<size_t>(std::min(n, 63)));
            } else {
                out.push_back('0');
            }
        }
        break;
    }
    case LspJson::Kind::String: appendEscapedJson(out, j.strVal); break;
    case LspJson::Kind::Array:
        out.push_back('[');
        for (size_t i = 0; i < j.arrVal.size(); ++i) {
            if (i > 0) out.push_back(',');
            stringifyRec(j.arrVal[i], out);
        }
        out.push_back(']');
        break;
    case LspJson::Kind::Object:
        out.push_back('{');
        for (size_t i = 0; i < j.objKeys.size(); ++i) {
            if (i > 0) out.push_back(',');
            appendEscapedJson(out, j.objKeys[i]);
            out.push_back(':');
            stringifyRec(j.objVals[i], out);
        }
        out.push_back('}');
        break;
    }
}

class JsonReader {
public:
    explicit JsonReader(std::string_view s) noexcept : s_(s) {}

    std::optional<LspJson> parseRoot() {
        skipWs();
        auto val = parseValue(0);
        if (!val) return std::nullopt;
        skipWs();
        if (pos_ != s_.size()) return std::nullopt;
        return val;
    }

private:
    static int hexVal(char c) noexcept {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
        if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
        return -1;
    }

    static void appendUtf8(std::string &out, uint32_t cp) {
        if (cp < 0x80) {
            out.push_back(static_cast<char>(cp));
        } else if (cp < 0x800) {
            out.push_back(static_cast<char>(0xC0 | (cp >> 6)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        } else if (cp < 0x10000) {
            out.push_back(static_cast<char>(0xE0 | (cp >> 12)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        } else {
            out.push_back(static_cast<char>(0xF0 | (cp >> 18)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        }
    }

    void skipWs() noexcept {
        while (pos_ < s_.size()) {
            const char c = s_[pos_];
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                ++pos_;
            } else {
                break;
            }
        }
    }

    std::optional<uint32_t> parseHex4() noexcept {
        if (pos_ + 4 > s_.size()) return std::nullopt;
        uint32_t cp = 0;
        for (int k = 0; k < 4; ++k) {
            const int d = hexVal(s_[pos_ + static_cast<size_t>(k)]);
            if (d < 0) return std::nullopt;
            cp = (cp << 4) | static_cast<uint32_t>(d);
        }
        pos_ += 4;
        return cp;
    }

    std::optional<std::string> parseString() {
        if (pos_ >= s_.size() || s_[pos_] != '"') return std::nullopt;
        ++pos_;
        std::string out;
        while (pos_ < s_.size()) {
            const char c = s_[pos_++];
            if (c == '"') return out;
            if (static_cast<unsigned char>(c) < 0x20) return std::nullopt;
            if (c != '\\') {
                out.push_back(c);
                continue;
            }
            if (pos_ >= s_.size()) return std::nullopt;
            const char esc = s_[pos_++];
            switch (esc) {
            case '"': out.push_back('"'); break;
            case '\\': out.push_back('\\'); break;
            case '/': out.push_back('/'); break;
            case 'b': out.push_back('\b'); break;
            case 'f': out.push_back('\f'); break;
            case 'n': out.push_back('\n'); break;
            case 'r': out.push_back('\r'); break;
            case 't': out.push_back('\t'); break;
            case 'u': {
                auto cp = parseHex4();
                if (!cp) return std::nullopt;
                if (*cp >= 0xD800 && *cp <= 0xDBFF) {
                    if (pos_ + 2 > s_.size() || s_[pos_] != '\\' || s_[pos_ + 1] != 'u') {
                        return std::nullopt;
                    }
                    pos_ += 2;
                    auto low = parseHex4();
                    if (!low || *low < 0xDC00 || *low > 0xDFFF) return std::nullopt;
                    const uint32_t full = 0x10000U + ((*cp - 0xD800U) << 10) + (*low - 0xDC00U);
                    appendUtf8(out, full);
                } else if (*cp >= 0xDC00 && *cp <= 0xDFFF) {
                    return std::nullopt;
                } else {
                    appendUtf8(out, *cp);
                }
                break;
            }
            default: return std::nullopt;
            }
        }
        return std::nullopt;
    }

    std::optional<LspJson> parseNumber() {
        const size_t start = pos_;
        bool neg = false;
        if (pos_ < s_.size() && s_[pos_] == '-') {
            neg = true;
            ++pos_;
        }
        if (pos_ >= s_.size() || !std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
            return std::nullopt;
        }
        uint64_t acc = 0;
        bool overflow = false;
        const uint64_t maxMag = neg ? 9223372036854775808ULL : 9223372036854775807ULL;
        if (s_[pos_] == '0') {
            ++pos_;
            if (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
                return std::nullopt;
            }
        } else {
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
                const uint64_t d = static_cast<uint64_t>(s_[pos_] - '0');
                if (!overflow) {
                    if (acc > (maxMag - d) / 10ULL) {
                        overflow = true;
                    } else {
                        acc = acc * 10ULL + d;
                    }
                }
                ++pos_;
            }
        }
        bool isFloat = false;
        if (pos_ < s_.size() && s_[pos_] == '.') {
            isFloat = true;
            ++pos_;
            if (pos_ >= s_.size() || !std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
                return std::nullopt;
            }
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        }
        if (pos_ < s_.size() && (s_[pos_] == 'e' || s_[pos_] == 'E')) {
            isFloat = true;
            ++pos_;
            if (pos_ < s_.size() && (s_[pos_] == '+' || s_[pos_] == '-')) ++pos_;
            if (pos_ >= s_.size() || !std::isdigit(static_cast<unsigned char>(s_[pos_]))) {
                return std::nullopt;
            }
            while (pos_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[pos_]))) ++pos_;
        }
        if (!isFloat && !overflow) {
            if (neg) {
                if (acc == 9223372036854775808ULL) {
                    return LspJson::makeInt(std::numeric_limits<int64_t>::min());
                }
                return LspJson::makeInt(-static_cast<int64_t>(acc));
            }
            return LspJson::makeInt(static_cast<int64_t>(acc));
        }
        std::string tmp(s_.substr(start, pos_ - start));
        char *endPtr = nullptr;
        const double dv = std::strtod(tmp.c_str(), &endPtr);
        return LspJson::makeDouble(dv);
    }

    std::optional<LspJson> parseValue(int depth) {
        if (depth > 128) return std::nullopt;
        skipWs();
        if (pos_ >= s_.size()) return std::nullopt;
        const char c = s_[pos_];
        if (c == '"') {
            auto str = parseString();
            if (!str) return std::nullopt;
            return LspJson::makeString(std::move(*str));
        }
        if (c == '{') {
            ++pos_;
            LspJson obj = LspJson::makeObject();
            skipWs();
            if (pos_ < s_.size() && s_[pos_] == '}') {
                ++pos_;
                return obj;
            }
            while (true) {
                skipWs();
                auto key = parseString();
                if (!key) return std::nullopt;
                skipWs();
                if (pos_ >= s_.size() || s_[pos_] != ':') return std::nullopt;
                ++pos_;
                auto val = parseValue(depth + 1);
                if (!val) return std::nullopt;
                obj.set(std::move(*key), std::move(*val));
                skipWs();
                if (pos_ >= s_.size()) return std::nullopt;
                if (s_[pos_] == '}') {
                    ++pos_;
                    return obj;
                }
                if (s_[pos_] != ',') return std::nullopt;
                ++pos_;
            }
        }
        if (c == '[') {
            ++pos_;
            LspJson arr = LspJson::makeArray();
            skipWs();
            if (pos_ < s_.size() && s_[pos_] == ']') {
                ++pos_;
                return arr;
            }
            while (true) {
                auto val = parseValue(depth + 1);
                if (!val) return std::nullopt;
                arr.push(std::move(*val));
                skipWs();
                if (pos_ >= s_.size()) return std::nullopt;
                if (s_[pos_] == ']') {
                    ++pos_;
                    return arr;
                }
                if (s_[pos_] != ',') return std::nullopt;
                ++pos_;
            }
        }
        if (c == 't' && s_.substr(pos_, 4) == "true") {
            pos_ += 4;
            return LspJson::makeBool(true);
        }
        if (c == 'f' && s_.substr(pos_, 5) == "false") {
            pos_ += 5;
            return LspJson::makeBool(false);
        }
        if (c == 'n' && s_.substr(pos_, 4) == "null") {
            pos_ += 4;
            return LspJson::makeNull();
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            return parseNumber();
        }
        return std::nullopt;
    }

    std::string_view s_;
    size_t pos_ = 0;
};

} // namespace

std::string LspJson::stringify() const {
    std::string out;
    out.reserve(128);
    stringifyRec(*this, out);
    return out;
}

std::optional<LspJson> LspJson::parse(std::string_view text) {
    JsonReader reader(text);
    return reader.parseRoot();
}

// ============================================================================
// URI, UTF-16 position & embedded kit extraction utilities
// ============================================================================

namespace {

int hexDigitVal(char c) noexcept {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

bool isIdentChar(char c) noexcept {
    const unsigned char u = static_cast<unsigned char>(c);
    return std::isalnum(u) != 0 || c == '_';
}

// Convert UTF-8 byte offset within a line to UTF-16 code unit column (0-based).
uint32_t utf8ByteColToUtf16(std::string_view lineText, uint32_t byteCol0) noexcept {
    uint32_t utf16 = 0;
    const size_t limit = std::min<size_t>(byteCol0, lineText.size());
    size_t i = 0;
    while (i < limit) {
        const unsigned char b = static_cast<unsigned char>(lineText[i]);
        if (b < 0x80) {
            ++i;
            ++utf16;
        } else if ((b & 0xE0) == 0xC0) {
            i += 2;
            ++utf16;
        } else if ((b & 0xF0) == 0xE0) {
            i += 3;
            ++utf16;
        } else if ((b & 0xF8) == 0xF0) {
            i += 4;
            utf16 += 2; // surrogate pair in UTF-16
        } else {
            ++i;
            ++utf16;
        }
    }
    return utf16;
}

// Convert 0-based (line, utf16Character) to byte offset inside `sf`.
uint32_t lspPosToByteOffset(const SourceFile &sf, uint32_t line0, uint32_t charUtf16) noexcept {
    if (sf.lineStarts.empty()) return 0;
    if (line0 >= sf.lineStarts.size()) {
        return static_cast<uint32_t>(sf.content.size());
    }
    const size_t lineStart = sf.lineStarts[line0];
    size_t lineEnd = (line0 + 1 < sf.lineStarts.size()) ? sf.lineStarts[line0 + 1] : sf.content.size();
    while (lineEnd > lineStart &&
           (sf.content[lineEnd - 1] == '\n' || sf.content[lineEnd - 1] == '\r')) {
        --lineEnd;
    }
    size_t i = lineStart;
    uint32_t u16 = 0;
    while (i < lineEnd && u16 < charUtf16) {
        const unsigned char b = static_cast<unsigned char>(sf.content[i]);
        if (b < 0x80) {
            ++i;
            ++u16;
        } else if ((b & 0xE0) == 0xC0) {
            i += 2;
            ++u16;
        } else if ((b & 0xF0) == 0xE0) {
            i += 3;
            ++u16;
        } else if ((b & 0xF8) == 0xF0) {
            i += 4;
            u16 += 2;
        } else {
            ++i;
            ++u16;
        }
    }
    return static_cast<uint32_t>(std::min(i, sf.content.size()));
}

LspJson makePositionJson(uint32_t line0, uint32_t char0) {
    LspJson pos = LspJson::makeObject();
    pos.set("line", LspJson::makeInt(static_cast<int64_t>(line0)));
    pos.set("character", LspJson::makeInt(static_cast<int64_t>(char0)));
    return pos;
}

LspJson spanToLspRange(const SourceManager &sources, Span span) {
    const SourceFile *sf = sources.getFile(span.fileId);
    if (!sf) {
        LspJson r = LspJson::makeObject();
        r.set("start", makePositionJson(0, 0));
        r.set("end", makePositionJson(0, 0));
        return r;
    }
    const LineCol startLC = sources.getLineCol(span.fileId, span.begin);
    const uint32_t endOff = span.end >= span.begin ? span.end : span.begin;
    const LineCol endLC = sources.getLineCol(span.fileId, endOff);
    const std::string_view startLine = sources.getLineText(span.fileId, startLC.line);
    const std::string_view endLine = sources.getLineText(span.fileId, endLC.line);
    const uint32_t sChar =
        utf8ByteColToUtf16(startLine, startLC.column > 0 ? startLC.column - 1 : 0);
    const uint32_t eChar = utf8ByteColToUtf16(endLine, endLC.column > 0 ? endLC.column - 1 : 0);
    LspJson r = LspJson::makeObject();
    r.set("start", makePositionJson(startLC.line > 0 ? startLC.line - 1 : 0, sChar));
    r.set("end", makePositionJson(endLC.line > 0 ? endLC.line - 1 : 0, eChar));
    return r;
}

// Extract an embedded `<kit/foo.stag>` into a persistent read-only cache path so VS Code
// Go-to-Definition can open Standard Kit modules directly.
std::string resolveMaterializedPath(const std::string &displayPath) {
    if (displayPath.size() > 2 && displayPath.front() == '<' && displayPath.back() == '>') {
        const std::string inner = displayPath.substr(1, displayPath.size() - 2);
        if (auto content = lookupEmbeddedKitFile(inner)) {
            namespace fs = std::filesystem;
            std::error_code ec;
            const fs::path cacheRoot =
                fs::temp_directory_path(ec) / ("stag-lsp-kit-" + std::string(STAG_VERSION_STRING));
            const fs::path outPath = cacheRoot / inner;
            fs::create_directories(outPath.parent_path(), ec);
            bool needWrite = true;
            if (fs::exists(outPath, ec)) {
                const auto existingSize = fs::file_size(outPath, ec);
                if (!ec && existingSize == content->size()) {
                    needWrite = false;
                }
            }
            if (needWrite) {
                std::ofstream ofs(outPath, std::ios::binary);
                if (ofs) {
                    ofs.write(content->data(), static_cast<std::streamsize>(content->size()));
                }
            }
            return outPath.string();
        }
    }
    return displayPath;
}

LspJson spanToLocationJson(const SourceManager &sources, Span span) {
    const SourceFile *sf = sources.getFile(span.fileId);
    const std::string path = sf ? resolveMaterializedPath(sf->path) : "";
    LspJson loc = LspJson::makeObject();
    loc.set("uri", LspJson::makeString(LspServer::pathToUri(path)));
    loc.set("range", spanToLspRange(sources, span));
    return loc;
}

std::string formatAstFnSig(const ast::FnDecl &fn, std::string_view ownerType = "") {
    std::string sig;
    if (fn.isPub) sig += "pub ";
    if (fn.isConst) sig += "const ";
    if (fn.isExtern) sig += "extern ";
    sig += "func ";
    if (!ownerType.empty()) {
        sig += std::string(ownerType) + ".";
    }
    sig += fn.name;
    if (!fn.typeParams.empty()) {
        sig += "[";
        for (size_t i = 0; i < fn.typeParams.size(); ++i) {
            if (i > 0) sig += ", ";
            sig += fn.typeParams[i].name;
            if (!fn.typeParams[i].bounds.empty()) {
                sig += ": ";
                for (size_t b = 0; b < fn.typeParams[i].bounds.size(); ++b) {
                    if (b > 0) sig += " + ";
                    if (fn.typeParams[i].bounds[b].moduleAlias.has_value()) {
                        sig += *fn.typeParams[i].bounds[b].moduleAlias + ".";
                    }
                    sig += fn.typeParams[i].bounds[b].name;
                }
            }
        }
        sig += "]";
    }
    sig += "(";
    bool needComma = false;
    switch (fn.selfKind) {
    case ast::SelfKind::None: break;
    case ast::SelfKind::Value: sig += "self"; needComma = true; break;
    case ast::SelfKind::MutValue: sig += "mut self"; needComma = true; break;
    case ast::SelfKind::Ref: sig += "in self"; needComma = true; break;
    case ast::SelfKind::MutRef: sig += "mut self"; needComma = true; break;
    }
    for (const auto &p : fn.params) {
        if (needComma) sig += ", ";
        needComma = true;
        if (p.isMutable) sig += "var ";
        sig += p.name;
        if (p.type) {
            sig += ": " + ast::formatTypeExpr(*p.type);
        }
    }
    if (fn.isVariadic) {
        if (needComma) sig += ", ";
        sig += "...";
    }
    sig += ")";
    if (fn.returnType) {
        sig += " -> " + ast::formatTypeExpr(*fn.returnType);
    }
    return sig;
}

std::string formatHirFnSig(const hir::Function &fn, const TypeRegistry &types) {
    std::string sig;
    if (fn.isConst) sig += "const ";
    if (fn.isExtern) sig += "extern ";
    sig += "func " + fn.name + "(";
    std::vector<const hir::LocalDecl *> params;
    for (const auto &loc : fn.locals) {
        if (loc.isParam) params.push_back(&loc);
    }
    std::sort(params.begin(), params.end(),
              [](const hir::LocalDecl *a, const hir::LocalDecl *b) {
                  return a->paramIndex < b->paramIndex;
              });
    if (!params.empty()) {
        for (size_t i = 0; i < params.size(); ++i) {
            if (i > 0) sig += ", ";
            sig += params[i]->name + ": " + types.format(params[i]->type);
        }
    } else {
        for (size_t i = 0; i < fn.paramTypes.size(); ++i) {
            if (i > 0) sig += ", ";
            sig += types.format(fn.paramTypes[i]);
        }
    }
    if (fn.isVariadic) {
        if (!params.empty() || !fn.paramTypes.empty()) sig += ", ";
        sig += "...";
    }
    sig += ")";
    if (fn.returnType != TypeRegistry::kUnit) {
        sig += " -> " + types.format(fn.returnType);
    }
    return sig;
}

std::string formatRecordDoc(const ast::RecordDecl &rec) {
    std::string out;
    if (rec.isPub) out += "pub ";
    if (rec.isExtern) out += "extern ";
    if (rec.isPacked) out += "packed ";
    out += rec.isUnion ? "union " : "record ";
    out += rec.name;
    if (!rec.typeParams.empty()) {
        out += "[";
        for (size_t i = 0; i < rec.typeParams.size(); ++i) {
            if (i > 0) out += ", ";
            out += rec.typeParams[i].name;
        }
        out += "]";
    }
    if (!rec.fields.empty()) {
        out += ":\n";
        for (const auto &f : rec.fields) {
            out += "    " + f.name + ": " + (f.type ? ast::formatTypeExpr(*f.type) : "?") + "\n";
        }
    }
    return out;
}

std::string formatChoiceDoc(const ast::ChoiceDecl &ch) {
    std::string out;
    if (ch.isPub) out += "pub ";
    out += "choice " + ch.name;
    if (!ch.typeParams.empty()) {
        out += "[";
        for (size_t i = 0; i < ch.typeParams.size(); ++i) {
            if (i > 0) out += ", ";
            out += ch.typeParams[i].name;
        }
        out += "]";
    }
    if (!ch.variants.empty()) {
        out += ":\n";
        for (const auto &v : ch.variants) {
            out += "    " + v.name;
            if (v.kind == VariantKind::Tuple && v.tuplePayloadType) {
                out += "(" + ast::formatTypeExpr(*v.tuplePayloadType) + ")";
            } else if (v.kind == VariantKind::Record) {
                out += " { ";
                for (size_t i = 0; i < v.fields.size(); ++i) {
                    if (i > 0) out += ", ";
                    out += v.fields[i].name + ": " +
                           (v.fields[i].type ? ast::formatTypeExpr(*v.fields[i].type) : "?");
                }
                out += " }";
            }
            out += "\n";
        }
    }
    return out;
}

std::string formatTraitDoc(const ast::TraitDecl &tr) {
    std::string out;
    if (tr.isPub) out += "pub ";
    out += "trait " + tr.name;
    if (!tr.methods.empty() || !tr.assocTypes.empty()) {
        out += ":\n";
        for (const auto &a : tr.assocTypes) {
            out += "    type " + a.name + "\n";
        }
        for (const auto &m : tr.methods) {
            out += "    " + formatAstFnSig(m) + "\n";
        }
    }
    return out;
}

std::string baseTypeNameOf(std::string_view typeStr) {
    // Strip leading pointer/slice/mut qualifiers and trailing `[...]` type args.
    size_t start = 0;
    while (start < typeStr.size()) {
        if (typeStr[start] == '*' || typeStr[start] == ' ') {
            ++start;
        } else if (typeStr.substr(start, 4) == "mut ") {
            start += 4;
        } else if (typeStr.substr(start, 2) == "[]") {
            return "[]";
        } else {
            break;
        }
    }
    size_t end = start;
    while (end < typeStr.size() && typeStr[end] != '[' && typeStr[end] != ' ') {
        ++end;
    }
    std::string name(typeStr.substr(start, end - start));
    // Strip module prefix if present (e.g. `kit.text.Text` -> `Text`).
    const size_t dot = name.rfind('.');
    if (dot != std::string::npos) {
        name = name.substr(dot + 1);
    }
    const size_t colon = name.rfind("::");
    if (colon != std::string::npos) {
        name = name.substr(colon + 2);
    }
    return name;
}

// LSP CompletionItemKind constants
constexpr int64_t kCompMethod = 2;
constexpr int64_t kCompFunction = 3;
constexpr int64_t kCompField = 5;
constexpr int64_t kCompVariable = 6;
constexpr int64_t kCompInterface = 8;
constexpr int64_t kCompModule = 9;
constexpr int64_t kCompEnum = 13;
constexpr int64_t kCompKeyword = 14;
constexpr int64_t kCompEnumMember = 20;
constexpr int64_t kCompConstant = 21;
constexpr int64_t kCompStruct = 22;

// LSP SymbolKind constants
constexpr int64_t kSymMethod = 6;
constexpr int64_t kSymField = 8;
constexpr int64_t kSymEnum = 10;
constexpr int64_t kSymInterface = 11;
constexpr int64_t kSymFunction = 12;
constexpr int64_t kSymVariable = 13;
constexpr int64_t kSymConstant = 14;
constexpr int64_t kSymEnumMember = 22;
constexpr int64_t kSymStruct = 23;

LspJson makeCompletionItem(std::string label, int64_t kind, std::string detail = "",
                           std::string doc = "") {
    LspJson item = LspJson::makeObject();
    item.set("label", LspJson::makeString(std::move(label)));
    item.set("kind", LspJson::makeInt(kind));
    if (!detail.empty()) {
        item.set("detail", LspJson::makeString(std::move(detail)));
    }
    if (!doc.empty()) {
        LspJson md = LspJson::makeObject();
        md.set("kind", LspJson::makeString("markdown"));
        md.set("value", LspJson::makeString("```stag\n" + doc + "\n```"));
        item.set("documentation", std::move(md));
    }
    return item;
}

bool spanContains(Span s, FileId fid, uint32_t offset) noexcept {
    if (!s.isValid() || s.fileId != fid) return false;
    return offset >= s.begin && offset <= s.end;
}

struct HirHit {
    uint32_t spanLen = std::numeric_limits<uint32_t>::max();
    std::string hoverMarkdown;
    Span defSpan;
    TypeId resolvedType = TypeRegistry::kError;
    bool found = false;
};

void recordHit(HirHit &best, Span span, std::string hover, Span defSpan, TypeId ty) {
    const uint32_t len = span.length();
    if (!best.found || len <= best.spanLen) {
        best.found = true;
        best.spanLen = len;
        best.hoverMarkdown = std::move(hover);
        best.defSpan = defSpan;
        best.resolvedType = ty;
    }
}

void walkHirExprForHit(const hir::Expr &expr, const hir::Function &fn, const hir::Program &prog,
                       FileId fid, uint32_t offset, HirHit &best) {
    if (spanContains(expr.span, fid, offset)) {
        const TypeRegistry &tr = prog.types;
        std::visit(
            [&](const auto &node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, hir::LocalRef>) {
                    if (node.local < fn.locals.size()) {
                        const auto &loc = fn.locals[node.local];
                        const std::string kind =
                            loc.isParam ? "param" : (loc.isMutable ? "var" : "local");
                        const std::string hover =
                            "(" + kind + ") " + loc.name + ": " + tr.format(loc.type);
                        recordHit(best, expr.span, hover, loc.span, loc.type);
                    }
                } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                    if (node.global < prog.externGlobals.size()) {
                        const auto &g = prog.externGlobals[node.global];
                        std::string hover = g.isExtern ? "extern static " : "static ";
                        if (g.isMutable) hover += "var ";
                        hover += g.name + ": " + tr.format(g.type);
                        recordHit(best, expr.span, hover, g.span, g.type);
                    }
                } else if constexpr (std::is_same_v<T, hir::FnRef>) {
                    if (node.fn < prog.functions.size()) {
                        const auto &cf = prog.functions[node.fn];
                        recordHit(best, expr.span, formatHirFnSig(cf, tr), cf.span, expr.type);
                    }
                } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                    if (node.callee < prog.functions.size()) {
                        const auto &cf = prog.functions[node.callee];
                        recordHit(best, expr.span, formatHirFnSig(cf, tr), cf.span, expr.type);
                    }
                    for (const auto &a : node.args) {
                        if (a) walkHirExprForHit(*a, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                    if (node.callee) walkHirExprForHit(*node.callee, fn, prog, fid, offset, best);
                    for (const auto &a : node.args) {
                        if (a) walkHirExprForHit(*a, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                    if (node.recordId < tr.records().size()) {
                        const auto &rd = tr.getRecord(node.recordId);
                        if (node.fieldIndex < rd.fields.size()) {
                            const auto &fld = rd.fields[node.fieldIndex];
                            const std::string hover = "(field) " + rd.name + "." + fld.name + ": " +
                                                      tr.format(fld.type);
                            recordHit(best, expr.span, hover, fld.span, fld.type);
                        }
                    }
                    if (node.base) walkHirExprForHit(*node.base, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                    if (expr.type != TypeRegistry::kError) {
                        const std::string hover =
                            "(tuple field ." + std::to_string(node.index) + ") " +
                            tr.format(expr.type);
                        recordHit(best, expr.span, hover, Span{}, expr.type);
                    }
                    if (node.base) walkHirExprForHit(*node.base, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                    if (node.recordId < tr.records().size()) {
                        const auto &rd = tr.getRecord(node.recordId);
                        recordHit(best, expr.span, "record " + rd.name, rd.span, expr.type);
                    }
                    for (const auto &[_, fv] : node.fieldInits) {
                        if (fv) walkHirExprForHit(*fv, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                    if (node.choiceId < tr.choices().size()) {
                        const auto &cd = tr.getChoice(node.choiceId);
                        Span dSpan = cd.span;
                        std::string hover = "choice " + cd.name;
                        if (node.variantIndex < cd.variants.size()) {
                            const auto &v = cd.variants[node.variantIndex];
                            hover += "." + v.name;
                            if (v.span.isValid()) dSpan = v.span;
                        }
                        recordHit(best, expr.span, hover, dSpan, expr.type);
                    }
                    if (node.tuplePayload) {
                        walkHirExprForHit(*node.tuplePayload, fn, prog, fid, offset, best);
                    }
                    for (const auto &[_, fv] : node.fieldInits) {
                        if (fv) walkHirExprForHit(*fv, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    for (const auto &st : node.stmts) {
                        if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                            if (b->local < fn.locals.size()) {
                                const auto &loc = fn.locals[b->local];
                                if (spanContains(loc.span, fid, offset)) {
                                    const std::string kind = loc.isMutable ? "var" : "local";
                                    recordHit(best, loc.span,
                                              "(" + kind + ") " + loc.name + ": " +
                                                  tr.format(loc.type),
                                              loc.span, loc.type);
                                }
                            }
                            if (b->init) walkHirExprForHit(*b->init, fn, prog, fid, offset, best);
                        } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                            if (es->expr) walkHirExprForHit(*es->expr, fn, prog, fid, offset, best);
                        } else if (const auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                            if (ds->action) walkHirExprForHit(*ds->action, fn, prog, fid, offset, best);
                        }
                    }
                    if (node.tail) walkHirExprForHit(*node.tail, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    if (node.condition) walkHirExprForHit(*node.condition, fn, prog, fid, offset, best);
                    if (node.thenBranch) walkHirExprForHit(*node.thenBranch, fn, prog, fid, offset, best);
                    if (node.elseBranch) walkHirExprForHit(*node.elseBranch, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                    for (const auto &arm : node.arms) {
                        if (arm.condition) {
                            walkHirExprForHit(*arm.condition, fn, prog, fid, offset, best);
                        }
                        if (arm.body) walkHirExprForHit(*arm.body, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                    if (node.subject) walkHirExprForHit(*node.subject, fn, prog, fid, offset, best);
                    for (const auto &arm : node.arms) {
                        if (arm.tupleBindLocal.has_value() && *arm.tupleBindLocal < fn.locals.size()) {
                            const auto &loc = fn.locals[*arm.tupleBindLocal];
                            if (spanContains(loc.span, fid, offset)) {
                                recordHit(best, loc.span,
                                          "(pattern) " + loc.name + ": " + tr.format(loc.type),
                                          loc.span, loc.type);
                            }
                        }
                        for (const auto &[_, lid] : arm.recordFieldBinds) {
                            if (lid < fn.locals.size()) {
                                const auto &loc = fn.locals[lid];
                                if (spanContains(loc.span, fid, offset)) {
                                    recordHit(best, loc.span,
                                              "(pattern) " + loc.name + ": " + tr.format(loc.type),
                                              loc.span, loc.type);
                                }
                            }
                        }
                        if (arm.body) walkHirExprForHit(*arm.body, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                    if (node.condition) walkHirExprForHit(*node.condition, fn, prog, fid, offset, best);
                    if (node.body) walkHirExprForHit(*node.body, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                    if (node.handleLocal < fn.locals.size()) {
                        const auto &loc = fn.locals[node.handleLocal];
                        if (spanContains(loc.span, fid, offset)) {
                            recordHit(best, loc.span, "(zone) " + loc.name + ": zone", loc.span,
                                      loc.type);
                        }
                    }
                    if (node.body) walkHirExprForHit(*node.body, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                    if (expr.type != TypeRegistry::kError) {
                        recordHit(best, expr.span, tr.format(expr.type), Span{}, expr.type);
                    }
                    if (node.arg0) walkHirExprForHit(*node.arg0, fn, prog, fid, offset, best);
                    if (node.arg1) walkHirExprForHit(*node.arg1, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr> ||
                                     std::is_same_v<T, hir::AddrOfExpr> ||
                                     std::is_same_v<T, hir::DerefExpr>) {
                    if (node.operand) walkHirExprForHit(*node.operand, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    if (node.lhs) walkHirExprForHit(*node.lhs, fn, prog, fid, offset, best);
                    if (node.rhs) walkHirExprForHit(*node.rhs, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                    if (node.target) walkHirExprForHit(*node.target, fn, prog, fid, offset, best);
                    if (node.value) walkHirExprForHit(*node.value, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    if (expr.type != TypeRegistry::kError) {
                        recordHit(best, expr.span, tr.format(expr.type), Span{}, expr.type);
                    }
                    if (node.expr) walkHirExprForHit(*node.expr, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    if (node.base) walkHirExprForHit(*node.base, fn, prog, fid, offset, best);
                    if (node.index) walkHirExprForHit(*node.index, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                    if (node.base) walkHirExprForHit(*node.base, fn, prog, fid, offset, best);
                    if (node.start) walkHirExprForHit(*node.start, fn, prog, fid, offset, best);
                    if (node.end) walkHirExprForHit(*node.end, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                    if (expr.type != TypeRegistry::kError) {
                        recordHit(best, expr.span, tr.format(expr.type), Span{}, expr.type);
                    }
                    if (node.base) walkHirExprForHit(*node.base, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr> ||
                                     std::is_same_v<T, hir::TupleLitExpr>) {
                    for (const auto &el : node.elements) {
                        if (el) walkHirExprForHit(*el, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                    if (node.value) walkHirExprForHit(*node.value, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::ReturnExpr> ||
                                     std::is_same_v<T, hir::BreakExpr>) {
                    if (node.value) walkHirExprForHit(*node.value, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                    if (node.base) walkHirExprForHit(*node.base, fn, prog, fid, offset, best);
                    if (node.offset) walkHirExprForHit(*node.offset, fn, prog, fid, offset, best);
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    for (const auto &a : node.args) {
                        if (a) walkHirExprForHit(*a, fn, prog, fid, offset, best);
                    }
                } else if constexpr (std::is_same_v<T, hir::IntConst> ||
                                     std::is_same_v<T, hir::FloatConst> ||
                                     std::is_same_v<T, hir::BoolConst> ||
                                     std::is_same_v<T, hir::StrConst> ||
                                     std::is_same_v<T, hir::NullConst>) {
                    if (expr.type != TypeRegistry::kError) {
                        recordHit(best, expr.span, tr.format(expr.type), Span{}, expr.type);
                    }
                }
            },
            expr.node);
        return;
    }

    // Even if outer span wasn't exact (e.g. desugared `for` loop), descend into children.
    std::visit(
        [&](const auto &node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (const auto &st : node.stmts) {
                    if (const auto *b = std::get_if<hir::BindingStmt>(&st.node)) {
                        if (b->init) walkHirExprForHit(*b->init, fn, prog, fid, offset, best);
                    } else if (const auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        if (es->expr) walkHirExprForHit(*es->expr, fn, prog, fid, offset, best);
                    } else if (const auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                        if (ds->action) walkHirExprForHit(*ds->action, fn, prog, fid, offset, best);
                    }
                }
                if (node.tail) walkHirExprForHit(*node.tail, fn, prog, fid, offset, best);
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                if (node.condition) walkHirExprForHit(*node.condition, fn, prog, fid, offset, best);
                if (node.body) walkHirExprForHit(*node.body, fn, prog, fid, offset, best);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                if (node.condition) walkHirExprForHit(*node.condition, fn, prog, fid, offset, best);
                if (node.thenBranch) walkHirExprForHit(*node.thenBranch, fn, prog, fid, offset, best);
                if (node.elseBranch) walkHirExprForHit(*node.elseBranch, fn, prog, fid, offset, best);
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                if (node.subject) walkHirExprForHit(*node.subject, fn, prog, fid, offset, best);
                for (const auto &arm : node.arms) {
                    if (arm.body) walkHirExprForHit(*arm.body, fn, prog, fid, offset, best);
                }
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                if (node.body) walkHirExprForHit(*node.body, fn, prog, fid, offset, best);
            }
        },
        expr.node);
}

std::string primitiveHoverDoc(std::string_view word) {
    if (word == "i8") return "i8 — 8-bit signed integer (-128..127)";
    if (word == "i16") return "i16 — 16-bit signed integer";
    if (word == "i32") return "i32 — 32-bit signed integer";
    if (word == "i64") return "i64 — 64-bit signed integer (default integer type)";
    if (word == "u8") return "u8 — 8-bit unsigned integer (0..255)";
    if (word == "u16") return "u16 — 16-bit unsigned integer";
    if (word == "u32") return "u32 — 32-bit unsigned integer";
    if (word == "u64") return "u64 — 64-bit unsigned integer";
    if (word == "f32") return "f32 — 32-bit IEEE-754 floating point";
    if (word == "f64") return "f64 — 64-bit IEEE-754 floating point (default float type)";
    if (word == "bool") return "bool — boolean value (true or false)";
    if (word == "str") return "str — borrowed UTF-8 string slice ({ ptr: *u8, len: i64 })";
    if (word == "unit") return "unit — empty zero-sized type ()";
    if (word == "never") return "never — diverging bottom type (never returns)";
    if (word == "zone") return "zone — lexical bump-allocated memory region (SZSM)";
    if (word == "ptr_offset") return "intrinsic func ptr_offset[T](ptr: *T, offset: i64) -> *T";
    if (word == "ptr_read") return "intrinsic func ptr_read[T](ptr: *T) -> T";
    if (word == "ptr_write") return "intrinsic func ptr_write[T](ptr: *mut T, value: T)";
    if (word == "mem_copy") return "intrinsic func mem_copy[T](dst: *mut T, src: *T, count: i64)";
    if (word == "mem_move") return "intrinsic func mem_move[T](dst: *mut T, src: *T, count: i64)";
    if (word == "mem_set") return "intrinsic func mem_set(dst: *mut u8, val: u8, count: i64)";
    if (word == "str_from_raw") return "intrinsic func str_from_raw(ptr: *u8, len: i64) -> str";
    if (word == "slice_from_raw") return "intrinsic func slice_from_raw[T](ptr: *T, len: i64) -> []T";
    if (word == "drop_in_place") return "intrinsic func drop_in_place[T](ptr: *mut T)";
    if (word == "forget") return "intrinsic func forget[T](value: T)";
    if (word == "trap") return "intrinsic func trap() -> never";
    if (word == "vec") return "vec[N]T — explicit SIMD vector (N in {2,4,8,16,32,64}; requires --unsafe)";
    if (word == "dispatch") return "dispatch idx in [@arm0, ...] { ... } — scoped computed-goto jump table (--unsafe)";
    if (word == "jump") return "jump idx — computed-goto transfer to arm index inside enclosing dispatch (--unsafe)";
    if (word == "jump_addr") return "jump_addr(ptr: *u8) — direct-threaded computed-goto transfer to blockaddress (--unsafe)";
    if (word == "dispatch_addr") return "dispatch_addr(@arm) -> *u8 — obtain blockaddress of a dispatch arm (--unsafe)";
    if (word == "packed") return "extern packed record — C-ABI record layout with 1-byte alignment and no interior padding";
    if (word == "forall") return "forall(i in lo..hi, pred) — universally quantified contract predicate verified by Z3";
    if (word == "old") return "old(expr) — pre-state value of an expression inside @ensures contracts";
    if (word == "result") return "result — return value binding inside @ensures postcondition contracts";
    if (word == "ptr_read_unaligned") return "intrinsic func ptr_read_unaligned[T](ptr: *T) -> T  // 1-byte aligned load";
    if (word == "ptr_write_unaligned") return "intrinsic func ptr_write_unaligned[T](ptr: *mut T, val: T)  // 1-byte aligned store";
    if (word == "ptr_read_volatile") return "intrinsic func ptr_read_volatile[T](ptr: *T) -> T  // volatile MMIO load";
    if (word == "ptr_write_volatile") return "intrinsic func ptr_write_volatile[T](ptr: *mut T, val: T)  // volatile MMIO store";
    if (word == "ptr_read_nontemporal") return "intrinsic func ptr_read_nontemporal[T](ptr: *T) -> T  // streaming cache-bypass load";
    if (word == "ptr_write_nontemporal") return "intrinsic func ptr_write_nontemporal[T](ptr: *mut T, val: T)  // streaming cache-bypass store";
    if (word == "mem_zero_secure") return "intrinsic func mem_zero_secure(dst: *mut u8, count: i64)  // non-elidable secure wipe";
    if (word == "prefetch_read") return "intrinsic func prefetch_read[T](ptr: *T, locality: const i64)  // locality 0..3";
    if (word == "prefetch_write") return "intrinsic func prefetch_write[T](ptr: *mut T, locality: const i64)  // locality 0..3";
    if (word == "assume") return "intrinsic func assume(cond: bool)  // optimizer invariant assertion";
    if (word == "assume_aligned") return "intrinsic func assume_aligned[P](ptr: P, align: const i64) -> P";
    if (word == "assume_range") return "intrinsic func assume_range[T](val: T, lo: const T, hi: const T)";
    if (word == "unreachable_unchecked") return "intrinsic func unreachable_unchecked() -> never";
    if (word == "likely") return "intrinsic func likely(cond: bool) -> bool  // llvm.expect true";
    if (word == "unlikely") return "intrinsic func unlikely(cond: bool) -> bool  // llvm.expect false";
    if (word == "cpu_pause") return "intrinsic func cpu_pause()  // x86 pause / arm64 yield";
    if (word == "compiler_fence") return "intrinsic func compiler_fence()  // compiler memory barrier";
    if (word == "memory_fence") return "intrinsic func memory_fence()  // seq_cst hardware fence";
    if (word == "black_box") return "intrinsic func black_box[T](val: T) -> T  // opaque optimization barrier";
    if (word == "select_branchless") return "intrinsic func select_branchless[T](cond: bool, a: T, b: T) -> T  // !unpredictable select";
    if (word == "ct_select") return "intrinsic func ct_select[T](cond: bool, a: T, b: T) -> T  // constant-time masked select";
    if (word == "bit_clz") return "intrinsic func bit_clz[T](x: T) -> T  // count leading zeros";
    if (word == "bit_ctz") return "intrinsic func bit_ctz[T](x: T) -> T  // count trailing zeros";
    if (word == "bit_popcnt") return "intrinsic func bit_popcnt[T](x: T) -> T  // population count";
    if (word == "bit_bswap") return "intrinsic func bit_bswap[T](x: T) -> T  // byte swap (>= 16-bit)";
    if (word == "bit_reverse") return "intrinsic func bit_reverse[T](x: T) -> T  // bit reversal";
    if (word == "bit_rotl") return "intrinsic func bit_rotl[T](x: T, amt: T) -> T  // rotate left";
    if (word == "bit_rotr") return "intrinsic func bit_rotr[T](x: T, amt: T) -> T  // rotate right";
    if (word == "bit_pdep") return "intrinsic func bit_pdep[T](src: T, mask: T) -> T  // parallel bit deposit";
    if (word == "bit_pext") return "intrinsic func bit_pext[T](src: T, mask: T) -> T  // parallel bit extract";
    if (word == "bit_cast") return "intrinsic func bit_cast[Dst](val: Src) -> Dst  // exact-size non-Drop reinterpret";
    if (word == "simd_splat") return "intrinsic func simd_splat[vec[N]T](scalar: T) -> vec[N]T";
    if (word == "simd_from_array") return "intrinsic func simd_from_array(arr: [N]T) -> vec[N]T";
    if (word == "simd_to_array") return "intrinsic func simd_to_array(v: vec[N]T) -> [N]T";
    if (word == "simd_load") return "intrinsic func simd_load[vec[N]T](ptr: *T) -> vec[N]T";
    if (word == "simd_load_unaligned") return "intrinsic func simd_load_unaligned[vec[N]T](ptr: *T) -> vec[N]T";
    if (word == "simd_store") return "intrinsic func simd_store(ptr: *mut T, v: vec[N]T)";
    if (word == "simd_store_unaligned") return "intrinsic func simd_store_unaligned(ptr: *mut T, v: vec[N]T)";
    if (word == "simd_store_nontemporal") return "intrinsic func simd_store_nontemporal(ptr: *mut T, v: vec[N]T)";
    if (word == "simd_gather") return "intrinsic func simd_gather(base: *T, idx: vec[N]I, mask: vec[N]bool, passthru: vec[N]T) -> vec[N]T";
    if (word == "simd_scatter") return "intrinsic func simd_scatter(base: *mut T, idx: vec[N]I, mask: vec[N]bool, vals: vec[N]T)";
    if (word == "simd_eq") return "intrinsic func simd_eq(a: vec[N]T, b: vec[N]T) -> vec[N]bool";
    if (word == "simd_ne") return "intrinsic func simd_ne(a: vec[N]T, b: vec[N]T) -> vec[N]bool";
    if (word == "simd_lt") return "intrinsic func simd_lt(a: vec[N]T, b: vec[N]T) -> vec[N]bool";
    if (word == "simd_le") return "intrinsic func simd_le(a: vec[N]T, b: vec[N]T) -> vec[N]bool";
    if (word == "simd_gt") return "intrinsic func simd_gt(a: vec[N]T, b: vec[N]T) -> vec[N]bool";
    if (word == "simd_ge") return "intrinsic func simd_ge(a: vec[N]T, b: vec[N]T) -> vec[N]bool";
    if (word == "simd_select") return "intrinsic func simd_select(mask: vec[N]bool, a: vec[N]T, b: vec[N]T) -> vec[N]T";
    if (word == "simd_bitmask") return "intrinsic func simd_bitmask(mask: vec[N]bool) -> u64";
    if (word == "simd_any") return "intrinsic func simd_any(mask: vec[N]bool) -> bool";
    if (word == "simd_all") return "intrinsic func simd_all(mask: vec[N]bool) -> bool";
    if (word == "simd_shuffle") return "intrinsic func simd_shuffle(a: vec[N]T, b: vec[N]T, mask: [M]const i64) -> vec[M]T";
    if (word == "simd_bitcast") return "intrinsic func simd_bitcast[vec[M]U](v: vec[N]T) -> vec[M]U";
    if (word == "simd_fma") return "intrinsic func simd_fma(a: vec[N]F, b: vec[N]F, c: vec[N]F) -> vec[N]F";
    if (word == "simd_sqrt") return "intrinsic func simd_sqrt(v: vec[N]F) -> vec[N]F";
    if (word == "simd_abs") return "intrinsic func simd_abs(v: vec[N]T) -> vec[N]T";
    if (word == "simd_min") return "intrinsic func simd_min(a: vec[N]T, b: vec[N]T) -> vec[N]T";
    if (word == "simd_max") return "intrinsic func simd_max(a: vec[N]T, b: vec[N]T) -> vec[N]T";
    if (word == "simd_floor") return "intrinsic func simd_floor(v: vec[N]F) -> vec[N]F";
    if (word == "simd_ceil") return "intrinsic func simd_ceil(v: vec[N]F) -> vec[N]F";
    if (word == "simd_add_sat") return "intrinsic func simd_add_sat(a: vec[N]I, b: vec[N]I) -> vec[N]I";
    if (word == "simd_sub_sat") return "intrinsic func simd_sub_sat(a: vec[N]I, b: vec[N]I) -> vec[N]I";
    if (word == "simd_reduce_add") return "intrinsic func simd_reduce_add(v: vec[N]T) -> T";
    if (word == "simd_reduce_mul") return "intrinsic func simd_reduce_mul(v: vec[N]T) -> T";
    if (word == "simd_reduce_min") return "intrinsic func simd_reduce_min(v: vec[N]T) -> T";
    if (word == "simd_reduce_max") return "intrinsic func simd_reduce_max(v: vec[N]T) -> T";
    if (word == "simd_reduce_and") return "intrinsic func simd_reduce_and(v: vec[N]I) -> I";
    if (word == "simd_reduce_or") return "intrinsic func simd_reduce_or(v: vec[N]I) -> I";
    if (word == "simd_reduce_xor") return "intrinsic func simd_reduce_xor(v: vec[N]I) -> I";
    if (word == "atomic_load") return "intrinsic func atomic_load[T](ptr: *T) -> T  // seq_cst";
    if (word == "atomic_load_acquire") return "intrinsic func atomic_load_acquire[T](ptr: *T) -> T";
    if (word == "atomic_load_relaxed") return "intrinsic func atomic_load_relaxed[T](ptr: *T) -> T";
    if (word == "atomic_store") return "intrinsic func atomic_store[T](ptr: *mut T, val: T)  // seq_cst";
    if (word == "atomic_store_release") return "intrinsic func atomic_store_release[T](ptr: *mut T, val: T)";
    if (word == "atomic_store_relaxed") return "intrinsic func atomic_store_relaxed[T](ptr: *mut T, val: T)";
    if (word == "atomic_cas") return "intrinsic func atomic_cas[T](ptr: *mut T, expected: T, desired: T) -> (T, bool)";
    if (word == "atomic_xchg") return "intrinsic func atomic_xchg[T](ptr: *mut T, val: T) -> T";
    if (word == "atomic_fetch_add") return "intrinsic func atomic_fetch_add[I](ptr: *mut I, val: I) -> I";
    if (word == "atomic_fetch_sub") return "intrinsic func atomic_fetch_sub[I](ptr: *mut I, val: I) -> I";
    if (word == "atomic_fetch_and") return "intrinsic func atomic_fetch_and[I](ptr: *mut I, val: I) -> I";
    if (word == "atomic_fetch_or") return "intrinsic func atomic_fetch_or[I](ptr: *mut I, val: I) -> I";
    if (word == "atomic_fetch_xor") return "intrinsic func atomic_fetch_xor[I](ptr: *mut I, val: I) -> I";
    if (word == "errdefer") return "errdefer [|e|] { ... } — run cleanup statements in LIFO order only on Outcome.Err / Maybe.None return exits";
    if (word == "static_assert") return "static_assert(cond [, msg]) — compile-time assertion (E2080 on failure)";
    if (word == "fields_of") return "const for f in fields_of[T] { ... } — compile-time unrolled iteration over record fields (f.name, f.index, f.is_bitfield, f.type, obj.(f))";
    if (word == "variants_of") return "const for v in variants_of[T] { ... } — compile-time unrolled iteration over choice variants (v.name, v.index, v.has_payload, v.payload_type)";
    if (word == "TARGET_OS") return "const TARGET_OS: str — compile-time target OS identifier (\"windows\", \"linux\", \"macos\", ...)";
    if (word == "TARGET_ARCH") return "const TARGET_ARCH: str — compile-time target CPU architecture (\"x86_64\", \"aarch64\", ...)";
    if (word == "TARGET_PTR_BITS") return "const TARGET_PTR_BITS: i64 — compile-time pointer bit width (64 or 32)";
    if (word == "type_name") return "const intrinsic func type_name[T]() -> str — canonical compile-time name of type T";
    if (word == "field_count") return "const intrinsic func field_count[T]() -> i64 — number of fields in record T";
    if (word == "variant_count") return "const intrinsic func variant_count[T]() -> i64 — number of variants in choice T";
    if (word == "is_int") return "const intrinsic func is_int[T]() -> bool — true if T is a signed or unsigned integer type";
    if (word == "is_signed") return "const intrinsic func is_signed[T]() -> bool — true if T is a signed integer type";
    if (word == "is_unsigned") return "const intrinsic func is_unsigned[T]() -> bool — true if T is an unsigned integer type";
    if (word == "is_float") return "const intrinsic func is_float[T]() -> bool — true if T is f32 or f64";
    if (word == "is_bool") return "const intrinsic func is_bool[T]() -> bool — true if T is bool";
    if (word == "is_ptr") return "const intrinsic func is_ptr[T]() -> bool — true if T is *U or *mut U";
    if (word == "is_slice") return "const intrinsic func is_slice[T]() -> bool — true if T is []U or []mut U";
    if (word == "is_array") return "const intrinsic func is_array[T]() -> bool — true if T is [N]U";
    if (word == "is_record") return "const intrinsic func is_record[T]() -> bool — true if T is a record";
    if (word == "is_choice") return "const intrinsic func is_choice[T]() -> bool — true if T is a choice or error union";
    if (word == "is_str") return "const intrinsic func is_str[T]() -> bool — true if T is str";
    if (word == "is_tuple") return "const intrinsic func is_tuple[T]() -> bool — true if T is a tuple";
    if (word == "has_field") return "const intrinsic func has_field[T](name: const str) -> bool — true if record T has field `name`";
    if (word == "has_method") return "const intrinsic func has_method[T](name: const str) -> bool — true if type T has attached method `name`";
    return "";
}

std::string hintHoverDoc(std::string_view name) {
    if (name == "inline") return "@inline — hint compiler to aggressively inline this function";
    if (name == "noinline") return "@noinline — prevent inlining of this function";
    if (name == "hot") return "@hot — mark function as frequently executed (optimize for speed)";
    if (name == "cold") return "@cold — mark function as rarely executed (optimize for size / branch layout)";
    if (name == "pure") return "@pure — assert function has no observable memory side effects";
    if (name == "likely") return "@likely — mark branch condition as likely taken (2000:1 profile weight)";
    if (name == "unlikely") return "@unlikely — mark branch condition as rarely taken (1:2000 profile weight)";
    if (name == "vectorize") return "@vectorize — encourage LLVM SIMD loop vectorization";
    if (name == "novectorize") return "@novectorize — disable LLVM loop vectorization";
    if (name == "unroll") return "@unroll / @unroll(N) — full or factor-N loop unrolling";
    if (name == "nounroll") return "@nounroll — disable loop unrolling";
    if (name == "parallel") return "@parallel — prefer parallelizing this proved loop even below static cost break-even";
    if (name == "noparallel") return "@noparallel — force loop to remain sequential under --par";
    if (name == "hint") return "@hint(...) — group multiple optimization hints on one item";
    if (name == "noalias") return "@noalias — assert pointer/slice parameter does not alias other accesses (--unsafe)";
    if (name == "restrict") return "@restrict — alias for @noalias on pointer/slice parameters (--unsafe)";
    if (name == "musttail") return "@musttail — guarantee LLVM musttail call on return with O(1) stack (--unsafe)";
    if (name == "trusted") return "@trusted — audited verification boundary: skips Z3 VC generation inside scope while keeping type safety, runtime checks, and caller contracts enforced";
    if (name == "critical") return "@critical — exact unoptimized codegen (LLVM optnone + noinline + nomerge), disables auto-hints and auto-parallelization, suppresses unused warnings";
    if (name == "requires") return "@requires(expr) — pure boolean function precondition verified by Z3 at every call site";
    if (name == "ensures") return "@ensures(expr) — pure boolean function postcondition (may reference `result`) verified by Z3 on all return paths";
    if (name == "invariant") return "@invariant(expr) — pure boolean loop invariant verified by Z3 for both initiation and consecution";
    if (name == "decreases") return "@decreases(expr) — pure integer loop termination measure proved >= 0 and strictly decreasing by Z3";
    if (name == "assert") return "@assert(expr) — formal proof assertion checked by Z3 under --verify-memory=z3";
    if (name == "nonnull") return "@nonnull(p) — shorthand precondition desugaring to @requires(valid_ptr(p))";
    if (name == "bounds") return "@bounds(p, n) — shorthand precondition desugaring to @requires(valid_range(p, n))";
    if (name == "disjoint") return "@disjoint(p1, n1, p2, n2) — shorthand precondition desugaring to @requires(disjoint(p1, n1, p2, n2))";
    return "";
}

struct AnalysisSnapshot {
    SourceManager sources;
    DiagnosticEngine diags;
    ModuleGraph graph;
    hir::Program hir;
    FileId rootFileId = kInvalidFileId;
    bool hasHir = false;
};

struct OpenDocument {
    std::string uri;
    std::string path;
    std::string text;
    int64_t version = 0;
    std::unique_ptr<AnalysisSnapshot> current;
    std::unique_ptr<AnalysisSnapshot> lastGood;
};

} // namespace

// ============================================================================
// LspServer::Impl
// ============================================================================

struct LspServer::Impl {
    SendCallback sendCb;
    std::unordered_map<std::string, OpenDocument> docs;
    std::vector<std::string> workspaceRoots;
    bool allowUnsafeLowLevel = false;
    bool shutdownRequested = false;

    void send(const LspJson &msg) {
        if (sendCb) {
            sendCb(msg);
        }
    }

    void sendResponse(const LspJson &id, LspJson result) {
        LspJson resp = LspJson::makeObject();
        resp.set("jsonrpc", LspJson::makeString("2.0"));
        resp.set("id", id);
        resp.set("result", std::move(result));
        send(resp);
    }

    void sendNotification(std::string method, LspJson params) {
        LspJson notif = LspJson::makeObject();
        notif.set("jsonrpc", LspJson::makeString("2.0"));
        notif.set("method", LspJson::makeString(std::move(method)));
        notif.set("params", std::move(params));
        send(notif);
    }

    std::unordered_map<std::string, std::string> buildVirtualFiles(const std::string &excludePath) const {
        std::unordered_map<std::string, std::string> vf;
        for (const auto &[_, doc] : docs) {
            if (doc.path != excludePath) {
                vf.emplace(doc.path, doc.text);
            }
        }
        return vf;
    }

    void analyzeAndPublish(OpenDocument &doc) {
        auto snap = std::make_unique<AnalysisSnapshot>();
        std::vector<std::string> importPaths = workspaceRoots;
        namespace fs = std::filesystem;
        std::error_code ec;
        const fs::path parent = fs::path(doc.path).parent_path();
        if (!parent.empty()) {
            importPaths.push_back(parent.string());
        }

        CImportOptions cImportOpts;
        cImportOpts.includeDirs = importPaths;
        ModuleLoader loader(snap->sources, snap->diags, importPaths, buildVirtualFiles(doc.path),
                            "", /*enableEmbeddedKit=*/true, std::move(cImportOpts));
        snap->graph = loader.loadFromRootBuffer(doc.path, doc.text);
        if (!snap->graph.modules.empty()) {
            snap->rootFileId = snap->graph.modules[0].fileId;
        }

        if (!snap->diags.hasErrors() && !snap->graph.modules.empty()) {
            SemanticAnalyzer sema(snap->diags, allowUnsafeLowLevel);
            snap->hir = sema.analyze(snap->graph);
            snap->hasHir = true;
            if (!snap->diags.hasErrors()) {
                MemoryAnalyzer mem(snap->diags);
                mem.analyze(snap->hir, hir::ParMode::Auto);
                HintAnalyzer hints(snap->diags);
                hints.analyze(snap->hir);
            }
        }

        // Publish diagnostics for the root document.
        LspJson diagArr = LspJson::makeArray();
        for (const auto &d : snap->diags.diagnostics()) {
            if (snap->rootFileId != kInvalidFileId && d.span.isValid() &&
                d.span.fileId != snap->rootFileId) {
                continue;
            }
            LspJson item = LspJson::makeObject();
            item.set("range", spanToLspRange(snap->sources, d.span));
            int64_t sev = 1; // Error
            if (d.severity == Severity::Warning) sev = 2;
            else if (d.severity == Severity::Note || d.severity == Severity::Help) sev = 3;
            item.set("severity", LspJson::makeInt(sev));
            if (!d.code.empty()) {
                item.set("code", LspJson::makeString(d.code));
            }
            item.set("source", LspJson::makeString("stagc"));
            std::string fullMsg = d.message;
            for (const auto &h : d.helps) {
                fullMsg += "\nhelp: " + h;
            }
            item.set("message", LspJson::makeString(std::move(fullMsg)));
            if (!d.notes.empty()) {
                LspJson rel = LspJson::makeArray();
                for (const auto &n : d.notes) {
                    if (!n.span.isValid()) continue;
                    LspJson ri = LspJson::makeObject();
                    ri.set("location", spanToLocationJson(snap->sources, n.span));
                    ri.set("message", LspJson::makeString(n.message));
                    rel.push(std::move(ri));
                }
                if (!rel.arrVal.empty()) {
                    item.set("relatedInformation", std::move(rel));
                }
            }
            diagArr.push(std::move(item));
        }

        LspJson params = LspJson::makeObject();
        params.set("uri", LspJson::makeString(doc.uri));
        params.set("diagnostics", std::move(diagArr));
        sendNotification("textDocument/publishDiagnostics", std::move(params));

        if (snap->hasHir) {
            doc.lastGood = std::make_unique<AnalysisSnapshot>();
            // Swap: keep `current` pointing to the latest analysis and keep `lastGood` valid.
            doc.current = std::move(snap);
            doc.lastGood.reset(); // current itself has HIR; no separate copy needed!
        } else {
            // Preserve previous good HIR snapshot so dot-completion/hover work mid-edit.
            if (doc.current && doc.current->hasHir) {
                doc.lastGood = std::move(doc.current);
            }
            doc.current = std::move(snap);
        }
    }

    const AnalysisSnapshot *bestSnapshot(const OpenDocument &doc) const noexcept {
        if (doc.current && doc.current->hasHir) return doc.current.get();
        if (doc.lastGood && doc.lastGood->hasHir) return doc.lastGood.get();
        return doc.current.get();
    }

    // Lookup a module by alias or last path segment inside `graph`.
    const LoadedModule *findImportedModule(const ModuleGraph &graph, std::string_view alias) const {
        if (graph.modules.empty()) return nullptr;
        const auto &root = graph.modules[0];
        for (const auto &imp : root.imports) {
            if (imp.targetModule >= graph.modules.size()) continue;
            if (!imp.alias.empty() && imp.alias == alias) {
                return &graph.modules[imp.targetModule];
            }
        }
        return nullptr;
    }

    // Resolve a selective import (`use kit.json (Json)`) to its source module.
    const LoadedModule *findSelectiveImportModule(const ModuleGraph &graph,
                                                  std::string_view sym) const {
        if (graph.modules.empty()) return nullptr;
        const auto &root = graph.modules[0];
        for (const auto &imp : root.imports) {
            if (imp.targetModule >= graph.modules.size()) continue;
            for (const auto &it : imp.selectiveItems) {
                if (it.name == sym) {
                    return &graph.modules[imp.targetModule];
                }
            }
        }
        return nullptr;
    }

    // Find a declaration (hover string + definition span) by name within a LoadedModule.
    bool findSymbolInModule(const LoadedModule &mod, std::string_view name, bool requirePub,
                            std::string &hoverOut, Span &defOut) const {
        for (const auto &fn : mod.ast.functions) {
            if (fn.name == name && (!requirePub || fn.isPub)) {
                hoverOut = formatAstFnSig(fn);
                defOut = fn.nameSpan.isValid() ? fn.nameSpan : fn.span;
                return true;
            }
        }
        for (const auto &rec : mod.ast.records) {
            if (rec.name == name && (!requirePub || rec.isPub)) {
                hoverOut = formatRecordDoc(rec);
                defOut = rec.nameSpan.isValid() ? rec.nameSpan : rec.span;
                return true;
            }
        }
        for (const auto &ch : mod.ast.choices) {
            if (ch.name == name && (!requirePub || ch.isPub)) {
                hoverOut = formatChoiceDoc(ch);
                defOut = ch.nameSpan.isValid() ? ch.nameSpan : ch.span;
                return true;
            }
        }
        for (const auto &tr : mod.ast.traits) {
            if (tr.name == name && (!requirePub || tr.isPub)) {
                hoverOut = formatTraitDoc(tr);
                defOut = tr.nameSpan.isValid() ? tr.nameSpan : tr.span;
                return true;
            }
        }
        for (const auto &c : mod.ast.constants) {
            if (c.name == name && (!requirePub || c.isPub)) {
                hoverOut = "const " + c.name +
                           (c.type ? (": " + ast::formatTypeExpr(*c.type)) : "");
                defOut = c.nameSpan.isValid() ? c.nameSpan : c.span;
                return true;
            }
        }
        for (const auto &s : mod.ast.statics) {
            if (s.name == name && (!requirePub || s.isPub)) {
                hoverOut = std::string(s.isMutable ? "static var " : "static ") + s.name +
                           (s.type ? (": " + ast::formatTypeExpr(*s.type)) : "");
                defOut = s.nameSpan.isValid() ? s.nameSpan : s.span;
                return true;
            }
        }
        for (const auto &eg : mod.ast.externGlobals) {
            if (eg.name == name && (!requirePub || eg.isPub)) {
                hoverOut = std::string(eg.isMutable ? "extern var " : "extern const ") + eg.name +
                           (eg.type ? (": " + ast::formatTypeExpr(*eg.type)) : "");
                defOut = eg.nameSpan.isValid() ? eg.nameSpan : eg.span;
                return true;
            }
        }
        return false;
    }

    // Find a member (method, field, or choice variant) on `typeName` across all loaded modules.
    bool findMemberOnType(const ModuleGraph &graph, std::string_view typeName,
                          std::string_view member, std::string &hoverOut, Span &defOut) const {
        for (const auto &mod : graph.modules) {
            for (const auto &rec : mod.ast.records) {
                if (rec.name == typeName) {
                    for (const auto &f : rec.fields) {
                        if (f.name == member) {
                            hoverOut = "(field) " + rec.name + "." + f.name + ": " +
                                       (f.type ? ast::formatTypeExpr(*f.type) : "?");
                            defOut = f.nameSpan.isValid() ? f.nameSpan : f.span;
                            return true;
                        }
                    }
                }
            }
            for (const auto &ch : mod.ast.choices) {
                if (ch.name == typeName) {
                    for (const auto &v : ch.variants) {
                        if (v.name == member) {
                            hoverOut = "choice " + ch.name + "." + v.name;
                            if (v.kind == VariantKind::Tuple && v.tuplePayloadType) {
                                hoverOut += "(" + ast::formatTypeExpr(*v.tuplePayloadType) + ")";
                            }
                            defOut = v.nameSpan.isValid() ? v.nameSpan : v.span;
                            return true;
                        }
                    }
                }
            }
            for (const auto &on : mod.ast.onBlocks) {
                if (on.targetType == typeName) {
                    for (const auto &m : on.methods) {
                        if (m.name == member) {
                            hoverOut = formatAstFnSig(m, on.targetType);
                            defOut = m.nameSpan.isValid() ? m.nameSpan : m.span;
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    // Extract word under cursor + optional preceding `lhs.` token.
    struct CursorToken {
        std::string word;
        std::string qualifier; // non-empty when preceded by `<qualifier>.`
        uint32_t wordStart = 0;
        uint32_t wordEnd = 0;
    };

    CursorToken extractCursorToken(std::string_view text, uint32_t offset) const {
        CursorToken ct;
        if (text.empty()) return ct;
        size_t pos = std::min<size_t>(offset, text.size());
        if (pos == text.size() && pos > 0) --pos;
        if (pos > 0 && !isIdentChar(text[pos]) && isIdentChar(text[pos - 1])) {
            --pos;
        }
        if (!isIdentChar(text[pos])) return ct;
        size_t lo = pos;
        while (lo > 0 && isIdentChar(text[lo - 1])) --lo;
        size_t hi = pos + 1;
        while (hi < text.size() && isIdentChar(text[hi])) ++hi;
        ct.word = std::string(text.substr(lo, hi - lo));
        ct.wordStart = static_cast<uint32_t>(lo);
        ct.wordEnd = static_cast<uint32_t>(hi);

        // Check for `<qual>.<word>`
        size_t scan = lo;
        while (scan > 0 && (text[scan - 1] == ' ' || text[scan - 1] == '\t')) --scan;
        if (scan > 0 && text[scan - 1] == '.') {
            --scan;
            while (scan > 0 && (text[scan - 1] == ' ' || text[scan - 1] == '\t')) --scan;
            // Skip trailing generic args `[...]` or call `()` on qualifier if simple identifier precedes.
            if (scan > 0 && text[scan - 1] == ']') {
                int br = 1;
                --scan;
                while (scan > 0 && br > 0) {
                    --scan;
                    if (text[scan] == ']') ++br;
                    else if (text[scan] == '[') --br;
                }
            }
            size_t qHi = scan;
            while (scan > 0 && isIdentChar(text[scan - 1])) --scan;
            if (qHi > scan) {
                ct.qualifier = std::string(text.substr(scan, qHi - scan));
            }
        }
        return ct;
    }

    // Lookup the enclosing HIR function & local variable type for `varName` near `offset`.
    std::optional<std::pair<TypeId, Span>> findLocalTypeNear(const AnalysisSnapshot &snap,
                                                             FileId fid, uint32_t offset,
                                                             std::string_view varName) const {
        if (!snap.hasHir) return std::nullopt;
        const hir::Function *bestFn = nullptr;
        uint32_t bestSpanLen = std::numeric_limits<uint32_t>::max();
        for (const auto &fn : snap.hir.functions) {
            if (spanContains(fn.span, fid, offset) && fn.span.length() <= bestSpanLen) {
                bestFn = &fn;
                bestSpanLen = fn.span.length();
            }
        }
        if (!bestFn) {
            // Fallback: pick nearest function whose start <= offset in the same file.
            uint32_t closestStart = 0;
            for (const auto &fn : snap.hir.functions) {
                if (fn.span.isValid() && fn.span.fileId == fid && fn.span.begin <= offset &&
                    fn.span.begin >= closestStart) {
                    closestStart = fn.span.begin;
                    bestFn = &fn;
                }
            }
        }
        if (!bestFn) return std::nullopt;
        std::optional<std::pair<TypeId, Span>> match;
        for (const auto &loc : bestFn->locals) {
            if (loc.name == varName) {
                if (!match.has_value() ||
                    (loc.span.isValid() && loc.span.begin <= offset)) {
                    match = std::make_pair(loc.type, loc.span);
                }
            }
        }
        return match;
    }

    // ---- Hover ----
    LspJson handleHover(const OpenDocument &doc, uint32_t line0, uint32_t char0) {
        const AnalysisSnapshot *snap = bestSnapshot(doc);
        if (!snap) return LspJson::makeNull();
        const SourceFile *sf =
            (doc.current && doc.current->rootFileId != kInvalidFileId)
                ? doc.current->sources.getFile(doc.current->rootFileId)
                : snap->sources.getFile(snap->rootFileId);
        if (!sf) return LspJson::makeNull();
        const uint32_t offset = lspPosToByteOffset(*sf, line0, char0);

        // 1. Exact HIR lookup when current snapshot has valid HIR.
        if (doc.current && doc.current->hasHir && doc.current->rootFileId != kInvalidFileId) {
            HirHit hit;
            for (const auto &fn : doc.current->hir.functions) {
                if (spanContains(fn.span, doc.current->rootFileId, offset)) {
                    for (const auto &loc : fn.locals) {
                        if (loc.isParam && spanContains(loc.span, doc.current->rootFileId, offset)) {
                            recordHit(hit, loc.span,
                                      "(param) " + loc.name + ": " +
                                          doc.current->hir.types.format(loc.type),
                                      loc.span, loc.type);
                        }
                    }
                    if (fn.body) {
                        walkHirExprForHit(*fn.body, fn, doc.current->hir, doc.current->rootFileId,
                                          offset, hit);
                    }
                }
            }
            if (hit.found && !hit.hoverMarkdown.empty()) {
                LspJson contents = LspJson::makeObject();
                contents.set("kind", LspJson::makeString("markdown"));
                contents.set("value", LspJson::makeString("```stag\n" + hit.hoverMarkdown + "\n```"));
                LspJson res = LspJson::makeObject();
                res.set("contents", std::move(contents));
                return res;
            }
        }

        // 2. Token + AST/Module/Type fallback (works on declarations, types, imports & partial edits).
        const CursorToken ct = extractCursorToken(doc.text, offset);
        if (ct.word.empty()) return LspJson::makeNull();

        std::string hoverText;
        Span dummySpan;

        if (ct.wordStart > 0 && doc.text[ct.wordStart - 1] == '@') {
            hoverText = hintHoverDoc(ct.word);
            if (!hoverText.empty()) {
                LspJson contents = LspJson::makeObject();
                contents.set("kind", LspJson::makeString("markdown"));
                contents.set("value", LspJson::makeString("```stag\n" + hoverText + "\n```"));
                LspJson res = LspJson::makeObject();
                res.set("contents", std::move(contents));
                return res;
            }
        }

        if (!ct.qualifier.empty() && !snap->graph.modules.empty()) {
            // Module-qualified symbol: `json.parse`
            if (const LoadedModule *mod = findImportedModule(snap->graph, ct.qualifier)) {
                findSymbolInModule(*mod, ct.word, true, hoverText, dummySpan);
            }
            // Type-qualified member: `Json.Int`, `Timer.start`
            if (hoverText.empty()) {
                findMemberOnType(snap->graph, ct.qualifier, ct.word, hoverText, dummySpan);
            }
            // Variable-qualified member: `doc.stringify`, `timer.elapsed_ms`
            if (hoverText.empty() && snap->rootFileId != kInvalidFileId) {
                if (auto locTy = findLocalTypeNear(*snap, snap->rootFileId, offset, ct.qualifier)) {
                    const std::string tName =
                        baseTypeNameOf(snap->hir.types.format(locTy->first));
                    findMemberOnType(snap->graph, tName, ct.word, hoverText, dummySpan);
                }
            }
        }

        if (hoverText.empty() && snap->rootFileId != kInvalidFileId) {
            if (auto locTy = findLocalTypeNear(*snap, snap->rootFileId, offset, ct.word)) {
                hoverText = ct.word + ": " + snap->hir.types.format(locTy->first);
            }
        }
        if (hoverText.empty() && !snap->graph.modules.empty()) {
            findSymbolInModule(snap->graph.modules[0], ct.word, false, hoverText, dummySpan);
        }
        if (hoverText.empty() && !snap->graph.modules.empty()) {
            if (const LoadedModule *mod = findSelectiveImportModule(snap->graph, ct.word)) {
                findSymbolInModule(*mod, ct.word, true, hoverText, dummySpan);
            }
        }
        if (hoverText.empty() && !snap->graph.modules.empty()) {
            if (const LoadedModule *mod = findImportedModule(snap->graph, ct.word)) {
                hoverText = "module " + mod->name;
            }
        }
        if (hoverText.empty()) {
            hoverText = primitiveHoverDoc(ct.word);
        }
        if (hoverText.empty()) return LspJson::makeNull();

        LspJson contents = LspJson::makeObject();
        contents.set("kind", LspJson::makeString("markdown"));
        contents.set("value", LspJson::makeString("```stag\n" + hoverText + "\n```"));
        LspJson res = LspJson::makeObject();
        res.set("contents", std::move(contents));
        return res;
    }

    // ---- Go-to-Definition ----
    LspJson handleDefinition(const OpenDocument &doc, uint32_t line0, uint32_t char0) {
        const AnalysisSnapshot *snap = bestSnapshot(doc);
        if (!snap) return LspJson::makeNull();
        const SourceFile *sf =
            (doc.current && doc.current->rootFileId != kInvalidFileId)
                ? doc.current->sources.getFile(doc.current->rootFileId)
                : snap->sources.getFile(snap->rootFileId);
        if (!sf) return LspJson::makeNull();
        const uint32_t offset = lspPosToByteOffset(*sf, line0, char0);

        // 0. Check if cursor is on an `use ...` import line -> jump to imported module file.
        if (!snap->graph.modules.empty()) {
            const auto &root = snap->graph.modules[0];
            for (const auto &imp : root.imports) {
                if (spanContains(imp.span, snap->rootFileId, offset) &&
                    imp.targetModule < snap->graph.modules.size()) {
                    const auto &targetMod = snap->graph.modules[imp.targetModule];
                    // If cursor is on a selective import item name, jump to that symbol!
                    for (const auto &it : imp.selectiveItems) {
                        if (spanContains(it.span, snap->rootFileId, offset)) {
                            std::string unusedHover;
                            Span symSpan;
                            if (findSymbolInModule(targetMod, it.name, true, unusedHover, symSpan) &&
                                symSpan.isValid()) {
                                return spanToLocationJson(snap->sources, symSpan);
                            }
                        }
                    }
                    return spanToLocationJson(snap->sources, Span{targetMod.fileId, 0, 0});
                }
            }
        }

        // 1. Exact HIR definition lookup.
        if (doc.current && doc.current->hasHir && doc.current->rootFileId != kInvalidFileId) {
            HirHit hit;
            for (const auto &fn : doc.current->hir.functions) {
                if (spanContains(fn.span, doc.current->rootFileId, offset) && fn.body) {
                    walkHirExprForHit(*fn.body, fn, doc.current->hir, doc.current->rootFileId,
                                      offset, hit);
                }
            }
            if (hit.found && hit.defSpan.isValid()) {
                return spanToLocationJson(doc.current->sources, hit.defSpan);
            }
        }

        // 2. AST & cross-module symbol fallback.
        const CursorToken ct = extractCursorToken(doc.text, offset);
        if (ct.word.empty()) return LspJson::makeNull();

        std::string unusedHover;
        Span defSpan;

        if (!ct.qualifier.empty() && !snap->graph.modules.empty()) {
            if (const LoadedModule *mod = findImportedModule(snap->graph, ct.qualifier)) {
                findSymbolInModule(*mod, ct.word, true, unusedHover, defSpan);
            }
            if (!defSpan.isValid()) {
                findMemberOnType(snap->graph, ct.qualifier, ct.word, unusedHover, defSpan);
            }
            if (!defSpan.isValid() && snap->rootFileId != kInvalidFileId) {
                if (auto locTy = findLocalTypeNear(*snap, snap->rootFileId, offset, ct.qualifier)) {
                    const std::string tName =
                        baseTypeNameOf(snap->hir.types.format(locTy->first));
                    findMemberOnType(snap->graph, tName, ct.word, unusedHover, defSpan);
                }
            }
        }

        if (!defSpan.isValid() && snap->rootFileId != kInvalidFileId) {
            if (auto locTy = findLocalTypeNear(*snap, snap->rootFileId, offset, ct.word)) {
                defSpan = locTy->second;
            }
        }
        if (!defSpan.isValid() && !snap->graph.modules.empty()) {
            findSymbolInModule(snap->graph.modules[0], ct.word, false, unusedHover, defSpan);
        }
        if (!defSpan.isValid() && !snap->graph.modules.empty()) {
            if (const LoadedModule *mod = findSelectiveImportModule(snap->graph, ct.word)) {
                findSymbolInModule(*mod, ct.word, true, unusedHover, defSpan);
            }
        }
        if (!defSpan.isValid() && !snap->graph.modules.empty()) {
            if (const LoadedModule *mod = findImportedModule(snap->graph, ct.word)) {
                defSpan = Span{mod->fileId, 0, 0};
            }
        }
        if (!defSpan.isValid()) return LspJson::makeNull();
        return spanToLocationJson(snap->sources, defSpan);
    }

    // ---- Autocomplete ----
    void addModuleMembersToCompletion(const LoadedModule &mod, bool requirePub,
                                      std::unordered_set<std::string> &seen, LspJson &items) const {
        for (const auto &fn : mod.ast.functions) {
            if ((!requirePub || fn.isPub) && seen.insert(fn.name).second) {
                items.push(makeCompletionItem(fn.name, kCompFunction, formatAstFnSig(fn)));
            }
        }
        for (const auto &rec : mod.ast.records) {
            if ((!requirePub || rec.isPub) && seen.insert(rec.name).second) {
                items.push(makeCompletionItem(rec.name, kCompStruct,
                                              rec.isUnion ? "union" : "record",
                                              formatRecordDoc(rec)));
            }
        }
        for (const auto &ch : mod.ast.choices) {
            if ((!requirePub || ch.isPub) && seen.insert(ch.name).second) {
                items.push(makeCompletionItem(ch.name, kCompEnum, "choice", formatChoiceDoc(ch)));
            }
        }
        for (const auto &tr : mod.ast.traits) {
            if ((!requirePub || tr.isPub) && seen.insert(tr.name).second) {
                items.push(makeCompletionItem(tr.name, kCompInterface, "trait", formatTraitDoc(tr)));
            }
        }
        for (const auto &c : mod.ast.constants) {
            if ((!requirePub || c.isPub) && seen.insert(c.name).second) {
                items.push(makeCompletionItem(
                    c.name, kCompConstant,
                    "const" + (c.type ? (": " + ast::formatTypeExpr(*c.type)) : "")));
            }
        }
        for (const auto &s : mod.ast.statics) {
            if ((!requirePub || s.isPub) && seen.insert(s.name).second) {
                items.push(makeCompletionItem(
                    s.name, kCompVariable,
                    (s.isMutable ? "static var" : "static") +
                        (s.type ? (": " + ast::formatTypeExpr(*s.type)) : "")));
            }
        }
        for (const auto &eg : mod.ast.externGlobals) {
            if ((!requirePub || eg.isPub) && seen.insert(eg.name).second) {
                items.push(makeCompletionItem(
                    eg.name, kCompVariable,
                    (eg.isMutable ? "extern var" : "extern const") +
                        (eg.type ? (": " + ast::formatTypeExpr(*eg.type)) : "")));
            }
        }
    }

    void addTypeMembersToCompletion(const ModuleGraph &graph, std::string_view typeName,
                                    bool instanceOnly, bool staticOnly,
                                    std::unordered_set<std::string> &seen, LspJson &items) const {
        for (const auto &mod : graph.modules) {
            if (!staticOnly) {
                for (const auto &rec : mod.ast.records) {
                    if (rec.name == typeName) {
                        for (const auto &f : rec.fields) {
                            if (seen.insert(f.name).second) {
                                items.push(makeCompletionItem(
                                    f.name, kCompField,
                                    f.type ? ast::formatTypeExpr(*f.type) : "field"));
                            }
                        }
                    }
                }
            }
            if (!instanceOnly) {
                for (const auto &ch : mod.ast.choices) {
                    if (ch.name == typeName) {
                        for (const auto &v : ch.variants) {
                            if (seen.insert(v.name).second) {
                                std::string detail = ch.name + "." + v.name;
                                if (v.kind == VariantKind::Tuple && v.tuplePayloadType) {
                                    detail += "(" + ast::formatTypeExpr(*v.tuplePayloadType) + ")";
                                }
                                items.push(makeCompletionItem(v.name, kCompEnumMember, detail));
                            }
                        }
                    }
                }
            }
            for (const auto &on : mod.ast.onBlocks) {
                if (on.targetType == typeName) {
                    for (const auto &m : on.methods) {
                        const bool isStatic = (m.selfKind == ast::SelfKind::None);
                        if (instanceOnly && isStatic) continue;
                        if (staticOnly && !isStatic) continue;
                        if (seen.insert(m.name).second) {
                            items.push(makeCompletionItem(m.name, kCompMethod,
                                                          formatAstFnSig(m, on.targetType)));
                        }
                    }
                }
            }
        }
    }

    LspJson handleCompletion(const OpenDocument &doc, uint32_t line0, uint32_t char0) {
        LspJson items = LspJson::makeArray();
        std::unordered_set<std::string> seen;

        // Compute current line prefix up to cursor.
        SourceManager tmpSm;
        const FileId tmpFid = tmpSm.addBuffer(doc.path, doc.text);
        const SourceFile *sf = tmpSm.getFile(tmpFid);
        if (!sf) return items;
        const uint32_t offset = lspPosToByteOffset(*sf, line0, char0);
        const size_t lineStart = (line0 < sf->lineStarts.size()) ? sf->lineStarts[line0] : 0;
        const std::string_view linePrefix =
            std::string_view(sf->content).substr(lineStart, offset - lineStart);

        // Trim leading whitespace on current line.
        size_t firstNonWs = 0;
        while (firstNonWs < linePrefix.size() &&
               (linePrefix[firstNonWs] == ' ' || linePrefix[firstNonWs] == '\t')) {
            ++firstNonWs;
        }
        const std::string_view trimmedLine = linePrefix.substr(firstNonWs);

        // 0. Optimization hint completion (`@inline`, `@hot`, `@vectorize`, `@parallel`, ...)
        {
            size_t scan = linePrefix.size();
            while (scan > 0 && isIdentChar(linePrefix[scan - 1])) --scan;
            if (scan > 0 && linePrefix[scan - 1] == '@') {
                static constexpr const char *kHints[] = {
                    "inline",    "noinline", "hot",       "cold",        "pure",
                    "likely",    "unlikely", "vectorize", "novectorize", "unroll",
                    "nounroll",  "parallel", "noparallel", "hint",
                    "noalias",   "restrict", "musttail",
                    "trusted",   "critical", "requires",  "ensures",    "invariant", "decreases",
                    "assert",    "nonnull",  "bounds",    "disjoint",
                };
                for (const char *h : kHints) {
                    if (seen.insert(h).second) {
                        items.push(makeCompletionItem(h, kCompKeyword, hintHoverDoc(h)));
                    }
                }
                return items;
            }
        }

        // 1. `use kit.` / `use ` completion
        if (trimmedLine.rfind("use ", 0) == 0) {
            const std::string_view rest = trimmedLine.substr(4);
            if (rest.find('(') != std::string_view::npos) {
                // Selective import completion: `use kit.json (`
                const size_t lp = rest.find('(');
                std::string modSpec(rest.substr(0, lp));
                while (!modSpec.empty() && modSpec.back() == ' ') modSpec.pop_back();
                const AnalysisSnapshot *snap = bestSnapshot(doc);
                if (snap) {
                    for (const auto &m : snap->graph.modules) {
                        if (m.name == modSpec) {
                            addModuleMembersToCompletion(m, true, seen, items);
                            return items;
                        }
                    }
                }
                // Try loading embedded kit module directly if not yet in graph.
                std::string relPath = modSpec;
                std::replace(relPath.begin(), relPath.end(), '.', '/');
                relPath += ".stag";
                if (auto src = lookupEmbeddedKitFile(relPath)) {
                    SourceManager ksm;
                    DiagnosticEngine kd;
                    ModuleLoader kl(ksm, kd);
                    ModuleGraph kg = kl.loadFromRootBuffer("<" + relPath + ">", std::string(*src));
                    if (!kg.modules.empty()) {
                        addModuleMembersToCompletion(kg.modules[0], true, seen, items);
                        return items;
                    }
                }
            }
            if (rest.rfind("kit.", 0) == 0) {
                for (const auto &entry : allEmbeddedKitFiles()) {
                    if (entry.path.rfind("kit/", 0) == 0 && entry.path.size() > 9 &&
                        entry.path.substr(entry.path.size() - 5) == ".stag") {
                        std::string modName(entry.path.substr(4, entry.path.size() - 9));
                        if (seen.insert(modName).second) {
                            items.push(makeCompletionItem(modName, kCompModule,
                                                          "Standard Kit module kit." + modName));
                        }
                    }
                }
                return items;
            }
            items.push(makeCompletionItem("c", kCompKeyword,
                                          "Direct C header import [beta]: use c <header.h> as alias"));
            items.push(makeCompletionItem("kit", kCompModule, "Stag Standard Kit"));
            for (const auto &entry : allEmbeddedKitFiles()) {
                if (entry.path.rfind("kit/", 0) == 0 && entry.path.size() > 9 &&
                    entry.path.substr(entry.path.size() - 5) == ".stag") {
                    std::string full = "kit." + std::string(entry.path.substr(4, entry.path.size() - 9));
                    if (seen.insert(full).second) {
                        items.push(makeCompletionItem(full, kCompModule, "Standard Kit module"));
                    }
                }
            }
            return items;
        }

        // 2. Dot completion: `<lhs>.<prefix>`
        size_t p = offset;
        while (p > lineStart && isIdentChar(sf->content[p - 1])) --p;
        size_t beforeWord = p;
        while (beforeWord > lineStart &&
               (sf->content[beforeWord - 1] == ' ' || sf->content[beforeWord - 1] == '\t')) {
            --beforeWord;
        }
        const AnalysisSnapshot *snap = bestSnapshot(doc);
        if (beforeWord > lineStart && sf->content[beforeWord - 1] == '.') {
            size_t lhsEnd = beforeWord - 1;
            while (lhsEnd > lineStart &&
                   (sf->content[lhsEnd - 1] == ' ' || sf->content[lhsEnd - 1] == '\t')) {
                --lhsEnd;
            }
            // Skip `[TypeArgs]` on `List[i64].`
            if (lhsEnd > lineStart && sf->content[lhsEnd - 1] == ']') {
                int br = 1;
                --lhsEnd;
                while (lhsEnd > lineStart && br > 0) {
                    --lhsEnd;
                    if (sf->content[lhsEnd] == ']') ++br;
                    else if (sf->content[lhsEnd] == '[') --br;
                }
            }
            size_t lhsStart = lhsEnd;
            while (lhsStart > lineStart && isIdentChar(sf->content[lhsStart - 1])) --lhsStart;
            const std::string lhs(sf->content.substr(lhsStart, lhsEnd - lhsStart));

            if (!lhs.empty() && snap && !snap->graph.modules.empty()) {
                // 2a. Module alias (e.g. `json.`, `time.`, `check.`)
                if (const LoadedModule *mod = findImportedModule(snap->graph, lhs)) {
                    addModuleMembersToCompletion(*mod, true, seen, items);
                }
                // 2b. Value/local variable -> resolve HIR type
                if (snap->hasHir && snap->rootFileId != kInvalidFileId) {
                    if (auto locTy = findLocalTypeNear(*snap, snap->rootFileId, offset, lhs)) {
                        const TypeRegistry &tr = snap->hir.types;
                        TypeId ty = locTy->first;
                        if (tr.isPointer(ty)) ty = tr.get(ty).ptrInfo.pointee;
                        const std::string tyStr = tr.format(ty);
                        if (tr.isStr(ty) || tr.isSlice(ty)) {
                            items.push(makeCompletionItem("len", kCompField, "i64"));
                            items.push(makeCompletionItem(
                                "ptr", kCompField,
                                tr.isStr(ty) ? "*u8" : ("*" + tr.format(tr.get(ty).sliceInfo.element))));
                        } else if (tr.isZone(ty)) {
                            items.push(makeCompletionItem("alloc", kCompMethod,
                                                          "func alloc[T](count: i64) -> []mut T"));
                            items.push(makeCompletionItem(
                                "alloc_zeroed", kCompMethod,
                                "func alloc_zeroed[T](count: i64) -> []mut T"));
                            items.push(makeCompletionItem("new", kCompMethod,
                                                          "func new[T](value: T) -> *mut T"));
                            items.push(makeCompletionItem("bytes", kCompMethod,
                                                          "func bytes(count: i64) -> []mut u8"));
                        } else if (tr.isTuple(ty)) {
                            const auto &elems = tr.get(ty).tupleInfo.elements;
                            for (size_t idx = 0; idx < elems.size(); ++idx) {
                                items.push(makeCompletionItem(std::to_string(idx), kCompField,
                                                              tr.format(elems[idx])));
                            }
                        } else {
                            const std::string tName = baseTypeNameOf(tyStr);
                            addTypeMembersToCompletion(snap->graph, tName, /*instanceOnly=*/true,
                                                       /*staticOnly=*/false, seen, items);
                        }
                    }
                }
                // 2c. Type / Choice / Record name (e.g. `Json.`, `Text.`, `Timer.`, `List[i64].`)
                addTypeMembersToCompletion(snap->graph, lhs, /*instanceOnly=*/false,
                                           /*staticOnly=*/true, seen, items);
            }
            return items;
        }

        // 3. General identifier completion: in-scope locals/params, module decls, imports, keywords.
        if (snap && snap->hasHir && snap->rootFileId != kInvalidFileId) {
            const hir::Function *bestFn = nullptr;
            uint32_t bestLen = std::numeric_limits<uint32_t>::max();
            for (const auto &fn : snap->hir.functions) {
                if (spanContains(fn.span, snap->rootFileId, offset) && fn.span.length() <= bestLen) {
                    bestFn = &fn;
                    bestLen = fn.span.length();
                }
            }
            if (bestFn) {
                for (const auto &loc : bestFn->locals) {
                    if (!loc.name.empty() && loc.name[0] != '_' &&
                        (!loc.span.isValid() || loc.span.begin <= offset) &&
                        seen.insert(loc.name).second) {
                        items.push(makeCompletionItem(loc.name, kCompVariable,
                                                      snap->hir.types.format(loc.type)));
                    }
                }
            }
        }

        if (snap && !snap->graph.modules.empty()) {
            const auto &root = snap->graph.modules[0];
            addModuleMembersToCompletion(root, false, seen, items);
            for (const auto &imp : root.imports) {
                if (imp.targetModule >= snap->graph.modules.size()) continue;
                const auto &tMod = snap->graph.modules[imp.targetModule];
                if (!imp.alias.empty() && seen.insert(imp.alias).second) {
                    items.push(makeCompletionItem(imp.alias, kCompModule, "module " + tMod.name));
                }
                for (const auto &sel : imp.selectiveItems) {
                    if (seen.insert(sel.name).second) {
                        std::string detail;
                        Span dummy;
                        findSymbolInModule(tMod, sel.name, true, detail, dummy);
                        items.push(makeCompletionItem(sel.name, kCompStruct, detail));
                    }
                }
            }
        }

        static constexpr const char *kKeywords[] = {
            "func",   "record", "union",   "choice", "trait",  "attach", "use",   "pub",
            "var",    "mut",    "in",      "const",  "static", "static_assert", "extern", "packed",
            "if",     "elif",   "then",    "else",   "match",  "case",   "while",  "for",   "loop",
            "do",     "zone",   "defer",   "errdefer", "or",   "return", "break",  "continue",
            "pass",   "test",   "true",    "false",  "null",   "as",     "sizeof", "alignof",
            "asm",    "fields_of", "variants_of", "forall", "old", "result",
            "TARGET_OS", "TARGET_ARCH", "TARGET_PTR_BITS",
            "dispatch", "jump", "jump_addr", "dispatch_addr", "inout", "pure",
        };
        for (const char *kw : kKeywords) {
            if (seen.insert(kw).second) {
                items.push(makeCompletionItem(kw, kCompKeyword, "keyword"));
            }
        }
        static constexpr const char *kPrimTypes[] = {
            "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64",
            "f32", "f64", "bool", "str", "unit", "never", "vec",
        };
        for (const char *pt : kPrimTypes) {
            if (seen.insert(pt).second) {
                items.push(makeCompletionItem(pt, kCompStruct, "primitive type"));
            }
        }
        static constexpr const char *kIntrinsics[] = {
            "ptr_offset", "ptr_read", "ptr_write", "mem_copy", "mem_move",
            "mem_set", "str_from_raw", "slice_from_raw", "drop_in_place", "forget", "trap",
            "type_name", "field_count", "variant_count", "is_int", "is_signed", "is_unsigned",
            "is_float", "is_bool", "is_ptr", "is_slice", "is_array", "is_record", "is_choice",
            "is_str", "is_tuple", "has_field", "has_method",
        };
        for (const char *in : kIntrinsics) {
            if (seen.insert(in).second) {
                items.push(makeCompletionItem(in, kCompFunction, primitiveHoverDoc(in)));
            }
        }
        if (allowUnsafeLowLevel) {
            static constexpr const char *kLowLevelIntrinsics[] = {
                "ptr_read_unaligned", "ptr_write_unaligned", "ptr_read_volatile",
                "ptr_write_volatile", "ptr_read_nontemporal", "ptr_write_nontemporal",
                "mem_zero_secure", "prefetch_read", "prefetch_write", "assume",
                "assume_aligned", "assume_range", "unreachable_unchecked", "likely",
                "unlikely", "cpu_pause", "compiler_fence", "memory_fence", "black_box",
                "select_branchless", "ct_select", "bit_clz", "bit_ctz", "bit_popcnt",
                "bit_bswap", "bit_reverse", "bit_rotl", "bit_rotr", "bit_pdep",
                "bit_pext", "bit_cast", "simd_splat", "simd_from_array", "simd_to_array",
                "simd_load", "simd_load_unaligned", "simd_store", "simd_store_unaligned",
                "simd_store_nontemporal", "simd_gather", "simd_scatter", "simd_eq",
                "simd_ne", "simd_lt", "simd_le", "simd_gt", "simd_ge", "simd_select",
                "simd_bitmask", "simd_any", "simd_all", "simd_shuffle", "simd_bitcast",
                "simd_fma", "simd_sqrt", "simd_abs", "simd_min", "simd_max", "simd_floor",
                "simd_ceil", "simd_add_sat", "simd_sub_sat", "simd_reduce_add",
                "simd_reduce_mul", "simd_reduce_min", "simd_reduce_max", "simd_reduce_and",
                "simd_reduce_or", "simd_reduce_xor", "atomic_load", "atomic_load_acquire",
                "atomic_load_relaxed", "atomic_store", "atomic_store_release",
                "atomic_store_relaxed", "atomic_cas", "atomic_xchg", "atomic_fetch_add",
                "atomic_fetch_sub", "atomic_fetch_and", "atomic_fetch_or", "atomic_fetch_xor",
            };
            for (const char *in : kLowLevelIntrinsics) {
                if (seen.insert(in).second) {
                    items.push(makeCompletionItem(in, kCompFunction, primitiveHoverDoc(in)));
                }
            }
        }

        return items;
    }

    // ---- Signature Help ----
    LspJson handleSignatureHelp(const OpenDocument &doc, uint32_t line0, uint32_t char0) {
        const AnalysisSnapshot *snap = bestSnapshot(doc);
        if (!snap || snap->graph.modules.empty()) return LspJson::makeNull();
        SourceManager tmpSm;
        const FileId tmpFid = tmpSm.addBuffer(doc.path, doc.text);
        const SourceFile *sf = tmpSm.getFile(tmpFid);
        if (!sf) return LspJson::makeNull();
        const uint32_t offset = lspPosToByteOffset(*sf, line0, char0);

        // Scan backward to find enclosing `(` and count active commas.
        int parenDepth = 0;
        int activeParam = 0;
        size_t openParen = std::string::npos;
        for (size_t i = offset; i > 0; --i) {
            const char c = sf->content[i - 1];
            if (c == ')') ++parenDepth;
            else if (c == '(') {
                if (parenDepth == 0) {
                    openParen = i - 1;
                    break;
                }
                --parenDepth;
            } else if (c == ',' && parenDepth == 0) {
                ++activeParam;
            } else if (c == '\n' && parenDepth == 0) {
                break;
            }
        }
        if (openParen == std::string::npos || openParen == 0) return LspJson::makeNull();

        const CursorToken ct = extractCursorToken(doc.text, static_cast<uint32_t>(openParen - 1));
        if (ct.word.empty()) return LspJson::makeNull();

        const ast::FnDecl *foundFn = nullptr;
        std::string ownerType;
        if (!ct.qualifier.empty()) {
            if (const LoadedModule *mod = findImportedModule(snap->graph, ct.qualifier)) {
                for (const auto &fn : mod->ast.functions) {
                    if (fn.name == ct.word && fn.isPub) {
                        foundFn = &fn;
                        break;
                    }
                }
            }
            if (!foundFn) {
                std::string tName = ct.qualifier;
                if (snap->hasHir && snap->rootFileId != kInvalidFileId) {
                    if (auto locTy = findLocalTypeNear(*snap, snap->rootFileId, offset, ct.qualifier)) {
                        tName = baseTypeNameOf(snap->hir.types.format(locTy->first));
                    }
                }
                for (const auto &mod : snap->graph.modules) {
                    for (const auto &on : mod.ast.onBlocks) {
                        if (on.targetType == tName) {
                            for (const auto &m : on.methods) {
                                if (m.name == ct.word) {
                                    foundFn = &m;
                                    ownerType = on.targetType;
                                    break;
                                }
                            }
                        }
                        if (foundFn) break;
                    }
                    if (foundFn) break;
                }
            }
        } else {
            for (const auto &fn : snap->graph.modules[0].ast.functions) {
                if (fn.name == ct.word) {
                    foundFn = &fn;
                    break;
                }
            }
            if (!foundFn) {
                if (const LoadedModule *mod = findSelectiveImportModule(snap->graph, ct.word)) {
                    for (const auto &fn : mod->ast.functions) {
                        if (fn.name == ct.word && fn.isPub) {
                            foundFn = &fn;
                            break;
                        }
                    }
                }
            }
        }
        if (!foundFn) return LspJson::makeNull();

        LspJson paramsArr = LspJson::makeArray();
        for (const auto &p : foundFn->params) {
            LspJson pi = LspJson::makeObject();
            std::string pl = p.name + (p.type ? (": " + ast::formatTypeExpr(*p.type)) : "");
            pi.set("label", LspJson::makeString(std::move(pl)));
            paramsArr.push(std::move(pi));
        }
        LspJson sigInfo = LspJson::makeObject();
        sigInfo.set("label", LspJson::makeString(formatAstFnSig(*foundFn, ownerType)));
        sigInfo.set("parameters", std::move(paramsArr));

        LspJson sigs = LspJson::makeArray();
        sigs.push(std::move(sigInfo));
        LspJson res = LspJson::makeObject();
        res.set("signatures", std::move(sigs));
        res.set("activeSignature", LspJson::makeInt(0));
        res.set("activeParameter", LspJson::makeInt(activeParam));
        return res;
    }

    // ---- Document Symbols ----
    LspJson handleDocumentSymbol(const OpenDocument &doc) {
        LspJson syms = LspJson::makeArray();
        const AnalysisSnapshot *snap = doc.current ? doc.current.get() : doc.lastGood.get();
        if (!snap || snap->graph.modules.empty()) return syms;
        const auto &ast = snap->graph.modules[0].ast;
        const auto &sm = snap->sources;

        auto makeSym = [&](std::string name, int64_t kind, Span fullSpan, Span selSpan,
                           std::string detail = "") -> LspJson {
            LspJson s = LspJson::makeObject();
            s.set("name", LspJson::makeString(std::move(name)));
            if (!detail.empty()) s.set("detail", LspJson::makeString(std::move(detail)));
            s.set("kind", LspJson::makeInt(kind));
            const Span safeSel = selSpan.isValid() ? selSpan : fullSpan;
            s.set("range", spanToLspRange(sm, fullSpan));
            s.set("selectionRange", spanToLspRange(sm, safeSel));
            return s;
        };

        for (const auto &c : ast.constants) {
            syms.push(makeSym(c.name, kSymConstant, c.span, c.nameSpan,
                              c.type ? ast::formatTypeExpr(*c.type) : ""));
        }
        for (const auto &st : ast.statics) {
            syms.push(makeSym(st.name, kSymVariable, st.span, st.nameSpan,
                              st.type ? ast::formatTypeExpr(*st.type) : ""));
        }
        for (const auto &rec : ast.records) {
            LspJson s = makeSym(rec.name, kSymStruct, rec.span, rec.nameSpan,
                                rec.isUnion ? "union" : "record");
            LspJson children = LspJson::makeArray();
            for (const auto &f : rec.fields) {
                children.push(makeSym(f.name, kSymField, f.span, f.nameSpan,
                                      f.type ? ast::formatTypeExpr(*f.type) : ""));
            }
            s.set("children", std::move(children));
            syms.push(std::move(s));
        }
        for (const auto &ch : ast.choices) {
            LspJson s = makeSym(ch.name, kSymEnum, ch.span, ch.nameSpan, "choice");
            LspJson children = LspJson::makeArray();
            for (const auto &v : ch.variants) {
                children.push(makeSym(v.name, kSymEnumMember, v.span, v.nameSpan));
            }
            s.set("children", std::move(children));
            syms.push(std::move(s));
        }
        for (const auto &tr : ast.traits) {
            LspJson s = makeSym(tr.name, kSymInterface, tr.span, tr.nameSpan, "trait");
            LspJson children = LspJson::makeArray();
            for (const auto &m : tr.methods) {
                children.push(makeSym(m.name, kSymMethod, m.span, m.nameSpan, formatAstFnSig(m)));
            }
            s.set("children", std::move(children));
            syms.push(std::move(s));
        }
        for (const auto &on : ast.onBlocks) {
            std::string label = "attach " + on.targetType;
            if (on.forTrait.has_value()) {
                label += " : " + on.forTrait->name;
            }
            LspJson s = makeSym(std::move(label), kSymStruct, on.span, on.targetTypeSpan);
            LspJson children = LspJson::makeArray();
            for (const auto &m : on.methods) {
                children.push(
                    makeSym(m.name, kSymMethod, m.span, m.nameSpan, formatAstFnSig(m, on.targetType)));
            }
            s.set("children", std::move(children));
            syms.push(std::move(s));
        }
        for (const auto &fn : ast.functions) {
            syms.push(makeSym(fn.name, kSymFunction, fn.span, fn.nameSpan, formatAstFnSig(fn)));
        }
        for (const auto &t : ast.tests) {
            syms.push(makeSym("test \"" + t.name + "\"", kSymFunction, t.span, t.nameSpan));
        }
        return syms;
    }

    // ---- Formatting ----
    LspJson handleFormatting(const OpenDocument &doc) {
        FormatOptions opts;
        DiagnosticEngine fmtDiags;
        const FormatResult res = formatSource(doc.text, doc.path, fmtDiags, opts);
        if (!res.success || res.formatted == doc.text) {
            return LspJson::makeArray();
        }
        // Compute full-document range.
        uint32_t endLine = 0;
        uint32_t lastLineStart = 0;
        for (size_t i = 0; i < doc.text.size(); ++i) {
            if (doc.text[i] == '\n') {
                ++endLine;
                lastLineStart = static_cast<uint32_t>(i + 1);
            }
        }
        const uint32_t endChar = utf8ByteColToUtf16(
            std::string_view(doc.text).substr(lastLineStart),
            static_cast<uint32_t>(doc.text.size() - lastLineStart));
        LspJson range = LspJson::makeObject();
        range.set("start", makePositionJson(0, 0));
        range.set("end", makePositionJson(endLine, endChar));
        LspJson edit = LspJson::makeObject();
        edit.set("range", std::move(range));
        edit.set("newText", LspJson::makeString(res.formatted));
        LspJson edits = LspJson::makeArray();
        edits.push(std::move(edit));
        return edits;
    }
};

// ============================================================================
// LspServer public methods
// ============================================================================

LspServer::LspServer() : impl_(std::make_unique<Impl>()) {}
LspServer::~LspServer() = default;

void LspServer::setSendCallback(SendCallback cb) {
    impl_->sendCb = std::move(cb);
}

void LspServer::setAllowUnsafeLowLevel(bool allow) noexcept {
    impl_->allowUnsafeLowLevel = allow;
}

std::string LspServer::pathToUri(const std::string &path) {
    std::string norm = path;
    std::replace(norm.begin(), norm.end(), '\\', '/');
    std::string out = "file://";
    if (!norm.empty() && norm[0] != '/') {
        out.push_back('/');
    }
    static constexpr char kHex[] = "0123456789ABCDEF";
    for (size_t i = 0; i < norm.size(); ++i) {
        const unsigned char c = static_cast<unsigned char>(norm[i]);
        const bool keep = std::isalnum(c) != 0 || c == '/' || c == '-' || c == '_' || c == '.' ||
                          c == '~' || (c == ':' && i == 1);
        if (keep) {
            out.push_back(static_cast<char>(c));
        } else {
            out.push_back('%');
            out.push_back(kHex[(c >> 4) & 0xF]);
            out.push_back(kHex[c & 0xF]);
        }
    }
    return out;
}

std::string LspServer::uriToPath(const std::string &uri) {
    std::string_view sv(uri);
    if (sv.rfind("file://", 0) == 0) {
        sv.remove_prefix(7);
        if (sv.rfind("localhost/", 0) == 0) {
            sv.remove_prefix(9);
        }
    }
    std::string decoded;
    decoded.reserve(sv.size());
    for (size_t i = 0; i < sv.size(); ++i) {
        if (sv[i] == '%' && i + 2 < sv.size()) {
            const int hi = hexDigitVal(sv[i + 1]);
            const int lo = hexDigitVal(sv[i + 2]);
            if (hi >= 0 && lo >= 0) {
                decoded.push_back(static_cast<char>((hi << 4) | lo));
                i += 2;
                continue;
            }
        }
        decoded.push_back(sv[i]);
    }
#ifdef _WIN32
    if (decoded.size() >= 3 && decoded[0] == '/' &&
        std::isalpha(static_cast<unsigned char>(decoded[1])) != 0 && decoded[2] == ':') {
        decoded.erase(decoded.begin());
    }
    std::replace(decoded.begin(), decoded.end(), '/', '\\');
#endif
    return decoded;
}

bool LspServer::handleMessage(const LspJson &msg) {
    const std::string method = msg.get("method") ? msg.get("method")->asString() : "";
    const LspJson *id = msg.get("id");
    const LspJson *params = msg.get("params");

    if (method == "initialize") {
        if (params) {
            if (const LspJson *rootUri = params->get("rootUri")) {
                if (rootUri->kind == LspJson::Kind::String && !rootUri->strVal.empty()) {
                    impl_->workspaceRoots.push_back(uriToPath(rootUri->strVal));
                }
            }
            if (const LspJson *folders = params->get("workspaceFolders")) {
                if (folders->kind == LspJson::Kind::Array) {
                    for (const auto &f : folders->arrVal) {
                        if (const LspJson *u = f.get("uri")) {
                            impl_->workspaceRoots.push_back(uriToPath(u->asString()));
                        }
                    }
                }
            }
            if (const LspJson *initOpts = params->get("initializationOptions")) {
                if (const LspJson *ll = initOpts->get("allowUnsafeLowLevel")) {
                    impl_->allowUnsafeLowLevel = ll->asBool(impl_->allowUnsafeLowLevel);
                }
            }
        }
        LspJson caps = LspJson::makeObject();
        caps.set("textDocumentSync", LspJson::makeInt(1)); // Full document sync
        caps.set("hoverProvider", LspJson::makeBool(true));
        caps.set("definitionProvider", LspJson::makeBool(true));
        caps.set("documentSymbolProvider", LspJson::makeBool(true));
        caps.set("documentFormattingProvider", LspJson::makeBool(true));

        LspJson compTriggers = LspJson::makeArray();
        compTriggers.push(LspJson::makeString("."));
        compTriggers.push(LspJson::makeString(":"));
        compTriggers.push(LspJson::makeString("@"));
        LspJson compOpts = LspJson::makeObject();
        compOpts.set("triggerCharacters", std::move(compTriggers));
        caps.set("completionProvider", std::move(compOpts));

        LspJson sigTriggers = LspJson::makeArray();
        sigTriggers.push(LspJson::makeString("("));
        sigTriggers.push(LspJson::makeString(","));
        LspJson sigOpts = LspJson::makeObject();
        sigOpts.set("triggerCharacters", std::move(sigTriggers));
        caps.set("signatureHelpProvider", std::move(sigOpts));

        LspJson serverInfo = LspJson::makeObject();
        serverInfo.set("name", LspJson::makeString("stag-lsp"));
        serverInfo.set("version", LspJson::makeString(STAG_VERSION_STRING));

        LspJson result = LspJson::makeObject();
        result.set("capabilities", std::move(caps));
        result.set("serverInfo", std::move(serverInfo));
        if (id) impl_->sendResponse(*id, std::move(result));
        return true;
    }

    if (method == "initialized") {
        return true;
    }

    if (method == "shutdown") {
        impl_->shutdownRequested = true;
        if (id) impl_->sendResponse(*id, LspJson::makeNull());
        return true;
    }

    if (method == "exit") {
        return false;
    }

    if (method == "textDocument/didOpen" && params) {
        if (const LspJson *td = params->get("textDocument")) {
            OpenDocument doc;
            doc.uri = td->get("uri") ? td->get("uri")->asString() : "";
            doc.path = uriToPath(doc.uri);
            doc.text = td->get("text") ? td->get("text")->asString() : "";
            doc.version = td->get("version") ? td->get("version")->asInt() : 0;
            auto &slot = impl_->docs[doc.uri];
            slot = std::move(doc);
            impl_->analyzeAndPublish(slot);
        }
        return true;
    }

    if (method == "textDocument/didChange" && params) {
        const LspJson *td = params->get("textDocument");
        const LspJson *changes = params->get("contentChanges");
        if (td && changes && changes->kind == LspJson::Kind::Array && !changes->arrVal.empty()) {
            const std::string uri = td->get("uri") ? td->get("uri")->asString() : "";
            auto it = impl_->docs.find(uri);
            if (it != impl_->docs.end()) {
                if (const LspJson *txt = changes->arrVal.back().get("text")) {
                    it->second.text = txt->asString();
                }
                if (const LspJson *ver = td->get("version")) {
                    it->second.version = ver->asInt();
                }
                impl_->analyzeAndPublish(it->second);
            }
        }
        return true;
    }

    if (method == "textDocument/didSave" && params) {
        const LspJson *td = params->get("textDocument");
        if (td) {
            const std::string uri = td->get("uri") ? td->get("uri")->asString() : "";
            auto it = impl_->docs.find(uri);
            if (it != impl_->docs.end()) {
                if (const LspJson *txt = params->get("text")) {
                    if (txt->kind == LspJson::Kind::String) {
                        it->second.text = txt->strVal;
                    }
                }
                impl_->analyzeAndPublish(it->second);
            }
        }
        return true;
    }

    if (method == "textDocument/didClose" && params) {
        if (const LspJson *td = params->get("textDocument")) {
            const std::string uri = td->get("uri") ? td->get("uri")->asString() : "";
            impl_->docs.erase(uri);
            LspJson clr = LspJson::makeObject();
            clr.set("uri", LspJson::makeString(uri));
            clr.set("diagnostics", LspJson::makeArray());
            impl_->sendNotification("textDocument/publishDiagnostics", std::move(clr));
        }
        return true;
    }

    auto lookupDocAndPos = [&](const LspJson *p, const OpenDocument *&docOut, uint32_t &lineOut,
                               uint32_t &charOut) -> bool {
        if (!p) return false;
        const LspJson *td = p->get("textDocument");
        const LspJson *pos = p->get("position");
        if (!td || !pos) return false;
        const std::string uri = td->get("uri") ? td->get("uri")->asString() : "";
        auto it = impl_->docs.find(uri);
        if (it == impl_->docs.end()) return false;
        docOut = &it->second;
        lineOut = static_cast<uint32_t>(std::max<int64_t>(0, pos->get("line") ? pos->get("line")->asInt() : 0));
        charOut = static_cast<uint32_t>(
            std::max<int64_t>(0, pos->get("character") ? pos->get("character")->asInt() : 0));
        return true;
    };

    if (method == "textDocument/hover" && id) {
        const OpenDocument *doc = nullptr;
        uint32_t line0 = 0;
        uint32_t char0 = 0;
        if (lookupDocAndPos(params, doc, line0, char0)) {
            impl_->sendResponse(*id, impl_->handleHover(*doc, line0, char0));
        } else {
            impl_->sendResponse(*id, LspJson::makeNull());
        }
        return true;
    }

    if (method == "textDocument/definition" && id) {
        const OpenDocument *doc = nullptr;
        uint32_t line0 = 0;
        uint32_t char0 = 0;
        if (lookupDocAndPos(params, doc, line0, char0)) {
            impl_->sendResponse(*id, impl_->handleDefinition(*doc, line0, char0));
        } else {
            impl_->sendResponse(*id, LspJson::makeNull());
        }
        return true;
    }

    if (method == "textDocument/completion" && id) {
        const OpenDocument *doc = nullptr;
        uint32_t line0 = 0;
        uint32_t char0 = 0;
        if (lookupDocAndPos(params, doc, line0, char0)) {
            LspJson list = LspJson::makeObject();
            list.set("isIncomplete", LspJson::makeBool(false));
            list.set("items", impl_->handleCompletion(*doc, line0, char0));
            impl_->sendResponse(*id, std::move(list));
        } else {
            impl_->sendResponse(*id, LspJson::makeArray());
        }
        return true;
    }

    if (method == "textDocument/signatureHelp" && id) {
        const OpenDocument *doc = nullptr;
        uint32_t line0 = 0;
        uint32_t char0 = 0;
        if (lookupDocAndPos(params, doc, line0, char0)) {
            impl_->sendResponse(*id, impl_->handleSignatureHelp(*doc, line0, char0));
        } else {
            impl_->sendResponse(*id, LspJson::makeNull());
        }
        return true;
    }

    if (method == "textDocument/documentSymbol" && id) {
        if (params && params->get("textDocument")) {
            const std::string uri = params->get("textDocument")->get("uri")
                                        ? params->get("textDocument")->get("uri")->asString()
                                        : "";
            auto it = impl_->docs.find(uri);
            if (it != impl_->docs.end()) {
                impl_->sendResponse(*id, impl_->handleDocumentSymbol(it->second));
                return true;
            }
        }
        impl_->sendResponse(*id, LspJson::makeArray());
        return true;
    }

    if (method == "textDocument/formatting" && id) {
        if (params && params->get("textDocument")) {
            const std::string uri = params->get("textDocument")->get("uri")
                                        ? params->get("textDocument")->get("uri")->asString()
                                        : "";
            auto it = impl_->docs.find(uri);
            if (it != impl_->docs.end()) {
                impl_->sendResponse(*id, impl_->handleFormatting(it->second));
                return true;
            }
        }
        impl_->sendResponse(*id, LspJson::makeArray());
        return true;
    }

    // Respond gracefully with null to any unknown request that expects an id.
    if (id) {
        impl_->sendResponse(*id, LspJson::makeNull());
    }
    return true;
}

int LspServer::runStdio() {
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
    _setmode(_fileno(stdout), _O_BINARY);
#endif
    setSendCallback([](const LspJson &msg) {
        const std::string payload = msg.stringify();
        const std::string header = "Content-Length: " + std::to_string(payload.size()) + "\r\n\r\n";
        std::fwrite(header.data(), 1, header.size(), stdout);
        std::fwrite(payload.data(), 1, payload.size(), stdout);
        std::fflush(stdout);
    });

    while (true) {
        size_t contentLength = 0;
        bool sawHeader = false;
        std::string line;
        while (true) {
            line.clear();
            int ch = 0;
            while ((ch = std::fgetc(stdin)) != EOF) {
                if (ch == '\n') break;
                if (ch != '\r') line.push_back(static_cast<char>(ch));
            }
            if (ch == EOF && line.empty()) {
                return impl_->shutdownRequested ? 0 : 1;
            }
            if (line.empty()) {
                if (sawHeader) break;
                continue;
            }
            sawHeader = true;
            static constexpr std::string_view kPrefix = "Content-Length:";
            if (line.size() >= kPrefix.size()) {
                bool match = true;
                for (size_t i = 0; i < kPrefix.size(); ++i) {
                    if (std::tolower(static_cast<unsigned char>(line[i])) !=
                        std::tolower(static_cast<unsigned char>(kPrefix[i]))) {
                        match = false;
                        break;
                    }
                }
                if (match) {
                    const char *numStart = line.c_str() + kPrefix.size();
                    while (*numStart == ' ' || *numStart == '\t') ++numStart;
                    contentLength = static_cast<size_t>(std::strtoull(numStart, nullptr, 10));
                }
            }
        }
        if (contentLength == 0 || contentLength > (64U * 1024U * 1024U)) {
            continue;
        }
        std::string body(contentLength, '\0');
        const size_t got = std::fread(body.data(), 1, contentLength, stdin);
        if (got != contentLength) {
            return impl_->shutdownRequested ? 0 : 1;
        }
        auto parsed = LspJson::parse(body);
        if (!parsed) continue;
        if (!handleMessage(*parsed)) {
            return impl_->shutdownRequested ? 0 : 1;
        }
    }
}

} // namespace stag
