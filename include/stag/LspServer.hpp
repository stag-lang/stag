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
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace stag {

// Lightweight RFC 8259 JSON value used internally by `stag-lsp` (no external JSON dependency,
// compatible with `-fno-exceptions`).
struct LspJson {
    enum class Kind : uint8_t {
        Null = 0,
        Bool,
        Int,
        Double,
        String,
        Array,
        Object,
    };

    Kind kind = Kind::Null;
    bool boolVal = false;
    int64_t intVal = 0;
    double doubleVal = 0.0;
    std::string strVal;
    std::vector<LspJson> arrVal;
    std::vector<std::string> objKeys;
    std::vector<LspJson> objVals;

    [[nodiscard]] static LspJson makeNull();
    [[nodiscard]] static LspJson makeBool(bool v);
    [[nodiscard]] static LspJson makeInt(int64_t v);
    [[nodiscard]] static LspJson makeDouble(double v);
    [[nodiscard]] static LspJson makeString(std::string v);
    [[nodiscard]] static LspJson makeArray();
    [[nodiscard]] static LspJson makeObject();

    void push(LspJson elem);
    void set(std::string key, LspJson val);

    [[nodiscard]] const LspJson *get(std::string_view key) const noexcept;
    [[nodiscard]] std::string asString(std::string_view fallback = "") const;
    [[nodiscard]] int64_t asInt(int64_t fallback = 0) const noexcept;
    [[nodiscard]] bool asBool(bool fallback = false) const noexcept;

    [[nodiscard]] std::string stringify() const;
    [[nodiscard]] static std::optional<LspJson> parse(std::string_view text);
};

// Native Stag Language Server implementing LSP 3.17 over JSON-RPC 2.0:
// - Live Diagnostics (Lexer, Parser, Sema, SZSM Memory Analysis, format.json)
// - Intelligent Autocomplete (use kit.*, module., Type., value., scope, keywords)
// - Hover (inferred types, function/method signatures, records, choices, traits, primitives)
// - Go-to-Definition (locals, functions, methods, types, fields, variants, modules & kit.*)
// - Signature Help, Document Symbols, and Document Formatting
class LspServer {
public:
    using SendCallback = std::function<void(const LspJson &)>;

    LspServer();
    ~LspServer();

    LspServer(const LspServer &) = delete;
    LspServer &operator=(const LspServer &) = delete;

    // Set outbound JSON-RPC message sink (used by tests and stdio driver).
    void setSendCallback(SendCallback cb);

    // Enable or disable opt-in low-level systems extensions (`--unsafe`).
    void setAllowUnsafeLowLevel(bool allow) noexcept;

    // Enable or disable legacy indentation/`end` block syntax (`--allow-legacy-blocks`).
    void setAllowLegacyBlocks(bool allow) noexcept;

    // Process a single decoded JSON-RPC message; returns false after `exit` notification.
    bool handleMessage(const LspJson &msg);

    // Run blocking JSON-RPC 2.0 Content-Length loop on stdin/stdout.
    int runStdio();

    [[nodiscard]] static std::string pathToUri(const std::string &path);
    [[nodiscard]] static std::string uriToPath(const std::string &uri);

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace stag
