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

#include "TestFramework.hpp"
#include "stag/LspServer.hpp"

#include <algorithm>
#include <string>
#include <vector>

namespace stag {
namespace {

LspJson makeReq(int64_t id, std::string method, LspJson params) {
    LspJson req = LspJson::makeObject();
    req.set("jsonrpc", LspJson::makeString("2.0"));
    req.set("id", LspJson::makeInt(id));
    req.set("method", LspJson::makeString(std::move(method)));
    req.set("params", std::move(params));
    return req;
}

LspJson makeNotif(std::string method, LspJson params) {
    LspJson n = LspJson::makeObject();
    n.set("jsonrpc", LspJson::makeString("2.0"));
    n.set("method", LspJson::makeString(std::move(method)));
    n.set("params", std::move(params));
    return n;
}

LspJson makeTextDocPos(const std::string &uri, int64_t line, int64_t character) {
    LspJson td = LspJson::makeObject();
    td.set("uri", LspJson::makeString(uri));
    LspJson pos = LspJson::makeObject();
    pos.set("line", LspJson::makeInt(line));
    pos.set("character", LspJson::makeInt(character));
    LspJson p = LspJson::makeObject();
    p.set("textDocument", std::move(td));
    p.set("position", std::move(pos));
    return p;
}

bool completionHasLabel(const LspJson &resp, std::string_view label) {
    const LspJson *res = resp.get("result");
    if (!res) return false;
    const LspJson *items = res->kind == LspJson::Kind::Object ? res->get("items") : res;
    if (!items || items->kind != LspJson::Kind::Array) return false;
    for (const auto &it : items->arrVal) {
        if (const LspJson *lbl = it.get("label")) {
            if (lbl->asString() == label) return true;
        }
    }
    return false;
}

} // namespace

STAG_TEST(lsp_json_roundtrip_and_uri_conversion) {
    const std::string raw = R"({"id":1,"method":"test","ok":true,"arr":[1,-2,3.5,null],"s":"a\nb\u0041"})";
    auto parsed = LspJson::parse(raw);
    STAG_CHECK(parsed.has_value());
    STAG_CHECK_EQ(parsed->get("id")->asInt(), 1);
    STAG_CHECK_EQ(parsed->get("method")->asString(), "test");
    STAG_CHECK(parsed->get("ok")->asBool());
    STAG_CHECK_EQ(parsed->get("s")->asString(), "a\nbA");

    const std::string back = parsed->stringify();
    auto reparsed = LspJson::parse(back);
    STAG_CHECK(reparsed.has_value());
    STAG_CHECK_EQ(reparsed->get("s")->asString(), "a\nbA");

    const std::string uri = LspServer::pathToUri("/tmp/hello world/main.stag");
    STAG_CHECK(uri.find("file://") == 0);
    STAG_CHECK(uri.find("%20") != std::string::npos);
}

STAG_TEST(lsp_live_diagnostics_hover_definition_completion_symbols_and_format) {
    LspServer srv;
    std::vector<LspJson> sent;
    srv.setSendCallback([&](const LspJson &m) { sent.push_back(m); });

    // 1. Initialize
    STAG_CHECK(srv.handleMessage(makeReq(1, "initialize", LspJson::makeObject())));
    STAG_CHECK(!sent.empty());
    const LspJson *caps = sent.back().get("result")->get("capabilities");
    STAG_CHECK(caps != nullptr);
    STAG_CHECK(caps->get("hoverProvider")->asBool());
    STAG_CHECK(caps->get("definitionProvider")->asBool());
    STAG_CHECK(caps->get("documentFormattingProvider")->asBool());

    const std::string uri = LspServer::pathToUri("/virtual/lsp_demo.stag");
    const std::string goodSrc =
        "use kit.json\n"
        "use kit.json (Json)\n"
        "use kit.text (Text)\n"
        "\n"
        "record Point {\n"
        "    x: i64\n"
        "    y: i64\n"
        "}\n"
        "attach Point {\n"
        "    func sum(in self) -> i64 = self.x + self.y\n"
        "}\n"
        "func helper(a: i64, b: i64) -> i64 = a + b\n"
        "\n"
        "func main() -> i32 {\n"
        "    pt := Point { x: 10, y: 32 }\n"
        "    total := helper(pt.sum(), 0)\n"
        "    _res := json.parse(\"{\\\"ok\\\":true}\")\n"
        "    total as i32\n"
        "}\n";

    // 2. Open valid document -> 0 diagnostics
    sent.clear();
    LspJson td = LspJson::makeObject();
    td.set("uri", LspJson::makeString(uri));
    td.set("languageId", LspJson::makeString("stag"));
    td.set("version", LspJson::makeInt(1));
    td.set("text", LspJson::makeString(goodSrc));
    LspJson openP = LspJson::makeObject();
    openP.set("textDocument", std::move(td));
    STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didOpen", std::move(openP))));
    STAG_CHECK(!sent.empty());
    STAG_CHECK_EQ(sent.back().get("method")->asString(), "textDocument/publishDiagnostics");
    STAG_CHECK_EQ(sent.back().get("params")->get("diagnostics")->arrVal.size(), 0U);

    // 3. Hover on local `pt` (line 15: `    total := helper(pt.sum(), 0)`)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(2, "textDocument/hover", makeTextDocPos(uri, 15, 21))));
    STAG_CHECK(!sent.empty());
    const std::string hoverPt = sent.back().get("result")->get("contents")->get("value")->asString();
    STAG_CHECK(hoverPt.find("Point") != std::string::npos);

    // 4. Hover on function call `helper` (line 15, col 15)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(3, "textDocument/hover", makeTextDocPos(uri, 15, 15))));
    const std::string hoverFn = sent.back().get("result")->get("contents")->get("value")->asString();
    STAG_CHECK(hoverFn.find("helper") != std::string::npos);

    // 5. Go-to-Definition on `helper` (line 15, col 15 -> line 11)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(4, "textDocument/definition", makeTextDocPos(uri, 15, 15))));
    const LspJson *defRes = sent.back().get("result");
    STAG_CHECK(defRes != nullptr && defRes->kind == LspJson::Kind::Object);
    STAG_CHECK_EQ(defRes->get("range")->get("start")->get("line")->asInt(), 11);

    // 6. Go-to-Definition on `json.parse` (line 16, col 19 -> opens materialized kit/json.stag!)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(5, "textDocument/definition", makeTextDocPos(uri, 16, 19))));
    const LspJson *kitDef = sent.back().get("result");
    STAG_CHECK(kitDef != nullptr && kitDef->kind == LspJson::Kind::Object);
    STAG_CHECK(kitDef->get("uri")->asString().find("json.stag") != std::string::npos);

    // 7. Document Symbols
    sent.clear();
    LspJson symP = LspJson::makeObject();
    LspJson symTd = LspJson::makeObject();
    symTd.set("uri", LspJson::makeString(uri));
    symP.set("textDocument", std::move(symTd));
    STAG_CHECK(srv.handleMessage(makeReq(6, "textDocument/documentSymbol", std::move(symP))));
    STAG_CHECK(sent.back().get("result")->arrVal.size() >= 4U);

    // 8. Signature Help on `helper(pt.sum(), 0)` (after comma at col 30 -> activeParameter = 1)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(7, "textDocument/signatureHelp", makeTextDocPos(uri, 15, 30))));
    const LspJson *sigRes = sent.back().get("result");
    STAG_CHECK(sigRes != nullptr && sigRes->kind == LspJson::Kind::Object);
    STAG_CHECK_EQ(sigRes->get("activeParameter")->asInt(), 1);

    // 9. Dot completion mid-edit: edit file to `    pt.` -> uses lastGood HIR snapshot!
    const std::string dotEditSrc =
        "use kit.json\n"
        "use kit.json (Json)\n"
        "use kit.text (Text)\n"
        "\n"
        "record Point {\n"
        "    x: i64\n"
        "    y: i64\n"
        "}\n"
        "attach Point {\n"
        "    func sum(in self) -> i64 = self.x + self.y\n"
        "}\n"
        "func helper(a: i64, b: i64) -> i64 = a + b\n"
        "\n"
        "func main() -> i32 {\n"
        "    pt := Point { x: 10, y: 32 }\n"
        "    pt.\n"
        "    json.\n"
        "    Json.\n"
        "    0i32\n"
        "}\n";
    sent.clear();
    LspJson chTd = LspJson::makeObject();
    chTd.set("uri", LspJson::makeString(uri));
    chTd.set("version", LspJson::makeInt(2));
    LspJson chObj = LspJson::makeObject();
    chObj.set("text", LspJson::makeString(dotEditSrc));
    LspJson chArr = LspJson::makeArray();
    chArr.push(std::move(chObj));
    LspJson chP = LspJson::makeObject();
    chP.set("textDocument", std::move(chTd));
    chP.set("contentChanges", std::move(chArr));
    STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didChange", std::move(chP))));
    // Live diagnostics emitted on broken edit!
    STAG_CHECK(!sent.empty());
    STAG_CHECK(!sent.back().get("params")->get("diagnostics")->arrVal.empty());

    // Value dot completion (`pt.` -> `x`, `y`, `sum`)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(8, "textDocument/completion", makeTextDocPos(uri, 15, 7))));
    STAG_CHECK(completionHasLabel(sent.back(), "x"));
    STAG_CHECK(completionHasLabel(sent.back(), "y"));
    STAG_CHECK(completionHasLabel(sent.back(), "sum"));

    // Module dot completion (`json.` -> `parse`, `validate`, `Json`)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(9, "textDocument/completion", makeTextDocPos(uri, 16, 9))));
    STAG_CHECK(completionHasLabel(sent.back(), "parse"));
    STAG_CHECK(completionHasLabel(sent.back(), "validate"));

    // Type/Choice static dot completion (`Json.` -> `Null`, `Int`, `object`)
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(10, "textDocument/completion", makeTextDocPos(uri, 17, 9))));
    STAG_CHECK(completionHasLabel(sent.back(), "Null"));
    STAG_CHECK(completionHasLabel(sent.back(), "Int"));
    STAG_CHECK(completionHasLabel(sent.back(), "object"));

    // 10. Formatting on unformatted buffer
    const std::string uglySrc = "func main()->i32{\n    x:=1+2\n    x as i32\n}\n";
    LspJson fmtTd = LspJson::makeObject();
    fmtTd.set("uri", LspJson::makeString(uri));
    fmtTd.set("version", LspJson::makeInt(3));
    LspJson fmtObj = LspJson::makeObject();
    fmtObj.set("text", LspJson::makeString(uglySrc));
    LspJson fmtArr = LspJson::makeArray();
    fmtArr.push(std::move(fmtObj));
    LspJson fmtCh = LspJson::makeObject();
    fmtCh.set("textDocument", std::move(fmtTd));
    fmtCh.set("contentChanges", std::move(fmtArr));
    STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didChange", std::move(fmtCh))));

    sent.clear();
    LspJson fmtP = LspJson::makeObject();
    LspJson fmtDoc = LspJson::makeObject();
    fmtDoc.set("uri", LspJson::makeString(uri));
    fmtP.set("textDocument", std::move(fmtDoc));
    STAG_CHECK(srv.handleMessage(makeReq(11, "textDocument/formatting", std::move(fmtP))));
    STAG_CHECK_EQ(sent.back().get("result")->arrVal.size(), 1U);
    const std::string formatted = sent.back().get("result")->arrVal[0].get("newText")->asString();
    STAG_CHECK(formatted.find("func main() -> i32 {") != std::string::npos);

    // 10b. Optimization hint live warning (W6001), `@` completion, and `@inline` hover
    const std::string hintSrc =
        "@inline\n"
        "func rec(n: i64) -> i64 {\n"
        "    if n <= 0 { return 0 }\n"
        "    rec(n - 1)\n"
        "}\n"
        "@par\n"
        "func main() -> i32 = rec(3) as i32\n";
    {
        LspJson hTd = LspJson::makeObject();
        hTd.set("uri", LspJson::makeString(uri));
        hTd.set("version", LspJson::makeInt(4));
        LspJson hObj = LspJson::makeObject();
        hObj.set("text", LspJson::makeString(hintSrc));
        LspJson hArr = LspJson::makeArray();
        hArr.push(std::move(hObj));
        LspJson hCh = LspJson::makeObject();
        hCh.set("textDocument", std::move(hTd));
        hCh.set("contentChanges", std::move(hArr));
        sent.clear();
        STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didChange", std::move(hCh))));

        // Hover on `@inline` (line 0, col 3)
        sent.clear();
        STAG_CHECK(srv.handleMessage(makeReq(13, "textDocument/hover", makeTextDocPos(uri, 0, 3))));
        const std::string hVal =
            sent.back().get("result")->get("contents")->get("value")->asString();
        STAG_CHECK(hVal.find("@inline") != std::string::npos);

        // Completion on `@par` (line 5, col 4)
        sent.clear();
        STAG_CHECK(
            srv.handleMessage(makeReq(14, "textDocument/completion", makeTextDocPos(uri, 5, 4))));
        STAG_CHECK(completionHasLabel(sent.back(), "parallel"));
        STAG_CHECK(completionHasLabel(sent.back(), "inline"));
        STAG_CHECK(completionHasLabel(sent.back(), "vectorize"));
        STAG_CHECK(completionHasLabel(sent.back(), "trusted"));
        STAG_CHECK(completionHasLabel(sent.back(), "critical"));
        STAG_CHECK(completionHasLabel(sent.back(), "assert"));
        STAG_CHECK(completionHasLabel(sent.back(), "nonnull"));
        STAG_CHECK(completionHasLabel(sent.back(), "bounds"));
        STAG_CHECK(completionHasLabel(sent.back(), "disjoint"));
    }
    // Live W6001 diagnostic when file parses cleanly with suspicious `@inline` on recursive fn
    {
        const std::string validHintSrc =
            "@inline\n"
            "func rec(n: i64) -> i64 {\n"
            "    if n <= 0 { return 0 }\n"
            "    rec(n - 1)\n"
            "}\n"
            "func main() -> i32 = rec(3) as i32\n";
        LspJson hTd = LspJson::makeObject();
        hTd.set("uri", LspJson::makeString(uri));
        hTd.set("version", LspJson::makeInt(5));
        LspJson hObj = LspJson::makeObject();
        hObj.set("text", LspJson::makeString(validHintSrc));
        LspJson hArr = LspJson::makeArray();
        hArr.push(std::move(hObj));
        LspJson hCh = LspJson::makeObject();
        hCh.set("textDocument", std::move(hTd));
        hCh.set("contentChanges", std::move(hArr));
        sent.clear();
        STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didChange", std::move(hCh))));
        bool sawW6001 = false;
        for (const auto &d : sent.back().get("params")->get("diagnostics")->arrVal) {
            if (const auto *code = d.get("code"); code && code->asString() == "W6001") {
                sawW6001 = true;
            }
        }
        STAG_CHECK(sawW6001);
    }

    // 10b. `use kit.` and selective `use kit.io (` completions
    {
        const std::string useKitSrc = "use kit.\nfunc main() -> i32 = 0\n";
        LspJson uTd = LspJson::makeObject();
        uTd.set("uri", LspJson::makeString(uri));
        uTd.set("version", LspJson::makeInt(6));
        LspJson uObj = LspJson::makeObject();
        uObj.set("text", LspJson::makeString(useKitSrc));
        LspJson uArr = LspJson::makeArray();
        uArr.push(std::move(uObj));
        LspJson uCh = LspJson::makeObject();
        uCh.set("textDocument", std::move(uTd));
        uCh.set("contentChanges", std::move(uArr));
        STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didChange", std::move(uCh))));
        sent.clear();
        STAG_CHECK(srv.handleMessage(makeReq(13, "textDocument/completion", makeTextDocPos(uri, 0, 8))));
        STAG_CHECK(completionHasLabel(sent.back(), "io"));
        STAG_CHECK(completionHasLabel(sent.back(), "json"));
        STAG_CHECK(completionHasLabel(sent.back(), "list"));

        const std::string selSrc = "use kit.io (\nfunc main() -> i32 = 0\n";
        LspJson sTd = LspJson::makeObject();
        sTd.set("uri", LspJson::makeString(uri));
        sTd.set("version", LspJson::makeInt(7));
        LspJson sObj = LspJson::makeObject();
        sObj.set("text", LspJson::makeString(selSrc));
        LspJson sArr = LspJson::makeArray();
        sArr.push(std::move(sObj));
        LspJson sCh = LspJson::makeObject();
        sCh.set("textDocument", std::move(sTd));
        sCh.set("contentChanges", std::move(sArr));
        STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didChange", std::move(sCh))));
        sent.clear();
        STAG_CHECK(srv.handleMessage(makeReq(14, "textDocument/completion", makeTextDocPos(uri, 0, 12))));
        STAG_CHECK(completionHasLabel(sent.back(), "Console"));
    }

    // 11. Shutdown + exit
    STAG_CHECK(srv.handleMessage(makeReq(12, "shutdown", LspJson::makeNull())));
    STAG_CHECK(!srv.handleMessage(makeNotif("exit", LspJson::makeNull())));
}

STAG_TEST(lsp_lowlevel_mode_diagnostics_hover_and_completion) {
    LspServer srv;
    srv.setAllowUnsafeLowLevel(true);
    std::vector<LspJson> sent;
    srv.setSendCallback([&](const LspJson &m) { sent.push_back(m); });

    STAG_CHECK(srv.handleMessage(makeReq(1, "initialize", LspJson::makeObject())));

    const std::string uri = LspServer::pathToUri("/virtual/ll_lsp.stag");
    const std::string src =
        "func kernel(@noalias dst: *mut f32, @restrict src: *f32) {\n"
        "    v := simd_load[vec[4]f32](src)\n"
        "    simd_store(dst, v)\n"
        "}\n"
        "func main() -> i32 {\n"
        "    a := simd_splat[vec[4]i32](1i32)\n"
        "    return simd_reduce_add(a)\n"
        "}\n";

    LspJson td = LspJson::makeObject();
    td.set("uri", LspJson::makeString(uri));
    td.set("languageId", LspJson::makeString("stag"));
    td.set("version", LspJson::makeInt(1));
    td.set("text", LspJson::makeString(src));
    LspJson openP = LspJson::makeObject();
    openP.set("textDocument", std::move(td));
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeNotif("textDocument/didOpen", std::move(openP))));
    STAG_REQUIRE(!sent.empty());
    // Zero errors under allowUnsafeLowLevel=true!
    STAG_CHECK(sent.back().get("params")->get("diagnostics")->arrVal.empty());

    // Hover on `simd_load` and `@noalias`
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(2, "textDocument/hover", makeTextDocPos(uri, 1, 12))));
    STAG_REQUIRE(!sent.empty());
    const LspJson *hRes = sent.back().get("result");
    STAG_REQUIRE(hRes != nullptr && hRes->get("contents") != nullptr);
    STAG_CHECK(hRes->get("contents")->get("value")->asString().find("simd_load") != std::string::npos);

    // Completions include low-level intrinsics & @noalias/@musttail
    sent.clear();
    STAG_CHECK(srv.handleMessage(makeReq(3, "textDocument/completion", makeTextDocPos(uri, 6, 4))));
    STAG_CHECK(completionHasLabel(sent.back(), "simd_fma"));
    STAG_CHECK(completionHasLabel(sent.back(), "atomic_cas"));
    STAG_CHECK(completionHasLabel(sent.back(), "ct_select"));
    STAG_CHECK(completionHasLabel(sent.back(), "dispatch"));

    // Verify default (disabled) server emits E7001 on the same low-level source
    LspServer gatedSrv;
    std::vector<LspJson> gatedSent;
    gatedSrv.setSendCallback([&](const LspJson &m) { gatedSent.push_back(m); });
    STAG_CHECK(gatedSrv.handleMessage(makeReq(1, "initialize", LspJson::makeObject())));
    LspJson td2 = LspJson::makeObject();
    td2.set("uri", LspJson::makeString(uri));
    td2.set("languageId", LspJson::makeString("stag"));
    td2.set("version", LspJson::makeInt(1));
    td2.set("text", LspJson::makeString(src));
    LspJson openP2 = LspJson::makeObject();
    openP2.set("textDocument", std::move(td2));
    gatedSent.clear();
    STAG_CHECK(gatedSrv.handleMessage(makeNotif("textDocument/didOpen", std::move(openP2))));
    bool sawE7001 = false;
    for (const auto &d : gatedSent.back().get("params")->get("diagnostics")->arrVal) {
        if (const auto *code = d.get("code"); code && code->asString() == "E7001") {
            sawE7001 = true;
        }
    }
    STAG_CHECK(sawE7001);
}

} // namespace stag
