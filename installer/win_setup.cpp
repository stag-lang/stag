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

// Stag Toolchain Windows Installer (portable pure Win32 GDI GUI + silent CLI mode).
// Uses only standard Win32 GDI/ComCtl32/Shell32 APIs (Windows 7/8/10/11 compatible)
// and zero external runtime DLLs when linked with -static-libstdc++ -static-libgcc.
#ifndef UNICODE
#define UNICODE
#endif
#ifndef _UNICODE
#define _UNICODE
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif

#include "bundle_format.hpp"

#include <windows.h>
#include <commctrl.h>
#include <shellapi.h>
#include <shlobj.h>

#include <algorithm>
#include <cctype>
#include <cwctype>
#include <filesystem>
#include <fstream>
#include <functional>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

constexpr int kIdPathEdit = 101;
constexpr int kIdBrowseBtn = 102;
constexpr int kIdChkPath = 103;
constexpr int kIdChkLsp = 104;
constexpr int kIdStatus = 106;
constexpr int kIdInstallBtn = 107;
constexpr int kIdCancelBtn = 108;
constexpr int kIdCardLblDir = 109;
constexpr int kIdCardLblComp = 110;
constexpr int kIdCardHintDir = 111;
constexpr int kIdCardHintComp = 112;

constexpr UINT kMsgProgress = WM_APP + 1;
constexpr UINT kMsgDone = WM_APP + 2;

// Color palette (slate & warm amber matching the Stag emblem)
constexpr COLORREF kColBg = RGB(241, 245, 249);          // #F1F5F9
constexpr COLORREF kColCard = RGB(255, 255, 255);        // #FFFFFF
constexpr COLORREF kColCardBorder = RGB(203, 213, 225);  // #CBD5E1
constexpr COLORREF kColHeaderTop = RGB(15, 23, 42);      // #0F172A
constexpr COLORREF kColHeaderBot = RGB(30, 41, 59);      // #1E293B
constexpr COLORREF kColAccent = RGB(217, 119, 6);        // #D97706
constexpr COLORREF kColAccentHover = RGB(180, 83, 9);    // #B45309
constexpr COLORREF kColAccentPress = RGB(146, 64, 14);   // #92400E
constexpr COLORREF kColAccentLight = RGB(245, 158, 11);  // #F59E0B
constexpr COLORREF kColSuccess = RGB(21, 128, 61);       // #15803D
constexpr COLORREF kColError = RGB(185, 28, 28);         // #B91C1C
constexpr COLORREF kColTextPrimary = RGB(15, 23, 42);    // #0F172A
constexpr COLORREF kColTextMuted = RGB(71, 85, 105);     // #475569
constexpr COLORREF kColTextOnDark = RGB(248, 250, 252);  // #F8FAFC
constexpr COLORREF kColSubOnDark = RGB(148, 163, 184);   // #94A3B8
constexpr COLORREF kColTrack = RGB(226, 232, 240);       // #E2E8F0
constexpr COLORREF kColBtnSecBg = RGB(255, 255, 255);    // #FFFFFF
constexpr COLORREF kColBtnSecHover = RGB(248, 250, 252); // #F8FAFC
constexpr COLORREF kColBtnSecPress = RGB(226, 232, 240); // #E2E8F0
constexpr COLORREF kColDisabledBg = RGB(203, 213, 225);  // #CBD5E1
constexpr COLORREF kColDisabledTxt = RGB(100, 116, 139); // #64748B

struct AppState {
    std::wstring selfPath;
    std::wstring version = L"0.2.1";
    std::wstring existingVersion;
    bool isUpgrade = false;
    bool installing = false;
    bool finished = false;
    bool installOk = false;
    int progressPct = 0;
    int dpi = 96;

    HWND hwnd = nullptr;
    HWND hPathEdit = nullptr;
    HWND hBrowseBtn = nullptr;
    HWND hChkPath = nullptr;
    HWND hChkLsp = nullptr;
    HWND hStatus = nullptr;
    HWND hInstallBtn = nullptr;
    HWND hCancelBtn = nullptr;
    HWND hoveredBtn = nullptr;

    RECT rcCardDir{};
    RECT rcCardComp{};
    RECT rcProgressBar{};
    RECT rcProgressLabel{};

    HFONT fTitle = nullptr;
    HFONT fBadge = nullptr;
    HFONT fSub = nullptr;
    HFONT fSection = nullptr;
    HFONT fBody = nullptr;
    HFONT fSmall = nullptr;
    HFONT fBtnBold = nullptr;
    HBRUSH brBg = nullptr;
    HBRUSH brCard = nullptr;

    std::wstring lastStatus;
};

AppState g;

int S(int px) noexcept {
    return MulDiv(px, g.dpi, 96);
}

std::wstring utf8ToWide(const std::string &s) {
    if (s.empty()) return {};
    const int n = MultiByteToWideChar(CP_UTF8, 0, s.data(), static_cast<int>(s.size()), nullptr, 0);
    if (n <= 0) return {};
    std::wstring out(static_cast<size_t>(n), L'\0');
    MultiByteToWideChar(CP_UTF8, 0, s.data(), static_cast<int>(s.size()), out.data(), n);
    return out;
}

std::wstring getEnvWide(const wchar_t *name) {
    DWORD sz = GetEnvironmentVariableW(name, nullptr, 0);
    if (sz == 0) return {};
    std::wstring val(sz, L'\0');
    DWORD got = GetEnvironmentVariableW(name, val.data(), sz);
    val.resize(got);
    return val;
}

std::wstring readRegString(HKEY root, const wchar_t *subkey, const wchar_t *valName) {
    HKEY hk = nullptr;
    if (RegOpenKeyExW(root, subkey, 0, KEY_READ, &hk) != ERROR_SUCCESS) return {};
    DWORD type = 0;
    DWORD cb = 0;
    std::wstring res;
    if (RegQueryValueExW(hk, valName, nullptr, &type, nullptr, &cb) == ERROR_SUCCESS &&
        (type == REG_SZ || type == REG_EXPAND_SZ) && cb >= sizeof(wchar_t)) {
        res.resize(cb / sizeof(wchar_t));
        if (RegQueryValueExW(hk, valName, nullptr, &type, reinterpret_cast<LPBYTE>(res.data()),
                             &cb) == ERROR_SUCCESS) {
            while (!res.empty() && res.back() == L'\0') res.pop_back();
        } else {
            res.clear();
        }
    }
    RegCloseKey(hk);
    return res;
}

bool writeRegString(HKEY root, const wchar_t *subkey, const wchar_t *valName,
                    const std::wstring &val, DWORD regType = REG_SZ) {
    HKEY hk = nullptr;
    if (RegCreateKeyExW(root, subkey, 0, nullptr, 0, KEY_WRITE, nullptr, &hk, nullptr) !=
        ERROR_SUCCESS) {
        return false;
    }
    const DWORD bytes = static_cast<DWORD>((val.size() + 1) * sizeof(wchar_t));
    const LONG rc = RegSetValueExW(hk, valName, 0, regType,
                                   reinterpret_cast<const BYTE *>(val.c_str()), bytes);
    RegCloseKey(hk);
    return rc == ERROR_SUCCESS;
}

std::wstring readInstalledVersionAt(const fs::path &dir) {
    std::ifstream ifs(dir / "VERSION");
    if (!ifs) return {};
    std::string line;
    std::getline(ifs, line);
    while (!line.empty() && (line.back() == '\r' || line.back() == '\n' || line.back() == ' ')) {
        line.pop_back();
    }
    return utf8ToWide(line);
}

std::wstring toLowerW(std::wstring s) {
    for (wchar_t &c : s) c = static_cast<wchar_t>(std::towlower(c));
    return s;
}

std::wstring trimTrailingSlashes(std::wstring s) {
    while (s.size() > 3 && (s.back() == L'\\' || s.back() == L'/')) s.pop_back();
    return s;
}

// Search live PATH (and User PATH in registry) for an existing stagc.exe installation prefix.
std::wstring detectExistingPrefixFromPath() {
    auto prefixFromExe = [](const fs::path &exeP) -> std::wstring {
        std::error_code ec;
        if (!fs::is_regular_file(exeP, ec)) return {};
        const fs::path binDir = exeP.parent_path();
        if (toLowerW(binDir.filename().wstring()) == L"bin") {
            return trimTrailingSlashes(binDir.parent_path().wstring());
        }
        return {};
    };

    // 1. Check User PATH directly from registry first (reflects latest saved PATH even without restart).
    const std::wstring userPath = readRegString(HKEY_CURRENT_USER, L"Environment", L"Path");
    size_t pos = 0;
    while (pos <= userPath.size()) {
        size_t semi = userPath.find(L';', pos);
        if (semi == std::wstring::npos) semi = userPath.size();
        const std::wstring seg = userPath.substr(pos, semi - pos);
        if (!seg.empty()) {
            std::wstring pfx = prefixFromExe(fs::path(seg) / L"stagc.exe");
            if (!pfx.empty()) return pfx;
        }
        if (semi == userPath.size()) break;
        pos = semi + 1;
    }

    // 2. Fall back to SearchPathW across the process's active PATH.
    wchar_t found[MAX_PATH] = {};
    if (SearchPathW(nullptr, L"stagc.exe", nullptr, MAX_PATH, found, nullptr) > 0) {
        std::wstring pfx = prefixFromExe(fs::path(found));
        if (!pfx.empty()) return pfx;
    }
    return {};
}

std::wstring findShadowingSystemStagc(const std::wstring &newBinDir) {
    const std::wstring sysPath = readRegString(
        HKEY_LOCAL_MACHINE,
        L"SYSTEM\\CurrentControlSet\\Control\\Session Manager\\Environment", L"Path");
    const std::wstring normNew = toLowerW(trimTrailingSlashes(newBinDir));
    size_t pos = 0;
    while (pos <= sysPath.size()) {
        size_t semi = sysPath.find(L';', pos);
        if (semi == std::wstring::npos) semi = sysPath.size();
        const std::wstring seg = sysPath.substr(pos, semi - pos);
        if (!seg.empty()) {
            std::error_code ec;
            const fs::path exeP = fs::path(seg) / L"stagc.exe";
            if (fs::is_regular_file(exeP, ec) &&
                toLowerW(trimTrailingSlashes(seg)) != normNew) {
                return exeP.wstring();
            }
        }
        if (semi == sysPath.size()) break;
        pos = semi + 1;
    }
    return {};
}

std::wstring defaultInstallDir() {
    // 1. Prefer the actual existing installation found on PATH so upgrades always overwrite it.
    const std::wstring pathPrefix = detectExistingPrefixFromPath();
    if (!pathPrefix.empty()) return pathPrefix;

    // 2. Otherwise use the recorded registry InstallDir ONLY if stagc.exe actually exists there.
    const std::wstring existing = readRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"InstallDir");
    if (!existing.empty()) {
        std::error_code ec;
        if (fs::is_regular_file(fs::path(existing) / L"bin" / L"stagc.exe", ec)) {
            return trimTrailingSlashes(existing);
        }
    }

    // 3. Default per-user installation prefix.
    std::wstring localApp = getEnvWide(L"LOCALAPPDATA");
    if (!localApp.empty()) return localApp + L"\\Stag";
    return L"C:\\Stag";
}

bool addDirToUserPath(const std::wstring &binDir, const std::wstring &oldBinDir) {
    const std::wstring cur = readRegString(HKEY_CURRENT_USER, L"Environment", L"Path");
    std::vector<std::wstring> parts;
    size_t pos = 0;
    while (pos <= cur.size()) {
        size_t semi = cur.find(L';', pos);
        if (semi == std::wstring::npos) semi = cur.size();
        std::wstring seg = cur.substr(pos, semi - pos);
        if (!seg.empty()) parts.push_back(std::move(seg));
        if (semi == cur.size()) break;
        pos = semi + 1;
    }

    const std::wstring normNew = toLowerW(trimTrailingSlashes(binDir));
    const std::wstring normOld =
        oldBinDir.empty() ? L"" : toLowerW(trimTrailingSlashes(oldBinDir));
    std::vector<std::wstring> cleaned;
    // Place the newly installed Stag bin directory first in User PATH so it always takes precedence
    // over any older user-level toolchain entries.
    cleaned.push_back(binDir);
    for (const auto &p : parts) {
        const std::wstring np = toLowerW(trimTrailingSlashes(p));
        if (np == normNew) {
            continue; // already placed at front
        }
        if (!normOld.empty() && np == normOld) {
            continue; // remove stale old Stag bin path on prefix move
        }
        // Remove any other User PATH entry that points to a different (stale) Stag installation
        // or a deleted temporary Stag directory.
        std::error_code ec;
        if (fs::is_regular_file(fs::path(p) / L"stagc.exe", ec)) {
            continue;
        }
        if (!fs::exists(fs::path(p), ec) &&
            (np.find(L"\\stag\\bin") != std::wstring::npos ||
             np.find(L"stag_inst_") != std::wstring::npos)) {
            continue;
        }
        cleaned.push_back(p);
    }

    std::wstring joined;
    for (size_t i = 0; i < cleaned.size(); ++i) {
        if (i > 0) joined.push_back(L';');
        joined += cleaned[i];
    }

    if (!writeRegString(HKEY_CURRENT_USER, L"Environment", L"Path", joined, REG_EXPAND_SZ)) {
        return false;
    }
    DWORD_PTR res = 0;
    SendMessageTimeoutW(HWND_BROADCAST, WM_SETTINGCHANGE, 0,
                        reinterpret_cast<LPARAM>(L"Environment"), SMTO_ABORTIFHUNG, 2000, &res);
    return true;
}

bool performInstall(const std::wstring &installDirW, bool updatePath, bool installLsp,
                    std::wstring &statusOut,
                    std::function<void(int, const std::wstring &)> onProgress,
                    bool updateRegistry = true) {
    std::ifstream ifs(fs::path(g.selfPath), std::ios::binary);
    if (!ifs) {
        statusOut = L"Cannot open installer executable.";
        return false;
    }

    stag_inst::BundleIndex index;
    std::string err;
    if (!stag_inst::readBundleIndex(ifs, index, err)) {
        statusOut = utf8ToWide(err);
        return false;
    }

    const fs::path targetDir(installDirW);
    std::error_code ec;
    fs::create_directories(targetDir, ec);
    if (ec) {
        statusOut = L"Cannot create installation directory: " + installDirW;
        return false;
    }

    const std::wstring prevDir = readRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"InstallDir");
    const size_t total = index.entries.size();
    for (size_t i = 0; i < total; ++i) {
        const auto &e = index.entries[i];
        if (!installLsp && (e.relPath == "bin/stag-lsp.exe" || e.relPath == "bin/stag-lsp")) {
            continue;
        }
        const int pct = static_cast<int>(((i + 1) * 88) / std::max<size_t>(1, total));
        if (onProgress) {
            onProgress(pct, L"Extracting " + utf8ToWide(e.relPath) + L"...");
        }
        const fs::path dst = targetDir / fs::path(e.relPath);
        if (!stag_inst::extractBundleEntry(ifs, e, dst, err)) {
            statusOut = utf8ToWide(err);
            return false;
        }
    }

    // Write VERSION file + registry metadata so future runs detect Upgrade automatically.
    {
        std::ofstream vofs(targetDir / "VERSION", std::ios::binary | std::ios::trunc);
        vofs << index.version << "\n";
    }
    if (updateRegistry) {
        writeRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"InstallDir", installDirW);
        writeRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"Version",
                       utf8ToWide(index.version));
    }

    if (updatePath) {
        if (onProgress) onProgress(95, L"Updating user PATH environment variable...");
        const std::wstring oldBin = prevDir.empty() ? L"" : (prevDir + L"\\bin");
        addDirToUserPath(installDirW + L"\\bin", oldBin);
    }

    if (onProgress) onProgress(100, L"Installation complete.");
    statusOut = (g.isUpgrade ? L"Upgraded Stag to " : L"Installed Stag ") +
                utf8ToWide(index.version) + L" in " + installDirW +
                (installLsp ? L" (stagc + stag-lsp)." : L" (stagc).") +
                L" Open a new terminal and run `stagc --version`.";
    const std::wstring shadow = findShadowingSystemStagc(installDirW + L"\\bin");
    if (!shadow.empty()) {
        statusOut += L" Note: System PATH also contains " + shadow + L".";
    }
    return true;
}

void invalidateProgressArea() {
    if (!g.hwnd) return;
    RECT rc;
    UnionRect(&rc, &g.rcProgressBar, &g.rcProgressLabel);
    InflateRect(&rc, S(4), S(4));
    InvalidateRect(g.hwnd, &rc, FALSE);
}

void refreshUpgradeDetection(const std::wstring &dirW) {
    const fs::path p(dirW);
    std::wstring prev = readInstalledVersionAt(p);
    if (prev.empty()) {
        const std::wstring regVer = readRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"Version");
        const std::wstring regDir = readRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"InstallDir");
        if (!regVer.empty() && !regDir.empty() && fs::exists(fs::path(regDir) / "bin" / "stagc.exe")) {
            prev = regVer;
        }
    }
    g.existingVersion = prev;
    g.isUpgrade = !prev.empty();
    if (g.hInstallBtn) {
        SetWindowTextW(g.hInstallBtn, g.isUpgrade ? L"Upgrade" : L"Install");
        InvalidateRect(g.hInstallBtn, nullptr, FALSE);
    }
    if (g.hStatus && !g.installing && !g.finished) {
        if (g.isUpgrade) {
            SetWindowTextW(g.hStatus,
                           (L"Existing installation detected (v" + g.existingVersion +
                            L") - ready to upgrade to v" + g.version + L".")
                               .c_str());
        } else {
            SetWindowTextW(g.hStatus,
                           (L"Ready to install Stag " + g.version + L" (stagc and optional stag-lsp).")
                               .c_str());
        }
    }
}

void browseForInstallDir(HWND hwnd) {
    BROWSEINFOW bi{};
    bi.hwndOwner = hwnd;
    bi.lpszTitle = L"Select installation folder for Stag";
    bi.ulFlags = BIF_RETURNONLYFSDIRS | BIF_NEWDIALOGSTYLE;
    LPITEMIDLIST pidl = SHBrowseForFolderW(&bi);
    if (pidl) {
        wchar_t buf[MAX_PATH] = {};
        if (SHGetPathFromIDListW(pidl, buf)) {
            std::wstring chosen(buf);
            if (toLowerW(chosen).find(L"\\stag") == std::wstring::npos) {
                if (!chosen.empty() && chosen.back() != L'\\') chosen.push_back(L'\\');
                chosen += L"Stag";
            }
            SetWindowTextW(g.hPathEdit, chosen.c_str());
            refreshUpgradeDetection(chosen);
        }
        CoTaskMemFree(pidl);
    }
}

struct InstallThreadArgs {
    std::wstring dirW;
    bool doPath = true;
    bool doLsp = true;
    HWND hwnd = nullptr;
};

DWORD WINAPI installWorkerProc(LPVOID param) {
    auto *args = static_cast<InstallThreadArgs *>(param);
    std::wstring finalMsg;
    const bool ok = performInstall(
        args->dirW, args->doPath, args->doLsp, finalMsg,
        [hwnd = args->hwnd](int pct, const std::wstring &st) {
            auto *copy = new std::wstring(st);
            PostMessageW(hwnd, kMsgProgress, static_cast<WPARAM>(pct),
                         reinterpret_cast<LPARAM>(copy));
        });
    g.installOk = ok;
    g.lastStatus = finalMsg;
    PostMessageW(args->hwnd, kMsgDone, ok ? 1 : 0, 0);
    delete args;
    return 0;
}

// Lightweight button hover tracking subclass (portable across all Windows versions via ComCtl32).
LRESULT CALLBACK hoverBtnSubclassProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp, UINT_PTR,
                                      DWORD_PTR) {
    if (msg == WM_MOUSEMOVE) {
        if (g.hoveredBtn != hwnd) {
            g.hoveredBtn = hwnd;
            TRACKMOUSEEVENT tme{};
            tme.cbSize = sizeof(tme);
            tme.dwFlags = TME_LEAVE;
            tme.hwndTrack = hwnd;
            TrackMouseEvent(&tme);
            InvalidateRect(hwnd, nullptr, FALSE);
        }
    } else if (msg == WM_MOUSELEAVE) {
        if (g.hoveredBtn == hwnd) {
            g.hoveredBtn = nullptr;
            InvalidateRect(hwnd, nullptr, FALSE);
        }
    }
    return DefSubclassProc(hwnd, msg, wp, lp);
}

void drawRoundedBox(HDC hdc, const RECT &rc, int radius, COLORREF fill, COLORREF border,
                    int borderWidth = 1) {
    HBRUSH hBr = CreateSolidBrush(fill);
    HPEN hPen = CreatePen(PS_SOLID, borderWidth, border);
    HGDIOBJ oldBr = SelectObject(hdc, hBr);
    HGDIOBJ oldPen = SelectObject(hdc, hPen);
    RoundRect(hdc, rc.left, rc.top, rc.right, rc.bottom, radius, radius);
    SelectObject(hdc, oldBr);
    SelectObject(hdc, oldPen);
    DeleteObject(hBr);
    DeleteObject(hPen);
}

// Crisp geometric Stag emblem rendered with portable GDI primitives.
void drawStagEmblem(HDC hdc, int x, int y, int size) {
    RECT tile = {x, y, x + size, y + size};
    drawRoundedBox(hdc, tile, S(10), RGB(30, 41, 59), RGB(71, 85, 105), 1);

    const int cx = x + size / 2;
    const int cy = y + size / 2;
    const int stroke = std::max(2, S(2));

    HPEN penAmber = CreatePen(PS_SOLID, stroke, kColAccentLight);
    HGDIOBJ oldPen = SelectObject(hdc, penAmber);

    // Lower geometric shield / head chevron
    MoveToEx(hdc, cx, cy + S(12), nullptr);
    LineTo(hdc, cx - S(8), cy + S(2));
    LineTo(hdc, cx, cy - S(2));
    LineTo(hdc, cx + S(8), cy + S(2));
    LineTo(hdc, cx, cy + S(12));

    // Left antler branch
    MoveToEx(hdc, cx - S(4), cy - S(1), nullptr);
    LineTo(hdc, cx - S(11), cy - S(8));
    LineTo(hdc, cx - S(13), cy - S(14));
    MoveToEx(hdc, cx - S(8), cy - S(5), nullptr);
    LineTo(hdc, cx - S(6), cy - S(13));
    MoveToEx(hdc, cx - S(11), cy - S(8), nullptr);
    LineTo(hdc, cx - S(16), cy - S(9));

    // Right antler branch (symmetric)
    MoveToEx(hdc, cx + S(4), cy - S(1), nullptr);
    LineTo(hdc, cx + S(11), cy - S(8));
    LineTo(hdc, cx + S(13), cy - S(14));
    MoveToEx(hdc, cx + S(8), cy - S(5), nullptr);
    LineTo(hdc, cx + S(6), cy - S(13));
    MoveToEx(hdc, cx + S(11), cy - S(8), nullptr);
    LineTo(hdc, cx + S(16), cy - S(9));

    SelectObject(hdc, oldPen);
    DeleteObject(penAmber);
}

void drawHeaderBanner(HDC hdc, int width, int height) {
    // Smooth horizontal band gradient (pure GDI FillRect strips — zero msimg32 dependency).
    const int bands = 24;
    for (int i = 0; i < bands; ++i) {
        const int y0 = (height * i) / bands;
        const int y1 = (height * (i + 1)) / bands;
        const int r = GetRValue(kColHeaderTop) +
                      ((GetRValue(kColHeaderBot) - GetRValue(kColHeaderTop)) * i) / (bands - 1);
        const int gr = GetGValue(kColHeaderTop) +
                       ((GetGValue(kColHeaderBot) - GetGValue(kColHeaderTop)) * i) / (bands - 1);
        const int b = GetBValue(kColHeaderTop) +
                      ((GetBValue(kColHeaderBot) - GetBValue(kColHeaderTop)) * i) / (bands - 1);
        HBRUSH br = CreateSolidBrush(RGB(r, gr, b));
        RECT bandRc = {0, y0, width, y1};
        FillRect(hdc, &bandRc, br);
        DeleteObject(br);
    }

    // Subtle warm amber bottom accent rule
    HBRUSH accentBr = CreateSolidBrush(kColAccent);
    RECT rule = {0, height - S(3), width, height};
    FillRect(hdc, &rule, accentBr);
    DeleteObject(accentBr);

    // Emblem tile on the left
    const int iconSize = S(46);
    const int iconX = S(24);
    const int iconY = (height - S(3) - iconSize) / 2;
    drawStagEmblem(hdc, iconX, iconY, iconSize);

    // Title text + version pill badge
    SetBkMode(hdc, TRANSPARENT);
    const int textX = iconX + iconSize + S(16);
    const int titleY = S(18);
    SelectObject(hdc, g.fTitle);
    SetTextColor(hdc, kColTextOnDark);
    const std::wstring title = L"Stag Toolchain";
    TextOutW(hdc, textX, titleY, title.c_str(), static_cast<int>(title.size()));

    SIZE titleSz{};
    GetTextExtentPoint32W(hdc, title.c_str(), static_cast<int>(title.size()), &titleSz);

    const std::wstring badgeText = L"v" + g.version;
    SelectObject(hdc, g.fBadge);
    SIZE badgeSz{};
    GetTextExtentPoint32W(hdc, badgeText.c_str(), static_cast<int>(badgeText.size()), &badgeSz);
    const int pillX = textX + titleSz.cx + S(10);
    const int pillY = titleY + S(4);
    const int pillW = badgeSz.cx + S(16);
    const int pillH = badgeSz.cy + S(6);
    RECT pillRc = {pillX, pillY, pillX + pillW, pillY + pillH};
    drawRoundedBox(hdc, pillRc, S(10), RGB(51, 65, 85), RGB(100, 116, 139), 1);
    SetTextColor(hdc, kColAccentLight);
    DrawTextW(hdc, badgeText.c_str(), static_cast<int>(badgeText.size()), &pillRc,
              DT_CENTER | DT_VCENTER | DT_SINGLELINE);

    // Subtitle
    SelectObject(hdc, g.fSub);
    SetTextColor(hdc, kColSubOnDark);
    const std::wstring sub = L"Stag Compiler (stagc) and Language Server (stag-lsp)";
    TextOutW(hdc, textX, titleY + S(31), sub.c_str(), static_cast<int>(sub.size()));
}

void drawProgressBar(HDC hdc) {
    const int radius = S(8);
    drawRoundedBox(hdc, g.rcProgressBar, radius, kColTrack, kColCardBorder, 1);

    if (g.progressPct > 0) {
        const int innerW = (g.rcProgressBar.right - g.rcProgressBar.left) - 2;
        const int fillW = std::max(S(10), (innerW * std::clamp(g.progressPct, 0, 100)) / 100);
        RECT fillRc = {g.rcProgressBar.left + 1, g.rcProgressBar.top + 1,
                       std::min(g.rcProgressBar.right - 1, g.rcProgressBar.left + 1 + fillW),
                       g.rcProgressBar.bottom - 1};
        COLORREF fillCol = kColAccent;
        if (g.finished) {
            fillCol = g.installOk ? kColSuccess : kColError;
        }
        drawRoundedBox(hdc, fillRc, radius, fillCol, fillCol, 1);
    }

    // Percentage label aligned right
    SetBkMode(hdc, TRANSPARENT);
    SelectObject(hdc, g.fSmall);
    SetTextColor(hdc, kColTextMuted);
    const std::wstring pctStr = std::to_wstring(std::clamp(g.progressPct, 0, 100)) + L"%";
    DrawTextW(hdc, pctStr.c_str(), static_cast<int>(pctStr.size()), &g.rcProgressLabel,
              DT_RIGHT | DT_VCENTER | DT_SINGLELINE);
}

void drawOwnerButton(const DRAWITEMSTRUCT *dis) {
    HDC hdc = dis->hDC;
    RECT rc = dis->rcItem;
    const bool isPrimary = (dis->CtlID == kIdInstallBtn);
    const bool disabled = (dis->itemState & ODS_DISABLED) != 0;
    const bool pressed = (dis->itemState & ODS_SELECTED) != 0;
    const bool focused = (dis->itemState & ODS_FOCUS) != 0;
    const bool hovered = (!disabled && g.hoveredBtn == dis->hwndItem);

    // Paint behind rounded corners using parent surface color
    const COLORREF parentBg = (dis->CtlID == kIdBrowseBtn) ? kColCard : kColBg;
    HBRUSH parentBr = CreateSolidBrush(parentBg);
    FillRect(hdc, &rc, parentBr);
    DeleteObject(parentBr);

    COLORREF fill = kColBtnSecBg;
    COLORREF border = kColCardBorder;
    COLORREF textCol = kColTextPrimary;

    if (disabled) {
        fill = kColDisabledBg;
        border = kColDisabledBg;
        textCol = kColDisabledTxt;
    } else if (isPrimary) {
        if (g.finished && g.installOk) {
            fill = pressed ? RGB(20, 83, 45) : (hovered ? RGB(22, 101, 52) : kColSuccess);
            border = fill;
        } else {
            fill = pressed ? kColAccentPress : (hovered ? kColAccentHover : kColAccent);
            border = fill;
        }
        textCol = kColTextOnDark;
    } else {
        fill = pressed ? kColBtnSecPress : (hovered ? kColBtnSecHover : kColBtnSecBg);
        border = hovered ? RGB(148, 163, 184) : kColCardBorder;
        textCol = kColTextPrimary;
    }

    drawRoundedBox(hdc, rc, S(8), fill, border, 1);

    if (focused && !disabled) {
        RECT foc = rc;
        InflateRect(&foc, -S(3), -S(3));
        HPEN focPen = CreatePen(PS_DOT, 1, isPrimary ? kColTextOnDark : kColAccent);
        HGDIOBJ oldP = SelectObject(hdc, focPen);
        HGDIOBJ oldB = SelectObject(hdc, GetStockObject(NULL_BRUSH));
        RoundRect(hdc, foc.left, foc.top, foc.right, foc.bottom, S(5), S(5));
        SelectObject(hdc, oldP);
        SelectObject(hdc, oldB);
        DeleteObject(focPen);
    }

    wchar_t label[128] = {};
    GetWindowTextW(dis->hwndItem, label, 128);
    SetBkMode(hdc, TRANSPARENT);
    SetTextColor(hdc, textCol);
    SelectObject(hdc, isPrimary ? g.fBtnBold : g.fBody);
    DrawTextW(hdc, label, -1, &rc, DT_CENTER | DT_VCENTER | DT_SINGLELINE);
}

LRESULT CALLBACK wndProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch (msg) {
    case WM_CREATE: {
        g.hwnd = hwnd;
        g.brBg = CreateSolidBrush(kColBg);
        g.brCard = CreateSolidBrush(kColCard);

        g.fTitle = CreateFontW(-S(21), 0, 0, 0, FW_BOLD, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                               OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                               DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fBadge = CreateFontW(-S(12), 0, 0, 0, FW_SEMIBOLD, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                               OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                               DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fSub = CreateFontW(-S(13), 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                             OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                             DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fSection = CreateFontW(-S(14), 0, 0, 0, FW_SEMIBOLD, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                                 OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                                 DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fBody = CreateFontW(-S(13), 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                              OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                              DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fSmall = CreateFontW(-S(12), 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                               OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                               DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fBtnBold = CreateFontW(-S(13), 0, 0, 0, FW_SEMIBOLD, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                                 OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                                 DEFAULT_PITCH | FF_SWISS, L"Segoe UI");

        const int pad = S(20);
        const int cardW = S(540);

        // Card 1: Destination folder
        g.rcCardDir = {pad, S(100), pad + cardW, S(202)};
        HWND hLblDir = CreateWindowW(L"STATIC", L"Destination Folder", WS_CHILD | WS_VISIBLE,
                                     pad + S(16), S(112), S(300), S(20), hwnd,
                                     reinterpret_cast<HMENU>(kIdCardLblDir), nullptr, nullptr);
        SendMessageW(hLblDir, WM_SETFONT, reinterpret_cast<WPARAM>(g.fSection), TRUE);

        HWND hHintDir = CreateWindowW(
            L"STATIC", L"Binaries and Standard Kit assets will be extracted under this prefix.",
            WS_CHILD | WS_VISIBLE, pad + S(16), S(133), S(490), S(18), hwnd,
            reinterpret_cast<HMENU>(kIdCardHintDir), nullptr, nullptr);
        SendMessageW(hHintDir, WM_SETFONT, reinterpret_cast<WPARAM>(g.fSmall), TRUE);

        const std::wstring defDir = defaultInstallDir();
        g.hPathEdit = CreateWindowExW(WS_EX_CLIENTEDGE, L"EDIT", defDir.c_str(),
                                      WS_CHILD | WS_VISIBLE | WS_TABSTOP | ES_AUTOHSCROLL,
                                      pad + S(16), S(157), S(402), S(28), hwnd,
                                      reinterpret_cast<HMENU>(kIdPathEdit), nullptr, nullptr);
        SendMessageW(g.hPathEdit, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);

        g.hBrowseBtn = CreateWindowW(L"BUTTON", L"Browse...",
                                     WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW,
                                     pad + S(428), S(157), S(96), S(28), hwnd,
                                     reinterpret_cast<HMENU>(kIdBrowseBtn), nullptr, nullptr);
        SetWindowSubclass(g.hBrowseBtn, hoverBtnSubclassProc, 1, 0);

        // Card 2: Components & environment
        g.rcCardComp = {pad, S(216), pad + cardW, S(324)};
        HWND hLblComp = CreateWindowW(L"STATIC", L"Components & Environment", WS_CHILD | WS_VISIBLE,
                                      pad + S(16), S(228), S(300), S(20), hwnd,
                                      reinterpret_cast<HMENU>(kIdCardLblComp), nullptr, nullptr);
        SendMessageW(hLblComp, WM_SETFONT, reinterpret_cast<WPARAM>(g.fSection), TRUE);

        g.hChkPath = CreateWindowW(
            L"BUTTON", L"Add Stag bin directory to User PATH (enables stagc and stag-lsp)",
            WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_AUTOCHECKBOX, pad + S(16), S(256), S(506),
            S(24), hwnd, reinterpret_cast<HMENU>(kIdChkPath), nullptr, nullptr);
        SendMessageW(g.hChkPath, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);
        SendMessageW(g.hChkPath, BM_SETCHECK, BST_CHECKED, 0);

        g.hChkLsp = CreateWindowW(
            L"BUTTON", L"Install Stag Language Server (stag-lsp) for VS Code and editors",
            WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_AUTOCHECKBOX, pad + S(16), S(286), S(506),
            S(24), hwnd, reinterpret_cast<HMENU>(kIdChkLsp), nullptr, nullptr);
        SendMessageW(g.hChkLsp, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);
        SendMessageW(g.hChkLsp, BM_SETCHECK, BST_CHECKED, 0);

        // Progress bar + status
        g.rcProgressBar = {pad, S(344), pad + cardW - S(46), S(358)};
        g.rcProgressLabel = {pad + cardW - S(42), S(341), pad + cardW, S(361)};

        g.hStatus = CreateWindowW(L"STATIC", L"", WS_CHILD | WS_VISIBLE, pad, S(368), cardW, S(38),
                                  hwnd, reinterpret_cast<HMENU>(kIdStatus), nullptr, nullptr);
        SendMessageW(g.hStatus, WM_SETFONT, reinterpret_cast<WPARAM>(g.fSmall), TRUE);

        // Footer action buttons
        g.hInstallBtn = CreateWindowW(L"BUTTON", L"Install",
                                      WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW,
                                      pad + cardW - S(214), S(416), S(106), S(34), hwnd,
                                      reinterpret_cast<HMENU>(kIdInstallBtn), nullptr, nullptr);
        SetWindowSubclass(g.hInstallBtn, hoverBtnSubclassProc, 2, 0);

        g.hCancelBtn = CreateWindowW(L"BUTTON", L"Cancel",
                                     WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_OWNERDRAW,
                                     pad + cardW - S(98), S(416), S(98), S(34), hwnd,
                                     reinterpret_cast<HMENU>(kIdCancelBtn), nullptr, nullptr);
        SetWindowSubclass(g.hCancelBtn, hoverBtnSubclassProc, 3, 0);

        refreshUpgradeDetection(defDir);
        return 0;
    }

    case WM_ERASEBKGND:
        return 1; // Double-buffered WM_PAINT handles the entire surface with zero flicker.

    case WM_PAINT: {
        PAINTSTRUCT ps;
        HDC hdc = BeginPaint(hwnd, &ps);
        RECT rc;
        GetClientRect(hwnd, &rc);
        const int w = rc.right - rc.left;
        const int h = rc.bottom - rc.top;

        HDC memDc = CreateCompatibleDC(hdc);
        HBITMAP bmp = CreateCompatibleBitmap(hdc, w, h);
        HGDIOBJ oldBmp = SelectObject(memDc, bmp);

        FillRect(memDc, &rc, g.brBg);
        drawHeaderBanner(memDc, w, S(84));

        // Cards
        drawRoundedBox(memDc, g.rcCardDir, S(10), kColCard, kColCardBorder, 1);
        drawRoundedBox(memDc, g.rcCardComp, S(10), kColCard, kColCardBorder, 1);

        // Progress bar
        drawProgressBar(memDc);

        // Subtle footer divider line
        HPEN divPen = CreatePen(PS_SOLID, 1, kColCardBorder);
        HGDIOBJ oldPen = SelectObject(memDc, divPen);
        MoveToEx(memDc, 0, S(406), nullptr);
        LineTo(memDc, w, S(406));
        SelectObject(memDc, oldPen);
        DeleteObject(divPen);

        BitBlt(hdc, 0, 0, w, h, memDc, 0, 0, SRCCOPY);
        SelectObject(memDc, oldBmp);
        DeleteObject(bmp);
        DeleteDC(memDc);
        EndPaint(hwnd, &ps);
        return 0;
    }

    case WM_DRAWITEM: {
        auto *dis = reinterpret_cast<const DRAWITEMSTRUCT *>(lp);
        if (dis && dis->CtlType == ODT_BUTTON) {
            drawOwnerButton(dis);
            return TRUE;
        }
        return FALSE;
    }

    case WM_CTLCOLORSTATIC: {
        HDC hdc = reinterpret_cast<HDC>(wp);
        HWND ctrl = reinterpret_cast<HWND>(lp);
        const int id = GetDlgCtrlID(ctrl);
        if (id == kIdStatus) {
            SetBkColor(hdc, kColBg);
            SetTextColor(hdc, (g.finished && !g.installOk) ? kColError : kColTextMuted);
            return reinterpret_cast<LRESULT>(g.brBg);
        }
        SetBkColor(hdc, kColCard);
        if (id == kIdCardHintDir || id == kIdCardHintComp) {
            SetTextColor(hdc, kColTextMuted);
        } else {
            SetTextColor(hdc, kColTextPrimary);
        }
        return reinterpret_cast<LRESULT>(g.brCard);
    }

    case WM_COMMAND: {
        const int id = LOWORD(wp);
        const int code = HIWORD(wp);
        if (id == kIdPathEdit && code == EN_CHANGE && !g.installing) {
            wchar_t buf[1024] = {};
            GetWindowTextW(g.hPathEdit, buf, 1024);
            refreshUpgradeDetection(buf);
        } else if (id == kIdBrowseBtn && !g.installing) {
            browseForInstallDir(hwnd);
        } else if (id == kIdCancelBtn) {
            if (!g.installing) DestroyWindow(hwnd);
        } else if (id == kIdInstallBtn) {
            if (g.finished) {
                DestroyWindow(hwnd);
                return 0;
            }
            if (g.installing) return 0;

            wchar_t buf[1024] = {};
            GetWindowTextW(g.hPathEdit, buf, 1024);
            std::wstring dirW(buf);
            if (dirW.empty()) {
                MessageBoxW(hwnd, L"Please enter a valid installation directory.", L"Stag Setup",
                            MB_OK | MB_ICONWARNING);
                return 0;
            }
            const bool doPath = (SendMessageW(g.hChkPath, BM_GETCHECK, 0, 0) == BST_CHECKED);
            const bool doLsp = (SendMessageW(g.hChkLsp, BM_GETCHECK, 0, 0) == BST_CHECKED);

            g.installing = true;
            g.progressPct = 2;
            invalidateProgressArea();
            EnableWindow(g.hPathEdit, FALSE);
            EnableWindow(g.hBrowseBtn, FALSE);
            EnableWindow(g.hChkPath, FALSE);
            EnableWindow(g.hChkLsp, FALSE);
            EnableWindow(g.hInstallBtn, FALSE);
            EnableWindow(g.hCancelBtn, FALSE);

            auto *args = new InstallThreadArgs{dirW, doPath, doLsp, hwnd};
            HANDLE hThread = CreateThread(nullptr, 0, installWorkerProc, args, 0, nullptr);
            if (hThread) {
                CloseHandle(hThread);
            } else {
                delete args;
                g.installing = false;
                EnableWindow(g.hInstallBtn, TRUE);
                EnableWindow(g.hCancelBtn, TRUE);
            }
        }
        return 0;
    }

    case kMsgProgress: {
        g.progressPct = static_cast<int>(wp);
        invalidateProgressArea();
        auto *st = reinterpret_cast<std::wstring *>(lp);
        if (st) {
            SetWindowTextW(g.hStatus, st->c_str());
            delete st;
        }
        return 0;
    }

    case kMsgDone: {
        g.installing = false;
        g.finished = true;
        g.progressPct = g.installOk ? 100 : std::max(g.progressPct, 5);
        invalidateProgressArea();
        SetWindowTextW(g.hStatus, g.lastStatus.c_str());
        InvalidateRect(g.hStatus, nullptr, TRUE);
        EnableWindow(g.hInstallBtn, TRUE);
        SetWindowTextW(g.hInstallBtn, L"Finish");
        InvalidateRect(g.hInstallBtn, nullptr, FALSE);
        ShowWindow(g.hCancelBtn, SW_HIDE);
        if (!g.installOk) {
            MessageBoxW(hwnd, g.lastStatus.c_str(), L"Stag Setup Error", MB_OK | MB_ICONERROR);
        }
        return 0;
    }

    case WM_DESTROY:
        if (g.fTitle) DeleteObject(g.fTitle);
        if (g.fBadge) DeleteObject(g.fBadge);
        if (g.fSub) DeleteObject(g.fSub);
        if (g.fSection) DeleteObject(g.fSection);
        if (g.fBody) DeleteObject(g.fBody);
        if (g.fSmall) DeleteObject(g.fSmall);
        if (g.fBtnBold) DeleteObject(g.fBtnBold);
        if (g.brBg) DeleteObject(g.brBg);
        if (g.brCard) DeleteObject(g.brCard);
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

} // namespace

int WINAPI wWinMain(HINSTANCE hInst, HINSTANCE, LPWSTR cmdLine, int nCmdShow) {
    SetProcessDPIAware();

    {
        HDC screenDc = GetDC(nullptr);
        if (screenDc) {
            g.dpi = std::max(96, GetDeviceCaps(screenDc, LOGPIXELSX));
            ReleaseDC(nullptr, screenDc);
        }
    }

    wchar_t exePath[MAX_PATH] = {};
    GetModuleFileNameW(nullptr, exePath, MAX_PATH);
    g.selfPath = exePath;

    // Peek embedded version from archive footer if present.
    {
        std::ifstream ifs(fs::path(g.selfPath), std::ios::binary);
        stag_inst::BundleIndex idx;
        std::string err;
        if (ifs && stag_inst::readBundleIndex(ifs, idx, err) && !idx.version.empty()) {
            g.version = utf8ToWide(idx.version);
        }
    }

    // Parse optional silent CLI flags: --silent --prefix=<dir> --no-path --no-lsp --with-lsp --no-registry
    int argc = 0;
    LPWSTR *argv = CommandLineToArgvW(cmdLine, &argc);
    bool silent = false;
    bool optPath = true;
    bool optLsp = true;
    bool optRegistry = true;
    std::wstring optPrefix = defaultInstallDir();
    if (argv) {
        for (int i = 0; i < argc; ++i) {
            const std::wstring arg(argv[i]);
            if (arg == L"--silent" || arg == L"/S" || arg == L"--yes") {
                silent = true;
            } else if (arg == L"--no-path") {
                optPath = false;
            } else if (arg == L"--no-lsp") {
                optLsp = false;
            } else if (arg == L"--with-lsp") {
                optLsp = true;
            } else if (arg == L"--no-registry") {
                optRegistry = false;
            } else if (arg.rfind(L"--prefix=", 0) == 0) {
                optPrefix = arg.substr(9);
            }
        }
        LocalFree(argv);
    }

    if (silent) {
        g.existingVersion = readInstalledVersionAt(fs::path(optPrefix));
        g.isUpgrade = !g.existingVersion.empty();
        std::wstring status;
        const bool ok = performInstall(optPrefix, optPath, optLsp, status, nullptr, optRegistry);
        return ok ? 0 : 1;
    }

    INITCOMMONCONTROLSEX icc{};
    icc.dwSize = sizeof(icc);
    icc.dwICC = ICC_STANDARD_CLASSES;
    InitCommonControlsEx(&icc);

    WNDCLASSW wc{};
    wc.lpfnWndProc = wndProc;
    wc.hInstance = hInst;
    wc.hCursor = LoadCursorW(nullptr, IDC_ARROW);
    wc.hIcon = LoadIconW(nullptr, IDI_APPLICATION);
    wc.lpszClassName = L"StagToolchainSetupWnd";
    RegisterClassW(&wc);

    const DWORD style = WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX;
    RECT wr = {0, 0, S(580), S(464)};
    AdjustWindowRectEx(&wr, style, FALSE, 0);
    const int w = wr.right - wr.left;
    const int h = wr.bottom - wr.top;
    const int sx = (GetSystemMetrics(SM_CXSCREEN) - w) / 2;
    const int sy = (GetSystemMetrics(SM_CYSCREEN) - h) / 2;

    HWND hwnd = CreateWindowExW(
        0, wc.lpszClassName, (L"Stag " + g.version + L" Setup").c_str(), style, sx, sy, w, h,
        nullptr, nullptr, hInst, nullptr);
    if (!hwnd) return 1;

    ShowWindow(hwnd, nCmdShow);
    UpdateWindow(hwnd);

    MSG msg{};
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) {
        if (!IsDialogMessageW(hwnd, &msg)) {
            TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    }
    return 0;
}
