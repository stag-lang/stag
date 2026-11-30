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

// Stag Toolchain Windows Installer (minimal modern Win32 GUI + silent CLI mode).
// Zero external DLL dependencies when linked with -static-libstdc++ -static-libgcc.
#define UNICODE
#define _UNICODE
#define WIN32_LEAN_AND_MEAN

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
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

constexpr int kIdPathEdit = 101;
constexpr int kIdBrowseBtn = 102;
constexpr int kIdChkPath = 103;
constexpr int kIdChkLsp = 104;
constexpr int kIdProgress = 105;
constexpr int kIdStatus = 106;
constexpr int kIdInstallBtn = 107;
constexpr int kIdCancelBtn = 108;

constexpr UINT kMsgProgress = WM_APP + 1;
constexpr UINT kMsgDone = WM_APP + 2;

struct AppState {
    std::wstring selfPath;
    std::wstring version = L"0.1.0";
    std::wstring existingVersion;
    bool isUpgrade = false;
    bool installing = false;
    bool finished = false;

    HWND hwnd = nullptr;
    HWND hPathEdit = nullptr;
    HWND hBrowseBtn = nullptr;
    HWND hChkPath = nullptr;
    HWND hChkLsp = nullptr;
    HWND hProgress = nullptr;
    HWND hStatus = nullptr;
    HWND hInstallBtn = nullptr;
    HWND hCancelBtn = nullptr;

    HFONT fTitle = nullptr;
    HFONT fSub = nullptr;
    HFONT fBody = nullptr;
    HFONT fBold = nullptr;
    HBRUSH brBg = nullptr;
    HBRUSH brHeader = nullptr;

    std::wstring lastStatus;
    bool installOk = false;
};

AppState g;

std::wstring utf8ToWide(const std::string &s) {
    if (s.empty()) return {};
    const int n = MultiByteToWideChar(CP_UTF8, 0, s.data(), static_cast<int>(s.size()), nullptr, 0);
    if (n <= 0) return {};
    std::wstring out(static_cast<size_t>(n), L'\0');
    MultiByteToWideChar(CP_UTF8, 0, s.data(), static_cast<int>(s.size()), out.data(), n);
    return out;
}

std::string wideToUtf8(const std::wstring &s) {
    if (s.empty()) return {};
    const int n = WideCharToMultiByte(CP_UTF8, 0, s.data(), static_cast<int>(s.size()), nullptr, 0,
                                      nullptr, nullptr);
    if (n <= 0) return {};
    std::string out(static_cast<size_t>(n), '\0');
    WideCharToMultiByte(CP_UTF8, 0, s.data(), static_cast<int>(s.size()), out.data(), n, nullptr,
                        nullptr);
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

std::wstring defaultInstallDir() {
    std::wstring existing = readRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"InstallDir");
    if (!existing.empty()) return existing;
    std::wstring localApp = getEnvWide(L"LOCALAPPDATA");
    if (!localApp.empty()) return localApp + L"\\Stag";
    return L"C:\\Stag";
}

std::wstring toLowerW(std::wstring s) {
    for (wchar_t &c : s) c = static_cast<wchar_t>(std::towlower(c));
    return s;
}

std::wstring trimTrailingSlashes(std::wstring s) {
    while (s.size() > 3 && (s.back() == L'\\' || s.back() == L'/')) s.pop_back();
    return s;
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
    bool alreadyPresent = false;
    for (const auto &p : parts) {
        const std::wstring np = toLowerW(trimTrailingSlashes(p));
        if (!normOld.empty() && np == normOld && normOld != normNew) {
            continue; // remove stale old Stag bin path on prefix move
        }
        if (np == normNew) {
            alreadyPresent = true;
        }
        cleaned.push_back(p);
    }
    if (!alreadyPresent) {
        cleaned.push_back(binDir);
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
                    std::function<void(int, const std::wstring &)> onProgress) {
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
    writeRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"InstallDir", installDirW);
    writeRegString(HKEY_CURRENT_USER, L"Software\\StagLang", L"Version", utf8ToWide(index.version));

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
    return true;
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
    }
    if (g.hStatus && !g.installing && !g.finished) {
        if (g.isUpgrade) {
            SetWindowTextW(g.hStatus,
                           (L"Existing installation detected (v" + g.existingVersion +
                            L") — ready to upgrade to v" + g.version + L".")
                               .c_str());
        } else {
            SetWindowTextW(g.hStatus,
                           (L"Ready to install Stag " + g.version + L" (stagc, optional stag-lsp).").c_str());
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

LRESULT CALLBACK wndProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch (msg) {
    case WM_CREATE: {
        g.hwnd = hwnd;
        g.brBg = CreateSolidBrush(RGB(248, 250, 252));
        g.brHeader = CreateSolidBrush(RGB(17, 24, 39));

        g.fTitle = CreateFontW(-22, 0, 0, 0, FW_SEMIBOLD, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                               OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                               DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fSub = CreateFontW(-13, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                             OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                             DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fBody = CreateFontW(-14, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                              OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                              DEFAULT_PITCH | FF_SWISS, L"Segoe UI");
        g.fBold = CreateFontW(-14, 0, 0, 0, FW_SEMIBOLD, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
                              OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                              DEFAULT_PITCH | FF_SWISS, L"Segoe UI");

        HWND hLblDir = CreateWindowW(L"STATIC", L"Installation Directory:", WS_CHILD | WS_VISIBLE,
                                     24, 96, 300, 20, hwnd, nullptr, nullptr, nullptr);
        SendMessageW(hLblDir, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBold), TRUE);

        const std::wstring defDir = defaultInstallDir();
        g.hPathEdit = CreateWindowExW(WS_EX_CLIENTEDGE, L"EDIT", defDir.c_str(),
                                      WS_CHILD | WS_VISIBLE | ES_AUTOHSCROLL, 24, 120, 384, 28,
                                      hwnd, reinterpret_cast<HMENU>(kIdPathEdit), nullptr, nullptr);
        SendMessageW(g.hPathEdit, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);

        g.hBrowseBtn = CreateWindowW(L"BUTTON", L"Browse...", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                     418, 120, 92, 28, hwnd, reinterpret_cast<HMENU>(kIdBrowseBtn),
                                     nullptr, nullptr);
        SendMessageW(g.hBrowseBtn, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);

        g.hChkPath = CreateWindowW(L"BUTTON", L"Add Stag to User PATH (enables stagc and stag-lsp)",
                                   WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX, 24, 166, 480, 24, hwnd,
                                   reinterpret_cast<HMENU>(kIdChkPath), nullptr, nullptr);
        SendMessageW(g.hChkPath, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);
        SendMessageW(g.hChkPath, BM_SETCHECK, BST_CHECKED, 0);

        g.hChkLsp = CreateWindowW(
            L"BUTTON", L"Install Stag Language Server (stag-lsp) for IDE support",
            WS_CHILD | WS_VISIBLE | BS_AUTOCHECKBOX, 24, 198, 480, 24, hwnd,
            reinterpret_cast<HMENU>(kIdChkLsp), nullptr, nullptr);
        SendMessageW(g.hChkLsp, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);
        SendMessageW(g.hChkLsp, BM_SETCHECK, BST_CHECKED, 0);

        g.hProgress = CreateWindowExW(0, PROGRESS_CLASSW, nullptr, WS_CHILD | WS_VISIBLE | PBS_SMOOTH,
                                      24, 244, 486, 18, hwnd, reinterpret_cast<HMENU>(kIdProgress),
                                      nullptr, nullptr);
        SendMessageW(g.hProgress, PBM_SETRANGE, 0, MAKELPARAM(0, 100));

        g.hStatus = CreateWindowW(L"STATIC", L"", WS_CHILD | WS_VISIBLE, 24, 274, 486, 44, hwnd,
                                  reinterpret_cast<HMENU>(kIdStatus), nullptr, nullptr);
        SendMessageW(g.hStatus, WM_SETFONT, reinterpret_cast<WPARAM>(g.fSub), TRUE);

        g.hInstallBtn = CreateWindowW(L"BUTTON", L"Install", WS_CHILD | WS_VISIBLE | BS_DEFPUSHBUTTON,
                                      316, 330, 96, 32, hwnd,
                                      reinterpret_cast<HMENU>(kIdInstallBtn), nullptr, nullptr);
        SendMessageW(g.hInstallBtn, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBold), TRUE);

        g.hCancelBtn = CreateWindowW(L"BUTTON", L"Cancel", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                     420, 330, 90, 32, hwnd, reinterpret_cast<HMENU>(kIdCancelBtn),
                                     nullptr, nullptr);
        SendMessageW(g.hCancelBtn, WM_SETFONT, reinterpret_cast<WPARAM>(g.fBody), TRUE);

        refreshUpgradeDetection(defDir);
        return 0;
    }

    case WM_PAINT: {
        PAINTSTRUCT ps;
        HDC hdc = BeginPaint(hwnd, &ps);
        RECT rc;
        GetClientRect(hwnd, &rc);
        FillRect(hdc, &rc, g.brBg);

        RECT hdr = {0, 0, rc.right, 76};
        FillRect(hdc, &hdr, g.brHeader);

        SetBkMode(hdc, TRANSPARENT);
        SetTextColor(hdc, RGB(249, 250, 251));
        SelectObject(hdc, g.fTitle);
        const std::wstring title = L"Stag " + g.version;
        TextOutW(hdc, 24, 16, title.c_str(), static_cast<int>(title.size()));

        SetTextColor(hdc, RGB(156, 163, 175));
        SelectObject(hdc, g.fSub);
        const std::wstring sub = L"Stag Compiler (stagc) and Optional Language Server (stag-lsp)";
        TextOutW(hdc, 24, 46, sub.c_str(), static_cast<int>(sub.size()));

        EndPaint(hwnd, &ps);
        return 0;
    }

    case WM_CTLCOLORSTATIC: {
        HDC hdc = reinterpret_cast<HDC>(wp);
        SetBkColor(hdc, RGB(248, 250, 252));
        SetTextColor(hdc, RGB(31, 41, 55));
        return reinterpret_cast<LRESULT>(g.brBg);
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
        SendMessageW(g.hProgress, PBM_SETPOS, wp, 0);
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
        SetWindowTextW(g.hStatus, g.lastStatus.c_str());
        EnableWindow(g.hInstallBtn, TRUE);
        SetWindowTextW(g.hInstallBtn, L"Finish");
        ShowWindow(g.hCancelBtn, SW_HIDE);
        if (!g.installOk) {
            MessageBoxW(hwnd, g.lastStatus.c_str(), L"Stag Setup Error", MB_OK | MB_ICONERROR);
        }
        return 0;
    }

    case WM_DESTROY:
        if (g.fTitle) DeleteObject(g.fTitle);
        if (g.fSub) DeleteObject(g.fSub);
        if (g.fBody) DeleteObject(g.fBody);
        if (g.fBold) DeleteObject(g.fBold);
        if (g.brBg) DeleteObject(g.brBg);
        if (g.brHeader) DeleteObject(g.brHeader);
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

} // namespace

int WINAPI wWinMain(HINSTANCE hInst, HINSTANCE, LPWSTR cmdLine, int nCmdShow) {
    SetProcessDPIAware();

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

    // Parse optional silent CLI flags: --silent --prefix=<dir> --no-path --no-lsp --with-lsp
    int argc = 0;
    LPWSTR *argv = CommandLineToArgvW(cmdLine, &argc);
    bool silent = false;
    bool optPath = true;
    bool optLsp = true;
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
        const bool ok = performInstall(optPrefix, optPath, optLsp, status, nullptr);
        return ok ? 0 : 1;
    }

    INITCOMMONCONTROLSEX icc{};
    icc.dwSize = sizeof(icc);
    icc.dwICC = ICC_PROGRESS_CLASS | ICC_STANDARD_CLASSES;
    InitCommonControlsEx(&icc);

    WNDCLASSW wc{};
    wc.lpfnWndProc = wndProc;
    wc.hInstance = hInst;
    wc.hCursor = LoadCursorW(nullptr, IDC_ARROW);
    wc.hIcon = LoadIconW(nullptr, IDI_APPLICATION);
    wc.lpszClassName = L"StagToolchainSetupWnd";
    RegisterClassW(&wc);

    const int w = 550;
    const int h = 435;
    const int sx = (GetSystemMetrics(SM_CXSCREEN) - w) / 2;
    const int sy = (GetSystemMetrics(SM_CYSCREEN) - h) / 2;

    HWND hwnd = CreateWindowExW(
        0, wc.lpszClassName, (L"Stag " + g.version + L" Setup").c_str(),
        WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX, sx, sy, w, h, nullptr, nullptr,
        hInst, nullptr);
    if (!hwnd) return 1;

    ShowWindow(hwnd, nCmdShow);
    UpdateWindow(hwnd);

    MSG msg{};
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }
    return 0;
}
