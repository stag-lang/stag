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

// Stag Toolchain Linux Installer:
// - Automatic minimal native GTK3 GUI (loaded dynamically via dlopen("libgtk-3.so.0")) when a
//   display server is available.
// - Full interactive and non-interactive terminal (CLI) installer when running headless / SSH /
//   WSL without GUI or when `--cli` / `--yes` is passed.
//
// Compile: c++ -std=c++20 -O2 installer/linux_setup.cpp -ldl -o build/stag-setup-linux-stub

#include "bundle_format.hpp"

#include <dlfcn.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits.h>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

std::string getSelfPath() {
    char buf[PATH_MAX] = {};
    const ssize_t n = readlink("/proc/self/exe", buf, sizeof(buf) - 1);
    if (n <= 0) return {};
    return std::string(buf, static_cast<size_t>(n));
}

std::string getHomeDir() {
    const char *h = std::getenv("HOME");
    return h ? std::string(h) : "/tmp";
}

std::string readTrimmedFile(const fs::path &p) {
    std::ifstream ifs(p);
    if (!ifs) return {};
    std::string line;
    std::getline(ifs, line);
    while (!line.empty() && (line.back() == '\r' || line.back() == '\n' || line.back() == ' ')) {
        line.pop_back();
    }
    return line;
}

std::string defaultPrefix() {
    const std::string saved = readTrimmedFile(fs::path(getHomeDir()) / ".config" / "stag" / "install_prefix");
    if (!saved.empty()) return saved;
    return getHomeDir() + "/.local";
}

std::string detectExistingVersion(const fs::path &prefix) {
    const std::string v = readTrimmedFile(prefix / "share" / "stag" / "VERSION");
    if (!v.empty()) return v;
    if (fs::exists(prefix / "bin" / "stagc")) return "unknown";
    return {};
}

void updateShellProfiles(const std::string &binDir) {
    const std::string home = getHomeDir();
    const std::string marker = "# Stag toolchain PATH";
    const std::string exportLine = "export PATH=\"" + binDir + ":$PATH\"";
    const std::vector<fs::path> profiles = {
        fs::path(home) / ".bashrc",
        fs::path(home) / ".zshrc",
        fs::path(home) / ".profile",
    };

    for (const auto &prof : profiles) {
        std::error_code ec;
        if (!fs::exists(prof, ec) && prof.filename() != ".bashrc") continue;
        std::string content;
        {
            std::ifstream ifs(prof);
            content.assign(std::istreambuf_iterator<char>(ifs), std::istreambuf_iterator<char>());
        }
        if (content.find(binDir) != std::string::npos) continue;
        std::ofstream ofs(prof, std::ios::app);
        if (!ofs) continue;
        if (!content.empty() && content.back() != '\n') ofs << "\n";
        ofs << marker << "\n" << exportLine << "\n";
    }
}

bool performInstall(const std::string &selfPath, const std::string &prefixStr, bool updatePath,
                    bool doLsp, std::string &statusOut,
                    std::function<void(int, const std::string &)> onProgress) {
    std::ifstream ifs(selfPath, std::ios::binary);
    if (!ifs) {
        statusOut = "Cannot open installer executable.";
        return false;
    }

    stag_inst::BundleIndex index;
    std::string err;
    if (!stag_inst::readBundleIndex(ifs, index, err)) {
        statusOut = err;
        return false;
    }

    const fs::path prefix(prefixStr);
    const std::string prevVer = detectExistingVersion(prefix);
    const bool isUpgrade = !prevVer.empty();

    std::error_code ec;
    fs::create_directories(prefix / "bin", ec);
    fs::create_directories(prefix / "share" / "stag", ec);
    if (ec) {
        statusOut = "Failed creating prefix directory: " + prefixStr;
        return false;
    }

    const size_t total = index.entries.size();
    for (size_t i = 0; i < total; ++i) {
        const auto &e = index.entries[i];
        if (!doLsp && (e.relPath == "bin/stag-lsp" || e.relPath == "bin/stag-lsp.exe")) {
            continue;
        }
        const int pct = static_cast<int>(((i + 1) * 88) / std::max<size_t>(1, total));
        if (onProgress) onProgress(pct, "Extracting " + e.relPath + "...");

        fs::path dest;
        if (e.relPath.rfind("bin/", 0) == 0) {
            dest = prefix / e.relPath;
        } else {
            dest = prefix / "share" / "stag" / e.relPath;
        }

        if (!stag_inst::extractBundleEntry(ifs, e, dest, err)) {
            statusOut = err;
            return false;
        }
        ::chmod(dest.c_str(), static_cast<mode_t>(e.mode));
    }

    {
        std::ofstream vofs(prefix / "share" / "stag" / "VERSION", std::ios::trunc);
        vofs << index.version << "\n";
    }
    {
        const fs::path cfgDir = fs::path(getHomeDir()) / ".config" / "stag";
        fs::create_directories(cfgDir, ec);
        std::ofstream pofs(cfgDir / "install_prefix", std::ios::trunc);
        pofs << prefixStr << "\n";
    }

    if (updatePath) {
        if (onProgress) onProgress(95, "Updating shell PATH profiles...");
        updateShellProfiles((prefix / "bin").string());
    }
    if (onProgress) onProgress(100, "Done.");

    statusOut = std::string(isUpgrade ? "Upgraded Stag to " : "Installed Stag ") + index.version +
                " in " + prefixStr + (doLsp ? " (stagc + stag-lsp)." : " (stagc).") +
                " Restart your shell and run `stagc --version`.";
    return true;
}

// ============================================================================
// Optional GTK3 GUI loaded dynamically via dlopen (no compile-time GTK headers)
// ============================================================================

struct GtkApi {
    void *lib = nullptr;
    using InitCheckFn = int (*)(int *, char ***);
    using MainFn = void (*)();
    using MainQuitFn = void (*)();
    using EventsPendingFn = int (*)();
    using MainIterationFn = int (*)();
    using WinNewFn = void *(*)(int);
    using WinSetTitleFn = void (*)(void *, const char *);
    using WinSetDefSizeFn = void (*)(void *, int, int);
    using WinSetPosFn = void (*)(void *, int);
    using ContainerSetBorderFn = void (*)(void *, unsigned int);
    using ContainerAddFn = void (*)(void *, void *);
    using GtkVBoxNewFn = void *(*)(int, int);
    using GtkVBoxPackStartFn = void (*)(void *, void *, int, int, unsigned int);
    using LabelNewFn = void *(*)(const char *);
    using LabelSetMarkupFn = void (*)(void *, const char *);
    using LabelSetTextFn = void (*)(void *, const char *);
    using LabelSetXAlignFn = void (*)(void *, float);
    using EntryNewFn = void *(*)();
    using EntrySetTextFn = void (*)(void *, const char *);
    using EntryGetTextFn = const char *(*)(void *);
    using CheckBtnNewFn = void *(*)(const char *);
    using ToggleSetActiveFn = void (*)(void *, int);
    using ToggleGetActiveFn = int (*)(void *);
    using ProgressNewFn = void *(*)();
    using ProgressSetFracFn = void (*)(void *, double);
    using BtnNewLabelFn = void *(*)(const char *);
    using BtnSetLabelFn = void (*)(void *, const char *);
    using WidgetSetSensitiveFn = void (*)(void *, int);
    using WidgetShowAllFn = void (*)(void *);
    using SignalConnectDataFn = unsigned long (*)(void *, const char *, void *, void *, void *, int);

    InitCheckFn init_check = nullptr;
    MainFn main = nullptr;
    MainQuitFn main_quit = nullptr;
    EventsPendingFn events_pending = nullptr;
    MainIterationFn main_iteration = nullptr;
    WinNewFn window_new = nullptr;
    WinSetTitleFn window_set_title = nullptr;
    WinSetDefSizeFn window_set_default_size = nullptr;
    WinSetPosFn window_set_position = nullptr;
    ContainerSetBorderFn container_set_border_width = nullptr;
    ContainerAddFn container_add = nullptr;
    GtkVBoxNewFn gtkVBoxNew = nullptr;
    GtkVBoxPackStartFn gtkVBoxPackStart = nullptr;
    LabelNewFn label_new = nullptr;
    LabelSetMarkupFn label_set_markup = nullptr;
    LabelSetTextFn label_set_text = nullptr;
    LabelSetXAlignFn label_set_xalign = nullptr;
    EntryNewFn entry_new = nullptr;
    EntrySetTextFn entry_set_text = nullptr;
    EntryGetTextFn entry_get_text = nullptr;
    CheckBtnNewFn check_button_new_with_label = nullptr;
    ToggleSetActiveFn toggle_button_set_active = nullptr;
    ToggleGetActiveFn toggle_button_get_active = nullptr;
    ProgressNewFn progress_bar_new = nullptr;
    ProgressSetFracFn progress_bar_set_fraction = nullptr;
    BtnNewLabelFn button_new_with_label = nullptr;
    BtnSetLabelFn button_set_label = nullptr;
    WidgetSetSensitiveFn widget_set_sensitive = nullptr;
    WidgetShowAllFn widget_show_all = nullptr;
    SignalConnectDataFn signal_connect_data = nullptr;

    template <typename Fn>
    bool loadSym(Fn &out, const char *name) {
        out = reinterpret_cast<Fn>(dlsym(lib, name));
        return out != nullptr;
    }

    bool load() {
        lib = dlopen("libgtk-3.so.0", RTLD_LAZY);
        if (!lib) return false;
        return loadSym(init_check, "gtk_init_check") && loadSym(main, "gtk_main") &&
               loadSym(main_quit, "gtk_main_quit") &&
               loadSym(events_pending, "gtk_events_pending") &&
               loadSym(main_iteration, "gtk_main_iteration") &&
               loadSym(window_new, "gtk_window_new") &&
               loadSym(window_set_title, "gtk_window_set_title") &&
               loadSym(window_set_default_size, "gtk_window_set_default_size") &&
               loadSym(window_set_position, "gtk_window_set_position") &&
               loadSym(container_set_border_width, "gtk_container_set_border_width") &&
               loadSym(container_add, "gtk_container_add") && loadSym(gtkVBoxNew, "gtk_box_new") &&
               loadSym(gtkVBoxPackStart, "gtk_box_pack_start") &&
               loadSym(label_new, "gtk_label_new") &&
               loadSym(label_set_markup, "gtk_label_set_markup") &&
               loadSym(label_set_text, "gtk_label_set_text") &&
               loadSym(label_set_xalign, "gtk_label_set_xalign") &&
               loadSym(entry_new, "gtk_entry_new") &&
               loadSym(entry_set_text, "gtk_entry_set_text") &&
               loadSym(entry_get_text, "gtk_entry_get_text") &&
               loadSym(check_button_new_with_label, "gtk_check_button_new_with_label") &&
               loadSym(toggle_button_set_active, "gtk_toggle_button_set_active") &&
               loadSym(toggle_button_get_active, "gtk_toggle_button_get_active") &&
               loadSym(progress_bar_new, "gtk_progress_bar_new") &&
               loadSym(progress_bar_set_fraction, "gtk_progress_bar_set_fraction") &&
               loadSym(button_new_with_label, "gtk_button_new_with_label") &&
               loadSym(button_set_label, "gtk_button_set_label") &&
               loadSym(widget_set_sensitive, "gtk_widget_set_sensitive") &&
               loadSym(widget_show_all, "gtk_widget_show_all") &&
               loadSym(signal_connect_data, "g_signal_connect_data");
    }
};

struct GuiCtx {
    GtkApi gtk;
    std::string selfPath;
    std::string version;
    void *entry = nullptr;
    void *chkPath = nullptr;
    void *chkLsp = nullptr;
    void *progress = nullptr;
    void *status = nullptr;
    void *btnInstall = nullptr;
    bool done = false;
};

void onGtkDestroy(void *, void *ud) {
    auto *ctx = static_cast<GuiCtx *>(ud);
    ctx->gtk.main_quit();
}

void onGtkInstallClicked(void *, void *ud) {
    auto *ctx = static_cast<GuiCtx *>(ud);
    if (ctx->done) {
        ctx->gtk.main_quit();
        return;
    }
    const char *rawPrefix = ctx->gtk.entry_get_text(ctx->entry);
    const std::string prefix = (rawPrefix && *rawPrefix) ? std::string(rawPrefix) : defaultPrefix();
    const bool doPath = ctx->gtk.toggle_button_get_active(ctx->chkPath) != 0;
    const bool doLsp = ctx->gtk.toggle_button_get_active(ctx->chkLsp) != 0;

    ctx->gtk.widget_set_sensitive(ctx->entry, 0);
    ctx->gtk.widget_set_sensitive(ctx->chkPath, 0);
    ctx->gtk.widget_set_sensitive(ctx->chkLsp, 0);
    ctx->gtk.widget_set_sensitive(ctx->btnInstall, 0);

    std::string finalMsg;
    const bool ok = performInstall(
        ctx->selfPath, prefix, doPath, doLsp, finalMsg, [&](int pct, const std::string &st) {
            ctx->gtk.progress_bar_set_fraction(ctx->progress, static_cast<double>(pct) / 100.0);
            ctx->gtk.label_set_text(ctx->status, st.c_str());
            while (ctx->gtk.events_pending()) ctx->gtk.main_iteration();
        });
    ctx->gtk.label_set_text(ctx->status, finalMsg.c_str());
    ctx->gtk.widget_set_sensitive(ctx->btnInstall, 1);
    ctx->gtk.button_set_label(ctx->btnInstall, ok ? "Finish" : "Retry");
    ctx->done = ok;
}

bool tryRunGtkGui(int argc, char **argv, const std::string &selfPath, const std::string &version) {
    const char *disp = std::getenv("DISPLAY");
    const char *wayl = std::getenv("WAYLAND_DISPLAY");
    if ((!disp || !*disp) && (!wayl || !*wayl)) return false;

    GuiCtx ctx;
    ctx.selfPath = selfPath;
    ctx.version = version;
    if (!ctx.gtk.load()) return false;
    if (!ctx.gtk.init_check(&argc, &argv)) return false;

    const std::string defPfx = defaultPrefix();
    const std::string prevVer = detectExistingVersion(defPfx);
    const bool isUpgrade = !prevVer.empty();

    void *win = ctx.gtk.window_new(0);
    const std::string title = "Stag " + version + " Setup";
    ctx.gtk.window_set_title(win, title.c_str());
    ctx.gtk.window_set_default_size(win, 500, 320);
    ctx.gtk.window_set_position(win, 1); // GTK_WIN_POS_CENTER
    ctx.gtk.container_set_border_width(win, 18);

    void *vlayout = ctx.gtk.gtkVBoxNew(1, 10); // vertical
    ctx.gtk.container_add(win, vlayout);

    void *hdr = ctx.gtk.label_new(nullptr);
    const std::string markup = "<span size='x-large' weight='bold'>Stag " + version +
                               "</span>\n<span size='small'>Stag Compiler (stagc) and Optional "
                               "Language Server (stag-lsp)</span>";
    ctx.gtk.label_set_markup(hdr, markup.c_str());
    ctx.gtk.label_set_xalign(hdr, 0.0f);
    ctx.gtk.gtkVBoxPackStart(vlayout, hdr, 0, 0, 4);

    void *lblDir = ctx.gtk.label_new("Install Prefix:");
    ctx.gtk.label_set_xalign(lblDir, 0.0f);
    ctx.gtk.gtkVBoxPackStart(vlayout, lblDir, 0, 0, 0);

    ctx.entry = ctx.gtk.entry_new();
    ctx.gtk.entry_set_text(ctx.entry, defPfx.c_str());
    ctx.gtk.gtkVBoxPackStart(vlayout, ctx.entry, 0, 0, 0);

    ctx.chkPath = ctx.gtk.check_button_new_with_label("Add <prefix>/bin to shell PATH");
    ctx.gtk.toggle_button_set_active(ctx.chkPath, 1);
    ctx.gtk.gtkVBoxPackStart(vlayout, ctx.chkPath, 0, 0, 0);

    ctx.chkLsp = ctx.gtk.check_button_new_with_label(
        "Install Stag Language Server (stag-lsp) for IDE support");
    ctx.gtk.toggle_button_set_active(ctx.chkLsp, 1);
    ctx.gtk.gtkVBoxPackStart(vlayout, ctx.chkLsp, 0, 0, 0);

    ctx.progress = ctx.gtk.progress_bar_new();
    ctx.gtk.gtkVBoxPackStart(vlayout, ctx.progress, 0, 0, 4);

    const std::string initStatus =
        isUpgrade ? ("Existing installation detected (v" + prevVer + ") — ready to upgrade.")
                  : ("Ready to install Stag " + version + ".");
    ctx.status = ctx.gtk.label_new(initStatus.c_str());
    ctx.gtk.label_set_xalign(ctx.status, 0.0f);
    ctx.gtk.gtkVBoxPackStart(vlayout, ctx.status, 0, 0, 2);

    ctx.btnInstall = ctx.gtk.button_new_with_label(isUpgrade ? "Upgrade" : "Install");
    ctx.gtk.gtkVBoxPackStart(vlayout, ctx.btnInstall, 0, 0, 4);

    ctx.gtk.signal_connect_data(win, "destroy", reinterpret_cast<void *>(onGtkDestroy), &ctx,
                                nullptr, 0);
    ctx.gtk.signal_connect_data(ctx.btnInstall, "clicked",
                                reinterpret_cast<void *>(onGtkInstallClicked), &ctx, nullptr, 0);

    ctx.gtk.widget_show_all(win);
    ctx.gtk.main();
    return true;
}

} // namespace

int main(int argc, char **argv) {
    const std::string selfPath = getSelfPath();
    if (selfPath.empty()) {
        std::cerr << "Error: cannot resolve installer executable path.\n";
        return 1;
    }

    std::string version = "0.1.0";
    {
        std::ifstream ifs(selfPath, std::ios::binary);
        stag_inst::BundleIndex idx;
        std::string err;
        if (ifs && stag_inst::readBundleIndex(ifs, idx, err) && !idx.version.empty()) {
            version = idx.version;
        }
    }

    bool forceCli = false;
    bool autoYes = false;
    bool optPath = true;
    bool optLsp = true;
    std::string prefix = defaultPrefix();

    for (int i = 1; i < argc; ++i) {
        const std::string arg(argv[i]);
        if (arg == "--help" || arg == "-h") {
            std::cout << "Stag " << version << " Linux Installer\n"
                      << "Usage: " << argv[0]
                      << " [--cli] [--yes] [--prefix=<dir>] [--no-path] [--no-lsp | --with-lsp]\n";
            return 0;
        }
        if (arg == "--cli") forceCli = true;
        else if (arg == "--yes" || arg == "-y") {
            autoYes = true;
            forceCli = true;
        } else if (arg == "--no-path") optPath = false;
        else if (arg == "--no-lsp") optLsp = false;
        else if (arg == "--with-lsp") optLsp = true;
        else if (arg.rfind("--prefix=", 0) == 0) {
            prefix = arg.substr(9);
        }
    }

    if (!forceCli && tryRunGtkGui(argc, argv, selfPath, version)) {
        return 0;
    }

    // Terminal (CLI / TUI) mode
    std::cout << "=== Stag " << version << " Installer (Linux) ===\n";
    const std::string prevVer = detectExistingVersion(prefix);
    if (!prevVer.empty()) {
        std::cout << "Existing installation detected (v" << prevVer << ") at " << prefix
                  << " -> upgrading to v" << version << ".\n";
    } else {
        std::cout << "Fresh installation of Stag " << version << " (stagc, optional stag-lsp).\n";
    }

    if (!autoYes) {
        std::cout << "Install prefix [" << prefix << "]: " << std::flush;
        std::string line;
        if (std::getline(std::cin, line) && !line.empty()) {
            prefix = line;
        }
        std::cout << "Add " << prefix << "/bin to shell PATH? [Y/n]: " << std::flush;
        if (std::getline(std::cin, line) && !line.empty() &&
            (line[0] == 'n' || line[0] == 'N')) {
            optPath = false;
        }
        std::cout << "Install Stag Language Server (stag-lsp) for IDE support? [Y/n]: " << std::flush;
        if (std::getline(std::cin, line) && !line.empty() &&
            (line[0] == 'n' || line[0] == 'N')) {
            optLsp = false;
        }
    }

    std::string status;
    const bool ok = performInstall(selfPath, prefix, optPath, optLsp, status,
                                   [](int pct, const std::string &st) {
                                       std::cout << "[" << pct << "%] " << st << "\n";
                                   });
    if (!ok) {
        std::cerr << "Error: " << status << "\n";
        return 1;
    }
    std::cout << status << "\n";
    return 0;
}
