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

// Multi-Core Cooperative 7-Engine Orchestrator for the Standalone Stag Fuzzer Ensemble.
// Runs 7 distinct, orthogonal fuzzing engines simultaneously across ALL CPU cores:
//   Engine 1: LLVM libFuzzer         (Official LLVM Entropic + SanCov + Stag mutator)
//   Engine 2: Google Honggfuzz       (Official mangle.c + SanCov + CMP auto-dict)
//   Engine 3: AFL++                  (Official afl-mutations.h Havoc/Explore/Text/Splice)
//   Engine 4: MOpt-Adaptive+RedQueen (Official afl-fuzz-mopt-adaptive.c + NDSS '19 I2S CMP solver)
//   Engine 5: AutoTokens             (Token-level structural lexer fuzzer + live vocab)
//   Engine 6: Gramatron + Superion   (Official HexHive PDA automaton + live AST-subtree splicer)
//   Engine 7: DiagSoundness          (Bidirectional error-path, false-positive/negative & Z3 CE oracle)
//
// Each 1 ensemble round (`--runs=N`) executes 1 test per engine (7x total executions),
// cooperatively sharing one evolving corpus, one Hunted.txt bug log, live & final combined
// 7-engine exact Clang llvm-cov coverage, and graceful Ctrl+C shutdown with full log.txt output!

#include "stag_fuzz_synth.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <fcntl.h>
#include <signal.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace fs = std::filesystem;

namespace {

constexpr size_t kNumEngines = 8;

enum class EngineKind : uint8_t {
    LibFuzzer = 0,
    Honggfuzz = 1,
    AflPP = 2,
    MoptRedQueen = 3,
    AutoTokens = 4,
    Gramatron = 5,
    DiagSoundness = 6,
    CImport = 7,
};

const char *engineLabel(EngineKind k) noexcept {
    switch (k) {
    case EngineKind::LibFuzzer: return "LLVM libFuzzer";
    case EngineKind::Honggfuzz: return "Google Honggfuzz";
    case EngineKind::AflPP: return "AFL++";
    case EngineKind::MoptRedQueen: return "MOpt-Adaptive + RedQueen";
    case EngineKind::AutoTokens: return "AutoTokens (Token-Level)";
    case EngineKind::Gramatron: return "Gramatron PDA + Superion AST";
    case EngineKind::DiagSoundness: return "DiagSoundness (Error-Path)";
    case EngineKind::CImport: return "CImport (libclang + ABI + Z3)";
    }
    return "?";
}

const char *engineShort(EngineKind k) noexcept {
    switch (k) {
    case EngineKind::LibFuzzer: return "LF";
    case EngineKind::Honggfuzz: return "HF";
    case EngineKind::AflPP: return "AFL";
    case EngineKind::MoptRedQueen: return "MQ";
    case EngineKind::AutoTokens: return "AT";
    case EngineKind::Gramatron: return "GR";
    case EngineKind::DiagSoundness: return "DS";
    case EngineKind::CImport: return "CI";
    }
    return "?";
}

const char *engineTag(EngineKind k) noexcept {
    switch (k) {
    case EngineKind::LibFuzzer: return "lf";
    case EngineKind::Honggfuzz: return "hf";
    case EngineKind::AflPP: return "afl";
    case EngineKind::MoptRedQueen: return "mq";
    case EngineKind::AutoTokens: return "at";
    case EngineKind::Gramatron: return "gr";
    case EngineKind::DiagSoundness: return "ds";
    case EngineKind::CImport: return "ci";
    }
    return "?";
}

struct Config {
    uint64_t roundsPerEngine = 20000; // `--runs=N` => N runs per engine => 6*N total executions!
    uint32_t threads = 0;             // 0 = auto (all CPU cores, split evenly across 6 engines)
    uint64_t maxTimeSec = 0;
    uint32_t covIntervalSec = 4;
    uint32_t maxLen = 4096;
    uint32_t timeoutSec = 5;
    std::array<fs::path, kNumEngines> engineExes;
    fs::path corpusDir;
    fs::path dictFile;
    fs::path huntedFile = "Hunted.txt";
    fs::path logFile = "log.txt";
    fs::path regressionDir;
    fs::path srcDir;
    fs::path workDir;
    bool keepGoing = true;
    bool freshCorpus = false;
};

struct CoverageStats {
    bool valid = false;
    double linePct = 0.0;
    uint64_t linesCovered = 0;
    uint64_t linesTotal = 0;
    double fnPct = 0.0;
    double regionPct = 0.0;
    double branchPct = 0.0;
    std::string fullReportText;
};

struct WorkerState {
    uint32_t id = 0;
    EngineKind engine = EngineKind::LibFuzzer;
    bool isPublisher = false;
    std::atomic<uint64_t> doneRuns{0};
    std::atomic<uint64_t> activeRuns{0};
    std::atomic<uint64_t> peakFt{0};
    std::atomic<uint64_t> lastCorp{0};
    std::atomic<uint32_t> restarts{0};
    std::atomic<bool> finished{false};
};

constexpr size_t kNumSeverities = 4;
enum class FindingSeverity : uint8_t {
    Critical = 0,
    High = 1,
    Medium = 2,
    Low = 3,
};

constexpr size_t kNumComponents = 11;
enum class FindingComponent : uint8_t {
    Lexer = 0,
    Parser = 1,
    Sema = 2,
    Szsm = 3,
    Z3 = 4,
    Hints = 5,
    Unsafe = 6,
    CodeGen = 7,
    Opt = 8,
    Formatter = 9,
    Runtime = 10,
};

const char *severityName(FindingSeverity s) noexcept {
    switch (s) {
    case FindingSeverity::Critical: return "CRITICAL";
    case FindingSeverity::High: return "HIGH";
    case FindingSeverity::Medium: return "MEDIUM";
    case FindingSeverity::Low: return "LOW";
    }
    return "MEDIUM";
}

const char *componentName(FindingComponent c) noexcept {
    switch (c) {
    case FindingComponent::Lexer: return "lexer";
    case FindingComponent::Parser: return "parser";
    case FindingComponent::Sema: return "sema";
    case FindingComponent::Szsm: return "szsm";
    case FindingComponent::Z3: return "z3";
    case FindingComponent::Hints: return "hints";
    case FindingComponent::Unsafe: return "unsafe";
    case FindingComponent::CodeGen: return "codegen";
    case FindingComponent::Opt: return "opt";
    case FindingComponent::Formatter: return "formatter";
    case FindingComponent::Runtime: return "runtime";
    }
    return "runtime";
}

const char *componentShort(FindingComponent c) noexcept {
    switch (c) {
    case FindingComponent::Lexer: return "lex";
    case FindingComponent::Parser: return "par";
    case FindingComponent::Sema: return "sema";
    case FindingComponent::Szsm: return "szsm";
    case FindingComponent::Z3: return "z3";
    case FindingComponent::Hints: return "hint";
    case FindingComponent::Unsafe: return "unsf";
    case FindingComponent::CodeGen: return "cg";
    case FindingComponent::Opt: return "opt";
    case FindingComponent::Formatter: return "fmt";
    case FindingComponent::Runtime: return "rt";
    }
    return "rt";
}

FindingSeverity parseSeverity(std::string_view s) noexcept {
    if (s == "CRITICAL") return FindingSeverity::Critical;
    if (s == "HIGH") return FindingSeverity::High;
    if (s == "LOW") return FindingSeverity::Low;
    return FindingSeverity::Medium;
}

FindingComponent parseComponent(std::string_view s) noexcept {
    if (s == "lexer") return FindingComponent::Lexer;
    if (s == "parser") return FindingComponent::Parser;
    if (s == "sema") return FindingComponent::Sema;
    if (s == "szsm") return FindingComponent::Szsm;
    if (s == "z3") return FindingComponent::Z3;
    if (s == "hints") return FindingComponent::Hints;
    if (s == "unsafe") return FindingComponent::Unsafe;
    if (s == "codegen") return FindingComponent::CodeGen;
    if (s == "opt") return FindingComponent::Opt;
    if (s == "formatter") return FindingComponent::Formatter;
    return FindingComponent::Runtime;
}

struct FindingAlert {
    FindingSeverity severity = FindingSeverity::Medium;
    FindingComponent component = FindingComponent::Runtime;
    std::string category;
    std::string engine;
    std::string sigHex;
};

std::mutex gHuntedMtx;
std::mutex gCovMtx;
std::mutex gProcMtx;
std::mutex gAlertMtx;
std::atomic<uint64_t> gBugsHunted{0};
std::atomic<uint64_t> gCrashBugs{0};
std::atomic<uint64_t> gInvariantBugs{0};
std::array<std::atomic<uint64_t>, kNumEngines> gBugsByEngine{};
std::array<std::atomic<uint64_t>, kNumSeverities> gBugsBySeverity{};
std::array<std::atomic<uint64_t>, kNumComponents> gBugsByComponent{};
std::vector<FindingAlert> gPendingAlerts;
std::atomic<bool> gStopRequested{false};
std::atomic<bool> gInterrupted{false};
std::unordered_set<std::string> gHarvestedArtifacts;
CoverageStats gLiveCov;

#ifdef _WIN32
std::vector<HANDLE> gActiveChildHandles;
BOOL WINAPI consoleCtrlHandler(DWORD ctrlType) {
    if (ctrlType == CTRL_C_EVENT || ctrlType == CTRL_BREAK_EVENT || ctrlType == CTRL_CLOSE_EVENT) {
        if (!gInterrupted.exchange(true)) {
            gStopRequested.store(true, std::memory_order_release);
            std::fprintf(stderr,
                         "\x1b[?25h\n[sigint] terminating workers and finalizing coverage report...\n");
            std::fflush(stderr);
            std::lock_guard<std::mutex> lk(gProcMtx);
            for (HANDLE h : gActiveChildHandles) {
                if (h) TerminateProcess(h, 0);
            }
        }
        return TRUE;
    }
    return FALSE;
}
#else
void posixSigIntHandler(int) {
    gInterrupted.store(true, std::memory_order_release);
    gStopRequested.store(true, std::memory_order_release);
}
#endif

std::string utcNow() {
    std::time_t now = std::time(nullptr);
    std::tm tmBuf{};
#ifdef _WIN32
    gmtime_s(&tmBuf, &now);
#else
    gmtime_r(&now, &tmBuf);
#endif
    char buf[32];
    std::snprintf(buf, sizeof(buf), "%04d-%02d-%02dT%02d:%02d:%02dZ",
                  tmBuf.tm_year + 1900, tmBuf.tm_mon + 1, tmBuf.tm_mday,
                  tmBuf.tm_hour, tmBuf.tm_min, tmBuf.tm_sec);
    return buf;
}

std::string fmtDuration(double sec) {
    if (!std::isfinite(sec) || sec < 0.0) return "--:--";
    const uint64_t total = static_cast<uint64_t>(sec);
    const uint64_t h = total / 3600;
    const uint64_t m = (total % 3600) / 60;
    const uint64_t s = total % 60;
    char buf[32];
    if (h > 0) {
        std::snprintf(buf, sizeof(buf), "%llu:%02llu:%02llu",
                      static_cast<unsigned long long>(h),
                      static_cast<unsigned long long>(m),
                      static_cast<unsigned long long>(s));
    } else {
        std::snprintf(buf, sizeof(buf), "%02llu:%02llu",
                      static_cast<unsigned long long>(m),
                      static_cast<unsigned long long>(s));
    }
    return buf;
}

std::string fmtCommas(uint64_t v) {
    std::string s = std::to_string(v);
    std::string out;
    out.reserve(s.size() + s.size() / 3);
    const size_t n = s.size();
    for (size_t i = 0; i < n; ++i) {
        if (i > 0 && (n - i) % 3 == 0) out.push_back(',');
        out.push_back(s[i]);
    }
    return out;
}

std::string fmtCompact(uint64_t v) {
    char buf[32];
    if (v >= 1000000000ULL) {
        std::snprintf(buf, sizeof(buf), "%.2fG", static_cast<double>(v) / 1e9);
    } else if (v >= 1000000ULL) {
        std::snprintf(buf, sizeof(buf), "%.2fM", static_cast<double>(v) / 1e6);
    } else if (v >= 10000ULL) {
        std::snprintf(buf, sizeof(buf), "%.1fk", static_cast<double>(v) / 1e3);
    } else {
        std::snprintf(buf, sizeof(buf), "%llu", static_cast<unsigned long long>(v));
    }
    return buf;
}

int getConsoleWidth() noexcept {
#ifdef _WIN32
    CONSOLE_SCREEN_BUFFER_INFO csbi{};
    if (GetConsoleScreenBufferInfo(GetStdHandle(STD_OUTPUT_HANDLE), &csbi)) {
        const int w = static_cast<int>(csbi.srWindow.Right - csbi.srWindow.Left + 1);
        if (w >= 40) return w;
    }
#else
    struct winsize ws{};
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) == 0 && ws.ws_col >= 40) {
        return static_cast<int>(ws.ws_col);
    }
#endif
    return 100;
}

std::string quoteArg(const std::string &a) {
    if (a.find_first_of(" \t\"") == std::string::npos) return a;
    std::string out = "\"";
    for (char c : a) {
        if (c == '"') out += "\\\"";
        else out.push_back(c);
    }
    out.push_back('"');
    return out;
}

int runCaptureCommand(const std::string &cmdLine, std::string &outText) {
    outText.clear();
#ifdef _WIN32
    SECURITY_ATTRIBUTES sa{};
    sa.nLength = sizeof(sa);
    sa.bInheritHandle = TRUE;
    HANDLE hRead = nullptr, hWrite = nullptr;
    if (!CreatePipe(&hRead, &hWrite, &sa, 0)) return -1;
    SetHandleInformation(hRead, HANDLE_FLAG_INHERIT, 0);

    STARTUPINFOA si{};
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdOutput = hWrite;
    si.hStdError = hWrite;
    si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);

    PROCESS_INFORMATION pi{};
    std::string mutableCmd = cmdLine;
    BOOL ok = CreateProcessA(nullptr, mutableCmd.data(), nullptr, nullptr, TRUE,
                             CREATE_NO_WINDOW, nullptr, nullptr, &si, &pi);
    CloseHandle(hWrite);
    if (!ok) {
        CloseHandle(hRead);
        return -1;
    }

    char buf[4096];
    DWORD nRead = 0;
    while (ReadFile(hRead, buf, sizeof(buf), &nRead, nullptr) && nRead > 0) {
        outText.append(buf, nRead);
    }
    WaitForSingleObject(pi.hProcess, INFINITE);
    DWORD exitCode = 1;
    GetExitCodeProcess(pi.hProcess, &exitCode);
    CloseHandle(hRead);
    CloseHandle(pi.hProcess);
    CloseHandle(pi.hThread);
    return static_cast<int>(exitCode);
#else
    FILE *fp = popen((cmdLine + " 2>&1").c_str(), "r");
    if (!fp) return -1;
    char buf[4096];
    while (size_t n = std::fread(buf, 1, sizeof(buf), fp)) {
        outText.append(buf, n);
    }
    int status = pclose(fp);
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
#endif
}

bool parseLlvmCovTotal(const std::string &report, CoverageStats &out) {
    std::istringstream iss(report);
    std::string line;
    std::string totalLine;
    while (std::getline(iss, line)) {
        if (line.rfind("TOTAL", 0) == 0) totalLine = line;
    }
    if (totalLine.empty()) return false;

    std::istringstream ls(totalLine);
    std::vector<std::string> toks;
    std::string tok;
    while (ls >> tok) toks.push_back(tok);
    if (toks.size() < 10) return false;

    auto parsePct = [](const std::string &s) -> double {
        std::string c = s;
        if (!c.empty() && c.back() == '%') c.pop_back();
        if (c == "-") return 0.0;
        return std::strtod(c.c_str(), nullptr);
    };
    const uint64_t totalLines = std::strtoull(toks[7].c_str(), nullptr, 10);
    const uint64_t missedLines = std::strtoull(toks[8].c_str(), nullptr, 10);
    out.valid = true;
    out.regionPct = parsePct(toks[3]);
    out.fnPct = parsePct(toks[6]);
    out.linesTotal = totalLines;
    out.linesCovered = (totalLines >= missedLines) ? (totalLines - missedLines) : 0;
    out.linePct = parsePct(toks[9]);
    if (toks.size() >= 13) out.branchPct = parsePct(toks[12]);
    out.fullReportText = report;
    return true;
}

// Compute exact combined source-line coverage across ALL 6 engines using llvm-profdata + llvm-cov!
CoverageStats computeExactLlvmCoverage(const Config &cfg, const fs::path &profDir) {
    CoverageStats stats;
    std::vector<fs::path> rawFiles;
    std::error_code ec;
    if (fs::exists(profDir, ec)) {
        for (const auto &ent : fs::directory_iterator(profDir, ec)) {
            if (ent.is_regular_file() && ent.path().extension() == ".profraw" &&
                ent.file_size(ec) > 0) {
                rawFiles.push_back(ent.path());
            }
        }
    }
    if (rawFiles.empty()) return stats;

    const fs::path mergedFile = profDir / "merged.profdata";
    std::ostringstream mergeCmd;
    mergeCmd << "llvm-profdata merge -sparse ";
    for (const auto &rf : rawFiles) {
        mergeCmd << quoteArg(rf.string()) << " ";
    }
    mergeCmd << "-o " << quoteArg(mergedFile.string());

    std::string mergeOut;
    if (runCaptureCommand(mergeCmd.str(), mergeOut) != 0 || !fs::exists(mergedFile, ec)) {
        return stats;
    }

    std::ostringstream covCmd;
    covCmd << "llvm-cov report " << quoteArg(cfg.engineExes[0].string());
    for (size_t e = 1; e < kNumEngines; ++e) {
        covCmd << " -object " << quoteArg(cfg.engineExes[e].string());
    }
    covCmd << " -instr-profile=" << quoteArg(mergedFile.string())
           << " --ignore-filename-regex=" << quoteArg(".*(third_party|tools[/\\\\]fuzzer|build[/\\\\]generated).*")
           << " " << quoteArg(cfg.srcDir.string());

    std::string covOut;
    if (runCaptureCommand(covCmd.str(), covOut) != 0) {
        return stats;
    }
    parseLlvmCovTotal(covOut, stats);
    return stats;
}

void harvestCrashArtifact(const Config &cfg, EngineKind eng, const fs::path &artPath,
                          uint32_t workerId, int exitCode, const std::string &stderrTail) {
    std::lock_guard<std::mutex> lk(gHuntedMtx);
    const std::string key = artPath.filename().string();
    if (!gHarvestedArtifacts.insert(key).second) return;

    std::ifstream ifs(artPath, std::ios::binary);
    std::string payload;
    if (ifs) {
        std::ostringstream ss;
        ss << ifs.rdbuf();
        payload = ss.str();
    }

    std::string kind = "FATAL_CRASH";
    FindingSeverity sev = FindingSeverity::Critical;
    FindingComponent comp = FindingComponent::Runtime;
    if (key.find("ubsan-trap") != std::string::npos) {
        kind = "UBSAN_UNDEFINED_BEHAVIOR";
        sev = FindingSeverity::Critical;
    } else if (key.find("timeout-") != std::string::npos) {
        kind = "HANG_TIMEOUT";
        sev = FindingSeverity::High;
    } else if (key.find("oom-") != std::string::npos) {
        kind = "OUT_OF_MEMORY";
        sev = FindingSeverity::Critical;
    }

    std::ofstream ofs(cfg.huntedFile, std::ios::app | std::ios::binary);
    if (ofs) {
        ofs << "================================================================================\n"
            << "[HUNTED BUG] " << kind << " (engine=" << engineLabel(eng)
            << ", worker=" << workerId << ", exit=" << exitCode << ")\n"
            << "Severity  : " << severityName(sev) << "\n"
            << "Component : " << componentName(comp) << "\n"
            << "Timestamp : " << utcNow() << "\n"
            << "Artifact  : " << artPath.string() << " (" << payload.size() << " bytes)\n";
        if (!stderrTail.empty()) {
            ofs << "--- Worker Diagnostic Tail ---\n" << stderrTail << "\n";
        }
        ofs << "--- Reproducer Payload ---\n";
        if (!payload.empty() && static_cast<uint8_t>(payload[0]) == 0x01) {
            ofs << "(structured synth seed, hex): ";
            for (size_t i = 0; i < std::min<size_t>(payload.size(), 96); ++i) {
                char hb[4];
                std::snprintf(hb, sizeof(hb), "%02x", static_cast<unsigned char>(payload[i]));
                ofs << hb;
            }
            ofs << "\n";
        } else {
            ofs << payload << "\n";
        }
        ofs << "--- End Reproducer ---\n\n";
    }

    // Auto-export crash/UBSan/hang reproducer directly into CTest regression suite
    if (!cfg.regressionDir.empty() && !payload.empty()) {
        std::error_code rec;
        fs::create_directories(cfg.regressionDir, rec);
        std::string stagSrc = (static_cast<uint8_t>(payload[0]) == 0x01)
                                 ? stag::fuzz::synthesizeStagProgram(
                                       reinterpret_cast<const uint8_t *>(payload.data()), payload.size())
                                 : payload;
        uint64_t h = 14695981039346656037ULL;
        for (unsigned char c : stagSrc) { h ^= c; h *= 1099511628211ULL; }
        char hexSig[20];
        std::snprintf(hexSig, sizeof(hexSig), "%016llx", static_cast<unsigned long long>(h));
        std::string safeKind = kind;
        for (char &ch : safeKind) {
            if (ch >= 'A' && ch <= 'Z') ch = static_cast<char>(ch - 'A' + 'a');
            else if (!(ch >= 'a' && ch <= 'z') && !(ch >= '0' && ch <= '9')) ch = '_';
        }
        const fs::path regFile = cfg.regressionDir / ("fuzz_" + safeKind + "_" + hexSig + ".stag");
        if (!fs::exists(regFile, rec)) {
            std::ofstream rofs(regFile, std::ios::binary | std::ios::trunc);
            if (rofs) {
                rofs << "// auto-exported fuzzer regression | kind=" << kind
                     << " | engine=" << engineLabel(eng) << " | sig=0x" << hexSig << "\n"
                     << stagSrc;
                if (stagSrc.empty() || stagSrc.back() != '\n') rofs << "\n";
            }
        }
    }

    gCrashBugs.fetch_add(1, std::memory_order_relaxed);
    gBugsHunted.fetch_add(1, std::memory_order_relaxed);
    gBugsByEngine[static_cast<size_t>(eng)].fetch_add(1, std::memory_order_relaxed);
    gBugsBySeverity[static_cast<size_t>(sev)].fetch_add(1, std::memory_order_relaxed);
    gBugsByComponent[static_cast<size_t>(comp)].fetch_add(1, std::memory_order_relaxed);
    {
        std::lock_guard<std::mutex> alk(gAlertMtx);
        gPendingAlerts.push_back(FindingAlert{sev, comp, kind, engineShort(eng), key});
    }
}

// Auto-bootstrap 96 diverse structured seeds from scratch whenever corpus is empty or --fresh-corpus!
void autoBootstrapCorpus(const Config &cfg) {
    std::error_code ec;
    if (cfg.freshCorpus && fs::exists(cfg.corpusDir, ec)) {
        fs::remove_all(cfg.corpusDir, ec);
    }
    fs::create_directories(cfg.corpusDir, ec);

    size_t existing = 0;
    for (const auto &ent : fs::directory_iterator(cfg.corpusDir, ec)) {
        if (ent.is_regular_file()) ++existing;
    }
    if (existing >= 48) return;

    for (uint32_t i = 0; i < 96; ++i) {
        fs::path p = cfg.corpusDir / ("auto_synth_" + std::to_string(i) + ".bin");
        if (fs::exists(p, ec)) continue;
        std::ofstream ofs(p, std::ios::binary);
        if (!ofs) continue;
        std::vector<uint8_t> buf(64);
        buf[0] = 0x01; // triggers stag::fuzz::synthesizeStagProgram
        uint64_t x = 0x9e3779b97f4a7c15ULL * (i + 17);
        for (size_t k = 1; k < buf.size(); ++k) {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            buf[k] = static_cast<uint8_t>(x & 0xFF);
        }
        ofs.write(reinterpret_cast<const char *>(buf.data()),
                  static_cast<std::streamsize>(buf.size()));
    }
}

void parseWorkerLine(const std::string &line, WorkerState &ws) {
    if (line.rfind("STAG_HUNTED_BUG:", 0) == 0) {
        // Format: STAG_HUNTED_BUG:<ENGINE>:<SEVERITY>:<COMPONENT>:<CATEGORY>:0x<SIG>
        std::vector<std::string> parts;
        size_t pos = 0;
        while (pos <= line.size()) {
            size_t next = line.find(':', pos);
            if (next == std::string::npos) {
                parts.push_back(line.substr(pos));
                break;
            }
            parts.push_back(line.substr(pos, next - pos));
            pos = next + 1;
        }
        FindingSeverity sev = FindingSeverity::Medium;
        FindingComponent comp = FindingComponent::Runtime;
        std::string cat = "ORACLE_VIOLATION";
        std::string sigHex = "0x0";
        if (parts.size() >= 6) {
            sev = parseSeverity(parts[2]);
            comp = parseComponent(parts[3]);
            cat = parts[4];
            sigHex = parts[5];
        } else if (parts.size() >= 4) {
            cat = parts[2];
            sigHex = parts[3];
        }
        gInvariantBugs.fetch_add(1, std::memory_order_relaxed);
        gBugsHunted.fetch_add(1, std::memory_order_relaxed);
        gBugsByEngine[static_cast<size_t>(ws.engine)].fetch_add(1, std::memory_order_relaxed);
        gBugsBySeverity[static_cast<size_t>(sev)].fetch_add(1, std::memory_order_relaxed);
        gBugsByComponent[static_cast<size_t>(comp)].fetch_add(1, std::memory_order_relaxed);
        {
            std::lock_guard<std::mutex> alk(gAlertMtx);
            gPendingAlerts.push_back(
                FindingAlert{sev, comp, std::move(cat), engineShort(ws.engine), std::move(sigHex)});
        }
        return;
    }
    if (!line.empty() && line[0] == '#') {
        const uint64_t runs = std::strtoull(line.c_str() + 1, nullptr, 10);
        if (runs > ws.activeRuns.load(std::memory_order_relaxed)) {
            ws.activeRuns.store(runs, std::memory_order_relaxed);
        }
        if (size_t fp = line.find("ft: "); fp != std::string::npos) {
            const uint64_t ft = std::strtoull(line.c_str() + fp + 4, nullptr, 10);
            uint64_t prev = ws.peakFt.load(std::memory_order_relaxed);
            while (ft > prev && !ws.peakFt.compare_exchange_weak(prev, ft)) {}
        }
        if (size_t cp = line.find("corp: "); cp != std::string::npos) {
            const uint64_t corp = std::strtoull(line.c_str() + cp + 6, nullptr, 10);
            ws.lastCorp.store(corp, std::memory_order_relaxed);
        }
    }
}

void writeLogReport(const Config &cfg, const std::string &startTimestamp, double totalElapsed,
                    const std::array<uint32_t, kNumEngines> &coresPerEngine,
                    const std::array<uint64_t, kNumEngines> &engRuns,
                    const std::array<uint64_t, kNumEngines> &engFt,
                    uint32_t totalRestarts, size_t corpusCount,
                    const CoverageStats &cov, bool isFinal) {
    uint64_t grandTotalRuns = 0;
    for (size_t e = 0; e < kNumEngines; ++e) grandTotalRuns += engRuns[e];
    const uint64_t totalTargetExecs = cfg.roundsPerEngine * static_cast<uint64_t>(kNumEngines);
    const uint64_t totalBugs = gBugsHunted.load(std::memory_order_relaxed);
    const uint64_t crashBugs = gCrashBugs.load(std::memory_order_relaxed);
    const uint64_t invBugs = gInvariantBugs.load(std::memory_order_relaxed);
    const double avgRate = static_cast<double>(grandTotalRuns) / std::max(0.001, totalElapsed);

    std::ostringstream rep;
    rep << "stag-fuzz coverage & differential verification report ("
        << (isFinal ? (gInterrupted.load() ? "interrupted" : "completed") : "snapshot") << ")\n";
    rep << "--------------------------------------------------------------------------------\n";
    rep << "engines         : libFuzzer, Honggfuzz, AFL++, MOpt+RedQueen, AutoTokens, Gramatron+AST, DiagSoundness, CImport\n";
    rep << "instrumentation : clang -O2, sancov (8bit/cmp), ubsan-trap, llvm-cov\n";
    rep << "started (utc)   : " << startTimestamp << "\n";
    rep << "updated (utc)   : " << utcNow() << "\n";
    rep << "elapsed         : " << fmtDuration(totalElapsed) << " (" << std::fixed
        << std::setprecision(2) << totalElapsed << "s)\n";
    rep << "workers         : " << cfg.threads << " (";
    for (size_t e = 0; e < kNumEngines; ++e) {
        if (e > 0) rep << " ";
        rep << engineShort(static_cast<EngineKind>(e)) << "=" << coresPerEngine[e];
    }
    rep << ")\n";
    rep << "target          : " << fmtCommas(cfg.roundsPerEngine)
        << " rounds/engine (" << fmtCommas(totalTargetExecs) << " total execs)\n";
    rep << "executions      : " << fmtCommas(grandTotalRuns) << " ("
        << fmtCommas(static_cast<uint64_t>(avgRate)) << " exec/s)\n";
    for (size_t e = 0; e < kNumEngines; ++e) {
        rep << "  " << std::left << std::setw(28) << engineLabel(static_cast<EngineKind>(e))
            << ": " << std::right << fmtCommas(engRuns[e]) << " execs | peak_ft="
            << fmtCommas(engFt[e]) << " | findings=" << gBugsByEngine[e].load() << "\n";
    }
    rep << "corpus          : " << fmtCommas(corpusCount) << " units ("
        << cfg.corpusDir.string() << ")\n";
    rep << "restarts        : " << totalRestarts << "\n";
    rep << "findings        : " << totalBugs << " (crash/ubsan/timeout=" << crashBugs
        << ", oracle=" << invBugs << ") -> " << cfg.huntedFile.string() << "\n";
    rep << "  by severity   : CRITICAL=" << gBugsBySeverity[0].load(std::memory_order_relaxed)
        << " HIGH=" << gBugsBySeverity[1].load(std::memory_order_relaxed)
        << " MEDIUM=" << gBugsBySeverity[2].load(std::memory_order_relaxed)
        << " LOW=" << gBugsBySeverity[3].load(std::memory_order_relaxed) << "\n";
    rep << "  by component  :";
    bool anyCompRep = false;
    for (size_t c = 0; c < kNumComponents; ++c) {
        const uint64_t cnt = gBugsByComponent[c].load(std::memory_order_relaxed);
        if (cnt > 0) {
            rep << " " << componentName(static_cast<FindingComponent>(c)) << "=" << cnt;
            anyCompRep = true;
        }
    }
    if (!anyCompRep) rep << " none";
    rep << "\n";
    rep << "regressions     : " << cfg.regressionDir.string() << "\n";
    rep << "--------------------------------------------------------------------------------\n";
    if (cov.valid) {
        rep << "line coverage   : " << std::fixed << std::setprecision(2) << cov.linePct
            << "% (" << fmtCommas(cov.linesCovered) << "/" << fmtCommas(cov.linesTotal) << ")\n";
        rep << "func coverage   : " << cov.fnPct << "%\n";
        rep << "region coverage : " << cov.regionPct << "%\n";
        rep << "branch coverage : " << cov.branchPct << "%\n";
        rep << "--------------------------------------------------------------------------------\n\n";
        rep << "per-file source coverage (llvm-cov report):\n";
        rep << cov.fullReportText << "\n";
    } else {
        rep << "line coverage   : unavailable (no .profraw profiles written yet)\n";
        rep << "--------------------------------------------------------------------------------\n";
    }

    std::ofstream ofs(cfg.logFile, std::ios::binary | std::ios::trunc);
    if (ofs) ofs << rep.str();
}

void runWorkerLoop(const Config &cfg, uint64_t targetRuns, const fs::path &crashDir,
                   const fs::path &profDir, WorkerState &ws,
                   std::chrono::steady_clock::time_point campaignStart) {
    const fs::path &workerExe = cfg.engineExes[static_cast<size_t>(ws.engine)];
    const char *eTag = engineTag(ws.engine);
    uint32_t attempt = 0;

    while (!gStopRequested.load(std::memory_order_acquire)) {
        const uint64_t done = ws.doneRuns.load(std::memory_order_relaxed);
        if (done >= targetRuns) break;
        const uint64_t remaining = targetRuns - done;

        uint64_t remTime = 0;
        if (cfg.maxTimeSec > 0) {
            const double elapsed =
                std::chrono::duration<double>(std::chrono::steady_clock::now() - campaignStart)
                    .count();
            if (elapsed >= static_cast<double>(cfg.maxTimeSec)) break;
            remTime = std::max<uint64_t>(1, cfg.maxTimeSec - static_cast<uint64_t>(elapsed));
        }

        const fs::path profFile = profDir / (std::string(eTag) + "_w" + std::to_string(ws.id) +
                                             "_a" + std::to_string(attempt) + ".profraw");
        const std::string artPrefix =
            (crashDir / (std::string(eTag) + "_w" + std::to_string(ws.id) + "_a" +
                         std::to_string(attempt) + "_"))
                .string();
        const uint32_t seed = static_cast<uint32_t>(
            std::chrono::high_resolution_clock::now().time_since_epoch().count() ^
            (static_cast<uint64_t>(ws.id + 1) * 2654435761ULL) ^
            (static_cast<uint64_t>(ws.engine) * 11400714819323198485ULL) ^
            (static_cast<uint64_t>(attempt + 1) * 40503ULL));

        // 1 designated publisher per engine writes to sharedCorpusDir; all other workers
        // read from sharedCorpusDir and keep new seeds local/in-RAM (zero NTFS storms!).
        // For LLVM libFuzzer, libFuzzer unconditionally replays every file in its input corpus
        // before counting `-runs=N`. When `sharedCorpusDir` is larger than half the worker's
        // run budget, stage a strided sample into a local seed dir so bounded runs terminate on
        // budget instead of spending minutes replaying tens of thousands of seeds.
        const uint32_t reloadSec = (remaining > 5000) ? 45 : 0;
        std::ostringstream cmd;
        cmd << quoteArg(workerExe.string()) << " ";
        if (ws.engine == EngineKind::LibFuzzer) {
            const uint64_t seedCap = std::max<uint64_t>(64ULL, remaining / 2ULL);
            std::vector<fs::path> allSeeds;
            std::error_code dirEc;
            if (fs::is_directory(cfg.corpusDir, dirEc)) {
                for (const auto &ent : fs::directory_iterator(cfg.corpusDir, dirEc)) {
                    if (ent.is_regular_file(dirEc)) {
                        allSeeds.push_back(ent.path());
                    }
                }
            }
            if (allSeeds.size() > seedCap) {
                const fs::path sampleDir =
                    cfg.workDir / "local" / ("lf_sample_w" + std::to_string(ws.id));
                fs::remove_all(sampleDir, dirEc);
                fs::create_directories(sampleDir, dirEc);
                const size_t step = std::max<size_t>(1, allSeeds.size() / static_cast<size_t>(seedCap));
                size_t copied = 0;
                for (size_t idx = (static_cast<size_t>(ws.id) % step);
                     idx < allSeeds.size() && copied < seedCap; idx += step) {
                    fs::copy_file(allSeeds[idx], sampleDir / allSeeds[idx].filename(),
                                  fs::copy_options::overwrite_existing, dirEc);
                    ++copied;
                }
                if (ws.isPublisher) {
                    cmd << quoteArg(sampleDir.string());
                } else {
                    const fs::path localDir =
                        cfg.workDir / "local" / ("lf_w" + std::to_string(ws.id));
                    fs::create_directories(localDir, dirEc);
                    cmd << quoteArg(localDir.string()) << " " << quoteArg(sampleDir.string());
                }
            } else if (!ws.isPublisher) {
                const fs::path localDir = cfg.workDir / "local" / ("lf_w" + std::to_string(ws.id));
                fs::create_directories(localDir, dirEc);
                cmd << quoteArg(localDir.string()) << " " << quoteArg(cfg.corpusDir.string());
            } else {
                cmd << quoteArg(cfg.corpusDir.string());
            }
        } else {
            cmd << quoteArg(cfg.corpusDir.string());
        }
        cmd << " -runs=" << remaining
            << " -max_len=" << cfg.maxLen
            << " -timeout=" << cfg.timeoutSec
            << " -seed=" << seed
            << " -reload=" << reloadSec
            << " -artifact_prefix=" << quoteArg(artPrefix);
        if (ws.engine == EngineKind::LibFuzzer) {
            cmd << " -ignore_crashes=0 -print_final_stats=1";
        } else if (!ws.isPublisher) {
            cmd << " -no_corpus_write=1";
        }
        if (remTime > 0) cmd << " -max_total_time=" << remTime;
        if (!cfg.dictFile.empty() && fs::exists(cfg.dictFile)) {
            cmd << " -dict=" << quoteArg(cfg.dictFile.string());
        }

        ws.activeRuns.store(0, std::memory_order_relaxed);
        std::vector<std::string> tailLines;
        int exitCode = 0;

#ifdef _WIN32
        std::string envBlock;
        {
            LPCH curEnv = GetEnvironmentStringsA();
            if (curEnv) {
                for (const char *p = curEnv; *p != '\0'; p += std::strlen(p) + 1) {
                    std::string entry(p);
                    if (entry.rfind("LLVM_PROFILE_FILE=", 0) == 0 ||
                        entry.rfind("STAG_FUZZ_HUNTED_FILE=", 0) == 0 ||
                        entry.rfind("STAG_FUZZ_REGRESSION_DIR=", 0) == 0 ||
                        entry.rfind("STAG_FUZZ_PROF_FLUSH_EVERY=", 0) == 0) {
                        continue;
                    }
                    envBlock += entry;
                    envBlock.push_back('\0');
                }
                FreeEnvironmentStringsA(curEnv);
            }
            envBlock += "LLVM_PROFILE_FILE=" + profFile.string();
            envBlock.push_back('\0');
            envBlock += "STAG_FUZZ_HUNTED_FILE=" + cfg.huntedFile.string();
            envBlock.push_back('\0');
            if (!cfg.regressionDir.empty()) {
                envBlock += "STAG_FUZZ_REGRESSION_DIR=" + cfg.regressionDir.string();
                envBlock.push_back('\0');
            }
            envBlock += "STAG_FUZZ_PROF_FLUSH_EVERY=2000";
            envBlock.push_back('\0');
            envBlock.push_back('\0');
        }

        SECURITY_ATTRIBUTES sa{};
        sa.nLength = sizeof(sa);
        sa.bInheritHandle = TRUE;
        HANDLE hRead = nullptr, hWrite = nullptr;
        if (!CreatePipe(&hRead, &hWrite, &sa, 0)) break;
        SetHandleInformation(hRead, HANDLE_FLAG_INHERIT, 0);

        STARTUPINFOA si{};
        si.cb = sizeof(si);
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdOutput = hWrite;
        si.hStdError = hWrite;
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);

        PROCESS_INFORMATION pi{};
        std::string mutCmd = cmd.str();
        BOOL ok = CreateProcessA(nullptr, mutCmd.data(), nullptr, nullptr, TRUE,
                                 CREATE_NO_WINDOW, envBlock.data(), nullptr, &si, &pi);
        CloseHandle(hWrite);
        if (!ok) {
            CloseHandle(hRead);
            break;
        }

        {
            std::lock_guard<std::mutex> lk(gProcMtx);
            gActiveChildHandles.push_back(pi.hProcess);
        }

        std::string lineBuf;
        char chunk[1024];
        DWORD nRead = 0;
        while (ReadFile(hRead, chunk, sizeof(chunk), &nRead, nullptr) && nRead > 0) {
            for (DWORD i = 0; i < nRead; ++i) {
                const char c = chunk[i];
                if (c == '\n') {
                    if (!lineBuf.empty() && lineBuf.back() == '\r') lineBuf.pop_back();
                    parseWorkerLine(lineBuf, ws);
                    if (tailLines.size() >= 18) tailLines.erase(tailLines.begin());
                    tailLines.push_back(lineBuf);
                    lineBuf.clear();
                } else {
                    lineBuf.push_back(c);
                }
            }
        }
        if (!lineBuf.empty()) {
            parseWorkerLine(lineBuf, ws);
            tailLines.push_back(lineBuf);
        }

        WaitForSingleObject(pi.hProcess, INFINITE);
        DWORD dwExit = 0;
        GetExitCodeProcess(pi.hProcess, &dwExit);
        exitCode = static_cast<int>(dwExit);

        {
            std::lock_guard<std::mutex> lk(gProcMtx);
            gActiveChildHandles.erase(
                std::remove(gActiveChildHandles.begin(), gActiveChildHandles.end(), pi.hProcess),
                gActiveChildHandles.end());
        }

        CloseHandle(hRead);
        CloseHandle(pi.hProcess);
        CloseHandle(pi.hThread);
#else
        setenv("LLVM_PROFILE_FILE", profFile.c_str(), 1);
        setenv("STAG_FUZZ_HUNTED_FILE", cfg.huntedFile.c_str(), 1);
        if (!cfg.regressionDir.empty()) {
            setenv("STAG_FUZZ_REGRESSION_DIR", cfg.regressionDir.c_str(), 1);
        }
        setenv("STAG_FUZZ_PROF_FLUSH_EVERY", "2000", 1);
        FILE *fp = popen((cmd.str() + " 2>&1").c_str(), "r");
        if (!fp) break;
        char lineArr[2048];
        while (std::fgets(lineArr, sizeof(lineArr), fp)) {
            std::string ln(lineArr);
            while (!ln.empty() && (ln.back() == '\n' || ln.back() == '\r')) ln.pop_back();
            parseWorkerLine(ln, ws);
            if (tailLines.size() >= 18) tailLines.erase(tailLines.begin());
            tailLines.push_back(ln);
        }
        int status = pclose(fp);
        exitCode = WIFEXITED(status) ? WEXITSTATUS(status) : 1;
#endif

        const uint64_t ranThisAttempt = ws.activeRuns.exchange(0, std::memory_order_relaxed);
        const uint64_t credit = gStopRequested.load(std::memory_order_acquire)
                                    ? ranThisAttempt
                                    : std::max<uint64_t>(ranThisAttempt, (exitCode == 0 ? remaining : 1));
        ws.doneRuns.fetch_add(credit, std::memory_order_relaxed);

        // Harvest any crash/UBSan-trap/timeout/oom artifacts created by this worker attempt
        std::error_code ec;
        if (fs::exists(crashDir, ec)) {
            const std::string pfx =
                std::string(eTag) + "_w" + std::to_string(ws.id) + "_a" + std::to_string(attempt) + "_";
            for (const auto &ent : fs::directory_iterator(crashDir, ec)) {
                if (!ent.is_regular_file()) continue;
                const std::string fn = ent.path().filename().string();
                if (fn.rfind(pfx, 0) == 0) {
                    std::ostringstream tl;
                    for (const auto &l : tailLines) tl << l << "\n";
                    harvestCrashArtifact(cfg, ws.engine, ent.path(), ws.id, exitCode, tl.str());
                }
            }
        }

        if (exitCode == 0 || gStopRequested.load(std::memory_order_acquire)) break;
        if (!cfg.keepGoing) {
            gStopRequested.store(true, std::memory_order_release);
            break;
        }
        ws.restarts.fetch_add(1, std::memory_order_relaxed);
        ++attempt;
        if (attempt > 200) break;
    }
    ws.finished.store(true, std::memory_order_relaxed);
}

void printUsage(const char *prog) {
    std::cout
        << "stag-fuzz: 8-engine coverage-guided compiler fuzzer\n"
        << "  engines: libFuzzer, Honggfuzz, AFL++, MOpt+RedQueen, AutoTokens, Gramatron+AST, DiagSoundness, CImport\n\n"
        << "usage: " << prog << " [options]\n\n"
        << "options:\n"
        << "  --runs=<N>             rounds per engine (total execs = 8*N; default: 20000)\n"
        << "  --threads=<N|auto>     worker processes across 8 engines (default: auto)\n"
        << "  --max-time=<sec>       wall-clock limit in seconds (default: 0 = unlimited)\n"
        << "  --corpus=<dir>         shared corpus directory (synthesized if empty)\n"
        << "  --fresh-corpus         clear corpus directory before starting\n"
        << "  --dict=<file>          token dictionary file\n"
        << "  --hunted=<file>        findings log file (default: Hunted.txt)\n"
        << "  --regression-dir=<dir> directory for auto-exported CTest .stag regressions\n"
        << "  --log=<file>           coverage and summary report file (default: log.txt)\n"
        << "  --cov-interval=<sec>   llvm-cov refresh interval in seconds (default: 4)\n"
        << "  --max-len=<bytes>      maximum input size in bytes (default: 4096)\n"
        << "  --timeout=<sec>        per-input timeout in seconds (default: 5)\n"
        << "  --stop-on-crash        terminate after first fatal crash\n"
        << "  --help                 display this message\n";
}

} // namespace

int main(int argc, char **argv) {
#ifdef _WIN32
    HANDLE hOut = GetStdHandle(STD_OUTPUT_HANDLE);
    DWORD mode = 0;
    if (GetConsoleMode(hOut, &mode)) {
        SetConsoleMode(hOut, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING);
    }
    SetConsoleCtrlHandler(consoleCtrlHandler, TRUE);
#else
    signal(SIGINT, posixSigIntHandler);
    signal(SIGTERM, posixSigIntHandler);
#endif

    Config cfg;
    const fs::path exeDir = fs::weakly_canonical(fs::path(argv[0])).parent_path();
    const fs::path fuzzerRoot = exeDir.parent_path();
    const fs::path repoRoot = fuzzerRoot.parent_path().parent_path();

#ifdef _WIN32
    cfg.engineExes[0] = exeDir / "stag_fuzzer_libfuzzer.exe";
    cfg.engineExes[1] = exeDir / "stag_fuzzer_honggfuzz.exe";
    cfg.engineExes[2] = exeDir / "stag_fuzzer_aflpp.exe";
    cfg.engineExes[3] = exeDir / "stag_fuzzer_mopt_rq.exe";
    cfg.engineExes[4] = exeDir / "stag_fuzzer_autotokens.exe";
    cfg.engineExes[5] = exeDir / "stag_fuzzer_gramatron.exe";
    cfg.engineExes[6] = exeDir / "stag_fuzzer_diag_soundness.exe";
    cfg.engineExes[7] = exeDir / "stag_fuzzer_cimport.exe";
#else
    cfg.engineExes[0] = exeDir / "stag_fuzzer_libfuzzer";
    cfg.engineExes[1] = exeDir / "stag_fuzzer_honggfuzz";
    cfg.engineExes[2] = exeDir / "stag_fuzzer_aflpp";
    cfg.engineExes[3] = exeDir / "stag_fuzzer_mopt_rq";
    cfg.engineExes[4] = exeDir / "stag_fuzzer_autotokens";
    cfg.engineExes[5] = exeDir / "stag_fuzzer_gramatron";
    cfg.engineExes[6] = exeDir / "stag_fuzzer_diag_soundness";
    cfg.engineExes[7] = exeDir / "stag_fuzzer_cimport";
#endif
    cfg.corpusDir = fuzzerRoot / "corpus";
    cfg.dictFile = fuzzerRoot / "stag.dict";
    cfg.regressionDir = repoRoot / "tests" / "fuzzer_regressions";
    cfg.srcDir = repoRoot / "src";
    cfg.workDir = fuzzerRoot;

    for (int i = 1; i < argc; ++i) {
        std::string a(argv[i]);
        auto starts = [&](const char *p) { return a.rfind(p, 0) == 0; };
        if (a == "--help" || a == "-h") {
            printUsage(argv[0]);
            return 0;
        } else if (starts("--runs=")) {
            cfg.roundsPerEngine = std::strtoull(a.c_str() + 7, nullptr, 10);
        } else if (starts("--threads=")) {
            std::string v = a.substr(10);
            if (v != "auto") cfg.threads = static_cast<uint32_t>(std::strtoul(v.c_str(), nullptr, 10));
        } else if (starts("--max-time=")) {
            cfg.maxTimeSec = std::strtoull(a.c_str() + 11, nullptr, 10);
        } else if (starts("--corpus=")) {
            cfg.corpusDir = fs::path(a.substr(9));
        } else if (a == "--fresh-corpus") {
            cfg.freshCorpus = true;
        } else if (starts("--dict=")) {
            cfg.dictFile = fs::path(a.substr(7));
        } else if (starts("--hunted=")) {
            cfg.huntedFile = fs::path(a.substr(9));
        } else if (starts("--regression-dir=")) {
            cfg.regressionDir = fs::path(a.substr(17));
        } else if (starts("--log=")) {
            cfg.logFile = fs::path(a.substr(6));
        } else if (starts("--cov-interval=")) {
            cfg.covIntervalSec = static_cast<uint32_t>(std::strtoul(a.c_str() + 15, nullptr, 10));
        } else if (starts("--max-len=")) {
            cfg.maxLen = static_cast<uint32_t>(std::strtoul(a.c_str() + 10, nullptr, 10));
        } else if (starts("--timeout=")) {
            cfg.timeoutSec = static_cast<uint32_t>(std::strtoul(a.c_str() + 10, nullptr, 10));
        } else if (a == "--stop-on-crash") {
            cfg.keepGoing = false;
        } else {
            std::cerr << "error: unknown option '" << a << "'\n";
            printUsage(argv[0]);
            return 1;
        }
    }

    if (cfg.threads == 0) {
        cfg.threads = std::max<uint32_t>(static_cast<uint32_t>(kNumEngines),
                                         std::thread::hardware_concurrency());
    }
    if (cfg.threads < kNumEngines) cfg.threads = static_cast<uint32_t>(kNumEngines);
    if (cfg.roundsPerEngine == 0) cfg.roundsPerEngine = 20000;

    for (size_t e = 0; e < kNumEngines; ++e) {
        if (!fs::exists(cfg.engineExes[e])) {
            std::cerr << "error: missing engine binary: " << cfg.engineExes[e] << "\n";
            return 1;
        }
    }

    cfg.huntedFile = fs::absolute(cfg.huntedFile);
    cfg.logFile = fs::absolute(cfg.logFile);
    cfg.corpusDir = fs::absolute(cfg.corpusDir);
    if (!cfg.regressionDir.empty()) cfg.regressionDir = fs::absolute(cfg.regressionDir);

    const fs::path crashDir = cfg.workDir / "crashes";
    const fs::path profDir = cfg.workDir / "profiles";
    std::error_code ec;
    fs::remove_all(crashDir, ec);
    fs::create_directories(crashDir, ec);
    fs::remove_all(profDir, ec);
    fs::create_directories(profDir, ec);
    fs::remove_all(cfg.workDir / "local", ec);

    autoBootstrapCorpus(cfg);

    // Distribute CPU cores evenly across all 6 cooperating engines!
    std::array<uint32_t, kNumEngines> coresPerEngine{};
    for (uint32_t c = 0; c < cfg.threads; ++c) {
        ++coresPerEngine[c % kNumEngines];
    }
    const uint64_t totalTargetExecs = cfg.roundsPerEngine * static_cast<uint64_t>(kNumEngines);

    std::cout << "stag-fuzz: 8-engine coverage-guided compiler fuzzer (sancov, ubsan-trap, llvm-cov)\n"
              << "  engines : [1] libFuzzer (" << coresPerEngine[0] << ")"
              << "  [2] Honggfuzz (" << coresPerEngine[1] << ")"
              << "  [3] AFL++ (" << coresPerEngine[2] << ")"
              << "  [4] MOpt+RedQueen (" << coresPerEngine[3] << ")\n"
              << "            [5] AutoTokens (" << coresPerEngine[4] << ")"
              << "  [6] Gramatron+AST (" << coresPerEngine[5] << ")"
              << "  [7] DiagSoundness (" << coresPerEngine[6] << ")"
              << "  [8] CImport (" << coresPerEngine[7] << ")\n"
              << "  target  : " << fmtCommas(cfg.roundsPerEngine)
              << " rounds/engine (" << fmtCommas(totalTargetExecs) << " total execs)"
              << (cfg.maxTimeSec > 0 ? (" | max " + std::to_string(cfg.maxTimeSec) + "s") : "")
              << "\n"
              << "  corpus  : " << cfg.corpusDir.string() << "\n"
              << "  findings: " << cfg.huntedFile.string() << "\n"
              << "  regress : " << cfg.regressionDir.string() << "\n"
              << "  report  : " << cfg.logFile.string() << "\n\n";

    const auto startTp = std::chrono::steady_clock::now();
    const std::string startTimestamp = utcNow();

    std::vector<std::unique_ptr<WorkerState>> states;
    std::vector<std::thread> workers;
    states.reserve(cfg.threads);
    workers.reserve(cfg.threads);

    uint32_t globalWid = 0;
    for (size_t e = 0; e < kNumEngines; ++e) {
        const uint32_t nCores = coresPerEngine[e];
        const uint64_t baseShare = cfg.roundsPerEngine / nCores;
        const uint64_t extraShare = cfg.roundsPerEngine % nCores;
        for (uint32_t k = 0; k < nCores; ++k) {
            auto ws = std::make_unique<WorkerState>();
            ws->id = globalWid++;
            ws->engine = static_cast<EngineKind>(e);
            ws->isPublisher = (k == 0);
            WorkerState *wsPtr = ws.get();
            states.push_back(std::move(ws));
            const uint64_t myRuns = baseShare + (k < extraShare ? 1 : 0);
            workers.emplace_back(runWorkerLoop, std::cref(cfg), myRuns, std::cref(crashDir),
                                 std::cref(profDir), std::ref(*wsPtr), startTp);
        }
    }

    auto snapshotStats = [&](std::array<uint64_t, kNumEngines> &runsOut,
                             std::array<uint64_t, kNumEngines> &ftOut,
                             uint32_t &restartsOut) {
        runsOut.fill(0);
        ftOut.fill(0);
        restartsOut = 0;
        for (const auto &ws : states) {
            const size_t e = static_cast<size_t>(ws->engine);
            runsOut[e] += ws->doneRuns.load(std::memory_order_relaxed) +
                          ws->activeRuns.load(std::memory_order_relaxed);
            ftOut[e] = std::max(ftOut[e], ws->peakFt.load(std::memory_order_relaxed));
            restartsOut += ws->restarts.load(std::memory_order_relaxed);
        }
    };

    // Background combined 6-engine llvm-cov + live log.txt snapshot thread!
    std::atomic<bool> covDone{false};
    std::thread covThread([&]() {
        while (!covDone.load(std::memory_order_relaxed)) {
            for (uint32_t s = 0; s < cfg.covIntervalSec * 4 && !covDone.load(); ++s) {
                std::this_thread::sleep_for(std::chrono::milliseconds(250));
            }
            if (covDone.load()) break;
            CoverageStats st = computeExactLlvmCoverage(cfg, profDir);
            if (st.valid) {
                {
                    std::lock_guard<std::mutex> lk(gCovMtx);
                    gLiveCov = st;
                }
                std::array<uint64_t, kNumEngines> rSnap{}, fSnap{};
                uint32_t rstSnap = 0;
                snapshotStats(rSnap, fSnap, rstSnap);
                size_t corpCnt = 0;
                std::error_code cec;
                for (const auto &ent : fs::directory_iterator(cfg.corpusDir, cec)) {
                    if (ent.is_regular_file()) ++corpCnt;
                }
                const double el = std::chrono::duration<double>(
                                      std::chrono::steady_clock::now() - startTp)
                                      .count();
                writeLogReport(cfg, startTimestamp, el, coresPerEngine, rSnap, fSnap, rstSnap,
                               corpCnt, st, false);
            }
        }
    });

    bool isTty = true;
#ifdef _WIN32
    DWORD dummyMode = 0;
    isTty = (GetConsoleMode(GetStdHandle(STD_OUTPUT_HANDLE), &dummyMode) != 0);
#else
    isTty = (isatty(STDOUT_FILENO) != 0);
#endif

    auto lastPrint = std::chrono::steady_clock::now() - std::chrono::seconds(2);
    size_t prevLineLen = 0;
    if (isTty) {
        std::cout << "\x1b[?25l" << std::flush; // hide cursor for flicker-free live bar
    }
    while (true) {
        bool allDone = true;
        std::array<uint64_t, kNumEngines> engRuns{};
        for (const auto &ws : states) {
            if (!ws->finished.load(std::memory_order_relaxed)) allDone = false;
            const uint64_t r = ws->doneRuns.load(std::memory_order_relaxed) +
                               ws->activeRuns.load(std::memory_order_relaxed);
            engRuns[static_cast<size_t>(ws->engine)] += r;
        }

        uint64_t totalExecs = 0;
        for (uint64_t r : engRuns) totalExecs += r;
        const uint64_t doneRounds =
            std::min(cfg.roundsPerEngine, totalExecs / static_cast<uint64_t>(kNumEngines));
        const auto now = std::chrono::steady_clock::now();
        const double elapsed = std::max(0.001, std::chrono::duration<double>(now - startTp).count());
        const double rate = static_cast<double>(totalExecs) / elapsed;
        const double frac =
            std::min(1.0, static_cast<double>(totalExecs) / static_cast<double>(totalTargetExecs));
        const double etaSec =
            (totalExecs > 0 && totalExecs < totalTargetExecs && rate > 0.1)
                ? (static_cast<double>(totalTargetExecs - totalExecs) / rate)
                : 0.0;

        CoverageStats covSnap;
        {
            std::lock_guard<std::mutex> lk(gCovMtx);
            covSnap = gLiveCov;
        }

        // Flush any newly discovered finding alerts cleanly ABOVE the live progress bar!
        {
            std::vector<FindingAlert> alerts;
            {
                std::lock_guard<std::mutex> alk(gAlertMtx);
                alerts.swap(gPendingAlerts);
            }
            if (!alerts.empty()) {
                if (isTty && prevLineLen > 0) {
                    std::cout << "\r" << std::string(prevLineLen, ' ') << "\r";
                    prevLineLen = 0;
                }
                for (const auto &al : alerts) {
                    std::cout << "[finding] " << severityName(al.severity) << " | "
                              << componentName(al.component) << " | " << al.category
                              << " (engine=" << al.engine << ", id=" << al.sigHex << ")\n";
                }
                std::cout << std::flush;
            }
        }

        const bool shouldPrint =
            allDone || isTty ||
            std::chrono::duration<double>(now - lastPrint).count() >= 2.0;
        if (shouldPrint) {
            lastPrint = now;
            const int termW = isTty ? getConsoleWidth() : 200;
            const int maxCols = std::max(40, termW - 1);
            const int kBarW = (maxCols >= 100) ? 16 : 10;
            const int filled = static_cast<int>(std::round(frac * kBarW));
            std::string bar;
            bar.reserve(kBarW);
            for (int b = 0; b < kBarW; ++b) bar.push_back(b < filled ? '#' : '-');

            const uint64_t totalF = gBugsHunted.load(std::memory_order_relaxed);
            std::ostringstream core;
            core << "[" << bar << "] " << std::fixed << std::setprecision(1) << (frac * 100.0)
                 << "% | " << fmtCompact(doneRounds) << "/" << fmtCompact(cfg.roundsPerEngine)
                 << " (" << fmtCompact(totalExecs) << ") | "
                 << fmtCommas(static_cast<uint64_t>(rate)) << " exec/s | eta " << fmtDuration(etaSec)
                 << " | cov ";
            if (covSnap.valid) core << std::setprecision(2) << covSnap.linePct << "%";
            else core << "--";
            core << " | find " << totalF;
            if (totalF > 0) {
                core << " [C:" << gBugsBySeverity[0].load(std::memory_order_relaxed)
                     << " H:" << gBugsBySeverity[1].load(std::memory_order_relaxed)
                     << " M:" << gBugsBySeverity[2].load(std::memory_order_relaxed)
                     << " L:" << gBugsBySeverity[3].load(std::memory_order_relaxed);
                bool firstComp = true;
                for (size_t c = 0; c < kNumComponents; ++c) {
                    const uint64_t cnt = gBugsByComponent[c].load(std::memory_order_relaxed);
                    if (cnt == 0) continue;
                    core << (firstComp ? " | " : " ")
                         << componentShort(static_cast<FindingComponent>(c)) << ":" << cnt;
                    firstComp = false;
                }
                core << "]";
            }

            std::string rendered = core.str();
            std::ostringstream engDetail;
            engDetail << " | LF:" << fmtCompact(engRuns[0])
                      << " HF:" << fmtCompact(engRuns[1])
                      << " AFL:" << fmtCompact(engRuns[2])
                      << " MQ:" << fmtCompact(engRuns[3])
                      << " AT:" << fmtCompact(engRuns[4])
                      << " GR:" << fmtCompact(engRuns[5])
                      << " DS:" << fmtCompact(engRuns[6])
                      << " CI:" << fmtCompact(engRuns[7]);
            const std::string detailStr = engDetail.str();
            if (static_cast<int>(rendered.size() + detailStr.size()) <= maxCols) {
                rendered += detailStr;
            }

            if (isTty) {
                // Strictly clamp to `consoleWidth - 1` so PowerShell NEVER auto-wraps!
                if (static_cast<int>(rendered.size()) > maxCols) {
                    rendered.resize(static_cast<size_t>(maxCols));
                }
                const size_t pad = (prevLineLen > rendered.size())
                                       ? std::min<size_t>(prevLineLen - rendered.size(),
                                                          static_cast<size_t>(maxCols) - rendered.size())
                                       : 0;
                prevLineLen = rendered.size();
                std::cout << "\r" << rendered << std::string(pad, ' ') << std::flush;
            } else {
                std::cout << rendered << "\n" << std::flush;
            }
        }

        if (allDone) break;
        std::this_thread::sleep_for(std::chrono::milliseconds(250));
    }

    for (auto &t : workers) t.join();
    covDone.store(true, std::memory_order_relaxed);
    covThread.join();

    if (isTty) std::cout << "\x1b[?25h\n" << std::flush;
    std::cout << "merging coverage profiles (llvm-profdata + llvm-cov)...\n";

    const double totalElapsed =
        std::max(0.001, std::chrono::duration<double>(std::chrono::steady_clock::now() - startTp)
                            .count());

    std::array<uint64_t, kNumEngines> finalEngRuns{};
    std::array<uint64_t, kNumEngines> finalEngFt{};
    uint32_t totalRestarts = 0;
    snapshotStats(finalEngRuns, finalEngFt, totalRestarts);

    uint64_t grandTotalRuns = 0;
    uint64_t peakFt = 0;
    for (size_t e = 0; e < kNumEngines; ++e) {
        grandTotalRuns += finalEngRuns[e];
        peakFt = std::max(peakFt, finalEngFt[e]);
    }

    size_t finalCorpusCount = 0;
    for (const auto &ent : fs::directory_iterator(cfg.corpusDir, ec)) {
        if (ent.is_regular_file()) ++finalCorpusCount;
    }

    const CoverageStats finalCov = computeExactLlvmCoverage(cfg, profDir);
    const uint64_t totalBugs = gBugsHunted.load(std::memory_order_relaxed);
    const double avgRate = static_cast<double>(grandTotalRuns) / totalElapsed;

    writeLogReport(cfg, startTimestamp, totalElapsed, coresPerEngine, finalEngRuns, finalEngFt,
                   totalRestarts, finalCorpusCount, finalCov, true);

    std::cout << "\nsummary (" << (gInterrupted.load() ? "interrupted" : "completed")
              << " | " << fmtDuration(totalElapsed)
              << " | " << fmtCommas(static_cast<uint64_t>(avgRate)) << " exec/s):\n"
              << "  execs   : " << fmtCommas(grandTotalRuns)
              << " (LF=" << fmtCommas(finalEngRuns[0])
              << " HF=" << fmtCommas(finalEngRuns[1])
              << " AFL=" << fmtCommas(finalEngRuns[2])
              << " MQ=" << fmtCommas(finalEngRuns[3])
              << " AT=" << fmtCommas(finalEngRuns[4])
              << " GR=" << fmtCommas(finalEngRuns[5])
              << " DS=" << fmtCommas(finalEngRuns[6])
              << " CI=" << fmtCommas(finalEngRuns[7]) << ")\n"
              << "  corpus  : " << fmtCommas(finalCorpusCount)
              << " units | peak_ft=" << fmtCommas(peakFt) << "\n";
    if (finalCov.valid) {
        std::cout << "  coverage: " << std::fixed << std::setprecision(2) << finalCov.linePct
                  << "% lines (" << fmtCommas(finalCov.linesCovered) << "/"
                  << fmtCommas(finalCov.linesTotal) << ") | " << finalCov.fnPct
                  << "% funcs | " << finalCov.branchPct << "% branches\n";
    }
    std::cout << "  findings: " << totalBugs
              << " [CRITICAL=" << gBugsBySeverity[0].load(std::memory_order_relaxed)
              << " HIGH=" << gBugsBySeverity[1].load(std::memory_order_relaxed)
              << " MEDIUM=" << gBugsBySeverity[2].load(std::memory_order_relaxed)
              << " LOW=" << gBugsBySeverity[3].load(std::memory_order_relaxed) << "]";
    bool anyCompOut = false;
    for (size_t c = 0; c < kNumComponents; ++c) {
        const uint64_t cnt = gBugsByComponent[c].load(std::memory_order_relaxed);
        if (cnt > 0) {
            std::cout << (anyCompOut ? " " : " (")
                      << componentName(static_cast<FindingComponent>(c)) << "=" << cnt;
            anyCompOut = true;
        }
    }
    if (anyCompOut) std::cout << ")";
    std::cout << " -> " << cfg.huntedFile.string()
              << " (regressions: " << cfg.regressionDir.string() << ")\n"
              << "  report  : " << cfg.logFile.string() << "\n";

    return (totalBugs > 0) ? 2 : 0;
}
