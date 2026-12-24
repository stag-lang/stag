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

#include "stag/Z3MemoryVerifier.hpp"

#include "stag/BuildCache.hpp"

#include <llvm/Support/Program.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#ifdef MemoryFence
#undef MemoryFence
#endif
#else
#include <cerrno>
#include <csignal>
#include <poll.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace stag {

namespace {

constexpr int64_t kI64Min = std::numeric_limits<int64_t>::min();
constexpr int64_t kI64Max = std::numeric_limits<int64_t>::max();
constexpr const char *kSyncSentinel = "__STAG_Z3_SYNC__";

#ifdef _WIN32
std::string quoteWindowsArg(const std::string &arg) {
    if (arg.find_first_of(" \t\"") == std::string::npos) {
        return arg;
    }
    std::string out = "\"";
    for (char c : arg) {
        if (c == '"') out += "\\\"";
        else out.push_back(c);
    }
    out.push_back('"');
    return out;
}
#endif

std::string trimSpaces(std::string_view s) {
    size_t b = 0;
    while (b < s.size() && (s[b] == ' ' || s[b] == '\t' || s[b] == '\r' || s[b] == '\n')) ++b;
    size_t e = s.size();
    while (e > b && (s[e - 1] == ' ' || s[e - 1] == '\t' || s[e - 1] == '\r' || s[e - 1] == '\n')) --e;
    return std::string(s.substr(b, e - b));
}

// ============================================================================
// Layer 1: Persistent Interactive Z3 SMT-LIB2 Subprocess Session
// ============================================================================

enum class SmtAnswer : uint8_t {
    Unsat = 0, // Obligation proved valid (negation unsatisfiable)
    Sat,       // Obligation disproved (counterexample exists)
    Unknown,   // Solver returned unknown / timeout / resource limit
    Error,     // Protocol / process failure
};

enum class Z3TacticMode : uint8_t {
    Default = 0,
    SimplifyEqs = 1,
    DeepPortfolio = 2,
    DeepBitBlast = 3,
};

struct Z3QueryResult {
    SmtAnswer answer = SmtAnswer::Error;
    std::string counterexample;
    std::unordered_map<std::string, int64_t> modelInts;
    double elapsedMs = 0.0;
};

class Z3Session {
public:
    Z3Session() = default;
    ~Z3Session() { close(); }

    Z3Session(const Z3Session &) = delete;
    Z3Session &operator=(const Z3Session &) = delete;

    bool start(const std::string &exePath) {
        close();
        exePath_ = exePath;
#ifdef _WIN32
        SECURITY_ATTRIBUTES sa{};
        sa.nLength = sizeof(sa);
        sa.bInheritHandle = TRUE;
        sa.lpSecurityDescriptor = nullptr;

        HANDLE childStdinRd = nullptr;
        HANDLE childStdinWr = nullptr;
        HANDLE childStdoutRd = nullptr;
        HANDLE childStdoutWr = nullptr;

        if (!CreatePipe(&childStdinRd, &childStdinWr, &sa, 0)) return false;
        if (!SetHandleInformation(childStdinWr, HANDLE_FLAG_INHERIT, 0)) {
            CloseHandle(childStdinRd);
            CloseHandle(childStdinWr);
            return false;
        }
        if (!CreatePipe(&childStdoutRd, &childStdoutWr, &sa, 0)) {
            CloseHandle(childStdinRd);
            CloseHandle(childStdinWr);
            return false;
        }
        if (!SetHandleInformation(childStdoutRd, HANDLE_FLAG_INHERIT, 0)) {
            CloseHandle(childStdinRd);
            CloseHandle(childStdinWr);
            CloseHandle(childStdoutRd);
            CloseHandle(childStdoutWr);
            return false;
        }

        STARTUPINFOA si{};
        si.cb = sizeof(si);
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdInput = childStdinRd;
        si.hStdOutput = childStdoutWr;
        si.hStdError = childStdoutWr;

        PROCESS_INFORMATION pi{};
        std::string cmdLine = quoteWindowsArg(exePath) + " -in -smt2";
        std::vector<char> mutableCmd(cmdLine.begin(), cmdLine.end());
        mutableCmd.push_back('\0');

        const BOOL ok = CreateProcessA(exePath.c_str(), mutableCmd.data(), nullptr, nullptr, TRUE,
                                       CREATE_NO_WINDOW, nullptr, nullptr, &si, &pi);
        CloseHandle(childStdinRd);
        CloseHandle(childStdoutWr);
        if (!ok) {
            CloseHandle(childStdinWr);
            CloseHandle(childStdoutRd);
            return false;
        }
        CloseHandle(pi.hThread);
        procHandle_ = pi.hProcess;
        stdinWr_ = childStdinWr;
        stdoutRd_ = childStdoutRd;
        alive_ = true;
#else
        int inPipe[2] = {-1, -1};
        int outPipe[2] = {-1, -1};
        if (::pipe(inPipe) != 0) return false;
        if (::pipe(outPipe) != 0) {
            ::close(inPipe[0]);
            ::close(inPipe[1]);
            return false;
        }
        pid_t pid = ::fork();
        if (pid < 0) {
            ::close(inPipe[0]);
            ::close(inPipe[1]);
            ::close(outPipe[0]);
            ::close(outPipe[1]);
            return false;
        }
        if (pid == 0) {
            ::dup2(inPipe[0], STDIN_FILENO);
            ::dup2(outPipe[1], STDOUT_FILENO);
            ::dup2(outPipe[1], STDERR_FILENO);
            ::close(inPipe[0]);
            ::close(inPipe[1]);
            ::close(outPipe[0]);
            ::close(outPipe[1]);
            char arg1[] = "-in";
            char arg2[] = "-smt2";
            char *argv[] = {const_cast<char *>(exePath.c_str()), arg1, arg2, nullptr};
            ::execv(exePath.c_str(), argv);
            ::_exit(127);
        }
        ::close(inPipe[0]);
        ::close(outPipe[1]);
        childPid_ = pid;
        stdinFd_ = inPipe[1];
        stdoutFd_ = outPipe[0];
        alive_ = true;
#endif
        // Handshake and fetch version string
        std::string resp;
        if (!sendAndReadUntilSync(
                "(set-option :print-success false)\n"
                "(get-info :version)\n",
                resp)) {
            close();
            return false;
        }
        const size_t q1 = resp.find('"');
        if (q1 != std::string::npos) {
            const size_t q2 = resp.find('"', q1 + 1);
            if (q2 != std::string::npos) {
                version_ = resp.substr(q1 + 1, q2 - q1 - 1);
            }
        }
        if (version_.empty()) version_ = "unknown";
        return true;
    }

    void close(bool forceKill = false) {
        if (!alive_) return;
        alive_ = false;
        if (!forceKill) {
            (void)writeAll("(exit)\n");
        }
#ifdef _WIN32
        if (stdinWr_) {
            CloseHandle(stdinWr_);
            stdinWr_ = nullptr;
        }
        if (stdoutRd_) {
            CloseHandle(stdoutRd_);
            stdoutRd_ = nullptr;
        }
        if (procHandle_) {
            if (forceKill || WaitForSingleObject(procHandle_, 1000) == WAIT_TIMEOUT) {
                TerminateProcess(procHandle_, 0);
                WaitForSingleObject(procHandle_, 250);
            }
            CloseHandle(procHandle_);
            procHandle_ = nullptr;
        }
#else
        if (stdinFd_ >= 0) {
            ::close(stdinFd_);
            stdinFd_ = -1;
        }
        if (stdoutFd_ >= 0) {
            ::close(stdoutFd_);
            stdoutFd_ = -1;
        }
        if (childPid_ > 0) {
            if (forceKill) {
                (void)::kill(childPid_, SIGKILL);
            }
            int status = 0;
            (void)::waitpid(childPid_, &status, 0);
            childPid_ = -1;
        }
#endif
        readBuf_.clear();
        activeLogic_.clear();
        activeTimeoutMs_ = 0;
        activeRlimit_ = 0;
        inPush_ = false;
        queriesSinceReset_ = 0;
    }

    [[nodiscard]] const std::string &version() const noexcept { return version_; }
    [[nodiscard]] const std::string &exePath() const noexcept { return exePath_; }
    [[nodiscard]] bool isAlive() const noexcept { return alive_; }

    void resetForNewVerification() noexcept {
        // Force a clean `(reset)` on the next query without tearing down the subprocess.
        inPush_ = false;
        activeLogic_.clear();
        queriesSinceReset_ = 0;
    }

    static const char *tacticCommand(Z3TacticMode mode, const std::string &logic) noexcept {
        switch (mode) {
        case Z3TacticMode::Default:
            return "(check-sat)\n";
        case Z3TacticMode::SimplifyEqs:
            return "(check-sat-using (then simplify propagate-values solve-eqs smt))\n";
        case Z3TacticMode::DeepPortfolio:
            if (logic == "QF_NIA") {
                return "(check-sat-using (or-else "
                       "(then simplify propagate-values solve-eqs ctx-solver-simplify smt) "
                       "(then simplify solve-eqs qfnia)))\n";
            }
            return "(check-sat-using (then simplify propagate-values solve-eqs "
                   "ctx-solver-simplify smt))\n";
        case Z3TacticMode::DeepBitBlast:
            return "(check-sat-using (then simplify propagate-values bit-blast sat))\n";
        }
        return "(check-sat)\n";
    }

    Z3QueryResult check(const std::string &smtBody,
                        const std::vector<std::pair<std::string, std::string>> &watchVars,
                        const std::string &targetLogic, uint32_t timeoutMs, uint32_t rlimit,
                        Z3TacticMode tacticMode = Z3TacticMode::Default,
                        const std::vector<std::string> &extraModelSyms = {}) {
        const auto t0 = std::chrono::steady_clock::now();
        Z3QueryResult res;
        if (!alive_ && !exePath_.empty()) {
            if (!start(exePath_)) {
                res.answer = SmtAnswer::Error;
                return res;
            }
        }

        const bool useTactic = (tacticMode != Z3TacticMode::Default);
        const bool needReset = useTactic || !inPush_ || activeLogic_ != targetLogic ||
                               activeTimeoutMs_ != timeoutMs || activeRlimit_ != rlimit ||
                               queriesSinceReset_ >= 256U;

        std::ostringstream req;
        if (needReset) {
            req << "(reset)\n"
                << "(set-option :print-success false)\n"
                << "(set-option :produce-models true)\n"
                << "(set-option :timeout " << timeoutMs << ")\n"
                << "(set-option :rlimit " << rlimit << ")\n"
                << "(set-logic " << targetLogic << ")\n"
                << "(push 1)\n";
            activeLogic_ = targetLogic;
            activeTimeoutMs_ = timeoutMs;
            activeRlimit_ = rlimit;
            queriesSinceReset_ = 0;
            inPush_ = true;
        } else {
            req << "(pop 1)\n(push 1)\n";
            ++queriesSinceReset_;
        }
        req << smtBody;
        req << tacticCommand(tacticMode, targetLogic);
        if (useTactic) {
            inPush_ = false; // Force clean reset after custom tactic invocation
        }

        const uint32_t hardDeadlineMs =
            (timeoutMs <= 250U) ? (timeoutMs + 250U) : (timeoutMs + 1500U);
        std::string resp;
        bool timedOut = false;
        if (!sendAndReadUntilSync(req.str(), resp, hardDeadlineMs, &timedOut)) {
            if (timedOut) {
                // Hard OS-level timeout exceeded (e.g., Z3 stuck in preprocessing):
                // return Unknown cleanly without emitting E4011; next query restarts Z3.
                res.answer = SmtAnswer::Unknown;
                res.elapsedMs = elapsedMs(t0);
                return res;
            }
            // Attempt one clean restart on unexpected pipe drop.
            inPush_ = false;
            activeLogic_.clear();
            std::ostringstream retryReq;
            retryReq << "(reset)\n"
                     << "(set-option :print-success false)\n"
                     << "(set-option :produce-models true)\n"
                     << "(set-option :timeout " << timeoutMs << ")\n"
                     << "(set-option :rlimit " << rlimit << ")\n"
                     << "(set-logic " << targetLogic << ")\n"
                     << "(push 1)\n"
                     << smtBody
                     << tacticCommand(tacticMode, targetLogic);
            bool retryTimedOut = false;
            if (!start(exePath_) ||
                !sendAndReadUntilSync(retryReq.str(), resp, hardDeadlineMs, &retryTimedOut)) {
                res.answer = retryTimedOut ? SmtAnswer::Unknown : SmtAnswer::Error;
                res.elapsedMs = elapsedMs(t0);
                return res;
            }
            activeLogic_ = targetLogic;
            activeTimeoutMs_ = timeoutMs;
            activeRlimit_ = rlimit;
            queriesSinceReset_ = 0;
            inPush_ = !useTactic;
        }

        const SmtAnswer parsed = parseSatToken(resp);
        res.answer = parsed;

        if (parsed == SmtAnswer::Sat && (!watchVars.empty() || !extraModelSyms.empty())) {
            std::ostringstream gv;
            gv << "(get-value (";
            size_t emitted = 0;
            std::unordered_set<std::string> queried;
            for (const auto &[sym, disp] : watchVars) {
                (void)disp;
                if (!queried.insert(sym).second) continue;
                if (emitted++ > 0) gv << ' ';
                gv << sym;
            }
            for (const auto &es : extraModelSyms) {
                if (!queried.insert(es).second) continue;
                if (emitted++ > 0) gv << ' ';
                gv << es;
            }
            gv << "))\n";
            std::string valResp;
            bool valTimedOut = false;
            if (emitted > 0 && sendAndReadUntilSync(gv.str(), valResp, 1500U, &valTimedOut)) {
                res.counterexample =
                    formatCounterexample(valResp, watchVars, res.modelInts);
            }
        }

        res.elapsedMs = elapsedMs(t0);
        return res;
    }

private:
    static double elapsedMs(std::chrono::steady_clock::time_point t0) {
        return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0)
            .count();
    }

    static SmtAnswer parseSatToken(const std::string &resp) {
        std::istringstream iss(resp);
        std::string line;
        SmtAnswer last = SmtAnswer::Error;
        while (std::getline(iss, line)) {
            const std::string t = trimSpaces(line);
            if (t == "unsat") last = SmtAnswer::Unsat;
            else if (t == "sat") last = SmtAnswer::Sat;
            else if (t == "unknown" || t == "timeout") last = SmtAnswer::Unknown;
        }
        return last;
    }

    static bool tryParseSmtIntOrBv(const std::string &rawVal, int64_t &outSigned,
                                   std::string &outDisplay) {
        if (rawVal.empty()) return false;
        // Hex bitvector literal `#x000000000000002a`
        if (rawVal.size() >= 3 && rawVal[0] == '#' && (rawVal[1] == 'x' || rawVal[1] == 'X')) {
            uint64_t u = 0;
            for (size_t i = 2; i < rawVal.size(); ++i) {
                const char c = rawVal[i];
                uint64_t d = 0;
                if (c >= '0' && c <= '9') d = static_cast<uint64_t>(c - '0');
                else if (c >= 'a' && c <= 'f') d = 10ULL + static_cast<uint64_t>(c - 'a');
                else if (c >= 'A' && c <= 'F') d = 10ULL + static_cast<uint64_t>(c - 'A');
                else return false;
                u = (u << 4) | d;
            }
            outSigned = static_cast<int64_t>(u);
            if (outSigned < 0 || u > 0xffffULL) {
                std::ostringstream oss;
                oss << outSigned << " (0x" << std::hex << u << std::dec << ")";
                outDisplay = oss.str();
            } else {
                outDisplay = std::to_string(outSigned);
            }
            return true;
        }
        // Binary bitvector literal `#b0101...`
        if (rawVal.size() >= 3 && rawVal[0] == '#' && (rawVal[1] == 'b' || rawVal[1] == 'B')) {
            uint64_t u = 0;
            for (size_t i = 2; i < rawVal.size(); ++i) {
                if (rawVal[i] != '0' && rawVal[i] != '1') return false;
                u = (u << 1) | static_cast<uint64_t>(rawVal[i] - '0');
            }
            outSigned = static_cast<int64_t>(u);
            outDisplay = std::to_string(outSigned);
            return true;
        }
        // Plain decimal integer (possibly leading '-')
        size_t i = 0;
        bool neg = false;
        if (rawVal[0] == '-') {
            neg = true;
            i = 1;
        }
        if (i >= rawVal.size()) return false;
        uint64_t mag = 0;
        bool overflow = false;
        for (; i < rawVal.size(); ++i) {
            if (rawVal[i] < '0' || rawVal[i] > '9') return false;
            const uint64_t d = static_cast<uint64_t>(rawVal[i] - '0');
            if (mag > (std::numeric_limits<uint64_t>::max() - d) / 10ULL) {
                overflow = true;
                break;
            }
            mag = mag * 10ULL + d;
        }
        if (overflow) {
            outDisplay = rawVal;
            return false;
        }
        if (neg) {
            if (mag == 9223372036854775808ULL) {
                outSigned = std::numeric_limits<int64_t>::min();
            } else if (mag <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                outSigned = -static_cast<int64_t>(mag);
            } else {
                outDisplay = rawVal;
                return false;
            }
        } else {
            if (mag <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                outSigned = static_cast<int64_t>(mag);
            } else {
                outDisplay = rawVal;
                return false;
            }
        }
        outDisplay = std::to_string(outSigned);
        return true;
    }

    static std::string formatCounterexample(
        const std::string &raw,
        const std::vector<std::pair<std::string, std::string>> &watchVars,
        std::unordered_map<std::string, int64_t> &modelIntsOut) {
        // Parse SMT-LIB2 `((sym val) (sym (- 5)) ...)` into ordered `name = val, ...`
        std::unordered_map<std::string, std::string> displayMap;
        std::unordered_map<std::string, size_t> orderMap;
        for (size_t i = 0; i < watchVars.size(); ++i) {
            displayMap[watchVars[i].first] = watchVars[i].second;
            orderMap[watchVars[i].first] = i;
        }

        std::string cleaned;
        cleaned.reserve(raw.size());
        for (char c : raw) {
            if (c == '\r' || c == '\n' || c == '\t') cleaned.push_back(' ');
            else cleaned.push_back(c);
        }

        std::vector<std::pair<size_t, std::string>> orderedParts;
        size_t pos = 0;
        const size_t n = cleaned.size();
        while (pos < n && cleaned[pos] != '(') ++pos;
        if (pos < n) ++pos; // skip outer '('

        while (pos < n) {
            while (pos < n && cleaned[pos] == ' ') ++pos;
            if (pos >= n || cleaned[pos] == ')') break;
            if (cleaned[pos] != '(') {
                ++pos;
                continue;
            }
            ++pos; // inner '('
            while (pos < n && cleaned[pos] == ' ') ++pos;
            const size_t symStart = pos;
            while (pos < n && cleaned[pos] != ' ' && cleaned[pos] != ')') ++pos;
            const std::string sym = cleaned.substr(symStart, pos - symStart);
            while (pos < n && cleaned[pos] == ' ') ++pos;

            std::string val;
            if (pos < n && cleaned[pos] == '(') {
                // Handle negative integer `(- N)` or compound expressions
                int depth = 0;
                const size_t vStart = pos;
                while (pos < n) {
                    if (cleaned[pos] == '(') ++depth;
                    else if (cleaned[pos] == ')') {
                        --depth;
                        if (depth == 0) {
                            ++pos;
                            break;
                        }
                    }
                    ++pos;
                }
                std::string expr = trimSpaces(cleaned.substr(vStart, pos - vStart));
                if (expr.size() >= 5 && expr.rfind("(- ", 0) == 0 && expr.back() == ')') {
                    val = "-" + trimSpaces(expr.substr(3, expr.size() - 4));
                } else {
                    val = expr;
                }
            } else {
                const size_t vStart = pos;
                while (pos < n && cleaned[pos] != ' ' && cleaned[pos] != ')') ++pos;
                val = cleaned.substr(vStart, pos - vStart);
            }
            while (pos < n && cleaned[pos] != ')') ++pos;
            if (pos < n) ++pos; // closing inner ')'

            if (!sym.empty() && !val.empty()) {
                int64_t parsedInt = 0;
                std::string prettyVal = val;
                if (tryParseSmtIntOrBv(val, parsedInt, prettyVal)) {
                    modelIntsOut[sym] = parsedInt;
                }
                auto it = displayMap.find(sym);
                if (it != displayMap.end()) {
                    const std::string &label = it->second;
                    // Format boolean pointer nonNull/live symbols cleanly when recognizable.
                    if (prettyVal == "false" && label.size() > 8 &&
                        (label.rfind(".nonNull") == label.size() - 8 ||
                         label.rfind(" != null") == label.size() - 8)) {
                        orderedParts.emplace_back(orderMap[sym],
                                                  label.substr(0, label.size() - 8) + " = null");
                    } else if (prettyVal == "true" && label.size() > 8 &&
                               (label.rfind(".nonNull") == label.size() - 8 ||
                                label.rfind(" != null") == label.size() - 8)) {
                        orderedParts.emplace_back(
                            orderMap[sym], label.substr(0, label.size() - 8) + " = <non-null>");
                    } else {
                        orderedParts.emplace_back(orderMap[sym], label + " = " + prettyVal);
                    }
                }
            }
        }

        std::sort(orderedParts.begin(), orderedParts.end(),
                  [](const auto &a, const auto &b) { return a.first < b.first; });
        std::string out;
        for (size_t i = 0; i < orderedParts.size(); ++i) {
            if (i > 0) out += ", ";
            out += orderedParts[i].second;
        }
        return out;
    }

    bool writeAll(const std::string &data) {
        size_t writtenTotal = 0;
        while (writtenTotal < data.size()) {
#ifdef _WIN32
            DWORD written = 0;
            if (!WriteFile(stdinWr_, data.data() + writtenTotal,
                           static_cast<DWORD>(data.size() - writtenTotal), &written, nullptr) ||
                written == 0) {
                alive_ = false;
                return false;
            }
            writtenTotal += static_cast<size_t>(written);
#else
            const ssize_t w =
                ::write(stdinFd_, data.data() + writtenTotal, data.size() - writtenTotal);
            if (w <= 0) {
                if (w < 0 && errno == EINTR) continue;
                alive_ = false;
                return false;
            }
            writtenTotal += static_cast<size_t>(w);
#endif
        }
        return true;
    }

    bool sendAndReadUntilSync(const std::string &cmd, std::string &out,
                              uint32_t hardTimeoutMs = 5000U, bool *timedOutOut = nullptr) {
        out.clear();
        if (timedOutOut) *timedOutOut = false;
        std::string payload = cmd;
        payload += "(echo \"";
        payload += kSyncSentinel;
        payload += "\")\n";
        if (!writeAll(payload)) return false;

        const auto tStart = std::chrono::steady_clock::now();
        const std::string marker = std::string(kSyncSentinel);
        while (true) {
            const size_t idx = readBuf_.find(marker);
            if (idx != std::string::npos) {
                out = readBuf_.substr(0, idx);
                size_t after = idx + marker.size();
                while (after < readBuf_.size() &&
                       (readBuf_[after] == '"' || readBuf_[after] == '\r' ||
                        readBuf_[after] == '\n')) {
                    ++after;
                }
                // Strip leading quote if Z3 echoed `"__STAG_Z3_SYNC__"`
                if (!out.empty() && out.back() == '"') out.pop_back();
                readBuf_.erase(0, after);
                return true;
            }
            char chunk[4096];
#ifdef _WIN32
            DWORD avail = 0;
            if (!PeekNamedPipe(stdoutRd_, nullptr, 0, nullptr, &avail, nullptr)) {
                alive_ = false;
                return false;
            }
            if (avail == 0) {
                if (hardTimeoutMs > 0 && elapsedMs(tStart) >= static_cast<double>(hardTimeoutMs)) {
                    if (timedOutOut) *timedOutOut = true;
                    close(/*forceKill=*/true);
                    return false;
                }
                if (procHandle_ && WaitForSingleObject(procHandle_, 0) == WAIT_OBJECT_0) {
                    if (!PeekNamedPipe(stdoutRd_, nullptr, 0, nullptr, &avail, nullptr) ||
                        avail == 0) {
                        alive_ = false;
                        return false;
                    }
                } else {
                    // Avoid Windows' 15.6ms kernel timer tick on fast (<5ms) Z3 queries!
                    if (elapsedMs(tStart) < 5.0) {
                        SwitchToThread();
                    } else {
                        Sleep(1);
                    }
                    continue;
                }
            }
            const DWORD toRead = std::min<DWORD>(avail, static_cast<DWORD>(sizeof(chunk)));
            DWORD nRead = 0;
            if (!ReadFile(stdoutRd_, chunk, toRead, &nRead, nullptr) || nRead == 0) {
                alive_ = false;
                return false;
            }
            readBuf_.append(chunk, static_cast<size_t>(nRead));
#else
            if (hardTimeoutMs > 0) {
                const double el = elapsedMs(tStart);
                if (el >= static_cast<double>(hardTimeoutMs)) {
                    if (timedOutOut) *timedOutOut = true;
                    close(/*forceKill=*/true);
                    return false;
                }
                const int remMs = std::max(1, static_cast<int>(hardTimeoutMs - el));
                struct pollfd pfd{};
                pfd.fd = stdoutFd_;
                pfd.events = POLLIN;
                const int prc = ::poll(&pfd, 1, remMs);
                if (prc == 0) {
                    if (timedOutOut) *timedOutOut = true;
                    close(/*forceKill=*/true);
                    return false;
                }
                if (prc < 0) {
                    if (errno == EINTR) continue;
                    alive_ = false;
                    return false;
                }
            }
            const ssize_t nRead = ::read(stdoutFd_, chunk, sizeof(chunk));
            if (nRead <= 0) {
                if (nRead < 0 && errno == EINTR) continue;
                alive_ = false;
                return false;
            }
            readBuf_.append(chunk, static_cast<size_t>(nRead));
#endif
        }
    }

    std::string exePath_;
    std::string version_;
    std::string readBuf_;
    std::string activeLogic_;
    uint32_t activeTimeoutMs_ = 0;
    uint32_t activeRlimit_ = 0;
    uint32_t queriesSinceReset_ = 0;
    bool inPush_ = false;
    bool alive_ = false;
#ifdef _WIN32
    HANDLE procHandle_ = nullptr;
    HANDLE stdinWr_ = nullptr;
    HANDLE stdoutRd_ = nullptr;
#else
    pid_t childPid_ = -1;
    int stdinFd_ = -1;
    int stdoutFd_ = -1;
#endif
};

// ============================================================================
// Layer 2: Typed SMT Term Arena & Cone-of-Influence (COI) Slicer
// ============================================================================

using TermId = uint32_t;
constexpr TermId kInvalidTerm = std::numeric_limits<uint32_t>::max();

enum class SmtSort : uint8_t {
    Int = 0,
    Bool,
    IntArray,
};

enum class SmtOp : uint8_t {
    IntConst = 0,
    BoolConst,
    Sym,
    Neg,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    BitShl,
    BitAShr,
    ArraySelect,
    ArrayStore,
    ConstArray,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Not,
    And,
    Or,
    Implies,
    Ite,
};

struct SmtNode {
    SmtOp op = SmtOp::IntConst;
    SmtSort sort = SmtSort::Int;
    int64_t intVal = 0;
    bool boolVal = false;
    uint32_t symId = 0;
    TermId a = kInvalidTerm;
    TermId b = kInvalidTerm;
    TermId c = kInvalidTerm;
};

struct SmtSymInfo {
    uint32_t id = 0;
    SmtSort sort = SmtSort::Int;
    std::string smtName;
    std::string displayName;
    bool userVisible = false;
    std::vector<TermId> axioms; // Type bounds & intrinsic axioms on this symbol
};

class SmtArena {
public:
    SmtArena() {
        trueTerm_ = addNode(SmtNode{SmtOp::BoolConst, SmtSort::Bool, 0, true, 0, kInvalidTerm,
                                    kInvalidTerm, kInvalidTerm});
        falseTerm_ = addNode(SmtNode{SmtOp::BoolConst, SmtSort::Bool, 0, false, 0, kInvalidTerm,
                                     kInvalidTerm, kInvalidTerm});
        zeroTerm_ = mkInt(0);
        oneTerm_ = mkInt(1);
    }

    [[nodiscard]] TermId mkTrue() const noexcept { return trueTerm_; }
    [[nodiscard]] TermId mkFalse() const noexcept { return falseTerm_; }
    [[nodiscard]] TermId mkZero() const noexcept { return zeroTerm_; }
    [[nodiscard]] TermId mkOne() const noexcept { return oneTerm_; }

    [[nodiscard]] TermId mkInt(int64_t v) {
        return addNode(SmtNode{SmtOp::IntConst, SmtSort::Int, v, false, 0, kInvalidTerm,
                               kInvalidTerm, kInvalidTerm});
    }

    [[nodiscard]] TermId mkBool(bool v) const noexcept { return v ? trueTerm_ : falseTerm_; }

    [[nodiscard]] TermId mkSym(SmtSort sort, const std::string &displayName, bool userVisible = true) {
        const uint32_t sid = static_cast<uint32_t>(syms_.size());
        const char *pfx = (sort == SmtSort::Int) ? "v_" : (sort == SmtSort::Bool ? "b_" : "a_");
        std::string smtName = std::string(pfx) + std::to_string(sid);
        syms_.push_back(SmtSymInfo{sid, sort, smtName, displayName,
                                    userVisible && sort != SmtSort::IntArray, {}});
        return addNode(SmtNode{SmtOp::Sym, sort, 0, false, sid, kInvalidTerm, kInvalidTerm,
                               kInvalidTerm});
    }

    void addSymAxiom(TermId symTerm, TermId axiom) {
        if (symTerm == kInvalidTerm || axiom == kInvalidTerm || axiom == trueTerm_) return;
        const SmtNode &n = nodes_[symTerm];
        if (n.op == SmtOp::Sym && n.symId < syms_.size()) {
            syms_[n.symId].axioms.push_back(axiom);
        }
    }

    [[nodiscard]] bool isConstInt(TermId t, int64_t &out) const noexcept {
        if (t == kInvalidTerm || t >= nodes_.size()) return false;
        if (nodes_[t].op == SmtOp::IntConst) {
            out = nodes_[t].intVal;
            return true;
        }
        return false;
    }

    [[nodiscard]] bool isConstBool(TermId t, bool &out) const noexcept {
        if (t == kInvalidTerm || t >= nodes_.size()) return false;
        if (nodes_[t].op == SmtOp::BoolConst) {
            out = nodes_[t].boolVal;
            return true;
        }
        return false;
    }

    [[nodiscard]] bool termContainsNonlinear(TermId root) const {
        if (root == kInvalidTerm || root >= nodes_.size()) return false;
        std::vector<TermId> stack{root};
        std::unordered_set<TermId> seen;
        while (!stack.empty()) {
            TermId cur = stack.back();
            stack.pop_back();
            if (cur == kInvalidTerm || cur >= nodes_.size() || !seen.insert(cur).second) continue;
            const SmtNode &n = nodes_[cur];
            if (n.op == SmtOp::Mul) {
                int64_t ca = 0, cb = 0;
                if (!isConstInt(n.a, ca) && !isConstInt(n.b, cb)) return true;
            } else if (n.op == SmtOp::Div || n.op == SmtOp::Mod) {
                int64_t cb = 0;
                if (!isConstInt(n.b, cb) || cb == 0) return true;
            }
            if (n.a != kInvalidTerm) stack.push_back(n.a);
            if (n.b != kInvalidTerm) stack.push_back(n.b);
            if (n.c != kInvalidTerm) stack.push_back(n.c);
        }
        return false;
    }

    [[nodiscard]] size_t nodeCount() const noexcept { return nodes_.size(); }
    [[nodiscard]] const SmtNode &node(TermId t) const noexcept { return nodes_[t]; }
    [[nodiscard]] const SmtSymInfo &sym(uint32_t sid) const noexcept { return syms_[sid]; }

    [[nodiscard]] TermId mkNeg(TermId x) {
        int64_t c = 0;
        if (isConstInt(x, c) && c != kI64Min) return mkInt(-c);
        if (nodes_[x].op == SmtOp::Neg) return nodes_[x].a;
        return addNode(SmtNode{SmtOp::Neg, SmtSort::Int, 0, false, 0, x, kInvalidTerm, kInvalidTerm});
    }

    [[nodiscard]] TermId mkAdd(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        const bool isCa = isConstInt(a, ca);
        const bool isCb = isConstInt(b, cb);
        if (isCa && isCb) {
            __int128 r = static_cast<__int128>(ca) + static_cast<__int128>(cb);
            if (r >= kI64Min && r <= kI64Max) return mkInt(static_cast<int64_t>(r));
        }
        if (isCa && ca == 0) return b;
        if (isCb && cb == 0) return a;
        // Fold (x + c1) + c2 -> x + (c1 + c2)
        if (isCb && nodes_[a].op == SmtOp::Add) {
            int64_t c1 = 0;
            if (isConstInt(nodes_[a].b, c1)) {
                __int128 s = static_cast<__int128>(c1) + static_cast<__int128>(cb);
                if (s >= kI64Min && s <= kI64Max) {
                    return mkAdd(nodes_[a].a, mkInt(static_cast<int64_t>(s)));
                }
            }
        }
        return addNode(SmtNode{SmtOp::Add, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkSub(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        const bool isCa = isConstInt(a, ca);
        const bool isCb = isConstInt(b, cb);
        if (isCa && isCb) {
            __int128 r = static_cast<__int128>(ca) - static_cast<__int128>(cb);
            if (r >= kI64Min && r <= kI64Max) return mkInt(static_cast<int64_t>(r));
        }
        if (a == b) return zeroTerm_;
        if (isCb && cb == 0) return a;
        if (isCb && cb != kI64Min) return mkAdd(a, mkInt(-cb));
        return addNode(SmtNode{SmtOp::Sub, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkMul(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        const bool isCa = isConstInt(a, ca);
        const bool isCb = isConstInt(b, cb);
        if (isCa && isCb) {
            __int128 r = static_cast<__int128>(ca) * static_cast<__int128>(cb);
            if (r >= kI64Min && r <= kI64Max) return mkInt(static_cast<int64_t>(r));
        }
        if ((isCa && ca == 0) || (isCb && cb == 0)) return zeroTerm_;
        if (isCa && ca == 1) return b;
        if (isCb && cb == 1) return a;
        return addNode(SmtNode{SmtOp::Mul, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkDiv(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb) && cb != 0 && !(ca == kI64Min && cb == -1)) {
            return mkInt(ca / cb);
        }
        if (isConstInt(b, cb) && cb == 1) return a;
        return addNode(SmtNode{SmtOp::Div, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkMod(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb) && cb > 0 && ca >= 0) {
            return mkInt(ca % cb);
        }
        return addNode(SmtNode{SmtOp::Mod, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkEq(TermId a, TermId b) {
        if (a == b) return trueTerm_;
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkBool(ca == cb);
        bool ba = false, bb = false;
        if (isConstBool(a, ba) && isConstBool(b, bb)) return mkBool(ba == bb);
        return addNode(SmtNode{SmtOp::Eq, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkNe(TermId a, TermId b) {
        if (a == b) return falseTerm_;
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkBool(ca != cb);
        return addNode(SmtNode{SmtOp::Ne, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkLt(TermId a, TermId b) {
        if (a == b) return falseTerm_;
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkBool(ca < cb);
        return addNode(SmtNode{SmtOp::Lt, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkLe(TermId a, TermId b) {
        if (a == b) return trueTerm_;
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkBool(ca <= cb);
        return addNode(SmtNode{SmtOp::Le, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkGt(TermId a, TermId b) { return mkLt(b, a); }
    [[nodiscard]] TermId mkGe(TermId a, TermId b) { return mkLe(b, a); }

    [[nodiscard]] TermId mkNot(TermId a) {
        bool b = false;
        if (isConstBool(a, b)) return mkBool(!b);
        const SmtNode n = nodes_[a];
        switch (n.op) {
        case SmtOp::Not: return n.a;
        case SmtOp::Eq: return mkNe(n.a, n.b);
        case SmtOp::Ne: return mkEq(n.a, n.b);
        case SmtOp::Lt: return mkGe(n.a, n.b);
        case SmtOp::Le: return mkGt(n.a, n.b);
        case SmtOp::Gt: return mkLe(n.a, n.b);
        case SmtOp::Ge: return mkLt(n.a, n.b);
        case SmtOp::Or: return mkAnd(mkNot(n.a), mkNot(n.b));
        default: break;
        }
        return addNode(SmtNode{SmtOp::Not, SmtSort::Bool, 0, false, 0, a, kInvalidTerm, kInvalidTerm});
    }

    [[nodiscard]] TermId mkAnd(TermId a, TermId b) {
        if (a == falseTerm_ || b == falseTerm_) return falseTerm_;
        if (a == trueTerm_) return b;
        if (b == trueTerm_) return a;
        if (a == b) return a;
        return addNode(SmtNode{SmtOp::And, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkOr(TermId a, TermId b) {
        if (a == trueTerm_ || b == trueTerm_) return trueTerm_;
        if (a == falseTerm_) return b;
        if (b == falseTerm_) return a;
        if (a == b) return a;
        return addNode(SmtNode{SmtOp::Or, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkImplies(TermId a, TermId b) {
        if (a == falseTerm_ || b == trueTerm_) return trueTerm_;
        if (a == trueTerm_) return b;
        return addNode(SmtNode{SmtOp::Implies, SmtSort::Bool, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkIte(TermId cond, TermId tVal, TermId fVal) {
        if (cond == trueTerm_) return tVal;
        if (cond == falseTerm_) return fVal;
        if (tVal == fVal) return tVal;
        return addNode(SmtNode{SmtOp::Ite, nodes_[tVal].sort, 0, false, 0, cond, tVal, fVal});
    }

    // Theory of Arrays (McCarthy select/store with algebraic read-over-write folding).
    [[nodiscard]] TermId mkConstArray(TermId defaultVal) {
        return addNode(SmtNode{SmtOp::ConstArray, SmtSort::IntArray, 0, false, 0, defaultVal,
                               kInvalidTerm, kInvalidTerm});
    }

    [[nodiscard]] TermId mkStore(TermId arr, TermId idx, TermId val) {
        return addNode(SmtNode{SmtOp::ArrayStore, SmtSort::IntArray, 0, false, 0, arr, idx, val});
    }

    [[nodiscard]] TermId mkSelect(TermId arr, TermId idx) {
        TermId cur = arr;
        int64_t idxC = 0;
        const bool idxIsC = isConstInt(idx, idxC);
        for (int depth = 0; depth < 32 && cur != kInvalidTerm; ++depth) {
            const SmtNode &n = nodes_[cur];
            if (n.op == SmtOp::ConstArray) return n.a;
            if (n.op == SmtOp::ArrayStore) {
                if (n.b == idx) return n.c;
                int64_t storeIdxC = 0;
                if (idxIsC && isConstInt(n.b, storeIdxC)) {
                    if (storeIdxC == idxC) return n.c;
                    cur = n.a;
                    continue;
                }
            }
            break;
        }
        return addNode(SmtNode{SmtOp::ArraySelect, SmtSort::Int, 0, false, 0, cur, idx,
                               kInvalidTerm});
    }

    // Targeted bitwise ops (solved via linear bit-bound axioms in QF_LIA + exact 64-bit QF_BV fallback).
    [[nodiscard]] TermId mkBitAnd(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkInt(ca & cb);
        if ((isConstInt(a, ca) && ca == 0) || (isConstInt(b, cb) && cb == 0)) return zeroTerm_;
        if (a == b) return a;
        return addNode(SmtNode{SmtOp::BitAnd, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkBitOr(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkInt(ca | cb);
        if (isConstInt(a, ca) && ca == 0) return b;
        if (isConstInt(b, cb) && cb == 0) return a;
        if (a == b) return a;
        return addNode(SmtNode{SmtOp::BitOr, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkBitXor(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb)) return mkInt(ca ^ cb);
        if (isConstInt(a, ca) && ca == 0) return b;
        if (isConstInt(b, cb) && cb == 0) return a;
        if (a == b) return zeroTerm_;
        return addNode(SmtNode{SmtOp::BitXor, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkBitShl(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb) && cb >= 0 && cb < 63) {
            return mkInt(static_cast<int64_t>(static_cast<uint64_t>(ca) << cb));
        }
        if (isConstInt(b, cb) && cb == 0) return a;
        return addNode(SmtNode{SmtOp::BitShl, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    [[nodiscard]] TermId mkBitAShr(TermId a, TermId b) {
        int64_t ca = 0, cb = 0;
        if (isConstInt(a, ca) && isConstInt(b, cb) && cb >= 0 && cb < 63) {
            return mkInt(ca >> cb);
        }
        if (isConstInt(b, cb) && cb == 0) return a;
        return addNode(SmtNode{SmtOp::BitAShr, SmtSort::Int, 0, false, 0, a, b, kInvalidTerm});
    }

    // Substitute multiple Int/Bool symbols in one DAG pass (used for two-iteration
    // LoopCarriedIndep queries across nested loops `W(k1, j1) != A(k2, j2)`).
    [[nodiscard]] TermId substituteSyms(TermId root,
                                        const std::unordered_map<uint32_t, TermId> &mapping) {
        if (root == kInvalidTerm || mapping.empty()) return root;
        std::unordered_map<TermId, TermId> memo;
        auto rec = [&](auto &self, TermId t) -> TermId {
            if (t == kInvalidTerm) return kInvalidTerm;
            auto it = memo.find(t);
            if (it != memo.end()) return it->second;
            const SmtNode n = nodes_[t];
            TermId res = t;
            if (n.op == SmtOp::Sym) {
                auto mi = mapping.find(n.symId);
                res = (mi != mapping.end()) ? mi->second : t;
            } else if (n.op != SmtOp::IntConst && n.op != SmtOp::BoolConst) {
                TermId na = self(self, n.a);
                TermId nb = self(self, n.b);
                TermId nc = self(self, n.c);
                if (na != n.a || nb != n.b || nc != n.c) {
                    SmtNode copy = n;
                    copy.a = na;
                    copy.b = nb;
                    copy.c = nc;
                    res = addNode(copy);
                }
            }
            memo[t] = res;
            return res;
        };
        return rec(rec, root);
    }

    // Substitute a single Int symbol `fromSymId` with `replacement` throughout `root`.
    [[nodiscard]] TermId substituteSym(TermId root, uint32_t fromSymId, TermId replacement) {
        std::unordered_map<uint32_t, TermId> m;
        m.emplace(fromSymId, replacement);
        return substituteSyms(root, m);
    }

    void collectSyms(TermId t, std::unordered_set<uint32_t> &out, bool &hasNonlinear,
                     bool &hasArrays, bool &hasBitwise) const {
        if (t == kInvalidTerm) return;
        std::vector<TermId> stack{t};
        std::unordered_set<TermId> visited;
        while (!stack.empty()) {
            const TermId cur = stack.back();
            stack.pop_back();
            if (cur == kInvalidTerm || !visited.insert(cur).second) continue;
            const SmtNode &n = nodes_[cur];
            if (n.op == SmtOp::Sym) {
                out.insert(n.symId);
                if (syms_[n.symId].sort == SmtSort::IntArray) hasArrays = true;
                continue;
            }
            if (n.op == SmtOp::ArraySelect || n.op == SmtOp::ArrayStore ||
                n.op == SmtOp::ConstArray) {
                hasArrays = true;
            } else if (n.op == SmtOp::BitAnd || n.op == SmtOp::BitOr || n.op == SmtOp::BitXor ||
                       n.op == SmtOp::BitShl || n.op == SmtOp::BitAShr) {
                hasBitwise = true;
            } else if (n.op == SmtOp::Mul) {
                int64_t dummy = 0;
                if (!isConstInt(n.a, dummy) && !isConstInt(n.b, dummy)) {
                    hasNonlinear = true;
                }
            } else if (n.op == SmtOp::Div || n.op == SmtOp::Mod) {
                int64_t dummy = 0;
                if (!isConstInt(n.b, dummy)) {
                    hasNonlinear = true;
                }
            }
            if (n.a != kInvalidTerm) stack.push_back(n.a);
            if (n.b != kInvalidTerm) stack.push_back(n.b);
            if (n.c != kInvalidTerm) stack.push_back(n.c);
        }
    }

    void collectBitwiseTerms(TermId t, std::vector<TermId> &out) const {
        if (t == kInvalidTerm) return;
        std::vector<TermId> stack{t};
        std::unordered_set<TermId> visited;
        while (!stack.empty()) {
            const TermId cur = stack.back();
            stack.pop_back();
            if (cur == kInvalidTerm || !visited.insert(cur).second) continue;
            const SmtNode &n = nodes_[cur];
            if (n.op == SmtOp::BitAnd || n.op == SmtOp::BitOr || n.op == SmtOp::BitXor ||
                n.op == SmtOp::BitShl || n.op == SmtOp::BitAShr) {
                out.push_back(cur);
            }
            if (n.a != kInvalidTerm) stack.push_back(n.a);
            if (n.b != kInvalidTerm) stack.push_back(n.b);
            if (n.c != kInvalidTerm) stack.push_back(n.c);
        }
    }

    // Collect non-constant Mul(x, y) pairs appearing in a term for bilinear bound lemmas.
    void collectNonlinearMuls(TermId t, std::vector<std::pair<TermId, TermId>> &out) const {
        if (t == kInvalidTerm) return;
        std::vector<TermId> stack{t};
        std::unordered_set<TermId> visited;
        while (!stack.empty()) {
            const TermId cur = stack.back();
            stack.pop_back();
            if (cur == kInvalidTerm || !visited.insert(cur).second) continue;
            const SmtNode &n = nodes_[cur];
            if (n.op == SmtOp::Mul) {
                int64_t dummy = 0;
                if (!isConstInt(n.a, dummy) && !isConstInt(n.b, dummy)) {
                    out.emplace_back(n.a, n.b);
                }
            }
            if (n.a != kInvalidTerm) stack.push_back(n.a);
            if (n.b != kInvalidTerm) stack.push_back(n.b);
            if (n.c != kInvalidTerm) stack.push_back(n.c);
        }
    }

    void formatTerm(TermId t, std::ostream &os,
                    const std::map<std::pair<TermId, TermId>, std::string> *nlSubst = nullptr,
                    const std::unordered_map<TermId, std::string> *bitSubst = nullptr) const {
        if (t == kInvalidTerm) {
            os << "true";
            return;
        }
        if (bitSubst) {
            auto bi = bitSubst->find(t);
            if (bi != bitSubst->end()) {
                os << bi->second;
                return;
            }
        }
        const SmtNode &n = nodes_[t];
        switch (n.op) {
        case SmtOp::IntConst:
            if (n.intVal < 0) {
                if (n.intVal == kI64Min) {
                    os << "(- 9223372036854775808)";
                } else {
                    os << "(- " << (-n.intVal) << ")";
                }
            } else {
                os << n.intVal;
            }
            break;
        case SmtOp::BoolConst:
            os << (n.boolVal ? "true" : "false");
            break;
        case SmtOp::Sym:
            os << syms_[n.symId].smtName;
            break;
        case SmtOp::Neg:
            os << "(- ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Add:
            os << "(+ ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Sub:
            os << "(- ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Mul:
            if (nlSubst) {
                const auto key = (n.a <= n.b) ? std::make_pair(n.a, n.b) : std::make_pair(n.b, n.a);
                auto it = nlSubst->find(key);
                if (it != nlSubst->end()) {
                    os << it->second;
                    break;
                }
            }
            os << "(* ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Div:
            os << "(div ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Mod:
            os << "(mod ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::BitAnd:
        case SmtOp::BitOr:
        case SmtOp::BitXor:
        case SmtOp::BitShl:
        case SmtOp::BitAShr:
            os << "0";
            break;
        case SmtOp::ArraySelect:
            os << "(select ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::ArrayStore:
            os << "(store ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.c, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::ConstArray:
            os << "((as const (Array Int Int)) ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Eq:
            os << "(= ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Ne:
            os << "(not (= ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << "))";
            break;
        case SmtOp::Lt:
            os << "(< ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Le:
            os << "(<= ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Gt:
            os << "(> ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Ge:
            os << "(>= ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Not:
            os << "(not ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::And:
            os << "(and ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Or:
            os << "(or ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Implies:
            os << "(=> ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << ")";
            break;
        case SmtOp::Ite:
            os << "(ite ";
            formatTerm(n.a, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.b, os, nlSubst, bitSubst);
            os << " ";
            formatTerm(n.c, os, nlSubst, bitSubst);
            os << ")";
            break;
        }
    }

    // Format a term in exact 64-bit signed two's-complement Bit-Vector SMT-LIB2 (`QF_BV`).
    void formatTermBv64(TermId t, std::ostream &os) const {
        if (t == kInvalidTerm) {
            os << "true";
            return;
        }
        const SmtNode &n = nodes_[t];
        switch (n.op) {
        case SmtOp::IntConst:
            os << "(_ bv" << static_cast<uint64_t>(n.intVal) << " 64)";
            break;
        case SmtOp::BoolConst:
            os << (n.boolVal ? "true" : "false");
            break;
        case SmtOp::Sym:
            os << syms_[n.symId].smtName;
            break;
        case SmtOp::Neg:
            os << "(bvneg ";
            formatTermBv64(n.a, os);
            os << ")";
            break;
        case SmtOp::Add:
            os << "(bvadd ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Sub:
            os << "(bvsub ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Mul:
            os << "(bvmul ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Div:
            os << "(bvsdiv ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Mod:
            os << "(bvsrem ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::BitAnd:
            os << "(bvand ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::BitOr:
            os << "(bvor ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::BitXor:
            os << "(bvxor ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::BitShl:
            os << "(bvshl ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::BitAShr:
            os << "(bvashr ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::ArraySelect:
        case SmtOp::ArrayStore:
        case SmtOp::ConstArray:
            os << "(_ bv0 64)";
            break;
        case SmtOp::Eq:
            os << "(= ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Ne:
            os << "(not (= ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << "))";
            break;
        case SmtOp::Lt:
            os << "(bvslt ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Le:
            os << "(bvsle ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Gt:
            os << "(bvsgt ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Ge:
            os << "(bvsge ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Not:
            os << "(not ";
            formatTermBv64(n.a, os);
            os << ")";
            break;
        case SmtOp::And:
            os << "(and ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Or:
            os << "(or ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Implies:
            os << "(=> ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << ")";
            break;
        case SmtOp::Ite:
            os << "(ite ";
            formatTermBv64(n.a, os);
            os << " ";
            formatTermBv64(n.b, os);
            os << " ";
            formatTermBv64(n.c, os);
            os << ")";
            break;
        }
    }

    // Human-readable Stag-like formatter for SMT terms (used in error diagnostics & notes).
    [[nodiscard]] std::string formatHumanTerm(TermId t, int depth = 0) const {
        if (t == kInvalidTerm || t >= nodes_.size()) return "?";
        if (depth > 8) return "...";
        const SmtNode n = nodes_[t];
        auto bin = [&](const char *opStr, bool paren = false) {
            std::string l = formatHumanTerm(n.a, depth + 1);
            std::string r = formatHumanTerm(n.b, depth + 1);
            std::string s = l + " " + opStr + " " + r;
            return paren ? ("(" + s + ")") : s;
        };
        switch (n.op) {
        case SmtOp::IntConst:
            return std::to_string(n.intVal);
        case SmtOp::BoolConst:
            return n.boolVal ? "true" : "false";
        case SmtOp::Sym:
            if (n.symId < syms_.size()) return syms_[n.symId].displayName;
            return "sym";
        case SmtOp::Neg:
            return "-" + formatHumanTerm(n.a, depth + 1);
        case SmtOp::Add:
            return bin("+", depth > 0);
        case SmtOp::Sub:
            return bin("-", depth > 0);
        case SmtOp::Mul:
            return bin("*", depth > 0);
        case SmtOp::Div:
            return bin("/", depth > 0);
        case SmtOp::Mod:
            return bin("%", depth > 0);
        case SmtOp::BitAnd:
            return bin("&", depth > 0);
        case SmtOp::BitOr:
            return bin("|", depth > 0);
        case SmtOp::BitXor:
            return bin("^", depth > 0);
        case SmtOp::BitShl:
            return bin("<<", depth > 0);
        case SmtOp::BitAShr:
            return bin(">>", depth > 0);
        case SmtOp::Eq:
            return bin("==");
        case SmtOp::Ne:
            return bin("!=");
        case SmtOp::Lt:
            return bin("<");
        case SmtOp::Le:
            return bin("<=");
        case SmtOp::Gt:
            return bin(">");
        case SmtOp::Ge:
            return bin(">=");
        case SmtOp::Not: {
            if (n.a < nodes_.size() && nodes_[n.a].op == SmtOp::Sym) {
                const std::string &dn = syms_[nodes_[n.a].symId].displayName;
                if (dn.size() > 8 && dn.rfind(".nonNull") == dn.size() - 8) {
                    return dn.substr(0, dn.size() - 8) + " == null";
                }
            }
            return "!(" + formatHumanTerm(n.a, depth + 1) + ")";
        }
        case SmtOp::And:
            return bin("&&", depth > 1);
        case SmtOp::Or:
            return bin("||", depth > 1);
        case SmtOp::Implies:
            return "(" + formatHumanTerm(n.a, depth + 1) + " => " +
                   formatHumanTerm(n.b, depth + 1) + ")";
        case SmtOp::Ite:
            return "(if " + formatHumanTerm(n.a, depth + 1) + " then " +
                   formatHumanTerm(n.b, depth + 1) + " else " + formatHumanTerm(n.c, depth + 1) +
                   ")";
        case SmtOp::ArraySelect:
            return formatHumanTerm(n.a, depth + 1) + "[" + formatHumanTerm(n.b, depth + 1) + "]";
        case SmtOp::ArrayStore:
            return "store(" + formatHumanTerm(n.a, depth + 1) + ", " +
                   formatHumanTerm(n.b, depth + 1) + ", " + formatHumanTerm(n.c, depth + 1) + ")";
        case SmtOp::ConstArray:
            return "[" + formatHumanTerm(n.a, depth + 1) + "; ..]";
        }
        return "?";
    }

    // Build minimal Cone-of-Influence SMT-LIB2 script proving `pathAsserts => goal`.
    struct BitwiseCheckSpec {
        std::string bwSym;
        SmtOp op = SmtOp::BitAnd;
        TermId lhs = kInvalidTerm;
        TermId rhs = kInvalidTerm;
    };

    struct SlicedVc {
        std::string smtBody;
        std::string smtLogic = "QF_LIA";
        std::string linearAbstractBody;  // Sound QF_LIA / QF_ALIA over-approximation for fast NIA proofs
        std::string linearAbstractLogic = "QF_LIA";
        std::string bv64Body;            // Targeted 64-bit QF_BV micro-query when bitwise ops appear
        std::string humanGoal;           // Readable Stag-style violated obligation formula
        std::string humanAssumptions;    // Compact summary of key active path assumptions
        std::vector<std::pair<std::string, std::string>> watchVars;
        std::vector<std::string> extraModelSyms; // Bitwise abstraction vars for spurious-model check
        std::vector<BitwiseCheckSpec> bitChecks;
        bool nonlinear = false;
        bool hasArrays = false;
        bool hasBitwise = false;
        bool triviallyProved = false;
    };

    [[nodiscard]] bool evalTermInModel(TermId t,
                                       const std::unordered_map<std::string, int64_t> &m,
                                       const std::unordered_map<TermId, std::string> &bwNames,
                                       int64_t &out, int depth = 0) const noexcept {
        if (t == kInvalidTerm || t >= nodes_.size() || depth > 24) return false;
        auto bwIt = bwNames.find(t);
        if (bwIt != bwNames.end()) {
            auto mv = m.find(bwIt->second);
            if (mv == m.end()) return false;
            out = mv->second;
            return true;
        }
        const SmtNode n = nodes_[t];
        int64_t a = 0, b = 0;
        switch (n.op) {
        case SmtOp::IntConst:
            out = n.intVal;
            return true;
        case SmtOp::Sym: {
            if (n.symId >= syms_.size()) return false;
            auto mv = m.find(syms_[n.symId].smtName);
            if (mv == m.end()) return false;
            out = mv->second;
            return true;
        }
        case SmtOp::Neg:
            if (!evalTermInModel(n.a, m, bwNames, a, depth + 1) || a == kI64Min) return false;
            out = -a;
            return true;
        case SmtOp::Add:
            if (!evalTermInModel(n.a, m, bwNames, a, depth + 1) ||
                !evalTermInModel(n.b, m, bwNames, b, depth + 1)) return false;
            out = static_cast<int64_t>(static_cast<uint64_t>(a) + static_cast<uint64_t>(b));
            return true;
        case SmtOp::Sub:
            if (!evalTermInModel(n.a, m, bwNames, a, depth + 1) ||
                !evalTermInModel(n.b, m, bwNames, b, depth + 1)) return false;
            out = static_cast<int64_t>(static_cast<uint64_t>(a) - static_cast<uint64_t>(b));
            return true;
        case SmtOp::Mul:
            if (!evalTermInModel(n.a, m, bwNames, a, depth + 1) ||
                !evalTermInModel(n.b, m, bwNames, b, depth + 1)) return false;
            out = static_cast<int64_t>(static_cast<uint64_t>(a) * static_cast<uint64_t>(b));
            return true;
        default:
            return false;
        }
    }

    [[nodiscard]] bool isBitwiseModelSpurious(
        const SlicedVc &vc, const std::unordered_map<std::string, int64_t> &model) const {
        if (vc.bitChecks.empty()) return false;
        std::unordered_map<TermId, std::string> bwNames;
        for (const auto &bc : vc.bitChecks) {
            auto mv = model.find(bc.bwSym);
            if (mv == model.end()) return true;
            int64_t lv = 0, rv = 0;
            if (!evalTermInModel(bc.lhs, model, bwNames, lv) ||
                !evalTermInModel(bc.rhs, model, bwNames, rv)) {
                return true;
            }
            int64_t exact = 0;
            const uint64_t ul = static_cast<uint64_t>(lv);
            const uint64_t ur = static_cast<uint64_t>(rv);
            switch (bc.op) {
            case SmtOp::BitAnd:
                exact = static_cast<int64_t>(ul & ur);
                break;
            case SmtOp::BitOr:
                exact = static_cast<int64_t>(ul | ur);
                break;
            case SmtOp::BitXor:
                exact = static_cast<int64_t>(ul ^ ur);
                break;
            case SmtOp::BitShl:
                if (rv < 0 || rv >= 64) return true;
                exact = static_cast<int64_t>(ul << static_cast<unsigned>(rv));
                break;
            case SmtOp::BitAShr:
                if (rv < 0 || rv >= 64) return true;
                exact = lv >> static_cast<unsigned>(rv);
                break;
            default:
                return true;
            }
            if (mv->second != exact) return true;
        }
        return false;
    }

    [[nodiscard]] SlicedVc sliceForGoal(const std::vector<TermId> &rawPathAsserts,
                                        TermId goal) const {
        SlicedVc vc;
        // Flatten top-level conjunctions `And(x, y)` into atomic path assertions so COI slicing
        // never drags unrelated conjuncts into the cone.
        std::vector<TermId> pathAsserts;
        pathAsserts.reserve(rawPathAsserts.size() + 8);
        std::vector<TermId> flatStack(rawPathAsserts.rbegin(), rawPathAsserts.rend());
        while (!flatStack.empty()) {
            const TermId cur = flatStack.back();
            flatStack.pop_back();
            if (cur == kInvalidTerm || cur == trueTerm_) continue;
            if (cur == falseTerm_ || cur == goal) {
                vc.triviallyProved = true;
                return vc;
            }
            if (nodes_[cur].op == SmtOp::And) {
                flatStack.push_back(nodes_[cur].b);
                flatStack.push_back(nodes_[cur].a);
            } else {
                pathAsserts.push_back(cur);
            }
        }

        std::unordered_set<uint32_t> goalSyms;
        collectSyms(goal, goalSyms, vc.nonlinear, vc.hasArrays, vc.hasBitwise);
        std::unordered_set<uint32_t> coneSyms = goalSyms;

        // Precompute symbols of each atomic path assertion.
        std::vector<std::unordered_set<uint32_t>> assertSyms(pathAsserts.size());
        std::vector<bool> assertNonlinear(pathAsserts.size(), false);
        std::vector<bool> assertArrays(pathAsserts.size(), false);
        std::vector<bool> assertBitwise(pathAsserts.size(), false);
        std::vector<bool> assertIncluded(pathAsserts.size(), false);
        for (size_t i = 0; i < pathAsserts.size(); ++i) {
            bool nl = false, ar = false, bw = false;
            collectSyms(pathAsserts[i], assertSyms[i], nl, ar, bw);
            assertNonlinear[i] = nl;
            assertArrays[i] = ar;
            assertBitwise[i] = bw;
        }

        // Fixed-point Cone-of-Influence closure.
        std::unordered_set<uint32_t> axiomsExpanded;
        std::vector<TermId> includedAxioms;
        bool changed = true;
        while (changed) {
            changed = false;
            std::vector<uint32_t> curSyms(coneSyms.begin(), coneSyms.end());
            for (uint32_t sid : curSyms) {
                if (!axiomsExpanded.insert(sid).second) continue;
                for (TermId ax : syms_[sid].axioms) {
                    if (ax == goal || ax == falseTerm_) {
                        vc.triviallyProved = true;
                        return vc;
                    }
                    includedAxioms.push_back(ax);
                    const size_t before = coneSyms.size();
                    collectSyms(ax, coneSyms, vc.nonlinear, vc.hasArrays, vc.hasBitwise);
                    if (coneSyms.size() > before) changed = true;
                }
            }
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (assertIncluded[i]) continue;
                bool touches = false;
                for (uint32_t s : assertSyms[i]) {
                    if (coneSyms.count(s) != 0) {
                        touches = true;
                        break;
                    }
                }
                if (touches) {
                    assertIncluded[i] = true;
                    if (assertNonlinear[i]) vc.nonlinear = true;
                    if (assertArrays[i]) vc.hasArrays = true;
                    if (assertBitwise[i]) vc.hasBitwise = true;
                    const size_t before = coneSyms.size();
                    for (uint32_t s : assertSyms[i]) coneSyms.insert(s);
                    if (coneSyms.size() > before) changed = true;
                }
            }
        }

        // Fast sound algebraic & constant-interval pre-discharge (O(N), zero Z3 IPC):
        // Discharges unsigned non-negativity, bitmask bounds (`x & 31 < 32`), direct
        // relational entailments (`a < b => a <= b`, `a < b => a != b`), and constant ranges!
        {
            struct FastIv {
                int64_t lo = std::numeric_limits<int64_t>::min();
                int64_t hi = std::numeric_limits<int64_t>::max();
                bool hasLo = false;
                bool hasHi = false;
            };
            std::unordered_map<uint32_t, FastIv> symBounds;
            std::unordered_set<TermId> activeFactSet;
            activeFactSet.reserve(includedAxioms.size() + pathAsserts.size());
            auto harvestFact = [&](TermId f, auto &&selfHarvest) -> void {
                if (f == kInvalidTerm || f == trueTerm_) return;
                const SmtNode &fn = nodes_[f];
                if (fn.op == SmtOp::And) {
                    selfHarvest(fn.a, selfHarvest);
                    selfHarvest(fn.b, selfHarvest);
                    return;
                }
                activeFactSet.insert(f);
                auto tightenLo = [&](uint32_t sid, int64_t lo) {
                    auto &iv = symBounds[sid];
                    iv.lo = iv.hasLo ? std::max(iv.lo, lo) : lo;
                    iv.hasLo = true;
                };
                auto tightenHi = [&](uint32_t sid, int64_t hi) {
                    auto &iv = symBounds[sid];
                    iv.hi = iv.hasHi ? std::min(iv.hi, hi) : hi;
                    iv.hasHi = true;
                };
                int64_t c = 0;
                if (fn.a < nodes_.size() && fn.b < nodes_.size()) {
                    const SmtNode &na = nodes_[fn.a];
                    const SmtNode &nb = nodes_[fn.b];
                    if (na.op == SmtOp::Sym && isConstInt(fn.b, c)) {
                        if (fn.op == SmtOp::Ge) tightenLo(na.symId, c);
                        else if (fn.op == SmtOp::Gt && c < std::numeric_limits<int64_t>::max())
                            tightenLo(na.symId, c + 1);
                        else if (fn.op == SmtOp::Le) tightenHi(na.symId, c);
                        else if (fn.op == SmtOp::Lt && c > std::numeric_limits<int64_t>::min())
                            tightenHi(na.symId, c - 1);
                        else if (fn.op == SmtOp::Eq) {
                            tightenLo(na.symId, c);
                            tightenHi(na.symId, c);
                        }
                    } else if (nb.op == SmtOp::Sym && isConstInt(fn.a, c)) {
                        if (fn.op == SmtOp::Le) tightenLo(nb.symId, c);
                        else if (fn.op == SmtOp::Lt && c < std::numeric_limits<int64_t>::max())
                            tightenLo(nb.symId, c + 1);
                        else if (fn.op == SmtOp::Ge) tightenHi(nb.symId, c);
                        else if (fn.op == SmtOp::Gt && c > std::numeric_limits<int64_t>::min())
                            tightenHi(nb.symId, c - 1);
                        else if (fn.op == SmtOp::Eq) {
                            tightenLo(nb.symId, c);
                            tightenHi(nb.symId, c);
                        }
                    }
                }
            };
            for (TermId ax : includedAxioms) harvestFact(ax, harvestFact);
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (assertIncluded[i]) harvestFact(pathAsserts[i], harvestFact);
            }
            if (activeFactSet.count(goal) != 0) {
                vc.triviallyProved = true;
                return vc;
            }
            // Check for contradictory symbol bounds (`lo > hi` -> unreachable path -> proved).
            for (const auto &[sid, iv] : symBounds) {
                (void)sid;
                if (iv.hasLo && iv.hasHi && iv.lo > iv.hi) {
                    vc.triviallyProved = true;
                    return vc;
                }
            }
            auto evalIv = [&](TermId t, uint32_t d, auto &&selfIv) -> FastIv {
                FastIv out;
                if (d > 12 || t >= nodes_.size()) return out;
                const SmtNode &nd = nodes_[t];
                if (nd.op == SmtOp::IntConst) {
                    out.lo = out.hi = nd.intVal;
                    out.hasLo = out.hasHi = true;
                    return out;
                }
                if (nd.op == SmtOp::Sym) {
                    if (auto it = symBounds.find(nd.symId); it != symBounds.end()) return it->second;
                    return out;
                }
                if (nd.op == SmtOp::BitAnd) {
                    int64_t mask = 0;
                    if ((isConstInt(nd.b, mask) || isConstInt(nd.a, mask)) && mask >= 0) {
                        out.lo = 0;
                        out.hi = mask;
                        out.hasLo = out.hasHi = true;
                    }
                    return out;
                }
                if (nd.op == SmtOp::Mod) {
                    int64_t m = 0;
                    if (isConstInt(nd.b, m) && m > 0) {
                        const FastIv lhsIv = selfIv(nd.a, d + 1, selfIv);
                        out.lo = (lhsIv.hasLo && lhsIv.lo >= 0) ? 0 : -(m - 1);
                        out.hi = m - 1;
                        out.hasLo = out.hasHi = true;
                    }
                    return out;
                }
                if (nd.op == SmtOp::Add) {
                    const FastIv a = selfIv(nd.a, d + 1, selfIv);
                    const FastIv b = selfIv(nd.b, d + 1, selfIv);
                    if (a.hasLo && b.hasLo &&
                        !((b.lo > 0 && a.lo > std::numeric_limits<int64_t>::max() - b.lo) ||
                          (b.lo < 0 && a.lo < std::numeric_limits<int64_t>::min() - b.lo))) {
                        out.lo = a.lo + b.lo;
                        out.hasLo = true;
                    }
                    if (a.hasHi && b.hasHi &&
                        !((b.hi > 0 && a.hi > std::numeric_limits<int64_t>::max() - b.hi) ||
                          (b.hi < 0 && a.hi < std::numeric_limits<int64_t>::min() - b.hi))) {
                        out.hi = a.hi + b.hi;
                        out.hasHi = true;
                    }
                    return out;
                }
                if (nd.op == SmtOp::Sub) {
                    const FastIv a = selfIv(nd.a, d + 1, selfIv);
                    const FastIv b = selfIv(nd.b, d + 1, selfIv);
                    if (a.hasLo && b.hasHi &&
                        !((b.hi < 0 && a.lo > std::numeric_limits<int64_t>::max() + b.hi) ||
                          (b.hi > 0 && a.lo < std::numeric_limits<int64_t>::min() + b.hi))) {
                        out.lo = a.lo - b.hi;
                        out.hasLo = true;
                    }
                    if (a.hasHi && b.hasLo &&
                        !((b.lo < 0 && a.hi > std::numeric_limits<int64_t>::max() + b.lo) ||
                          (b.lo > 0 && a.hi < std::numeric_limits<int64_t>::min() + b.lo))) {
                        out.hi = a.hi - b.lo;
                        out.hasHi = true;
                    }
                    return out;
                }
                if (nd.op == SmtOp::BitAShr) {
                    int64_t sh = 0;
                    const FastIv a = selfIv(nd.a, d + 1, selfIv);
                    if (isConstInt(nd.b, sh) && sh >= 0 && sh < 63 && a.hasLo && a.lo >= 0) {
                        out.lo = a.lo >> sh;
                        out.hasLo = true;
                        if (a.hasHi) {
                            out.hi = a.hi >> sh;
                            out.hasHi = true;
                        }
                    }
                    return out;
                }
                return out;
            };
            auto fastProved = [&](TermId g, uint32_t d, auto &&selfP) -> bool {
                if (d > 8 || g >= nodes_.size()) return false;
                if (g == trueTerm_ || activeFactSet.count(g) != 0) return true;
                const SmtNode &gn = nodes_[g];
                if (gn.op == SmtOp::And) {
                    return selfP(gn.a, d + 1, selfP) && selfP(gn.b, d + 1, selfP);
                }
                if (gn.op == SmtOp::Or) {
                    return selfP(gn.a, d + 1, selfP) || selfP(gn.b, d + 1, selfP);
                }
                if (gn.op == SmtOp::Le || gn.op == SmtOp::Lt || gn.op == SmtOp::Ge ||
                    gn.op == SmtOp::Gt || gn.op == SmtOp::Eq || gn.op == SmtOp::Ne) {
                    // Direct relational entailment from active facts (e.g. `a < b` => `a <= b`, `a != b`)
                    for (TermId f : activeFactSet) {
                        const SmtNode &fn = nodes_[f];
                        if (gn.op == SmtOp::Le &&
                            ((fn.op == SmtOp::Lt && fn.a == gn.a && fn.b == gn.b) ||
                             (fn.op == SmtOp::Eq && ((fn.a == gn.a && fn.b == gn.b) ||
                                                     (fn.a == gn.b && fn.b == gn.a))) ||
                             (fn.op == SmtOp::Ge && fn.a == gn.b && fn.b == gn.a) ||
                             (fn.op == SmtOp::Gt && fn.a == gn.b && fn.b == gn.a))) {
                            return true;
                        }
                        if (gn.op == SmtOp::Ge &&
                            ((fn.op == SmtOp::Gt && fn.a == gn.a && fn.b == gn.b) ||
                             (fn.op == SmtOp::Eq && ((fn.a == gn.a && fn.b == gn.b) ||
                                                     (fn.a == gn.b && fn.b == gn.a))) ||
                             (fn.op == SmtOp::Le && fn.a == gn.b && fn.b == gn.a) ||
                             (fn.op == SmtOp::Lt && fn.a == gn.b && fn.b == gn.a))) {
                            return true;
                        }
                        if (gn.op == SmtOp::Ne &&
                            ((fn.op == SmtOp::Lt || fn.op == SmtOp::Gt) &&
                             ((fn.a == gn.a && fn.b == gn.b) ||
                              (fn.a == gn.b && fn.b == gn.a)))) {
                            return true;
                        }
                    }
                    const FastIv a = evalIv(gn.a, 0, evalIv);
                    const FastIv b = evalIv(gn.b, 0, evalIv);
                    if (gn.op == SmtOp::Le && a.hasHi && b.hasLo && a.hi <= b.lo) return true;
                    if (gn.op == SmtOp::Lt && a.hasHi && b.hasLo && a.hi < b.lo) return true;
                    if (gn.op == SmtOp::Ge && a.hasLo && b.hasHi && a.lo >= b.hi) return true;
                    if (gn.op == SmtOp::Gt && a.hasLo && b.hasHi && a.lo > b.hi) return true;
                    if (gn.op == SmtOp::Ne &&
                        ((a.hasHi && b.hasLo && a.hi < b.lo) ||
                         (b.hasHi && a.hasLo && b.hi < a.lo))) {
                        return true;
                    }
                    if (gn.op == SmtOp::Eq && a.hasLo && a.hasHi && b.hasLo && b.hasHi &&
                        a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) {
                        return true;
                    }
                }
                return false;
            };
            if (fastProved(goal, 0, fastProved)) {
                vc.triviallyProved = true;
                return vc;
            }
        }

        if (vc.nonlinear && vc.hasArrays) vc.smtLogic = "QF_AUFNIA";
        else if (vc.nonlinear) vc.smtLogic = "QF_NIA";
        else if (vc.hasArrays) vc.smtLogic = "QF_ALIA";
        else vc.smtLogic = "QF_LIA";
        vc.linearAbstractLogic = vc.hasArrays ? "QF_ALIA" : "QF_LIA";

        vc.humanGoal = formatHumanTerm(goal);
        if (vc.humanGoal.size() > 160) {
            vc.humanGoal = vc.humanGoal.substr(0, 157) + "...";
        }
        // Build compact human-readable summary of key active path assumptions directly touching goal.
        {
            std::vector<std::string> keyAssumps;
            for (size_t i = 0; i < pathAsserts.size() && keyAssumps.size() < 3; ++i) {
                if (!assertIncluded[i]) continue;
                bool touchesGoal = false;
                for (uint32_t s : assertSyms[i]) {
                    if (goalSyms.count(s) != 0) {
                        touchesGoal = true;
                        break;
                    }
                }
                if (!touchesGoal) continue;
                std::string hs = formatHumanTerm(pathAsserts[i]);
                if (hs.size() <= 72 &&
                    std::find(keyAssumps.begin(), keyAssumps.end(), hs) == keyAssumps.end()) {
                    keyAssumps.push_back(std::move(hs));
                }
            }
            for (size_t i = 0; i < keyAssumps.size(); ++i) {
                if (i > 0) vc.humanAssumptions += "; ";
                vc.humanAssumptions += keyAssumps[i];
            }
        }

        // Order watched variables: symbols appearing directly in `goal` first, then other COI
        // symbols, disambiguating duplicate display names (`i` vs `i@prev`) cleanly!
        std::vector<uint32_t> sortedSyms(coneSyms.begin(), coneSyms.end());
        std::sort(sortedSyms.begin(), sortedSyms.end());
        std::vector<uint32_t> watchOrder;
        for (uint32_t sid : sortedSyms) {
            if (syms_[sid].userVisible && goalSyms.count(sid) != 0) watchOrder.push_back(sid);
        }
        for (uint32_t sid : sortedSyms) {
            if (syms_[sid].userVisible && goalSyms.count(sid) == 0) watchOrder.push_back(sid);
        }
        std::unordered_map<std::string, uint32_t> nameCounts;
        for (uint32_t sid : watchOrder) nameCounts[syms_[sid].displayName] += 1;
        std::unordered_map<std::string, uint32_t> nameSeen;
        for (uint32_t sid : watchOrder) {
            if (vc.watchVars.size() >= 16) break;
            const SmtSymInfo &si = syms_[sid];
            std::string label = si.displayName;
            if (nameCounts[si.displayName] > 1) {
                const uint32_t occ = nameSeen[si.displayName]++;
                if (occ > 0) {
                    label += (goalSyms.count(sid) == 0) ? ("@prev" + std::to_string(occ))
                                                        : ("#" + std::to_string(occ));
                }
            }
            vc.watchVars.emplace_back(si.smtName, std::move(label));
        }

        // Collect bitwise terms for sound linear bit-bound abstraction + exact QF_BV micro-query.
        std::vector<TermId> bitTerms;
        std::unordered_map<TermId, std::string> bitSubst;
        if (vc.hasBitwise) {
            collectBitwiseTerms(goal, bitTerms);
            for (TermId ax : includedAxioms) collectBitwiseTerms(ax, bitTerms);
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (assertIncluded[i]) collectBitwiseTerms(pathAsserts[i], bitTerms);
            }
            for (TermId bt : bitTerms) {
                if (bitSubst.find(bt) == bitSubst.end()) {
                    std::string bname = "bw_" + std::to_string(bitSubst.size());
                    bitSubst[bt] = bname;
                    vc.extraModelSyms.push_back(bname);
                    const SmtNode &bn = nodes_[bt];
                    vc.bitChecks.push_back(BitwiseCheckSpec{bname, bn.op, bn.a, bn.b});
                }
            }
        }

        // Collect nonlinear products and strict upper bounds for bilinear monotonicity lemmas.
        std::vector<std::pair<TermId, TermId>> nlMuls;
        std::vector<std::pair<TermId, TermId>> strictUppers;
        bool hasNonConstDivMod = false;
        if (vc.nonlinear) {
            auto checkDivMod = [&](TermId t) {
                std::vector<TermId> st{t};
                std::unordered_set<TermId> vis;
                while (!st.empty()) {
                    TermId cur = st.back();
                    st.pop_back();
                    if (cur == kInvalidTerm || !vis.insert(cur).second) continue;
                    const SmtNode &n = nodes_[cur];
                    if (n.op == SmtOp::Div || n.op == SmtOp::Mod) {
                        int64_t dummy = 0;
                        if (!isConstInt(n.b, dummy)) hasNonConstDivMod = true;
                    }
                    if (n.a != kInvalidTerm) st.push_back(n.a);
                    if (n.b != kInvalidTerm) st.push_back(n.b);
                    if (n.c != kInvalidTerm) st.push_back(n.c);
                }
            };
            collectNonlinearMuls(goal, nlMuls);
            checkDivMod(goal);
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (!assertIncluded[i]) continue;
                collectNonlinearMuls(pathAsserts[i], nlMuls);
                checkDivMod(pathAsserts[i]);
                const SmtNode &an = nodes_[pathAsserts[i]];
                if (an.op == SmtOp::Lt) {
                    strictUppers.emplace_back(an.a, an.b);
                }
            }
        }

        const auto *bitSubstPtr = bitSubst.empty() ? nullptr : &bitSubst;

        auto emitScript = [&](std::ostream &os,
                              const std::map<std::pair<TermId, TermId>, std::string> *nlSubst) {
            for (uint32_t sid : sortedSyms) {
                const SmtSymInfo &si = syms_[sid];
                const char *sortStr = (si.sort == SmtSort::Int)
                                          ? "Int"
                                          : (si.sort == SmtSort::Bool ? "Bool" : "(Array Int Int)");
                os << "(declare-const " << si.smtName << " " << sortStr << ")\n";
            }
            for (const auto &[bt, bname] : bitSubst) {
                (void)bt;
                os << "(declare-const " << bname << " Int)\n";
            }
            if (nlSubst) {
                for (const auto &[pair, name] : *nlSubst) {
                    (void)pair;
                    os << "(declare-const " << name << " Int)\n";
                }
            }
            // Emit sound linear bit-bound axioms for abstracted bitwise terms.
            for (const auto &[bt, bname] : bitSubst) {
                const SmtNode &bn = nodes_[bt];
                os << "(assert (and (<= (- 9223372036854775808) " << bname << ") (<= " << bname
                   << " 9223372036854775807)))\n";
                int64_t ca = 0, cb = 0;
                if (bn.op == SmtOp::BitAnd) {
                    if (isConstInt(bn.b, cb) && cb >= 0) {
                        os << "(assert (and (<= 0 " << bname << ") (<= " << bname << " " << cb
                           << ")))\n";
                        os << "(assert (=> (<= 0 ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << ") (<= " << bname << " ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << ")))\n";
                    } else if (isConstInt(bn.a, ca) && ca >= 0) {
                        os << "(assert (and (<= 0 " << bname << ") (<= " << bname << " " << ca
                           << ")))\n";
                    } else if (isConstInt(bn.b, cb) && cb < 0 && cb != kI64Min &&
                               (static_cast<uint64_t>(-cb) & (static_cast<uint64_t>(-cb) - 1ULL)) ==
                                   0ULL &&
                               static_cast<uint64_t>(-cb) <= (1ULL << 30)) {
                        // Exact downward alignment mask `x & -S` (S = 2^k, e.g. `n & -4`, `n & -8`):
                        // for `x >= 0`: `0 <= res <= x`, `x - (S - 1) <= res`, and `res mod S == 0`.
                        const int64_t step = -cb;
                        os << "(assert (=> (<= 0 ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << ") (and (<= 0 " << bname << ") (<= " << bname << " ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << ") (<= (- ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << " " << (step - 1) << ") " << bname << ") (= (mod " << bname << " "
                           << step << ") 0))))\n";
                    } else if (isConstInt(bn.a, ca) && ca < 0 && ca != kI64Min &&
                               (static_cast<uint64_t>(-ca) & (static_cast<uint64_t>(-ca) - 1ULL)) ==
                                   0ULL &&
                               static_cast<uint64_t>(-ca) <= (1ULL << 30)) {
                        const int64_t step = -ca;
                        os << "(assert (=> (<= 0 ";
                        formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                        os << ") (and (<= 0 " << bname << ") (<= " << bname << " ";
                        formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                        os << ") (<= (- ";
                        formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                        os << " " << (step - 1) << ") " << bname << ") (= (mod " << bname << " "
                           << step << ") 0))))\n";
                    } else {
                        // General symbolic mask axiom (proves ring buffers / power-of-2 hash
                        // tables `h & (cap - 1) < cap` in pure QF_LIA!):
                        os << "(assert (=> (<= 0 ";
                        formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                        os << ") (and (<= 0 " << bname << ") (<= " << bname << " ";
                        formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                        os << "))))\n";
                        os << "(assert (=> (<= 0 ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << ") (and (<= 0 " << bname << ") (<= " << bname << " ";
                        formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                        os << "))))\n";
                    }
                } else if (bn.op == SmtOp::BitOr) {
                    os << "(assert (=> (and (<= 0 ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ") (<= 0 ";
                    formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                    os << ")) (and (<= ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << " " << bname << ") (<= ";
                    formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                    os << " " << bname << "))))\n";
                } else if (bn.op == SmtOp::BitXor) {
                    os << "(assert (=> (and (<= 0 ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ") (<= 0 ";
                    formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                    os << ")) (<= 0 " << bname << ")))\n";
                } else if (bn.op == SmtOp::BitAShr && isConstInt(bn.b, cb) && cb >= 0 && cb < 62) {
                    const int64_t denom = 1LL << cb;
                    os << "(assert (=> (<= 0 ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ") (= " << bname << " (div ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << " " << denom << "))))\n";
                } else if (bn.op == SmtOp::BitAShr) {
                    os << "(assert (=> (and (<= 0 ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ") (<= 0 ";
                    formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                    os << ")) (and (<= 0 " << bname << ") (<= " << bname << " ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << "))))\n";
                    os << "(assert (=> (and (< 0 ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ") (< 0 ";
                    formatTerm(bn.b, os, nlSubst, bitSubstPtr);
                    os << ")) (< " << bname << " ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ")))\n";
                } else if (bn.op == SmtOp::BitShl && isConstInt(bn.b, cb) && cb >= 0 && cb < 30) {
                    const int64_t factor = 1LL << cb;
                    os << "(assert (=> (and (<= 0 ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << ") (<= (* ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << " " << factor << ") 9223372036854775807)) (= " << bname << " (* ";
                    formatTerm(bn.a, os, nlSubst, bitSubstPtr);
                    os << " " << factor << "))))\n";
                }
            }
            for (TermId ax : includedAxioms) {
                os << "(assert ";
                formatTerm(ax, os, nlSubst, bitSubstPtr);
                os << ")\n";
            }
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (!assertIncluded[i]) continue;
                os << "(assert ";
                formatTerm(pathAsserts[i], os, nlSubst, bitSubstPtr);
                os << ")\n";
            }
            if (!nlMuls.empty()) {
                auto emitProd = [&](TermId x, TermId y) {
                    if (nlSubst) {
                        auto key = (x <= y) ? std::make_pair(x, y) : std::make_pair(y, x);
                        auto it = nlSubst->find(key);
                        if (it != nlSubst->end()) {
                            os << it->second;
                            return;
                        }
                    }
                    os << "(* ";
                    formatTerm(x, os, nlSubst, bitSubstPtr);
                    os << " ";
                    formatTerm(y, os, nlSubst, bitSubstPtr);
                    os << ")";
                };
                std::set<std::pair<TermId, TermId>> seenPairs;
                for (const auto &[ma, mb] : nlMuls) {
                    if (!seenPairs.insert({ma, mb}).second) continue;
                    os << "(assert (=> (and (<= 0 ";
                    formatTerm(ma, os, nlSubst, bitSubstPtr);
                    os << ") (<= 0 ";
                    formatTerm(mb, os, nlSubst, bitSubstPtr);
                    os << ")) (<= 0 ";
                    emitProd(ma, mb);
                    os << ")))\n";
                    for (const auto &[ux, ulim] : strictUppers) {
                        if (ux == ma) {
                            os << "(assert (=> (and (<= 0 ";
                            formatTerm(ma, os, nlSubst, bitSubstPtr);
                            os << ") (< ";
                            formatTerm(ma, os, nlSubst, bitSubstPtr);
                            os << " ";
                            formatTerm(ulim, os, nlSubst, bitSubstPtr);
                            os << ") (<= 0 ";
                            formatTerm(mb, os, nlSubst, bitSubstPtr);
                            os << ")) (<= ";
                            emitProd(ma, mb);
                            os << " (- ";
                            emitProd(ulim, mb);
                            os << " ";
                            formatTerm(mb, os, nlSubst, bitSubstPtr);
                            os << "))))\n";
                        } else if (ux == mb) {
                            os << "(assert (=> (and (<= 0 ";
                            formatTerm(mb, os, nlSubst, bitSubstPtr);
                            os << ") (< ";
                            formatTerm(mb, os, nlSubst, bitSubstPtr);
                            os << " ";
                            formatTerm(ulim, os, nlSubst, bitSubstPtr);
                            os << ") (<= 0 ";
                            formatTerm(ma, os, nlSubst, bitSubstPtr);
                            os << ")) (<= ";
                            emitProd(ma, mb);
                            os << " (- ";
                            emitProd(ma, ulim);
                            os << " ";
                            formatTerm(ma, os, nlSubst, bitSubstPtr);
                            os << "))))\n";
                        }
                    }
                }
            }
            os << "(assert (not ";
            formatTerm(goal, os, nlSubst, bitSubstPtr);
            os << "))\n";
        };

        std::ostringstream exactOs;
        emitScript(exactOs, nullptr);
        vc.smtBody = exactOs.str();

        // Build sound QF_LIA / QF_ALIA linear abstraction when nonlinearity is multiplication.
        if (vc.nonlinear && !hasNonConstDivMod && !nlMuls.empty()) {
            std::map<std::pair<TermId, TermId>, std::string> nlSubst;
            auto registerProd = [&](TermId x, TermId y) {
                auto key = (x <= y) ? std::make_pair(x, y) : std::make_pair(y, x);
                if (nlSubst.find(key) == nlSubst.end()) {
                    const size_t idx = nlSubst.size();
                    nlSubst[key] = "nl_" + std::to_string(idx);
                }
            };
            for (const auto &[ma, mb] : nlMuls) {
                registerProd(ma, mb);
                for (const auto &[ux, ulim] : strictUppers) {
                    if (ux == ma) registerProd(ulim, mb);
                    else if (ux == mb) registerProd(ma, ulim);
                }
            }
            std::ostringstream linOs;
            emitScript(linOs, &nlSubst);
            vc.linearAbstractBody = linOs.str();
        }

        // Build targeted 64-bit QF_BV micro-query when bitwise ops appear without arrays.
        if (vc.hasBitwise && !vc.hasArrays && sortedSyms.size() <= 16) {
            std::ostringstream bvOs;
            for (uint32_t sid : sortedSyms) {
                const SmtSymInfo &si = syms_[sid];
                bvOs << "(declare-const " << si.smtName << " "
                     << (si.sort == SmtSort::Int ? "(_ BitVec 64)" : "Bool") << ")\n";
            }
            for (TermId ax : includedAxioms) {
                bvOs << "(assert ";
                formatTermBv64(ax, bvOs);
                bvOs << ")\n";
            }
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (!assertIncluded[i]) continue;
                bvOs << "(assert ";
                formatTermBv64(pathAsserts[i], bvOs);
                bvOs << ")\n";
            }
            bvOs << "(assert (not ";
            formatTermBv64(goal, bvOs);
            bvOs << "))\n";
            vc.bv64Body = bvOs.str();
        }

        return vc;
    }

private:
    struct SmtNodeKey {
        SmtOp op = SmtOp::IntConst;
        SmtSort sort = SmtSort::Int;
        int64_t intVal = 0;
        bool boolVal = false;
        uint32_t symId = 0;
        TermId a = kInvalidTerm;
        TermId b = kInvalidTerm;
        TermId c = kInvalidTerm;

        bool operator==(const SmtNodeKey &o) const noexcept {
            return op == o.op && sort == o.sort && intVal == o.intVal && boolVal == o.boolVal &&
                   symId == o.symId && a == o.a && b == o.b && c == o.c;
        }
    };

    struct SmtNodeKeyHash {
        size_t operator()(const SmtNodeKey &k) const noexcept {
            uint64_t h = 14695981039346656037ULL;
            auto mix = [&](uint64_t v) noexcept {
                h ^= v;
                h *= 1099511628211ULL;
            };
            mix(static_cast<uint64_t>(k.op));
            mix(static_cast<uint64_t>(k.sort));
            mix(static_cast<uint64_t>(k.intVal));
            mix(static_cast<uint64_t>(k.boolVal ? 1U : 0U));
            mix(static_cast<uint64_t>(k.symId));
            mix(static_cast<uint64_t>(k.a));
            mix(static_cast<uint64_t>(k.b));
            mix(static_cast<uint64_t>(k.c));
            return static_cast<size_t>(h);
        }
    };

    // O(1) structural hash-consing with canonical operand ordering for commutative operations.
    TermId addNode(const SmtNode &raw) {
        SmtNode n = raw;
        switch (n.op) {
        case SmtOp::Add:
        case SmtOp::Mul:
        case SmtOp::BitAnd:
        case SmtOp::BitOr:
        case SmtOp::BitXor:
        case SmtOp::Eq:
        case SmtOp::Ne:
        case SmtOp::And:
        case SmtOp::Or:
            if (n.a > n.b) std::swap(n.a, n.b);
            break;
        default:
            break;
        }
        const SmtNodeKey key{n.op, n.sort, n.intVal, n.boolVal, n.symId, n.a, n.b, n.c};
        auto it = consTable_.find(key);
        if (it != consTable_.end()) {
            return it->second;
        }
        const TermId id = static_cast<TermId>(nodes_.size());
        nodes_.push_back(n);
        consTable_.emplace(key, id);
        return id;
    }

    std::vector<SmtNode> nodes_;
    std::unordered_map<SmtNodeKey, TermId, SmtNodeKeyHash> consTable_;
    std::vector<SmtSymInfo> syms_;
    TermId trueTerm_ = kInvalidTerm;
    TermId falseTerm_ = kInvalidTerm;
    TermId zeroTerm_ = kInvalidTerm;
    TermId oneTerm_ = kInvalidTerm;
};

// ============================================================================
// Layer 3: Verification Condition Engine (Caching, Case-Splitting, Diagnostics)
// ============================================================================

[[nodiscard]] const char *obligationKindLabel(hir::Z3ObligationKind kind) noexcept {
    switch (kind) {
    case hir::Z3ObligationKind::RegionEscape:
        return "region-escape";
    case hir::Z3ObligationKind::ZoneLifetime:
        return "zone-lifetime";
    case hir::Z3ObligationKind::NullDeref:
        return "null-deref";
    case hir::Z3ObligationKind::IndexBounds:
        return "index-bounds";
    case hir::Z3ObligationKind::SliceBounds:
        return "slice-bounds";
    case hir::Z3ObligationKind::PtrOffsetBounds:
        return "ptr-offset-bounds";
    case hir::Z3ObligationKind::RawMemBounds:
        return "raw-mem-bounds";
    case hir::Z3ObligationKind::RawMemOverlap:
        return "raw-mem-overlap";
    case hir::Z3ObligationKind::BorrowDisjoint:
        return "borrow-disjoint";
    case hir::Z3ObligationKind::CallArgDisjoint:
        return "call-arg-disjoint";
    case hir::Z3ObligationKind::MoveOwnership:
        return "move-ownership";
    case hir::Z3ObligationKind::DoubleDrop:
        return "double-drop";
    case hir::Z3ObligationKind::IndexOverflow:
        return "index-overflow";
    case hir::Z3ObligationKind::IndexDivZero:
        return "index-div-zero";
    case hir::Z3ObligationKind::LoopInvariant:
        return "loop-invariant";
    case hir::Z3ObligationKind::CalleePrecondition:
        return "callee-precondition";
    case hir::Z3ObligationKind::Postcondition:
        return "postcondition";
    case hir::Z3ObligationKind::Termination:
        return "termination";
    case hir::Z3ObligationKind::LoopCarriedIndep:
        return "loop-carried-indep";
    }
    return "unknown";
}

[[nodiscard]] const char *diagnosticCodeFor(hir::Z3ObligationKind kind) noexcept {
    switch (kind) {
    case hir::Z3ObligationKind::RegionEscape:
    case hir::Z3ObligationKind::ZoneLifetime:
        return "E4012";
    case hir::Z3ObligationKind::NullDeref:
        return "E4013";
    case hir::Z3ObligationKind::IndexBounds:
    case hir::Z3ObligationKind::SliceBounds:
    case hir::Z3ObligationKind::PtrOffsetBounds:
    case hir::Z3ObligationKind::RawMemBounds:
    case hir::Z3ObligationKind::LoopInvariant:
    case hir::Z3ObligationKind::CalleePrecondition:
    case hir::Z3ObligationKind::Postcondition:
        return "E4014";
    case hir::Z3ObligationKind::RawMemOverlap:
    case hir::Z3ObligationKind::BorrowDisjoint:
    case hir::Z3ObligationKind::CallArgDisjoint:
    case hir::Z3ObligationKind::LoopCarriedIndep:
        return "E4015";
    case hir::Z3ObligationKind::MoveOwnership:
    case hir::Z3ObligationKind::DoubleDrop:
        return "E4016";
    case hir::Z3ObligationKind::IndexOverflow:
    case hir::Z3ObligationKind::IndexDivZero:
        return "E4017";
    case hir::Z3ObligationKind::Termination:
        return "E4018";
    }
    return "E4018";
}

struct VcOutcome {
    hir::Z3ObligationVerdict verdict = hir::Z3ObligationVerdict::Proved;
    std::string counterexample;
    std::string violatedFormula;
    std::string activeAssumptions;
    std::string smtScript;
    double solveMs = 0.0;
    bool wasSplit = false;
};

class VcEngine {
public:
    VcEngine(Z3Session &session, DiagnosticEngine &diags, hir::Z3VerificationReport &report,
             const Z3VerifyOptions &opts) noexcept
        : session_(session), diags_(diags), report_(report), opts_(opts) {}

    void setSilent(bool silent) noexcept { silent_ = silent; }
    [[nodiscard]] bool isSilent() const noexcept { return silent_; }
    [[nodiscard]] const Z3VerifyOptions &options() const noexcept { return opts_; }
    void recordLoopReport(hir::Z3LoopReportRecord rec) {
        if (!silent_) report_.loops.push_back(std::move(rec));
    }

    [[nodiscard]] bool budgetExhausted() const noexcept {
        if (opts_.totalBudgetMs == 0U) return false;
        const auto elapsedMs = std::chrono::duration_cast<std::chrono::milliseconds>(
                                   std::chrono::steady_clock::now() - startTime_)
                                   .count();
        return elapsedMs >= static_cast<int64_t>(opts_.totalBudgetMs);
    }

    // Silent reachability / invariant / drop-elision query (does not emit diagnostics or report).
    [[nodiscard]] bool queryUnsat(const SmtArena &arena, const std::vector<TermId> &pathAsserts,
                                  TermId goal, bool allowNonlinear = true,
                                  bool allowBv = true) {
        bool bConst = false;
        if (arena.isConstBool(goal, bConst) && bConst) return true;
        for (TermId a : pathAsserts) {
            if (arena.isConstBool(a, bConst) && !bConst) return true;
        }
        const SmtArena::SlicedVc vc = arena.sliceForGoal(pathAsserts, goal);
        if (vc.triviallyProved) return true;
        const std::string key = Sha256::hashString(
            std::string(allowNonlinear ? "1" : "0") + (allowBv ? "1:" : "0:") + vc.smtLogic +
            "\n" + vc.smtBody);
        if (provedCache_.count(key) != 0) return true;
        if (failedQueryCache_.count(key) != 0) return false;
        if (budgetExhausted()) return false;

        // Sound CEGAR Linear Abstraction: try QF_LIA / QF_ALIA over-approximation first!
        const uint32_t qTimeout =
            opts_.deepMode ? std::min<uint32_t>(opts_.vcTimeoutMs, 2500U)
                           : std::min<uint32_t>(opts_.vcTimeoutMs, 250U);
        const uint32_t qRlimit =
            opts_.deepMode ? std::min<uint32_t>(opts_.vcRlimit, 1000000U)
                           : std::min<uint32_t>(opts_.vcRlimit, 100000U);
        if (vc.nonlinear && !vc.linearAbstractBody.empty()) {
            const Z3QueryResult linRes = session_.check(
                vc.linearAbstractBody, {}, vc.linearAbstractLogic, qTimeout, qRlimit,
                Z3TacticMode::Default);
            if (linRes.answer == SmtAnswer::Unsat) {
                provedCache_.insert(key);
                return true;
            }
            if (!allowNonlinear ||
                (!opts_.deepMode && (vc.hasArrays || !arena.termContainsNonlinear(goal))) ||
                budgetExhausted()) {
                failedQueryCache_.insert(key);
                return false;
            }
        }

        // Speculative NIA probes (Houdini / lemma discovery) use a tight rlimit/timeout so
        // false candidate invariants cannot spin Z3's nonlinear solver for 500ms each.
        const uint32_t niaTimeout =
            vc.nonlinear ? (opts_.deepMode ? std::min<uint32_t>(qTimeout, 400U)
                                           : std::min<uint32_t>(qTimeout, 50U))
                         : qTimeout;
        const uint32_t niaRlimit =
            vc.nonlinear ? (opts_.deepMode ? std::min<uint32_t>(qRlimit, 200000U)
                                           : std::min<uint32_t>(qRlimit, 25000U))
                         : qRlimit;
        const Z3QueryResult res = session_.check(vc.smtBody, {}, vc.smtLogic, niaTimeout, niaRlimit,
                                                 Z3TacticMode::Default);
        if (res.answer == SmtAnswer::Unsat) {
            provedCache_.insert(key);
            return true;
        }
        if (allowBv && vc.hasBitwise && !vc.bv64Body.empty() && !budgetExhausted()) {
            const Z3QueryResult bvRes =
                session_.check(vc.bv64Body, {}, "QF_BV", qTimeout, qRlimit, Z3TacticMode::Default);
            if (bvRes.answer == SmtAnswer::Unsat) {
                provedCache_.insert(key);
                return true;
            }
        }
        if (opts_.deepMode && res.answer == SmtAnswer::Unknown && !budgetExhausted()) {
            const Z3QueryResult deepRes = session_.check(
                vc.smtBody, {}, vc.smtLogic, qTimeout, qRlimit, Z3TacticMode::DeepPortfolio);
            if (deepRes.answer == SmtAnswer::Unsat) {
                provedCache_.insert(key);
                return true;
            }
        }
        failedQueryCache_.insert(key);
        return false;
    }

    // Prove an atomic memory safety obligation; emits exact E4012..E4018 on failure unless silent.
    bool prove(const SmtArena &arena, const std::vector<TermId> &pathAsserts, TermId goal,
               const std::string &fnName, hir::Z3ObligationKind kind,
               const std::string &description, const std::string &helpHint, Span span) {
        if (silent_) return true;

        VcOutcome outcome;
        bool bConst = false;
        bool unreachablePath = false;
        for (TermId a : pathAsserts) {
            if (arena.isConstBool(a, bConst) && !bConst) {
                unreachablePath = true;
                break;
            }
        }
        if (unreachablePath || (arena.isConstBool(goal, bConst) && bConst)) {
            outcome.verdict = hir::Z3ObligationVerdict::Proved;
            if (opts_.recordSmtTranscript) {
                outcome.smtScript =
                    unreachablePath ? "; trivially proved (unreachable path)\n"
                                    : "; trivially proved (constant true)\n";
            }
        } else {
            const bool allowBv = (kind != hir::Z3ObligationKind::IndexOverflow);
            outcome = solveRecursive(arena, pathAsserts, goal, 0, allowBv);
        }

        report_.totalVcs += 1;
        report_.totalSolveMs += outcome.solveMs;
        if (outcome.wasSplit) report_.splitVcs += 1;
        switch (outcome.verdict) {
        case hir::Z3ObligationVerdict::Proved:
            report_.provedVcs += 1;
            break;
        case hir::Z3ObligationVerdict::CachedProved:
            report_.provedVcs += 1;
            report_.cachedVcs += 1;
            break;
        case hir::Z3ObligationVerdict::Disproved:
            report_.disprovedVcs += 1;
            break;
        case hir::Z3ObligationVerdict::Unknown:
            report_.unknownVcs += 1;
            break;
        }
        if (opts_.verbose) {
            ++fnVcCounter_;
            if (outcome.solveMs >= 250.0 || (fnVcCounter_ % 50U) == 0U ||
                outcome.verdict == hir::Z3ObligationVerdict::Disproved ||
                outcome.verdict == hir::Z3ObligationVerdict::Unknown) {
                std::ostream &vos = opts_.verboseStream ? *opts_.verboseStream : std::cerr;
                const char *vLabel = "proved";
                if (outcome.verdict == hir::Z3ObligationVerdict::CachedProved) vLabel = "cached";
                else if (outcome.verdict == hir::Z3ObligationVerdict::Disproved) vLabel = "DISPROVED";
                else if (outcome.verdict == hir::Z3ObligationVerdict::Unknown) vLabel = "UNKNOWN";
                vos << "[z3]   vc #" << fnVcCounter_ << " in " << fnName << " ["
                    << obligationKindLabel(kind) << "]: " << vLabel << " ("
                    << std::fixed << std::setprecision(1) << outcome.solveMs << " ms)\n"
                    << std::flush;
            }
        }

        hir::Z3ObligationRecord rec;
        rec.fnName = fnName;
        rec.kind = kind;
        rec.description = description;
        rec.span = span;
        rec.verdict = outcome.verdict;
        rec.counterexample = outcome.counterexample;
        if (opts_.recordSmtTranscript) {
            rec.smtScript = outcome.smtScript;
        }
        rec.solveMs = outcome.solveMs;
        rec.wasSplit = outcome.wasSplit;
        report_.obligations.push_back(std::move(rec));

        auto prettifyText = [](std::string s) {
            static constexpr std::pair<const char *, const char *> kReplacements[] = {
                {"_for_cur", "loop_index"},
                {"_for_end", "loop_limit"},
                {"_try_ok", "try_value"},
                {"_try_err", "try_error"},
                {"_coal_ok", "coalesce_value"},
                {"_coal_err", "coalesce_error"},
                {"_or_ok", "or_value"},
                {"_or_err", "or_error"},
            };
            for (const auto &[from, to] : kReplacements) {
                const size_t fromLen = std::strlen(from);
                const size_t toLen = std::strlen(to);
                for (size_t pos = 0; (pos = s.find(from, pos)) != std::string::npos;) {
                    s.replace(pos, fromLen, to);
                    pos += toLen;
                }
            }
            return s;
        };

        if (outcome.verdict == hir::Z3ObligationVerdict::Disproved) {
            const std::string cleanFormula = prettifyText(outcome.violatedFormula);
            const std::string cleanCex = prettifyText(outcome.counterexample);
            const std::string cleanAssump = prettifyText(outcome.activeAssumptions);

            std::string msg = "Z3 formal memory verifier disproved " +
                              std::string(obligationKindLabel(kind)) + ": " + description;
            std::vector<DiagnosticNote> notes;
            if (!cleanFormula.empty()) {
                notes.push_back(DiagnosticNote{"violated condition: " + cleanFormula, span});
            }
            if (!cleanCex.empty()) {
                notes.push_back(DiagnosticNote{"counterexample: " + cleanCex, span});
            }
            if (!cleanAssump.empty()) {
                notes.push_back(DiagnosticNote{"active assumptions: " + cleanAssump, span});
            }
            std::vector<std::string> helps;
            if (!helpHint.empty()) helps.push_back(helpHint);
            // Obligation-specific actionable counterexample guidance.
            switch (kind) {
            case hir::Z3ObligationKind::IndexBounds:
            case hir::Z3ObligationKind::SliceBounds:
            case hir::Z3ObligationKind::PtrOffsetBounds:
            case hir::Z3ObligationKind::RawMemBounds:
                if (cleanFormula.find("0 <=") != std::string::npos &&
                    cleanCex.find("= -") != std::string::npos) {
                    helps.push_back(
                        "counterexample exhibits a negative index/offset; guard with 'if idx >= 0' "
                        "or constrain the parameter with '@requires(idx >= 0)'");
                } else if (cleanFormula.find(" < ") != std::string::npos) {
                    helps.push_back(
                        "check for off-by-one boundary ('<= len' instead of '< len') or establish "
                        "the upper bound with '@bounds(ptr, len)' / '@requires(idx < len)'");
                }
                break;
            case hir::Z3ObligationKind::NullDeref:
                helps.push_back(
                    "pointer may be null on this path; guard with 'if ptr != null { ... }' or "
                    "add '@nonnull(ptr)' if callers guarantee a non-null pointer");
                break;
            case hir::Z3ObligationKind::RegionEscape:
            case hir::Z3ObligationKind::ZoneLifetime:
                helps.push_back(
                    "a pointer referencing a stack local or lexical zone cannot escape its owner; "
                    "return by value or allocate in an outer zone");
                break;
            case hir::Z3ObligationKind::RawMemOverlap:
            case hir::Z3ObligationKind::BorrowDisjoint:
            case hir::Z3ObligationKind::CallArgDisjoint:
                helps.push_back(
                    "memory regions may alias; use 'mem_move' for overlapping copies or add "
                    "'@disjoint(p1, n1, p2, n2)' if callers guarantee non-overlapping buffers");
                break;
            case hir::Z3ObligationKind::MoveOwnership:
            case hir::Z3ObligationKind::DoubleDrop:
                helps.push_back(
                    "value may already be moved or dropped on this path; borrow with '&' instead "
                    "of moving or restructure ownership along each branch");
                break;
            case hir::Z3ObligationKind::IndexDivZero:
                helps.push_back(
                    "divisor may be zero on this path; guard with 'if denom != 0 { ... }' or "
                    "constrain with '@requires(denom != 0)'");
                break;
            case hir::Z3ObligationKind::IndexOverflow:
                helps.push_back(
                    "signed arithmetic may overflow 64-bit bounds; bound operands with "
                    "'@requires(...)' or check ranges before the operation");
                break;
            case hir::Z3ObligationKind::CalleePrecondition:
                helps.push_back(
                    "establish the callee's '@requires' precondition before the call or propagate "
                    "the constraint to this function's own '@requires' contract");
                break;
            case hir::Z3ObligationKind::Postcondition:
                helps.push_back(
                    "returned value can violate '@ensures'; strengthen input '@requires' or "
                    "fix the return computation on the counterexample path");
                break;
            case hir::Z3ObligationKind::LoopInvariant:
                helps.push_back(
                    "loop '@invariant(...)' fails on entry or is not preserved across iterations; "
                    "verify both base case and inductive step");
                break;
            case hir::Z3ObligationKind::Termination:
                helps.push_back(
                    "loop may not terminate; provide a strictly decreasing non-negative measure "
                    "with '@decreases(expr)' and ensure every back-edge reduces it");
                break;
            case hir::Z3ObligationKind::LoopCarriedIndep:
                helps.push_back(
                    "iterations may access the same element; remove '@parallel' or establish "
                    "injective/disjoint indexing");
                break;
            }
            diags_.error(diagnosticCodeFor(kind), std::move(msg), span, std::move(notes),
                         std::move(helps));
            return false;
        }
        if (outcome.verdict == hir::Z3ObligationVerdict::Unknown) {
            if (!opts_.deepMode && opts_.autoFallbackOnUnknown) {
                if (firstUnknownDesc_.empty()) {
                    firstUnknownDesc_ = description;
                    firstUnknownSpan_ = span;
                }
                return true;
            }
            if (opts_.strictMode) {
                const std::string cleanFormula = prettifyText(outcome.violatedFormula);
                const std::string cleanAssump = prettifyText(outcome.activeAssumptions);
                std::string msg = "Z3 formal memory verifier could not prove " +
                                  std::string(obligationKindLabel(kind)) +
                                  " within resource limit: " + description;
                std::vector<DiagnosticNote> notes;
                if (!cleanFormula.empty()) {
                    notes.push_back(DiagnosticNote{"unproved condition: " + cleanFormula, span});
                }
                if (!cleanAssump.empty()) {
                    notes.push_back(DiagnosticNote{"active assumptions: " + cleanAssump, span});
                }
                std::vector<std::string> helps;
                if (kind == hir::Z3ObligationKind::Termination) {
                    helps.push_back(
                        "add an explicit '@decreases(expr)' ranking measure that stays >= 0 and "
                        "strictly decreases each iteration");
                } else if (kind == hir::Z3ObligationKind::LoopInvariant ||
                           kind == hir::Z3ObligationKind::IndexBounds ||
                           kind == hir::Z3ObligationKind::SliceBounds ||
                           kind == hir::Z3ObligationKind::PtrOffsetBounds) {
                    helps.push_back(
                        "add loop '@invariant(...)' or preconditions ('@bounds(p, n)', "
                        "'@requires(...)') to make the bound inductive");
                } else if (kind == hir::Z3ObligationKind::NullDeref) {
                    helps.push_back(
                        "add '@nonnull(p)' on pointer parameters or an explicit 'if p != null' check");
                } else if (kind == hir::Z3ObligationKind::RawMemOverlap ||
                           kind == hir::Z3ObligationKind::BorrowDisjoint ||
                           kind == hir::Z3ObligationKind::CallArgDisjoint) {
                    helps.push_back(
                        "add '@disjoint(p1, n1, p2, n2)' to state non-overlapping pointer ranges");
                }
                if (opts_.deepMode) {
                    helps.push_back(
                        "Z3 is contract-guided; simplify non-linear index arithmetic or isolate "
                        "the target function with '--z3-only=<name>'");
                } else {
                    helps.push_back(
                        "rerun with '--z3-deep' for higher solver budget, or isolate this function "
                        "with '--z3-only=<name>'");
                }
                diags_.error("E4018", std::move(msg), span, std::move(notes), std::move(helps));
                return false;
            }
        }
        return true;
    }

private:
    VcOutcome solveRecursive(const SmtArena &arena, const std::vector<TermId> &pathAsserts,
                             TermId goal, uint32_t splitDepth, bool allowBvFallback) {
        const uint32_t maxSplit = opts_.deepMode ? 6U : 3U;
        // Decompose conjunctive goals `And(g1, g2)` into atomic sub-goals so each sub-obligation
        // stays small, fast, and produces a sharp counterexample if one conjunct fails.
        if (splitDepth < maxSplit && arena.node(goal).op == SmtOp::And) {
            const SmtNode gn = arena.node(goal);
            VcOutcome lhs = solveRecursive(arena, pathAsserts, gn.a, splitDepth + 1, allowBvFallback);
            if (lhs.verdict == hir::Z3ObligationVerdict::Disproved ||
                lhs.verdict == hir::Z3ObligationVerdict::Unknown) {
                lhs.wasSplit = true;
                return lhs;
            }
            VcOutcome rhs = solveRecursive(arena, pathAsserts, gn.b, splitDepth + 1, allowBvFallback);
            rhs.solveMs += lhs.solveMs;
            rhs.wasSplit = true;
            if (opts_.recordSmtTranscript && !lhs.smtScript.empty()) {
                rhs.smtScript = lhs.smtScript + "\n; --- conjunctive split ---\n" + rhs.smtScript;
            }
            return rhs;
        }

        const SmtArena::SlicedVc vc = arena.sliceForGoal(pathAsserts, goal);
        if (vc.triviallyProved) {
            VcOutcome triv;
            triv.verdict = hir::Z3ObligationVerdict::Proved;
            if (opts_.recordSmtTranscript) triv.smtScript = "; trivially proved (direct entailment)\n";
            return triv;
        }
        const std::string key = Sha256::hashString(vc.smtLogic + "\n" + vc.smtBody);
        if (provedCache_.count(key) != 0) {
            VcOutcome cached;
            cached.verdict = hir::Z3ObligationVerdict::CachedProved;
            if (opts_.recordSmtTranscript) cached.smtScript = vc.smtBody;
            return cached;
        }
        if (budgetExhausted()) {
            VcOutcome oob;
            oob.verdict = hir::Z3ObligationVerdict::Unknown;
            oob.violatedFormula = vc.humanGoal;
            oob.activeAssumptions = vc.humanAssumptions;
            if (opts_.recordSmtTranscript) oob.smtScript = "; skipped (total Z3 budget reached)\n";
            return oob;
        }

        // Sound CEGAR Linear Abstraction: attempt fast QF_LIA / QF_ALIA proof before QF_NIA.
        if (vc.nonlinear && !vc.linearAbstractBody.empty()) {
            const Z3QueryResult linRes = session_.check(
                vc.linearAbstractBody, {}, vc.linearAbstractLogic, opts_.vcTimeoutMs,
                opts_.vcRlimit, Z3TacticMode::Default);
            if (linRes.answer == SmtAnswer::Unsat) {
                provedCache_.insert(key);
                VcOutcome linOut;
                linOut.verdict = hir::Z3ObligationVerdict::Proved;
                linOut.solveMs = linRes.elapsedMs;
                if (opts_.recordSmtTranscript) linOut.smtScript = vc.linearAbstractBody;
                return linOut;
            }
        }

        Z3QueryResult res = session_.check(vc.smtBody, vc.watchVars, vc.smtLogic,
                                           opts_.vcTimeoutMs, opts_.vcRlimit,
                                           Z3TacticMode::Default, vc.extraModelSyms);
        bool usedExactBv = false;
        // If bitwise linear abstraction yielded Sat/Unknown on a non-overflow obligation, refine
        // with exact 64-bit QF_BV micro-solver!
        if (allowBvFallback && vc.hasBitwise && !vc.bv64Body.empty() &&
            res.answer != SmtAnswer::Unsat) {
            const uint32_t bvTimeout =
                opts_.deepMode ? std::min<uint32_t>(opts_.vcTimeoutMs, 4000U)
                               : std::min<uint32_t>(opts_.vcTimeoutMs, 600U);
            const uint32_t bvRlimit =
                opts_.deepMode ? std::min<uint32_t>(opts_.vcRlimit, 2000000U)
                               : std::min<uint32_t>(opts_.vcRlimit, 250000U);
            Z3QueryResult bvRes = session_.check(vc.bv64Body, vc.watchVars, "QF_BV", bvTimeout,
                                                 bvRlimit, Z3TacticMode::Default);
            if (opts_.deepMode && bvRes.answer == SmtAnswer::Unknown && !budgetExhausted()) {
                Z3QueryResult bbRes = session_.check(vc.bv64Body, vc.watchVars, "QF_BV", bvTimeout,
                                                     bvRlimit, Z3TacticMode::DeepBitBlast);
                bbRes.elapsedMs += bvRes.elapsedMs;
                if (bbRes.answer == SmtAnswer::Unsat || bbRes.answer == SmtAnswer::Sat) {
                    bvRes = std::move(bbRes);
                }
            }
            bvRes.elapsedMs += res.elapsedMs;
            if (bvRes.answer == SmtAnswer::Unsat || bvRes.answer == SmtAnswer::Sat) {
                res = std::move(bvRes);
                usedExactBv = true;
            }
        }
        // Reject spurious models produced by linear bitwise over-approximation when exact QF_BV
        // could not run (e.g. mixed arrays + bitwise ops), preventing false counterexamples.
        if (vc.hasBitwise && !usedExactBv && res.answer == SmtAnswer::Sat &&
            arena.isBitwiseModelSpurious(vc, res.modelInts)) {
            res.answer = SmtAnswer::Unknown;
            res.counterexample.clear();
        }
        // If solver returns Unknown, escalate to Z3 tactics (and deep portfolio under `--z3-deep`).
        if (res.answer == SmtAnswer::Unknown && !budgetExhausted()) {
            Z3QueryResult tacRes =
                session_.check(vc.smtBody, vc.watchVars, vc.smtLogic, opts_.vcTimeoutMs,
                               opts_.vcRlimit,
                               opts_.deepMode ? Z3TacticMode::DeepPortfolio
                                              : Z3TacticMode::SimplifyEqs,
                               vc.extraModelSyms);
            tacRes.elapsedMs += res.elapsedMs;
            if (vc.hasBitwise && !usedExactBv && tacRes.answer == SmtAnswer::Sat &&
                arena.isBitwiseModelSpurious(vc, tacRes.modelInts)) {
                tacRes.answer = SmtAnswer::Unknown;
                tacRes.counterexample.clear();
            }
            res = std::move(tacRes);
        }
        VcOutcome out;
        out.solveMs = res.elapsedMs;
        out.violatedFormula = vc.humanGoal;
        out.activeAssumptions = vc.humanAssumptions;
        if (opts_.recordSmtTranscript) out.smtScript = vc.smtBody;

        if (res.answer == SmtAnswer::Unsat) {
            provedCache_.insert(key);
            out.verdict = hir::Z3ObligationVerdict::Proved;
            return out;
        }
        if (res.answer == SmtAnswer::Sat) {
            out.verdict = hir::Z3ObligationVerdict::Disproved;
            out.counterexample = res.counterexample;
            if (out.counterexample.empty()) {
                out.counterexample = "violated for all inputs (unsatisfiable condition)";
            }
            return out;
        }

        // Disjunctive case-splitting on `Or(a, b)` in active path assertions when solver reports
        // Unknown (typically nonlinear disjunctions). Bounded to `maxSplit` (3 standard, 6 deep).
        if (splitDepth < maxSplit && !budgetExhausted()) {
            for (size_t i = 0; i < pathAsserts.size(); ++i) {
                if (arena.node(pathAsserts[i]).op == SmtOp::Or) {
                    const SmtNode on = arena.node(pathAsserts[i]);
                    std::vector<TermId> leftAsserts = pathAsserts;
                    leftAsserts[i] = on.a;
                    VcOutcome leftRes =
                        solveRecursive(arena, leftAsserts, goal, splitDepth + 1, allowBvFallback);
                    if (leftRes.verdict == hir::Z3ObligationVerdict::Disproved ||
                        leftRes.verdict == hir::Z3ObligationVerdict::Unknown) {
                        leftRes.solveMs += out.solveMs;
                        leftRes.wasSplit = true;
                        return leftRes;
                    }
                    std::vector<TermId> rightAsserts = pathAsserts;
                    rightAsserts[i] = on.b;
                    VcOutcome rightRes =
                        solveRecursive(arena, rightAsserts, goal, splitDepth + 1, allowBvFallback);
                    rightRes.solveMs += out.solveMs + leftRes.solveMs;
                    rightRes.wasSplit = true;
                    return rightRes;
                }
            }
        }

        out.verdict = hir::Z3ObligationVerdict::Unknown;
        return out;
    }

    Z3Session &session_;
    DiagnosticEngine &diags_;
    hir::Z3VerificationReport &report_;
    const Z3VerifyOptions &opts_;
    std::chrono::steady_clock::time_point startTime_ = std::chrono::steady_clock::now();
    std::unordered_set<std::string> provedCache_;
    std::unordered_set<std::string> failedQueryCache_;
    uint64_t fnVcCounter_ = 0;
    std::string firstUnknownDesc_;
    Span firstUnknownSpan_{};
    bool silent_ = false;
public:
    void resetFnVcCounter() noexcept {
        fnVcCounter_ = 0;
        firstUnknownDesc_.clear();
        firstUnknownSpan_ = Span{};
    }
    [[nodiscard]] const std::string &firstUnknownDesc() const noexcept { return firstUnknownDesc_; }
    [[nodiscard]] Span firstUnknownSpan() const noexcept { return firstUnknownSpan_; }
};

// ============================================================================
// Layer 4: Symbolic Memory Domain, Interprocedural Contracts & HIR Verifier
// ============================================================================

struct PtrInfo {
    bool valid = false;
    TermId obj = kInvalidTerm;
    TermId region = kInvalidTerm;  // 0 = global/heap/caller, 1 = stack frame, >= 2 = zone depth
    TermId nonNull = kInvalidTerm; // Bool term
    TermId live = kInvalidTerm;    // Bool term
    TermId offset = kInvalidTerm;  // Element offset from base (>= 0)
    TermId cap = kInvalidTerm;     // Element capacity (>= 0)
    TermId len = kInvalidTerm;     // Slice / array / str length (>= 0)
    TermId shapeRank = kInvalidTerm; // Acyclic recursive shape depth (>= 0; 0 iff null)
    bool isAcyclicRec = false;     // Proved acyclic recursive node chain (next.rank < cur.rank)
    bool isMutable = false;
    bool isSlice = false;
    bool isArray = false;
    bool fromParam = false;
    uint32_t paramIdx = 0;
    int64_t fieldPathHash = 0;
    bool inUnion = false;
    hir::LocalId rootLocal = hir::kInvalidLocalId;
    hir::ZoneId zoneId = hir::kInvalidZoneId;
};

struct SymVal {
    TypeId type = TypeRegistry::kError;
    TermId intVal = kInvalidTerm;
    TermId boolVal = kInvalidTerm;
    TermId choiceTag = kInvalidTerm; // Exact algebraic `choice` variant discriminant
    PtrInfo ptr;
    std::unordered_map<uint32_t, std::shared_ptr<SymVal>> fields;
    std::optional<uint32_t> activeUnionField;
};

// Portable symbolic template for interprocedural return expressions & slice lengths.
enum class TplOp : uint8_t {
    IntConst = 0,
    BoolConst,
    ParamVal,
    ParamSliceLen,
    Neg,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    BitShl,
    BitAShr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Not,
    And,
    Or,
    Implies,
    Ite,
};

struct TplNode {
    TplOp op = TplOp::IntConst;
    int64_t imm = 0;
    bool bImm = false;
    uint32_t paramIdx = 0;
    uint32_t a = kInvalidTerm;
    uint32_t b = kInvalidTerm;
    uint32_t c = kInvalidTerm;
};

struct ExprTemplate {
    std::vector<TplNode> nodes;
    uint32_t root = kInvalidTerm;
    bool valid = false;

    [[nodiscard]] TermId instantiate(SmtArena &arena, const std::vector<SymVal> &args) const {
        if (!valid || root >= nodes.size()) return kInvalidTerm;
        std::vector<TermId> memo(nodes.size(), kInvalidTerm);
        return instNode(root, arena, args, memo);
    }

private:
    TermId instNode(uint32_t idx, SmtArena &arena, const std::vector<SymVal> &args,
                    std::vector<TermId> &memo) const {
        if (idx >= nodes.size()) return kInvalidTerm;
        if (memo[idx] != kInvalidTerm) return memo[idx];
        const TplNode &n = nodes[idx];
        TermId res = kInvalidTerm;
        switch (n.op) {
        case TplOp::IntConst:
            res = arena.mkInt(n.imm);
            break;
        case TplOp::BoolConst:
            res = arena.mkBool(n.bImm);
            break;
        case TplOp::ParamVal:
            if (n.paramIdx < args.size()) {
                res = (args[n.paramIdx].intVal != kInvalidTerm) ? args[n.paramIdx].intVal
                                                                : args[n.paramIdx].boolVal;
            }
            break;
        case TplOp::ParamSliceLen:
            if (n.paramIdx < args.size() && args[n.paramIdx].ptr.valid) {
                res = args[n.paramIdx].ptr.len;
            }
            break;
        case TplOp::Neg: {
            TermId a = instNode(n.a, arena, args, memo);
            if (a != kInvalidTerm) res = arena.mkNeg(a);
            break;
        }
        case TplOp::Add: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkAdd(a, b);
            break;
        }
        case TplOp::Sub: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkSub(a, b);
            break;
        }
        case TplOp::Mul: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkMul(a, b);
            break;
        }
        case TplOp::Div: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkDiv(a, b);
            break;
        }
        case TplOp::Mod: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkMod(a, b);
            break;
        }
        case TplOp::BitAnd: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkBitAnd(a, b);
            break;
        }
        case TplOp::BitOr: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkBitOr(a, b);
            break;
        }
        case TplOp::BitXor: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkBitXor(a, b);
            break;
        }
        case TplOp::BitShl: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkBitShl(a, b);
            break;
        }
        case TplOp::BitAShr: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkBitAShr(a, b);
            break;
        }
        case TplOp::Eq: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkEq(a, b);
            break;
        }
        case TplOp::Ne: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkNe(a, b);
            break;
        }
        case TplOp::Lt: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkLt(a, b);
            break;
        }
        case TplOp::Le: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkLe(a, b);
            break;
        }
        case TplOp::Gt: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkGt(a, b);
            break;
        }
        case TplOp::Ge: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkGe(a, b);
            break;
        }
        case TplOp::Not: {
            TermId a = instNode(n.a, arena, args, memo);
            if (a != kInvalidTerm) res = arena.mkNot(a);
            break;
        }
        case TplOp::And: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkAnd(a, b);
            break;
        }
        case TplOp::Or: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkOr(a, b);
            break;
        }
        case TplOp::Implies: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm) res = arena.mkImplies(a, b);
            break;
        }
        case TplOp::Ite: {
            TermId a = instNode(n.a, arena, args, memo);
            TermId b = instNode(n.b, arena, args, memo);
            TermId c = instNode(n.c, arena, args, memo);
            if (a != kInvalidTerm && b != kInvalidTerm && c != kInvalidTerm) {
                res = arena.mkIte(a, b, c);
            }
            break;
        }
        }
        memo[idx] = res;
        return res;
    }
};

struct FnContract {
    bool isKitAxiomatic = false;
    bool verified = false;
    bool retNonNull = false;
    std::optional<uint32_t> retFromParam; // If return ptr/slice is derived from param k
    ExprTemplate retIntTemplate;          // Exact return Int/Bool DAG formula in terms of params
    ExprTemplate retSliceLenTemplate;     // Exact return slice length DAG formula in terms of params
    bool retIntNonNeg = false;
    std::optional<uint32_t> retLtSliceParam;  // Proved `ret < param[k].len`
    std::optional<uint32_t> retOptIndexParam; // Proved `ret == -1 || (0 <= ret < param[k].len)`
};

struct CallSiteFacts {
    uint32_t callCount = 0;
    std::vector<bool> paramAlwaysNonNull;
    std::vector<bool> paramAlwaysNonNeg;
    std::vector<std::optional<int64_t>> paramConstInt;
    std::vector<std::optional<uint32_t>> paramAlwaysLtSliceLen; // param[i] < param[j].len
    bool allPointerArgsDisjoint = true;
};

struct ArrayElemRange {
    bool allNonNeg = false;       // Every element proved >= 0
    std::vector<TermId> upperLts; // Every element proved < B for each B in upperLts
};

struct SymState;

struct ForallAssumption {
    const hir::Function *ownerFn = nullptr;
    const hir::ForallExpr *expr = nullptr;
    std::shared_ptr<SymState> snapshot; // Snapshot at assumption point (forallAssumptions cleared)
    std::shared_ptr<SymState> oldSnapshot; // Optional pre-state for `old(...)` inside `@ensures`
};

struct SymState {
    std::vector<SymVal> locals;
    std::vector<TermId> dropLive; // Bool term per local (valid iff needsDrop)
    std::vector<int32_t> localDeclDepth;
    std::vector<TermId> pathAsserts;
    std::unordered_map<hir::ZoneId, TermId> zoneLive;
    std::unordered_map<TermId, TermId> arrayMem;        // Alias-aware Theory of Arrays: objTerm -> (Array Int Int)
    std::unordered_map<TermId, TermId> ptrArrayNonNull; // Pointer-element non-null array (0/1)
    std::unordered_map<TermId, TermId> ptrArrayLive;    // Pointer-element liveness array (0/1)
    std::unordered_map<TermId, ArrayElemRange> arrElemRange; // Quantified element range summary per array object
    std::unordered_map<TermId, std::unordered_map<uint32_t, SymVal>> heapNodeFields; // Recursive heap/zone node fields
    std::vector<ForallAssumption> forallAssumptions; // Bounded `forall(...)` lemmas for E-matching instantiation
    std::unordered_set<uint64_t> instantiatedForallKeys; // Deduplication: (assumptionIdx << 32) | termId
    std::unordered_set<TermId> escapedObjs; // Concrete heap/stack objIds that escaped to an extern C call
    int32_t curZoneDepth = 1; // 1 = stack frame, >= 2 = nested zones
    bool terminated = false;
};

// Extract an ExprTemplate DAG from an SmtArena term if all its leaves are param symbols / constants.
[[nodiscard]] ExprTemplate extractTemplate(const SmtArena &arena, TermId term,
                                           const std::unordered_map<uint32_t, uint32_t> &symToParam,
                                           const std::unordered_map<uint32_t, uint32_t> &symToSliceLenParam) {
    ExprTemplate tpl;
    if (term == kInvalidTerm) return tpl;
    std::unordered_map<TermId, uint32_t> memo;
    constexpr size_t kMaxTplNodes = 4096;

    auto rec = [&](auto &self, TermId t) -> uint32_t {
        if (t == kInvalidTerm || tpl.nodes.size() >= kMaxTplNodes) return kInvalidTerm;
        auto it = memo.find(t);
        if (it != memo.end()) return it->second;
        const SmtNode n = arena.node(t);
        TplNode out;
        switch (n.op) {
        case SmtOp::IntConst:
            out.op = TplOp::IntConst;
            out.imm = n.intVal;
            break;
        case SmtOp::BoolConst:
            out.op = TplOp::BoolConst;
            out.bImm = n.boolVal;
            break;
        case SmtOp::Sym: {
            auto ip = symToParam.find(n.symId);
            if (ip != symToParam.end()) {
                out.op = TplOp::ParamVal;
                out.paramIdx = ip->second;
            } else {
                auto il = symToSliceLenParam.find(n.symId);
                if (il != symToSliceLenParam.end()) {
                    out.op = TplOp::ParamSliceLen;
                    out.paramIdx = il->second;
                } else {
                    return kInvalidTerm;
                }
            }
            break;
        }
        case SmtOp::Neg:
            out.op = TplOp::Neg;
            out.a = self(self, n.a);
            if (out.a == kInvalidTerm) return kInvalidTerm;
            break;
        case SmtOp::Not:
            out.op = TplOp::Not;
            out.a = self(self, n.a);
            if (out.a == kInvalidTerm) return kInvalidTerm;
            break;
        case SmtOp::Add:
        case SmtOp::Sub:
        case SmtOp::Mul:
        case SmtOp::Div:
        case SmtOp::Mod:
        case SmtOp::BitAnd:
        case SmtOp::BitOr:
        case SmtOp::BitXor:
        case SmtOp::BitShl:
        case SmtOp::BitAShr:
        case SmtOp::Eq:
        case SmtOp::Ne:
        case SmtOp::Lt:
        case SmtOp::Le:
        case SmtOp::Gt:
        case SmtOp::Ge:
        case SmtOp::And:
        case SmtOp::Or:
        case SmtOp::Implies: {
            switch (n.op) {
            case SmtOp::Add: out.op = TplOp::Add; break;
            case SmtOp::Sub: out.op = TplOp::Sub; break;
            case SmtOp::Mul: out.op = TplOp::Mul; break;
            case SmtOp::Div: out.op = TplOp::Div; break;
            case SmtOp::Mod: out.op = TplOp::Mod; break;
            case SmtOp::BitAnd: out.op = TplOp::BitAnd; break;
            case SmtOp::BitOr: out.op = TplOp::BitOr; break;
            case SmtOp::BitXor: out.op = TplOp::BitXor; break;
            case SmtOp::BitShl: out.op = TplOp::BitShl; break;
            case SmtOp::BitAShr: out.op = TplOp::BitAShr; break;
            case SmtOp::Eq: out.op = TplOp::Eq; break;
            case SmtOp::Ne: out.op = TplOp::Ne; break;
            case SmtOp::Lt: out.op = TplOp::Lt; break;
            case SmtOp::Le: out.op = TplOp::Le; break;
            case SmtOp::Gt: out.op = TplOp::Gt; break;
            case SmtOp::Ge: out.op = TplOp::Ge; break;
            case SmtOp::And: out.op = TplOp::And; break;
            case SmtOp::Or: out.op = TplOp::Or; break;
            case SmtOp::Implies: out.op = TplOp::Implies; break;
            default: return kInvalidTerm;
            }
            out.a = self(self, n.a);
            out.b = self(self, n.b);
            if (out.a == kInvalidTerm || out.b == kInvalidTerm) return kInvalidTerm;
            break;
        }
        case SmtOp::Ite:
            out.op = TplOp::Ite;
            out.a = self(self, n.a);
            out.b = self(self, n.b);
            out.c = self(self, n.c);
            if (out.a == kInvalidTerm || out.b == kInvalidTerm || out.c == kInvalidTerm) {
                return kInvalidTerm;
            }
            break;
        case SmtOp::ArraySelect:
        case SmtOp::ArrayStore:
        case SmtOp::ConstArray:
            return kInvalidTerm;
        }
        const uint32_t id = static_cast<uint32_t>(tpl.nodes.size());
        tpl.nodes.push_back(out);
        memo[t] = id;
        return id;
    };

    const uint32_t r = rec(rec, term);
    if (r != kInvalidTerm) {
        tpl.root = r;
        tpl.valid = true;
    }
    return tpl;
}

void collectModifiedLocals(const hir::Expr *expr, std::unordered_set<hir::LocalId> &modified,
                           bool &hasBreak) {
    if (!expr) return;
    std::visit(
        [&](const auto &node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                if (node.target) {
                    const hir::Expr *cur = node.target.get();
                    while (cur) {
                        if (auto *lr = std::get_if<hir::LocalRef>(&cur->node)) {
                            modified.insert(lr->local);
                            break;
                        }
                        if (auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                            cur = fa->autoDeref ? nullptr : fa->base.get();
                        } else if (auto *ti = std::get_if<hir::TupleIndexExpr>(&cur->node)) {
                            cur = ti->autoDeref ? nullptr : ti->base.get();
                        } else {
                            break;
                        }
                    }
                }
                collectModifiedLocals(node.target.get(), modified, hasBreak);
                collectModifiedLocals(node.value.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                hasBreak = true;
                collectModifiedLocals(node.value.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (const auto &st : node.stmts) {
                    if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                        modified.insert(bs->local);
                        collectModifiedLocals(bs->init.get(), modified, hasBreak);
                    } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        collectModifiedLocals(es->expr.get(), modified, hasBreak);
                    } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                        collectModifiedLocals(ds->action.get(), modified, hasBreak);
                    }
                }
                collectModifiedLocals(node.tail.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                collectModifiedLocals(node.condition.get(), modified, hasBreak);
                collectModifiedLocals(node.thenBranch.get(), modified, hasBreak);
                collectModifiedLocals(node.elseBranch.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                for (const auto &arm : node.arms) {
                    collectModifiedLocals(arm.condition.get(), modified, hasBreak);
                    collectModifiedLocals(arm.body.get(), modified, hasBreak);
                }
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                collectModifiedLocals(node.subject.get(), modified, hasBreak);
                for (const auto &arm : node.arms) {
                    if (arm.tupleBindLocal) modified.insert(*arm.tupleBindLocal);
                    for (const auto &[fi, lid] : arm.recordFieldBinds) {
                        (void)fi;
                        modified.insert(lid);
                    }
                    collectModifiedLocals(arm.body.get(), modified, hasBreak);
                }
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                collectModifiedLocals(node.condition.get(), modified, hasBreak);
                bool innerBreak = false;
                collectModifiedLocals(node.body.get(), modified, innerBreak);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                collectModifiedLocals(node.body.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                collectModifiedLocals(node.operand.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                if (node.operand) {
                    if (auto *lr = std::get_if<hir::LocalRef>(&node.operand->node)) {
                        // Taking a mutable address of a local may mutate it through pointers/calls.
                        if (expr->type != TypeRegistry::kError &&
                            std::holds_alternative<hir::AddrOfExpr>(expr->node)) {
                            modified.insert(lr->local);
                        }
                    }
                }
                collectModifiedLocals(node.operand.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                collectModifiedLocals(node.operand.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                collectModifiedLocals(node.lhs.get(), modified, hasBreak);
                collectModifiedLocals(node.rhs.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                for (const auto &a : node.args) collectModifiedLocals(a.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                collectModifiedLocals(node.callee.get(), modified, hasBreak);
                for (const auto &a : node.args) collectModifiedLocals(a.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                collectModifiedLocals(node.base.get(), modified, hasBreak);
                collectModifiedLocals(node.index.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                collectModifiedLocals(node.base.get(), modified, hasBreak);
                collectModifiedLocals(node.start.get(), modified, hasBreak);
                collectModifiedLocals(node.end.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                collectModifiedLocals(node.value.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                collectModifiedLocals(node.expr.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                collectModifiedLocals(node.base.get(), modified, hasBreak);
                collectModifiedLocals(node.offset.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                for (const auto &a : node.args) collectModifiedLocals(a.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                collectModifiedLocals(node.arg0.get(), modified, hasBreak);
                collectModifiedLocals(node.arg1.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                collectModifiedLocals(node.base.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                collectModifiedLocals(node.base.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                collectModifiedLocals(node.base.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                for (const auto &e : node.elements) collectModifiedLocals(e.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                for (const auto &e : node.elements) collectModifiedLocals(e.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                collectModifiedLocals(node.value.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                for (const auto &[fi, e] : node.fieldInits) {
                    (void)fi;
                    collectModifiedLocals(e.get(), modified, hasBreak);
                }
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                collectModifiedLocals(node.tuplePayload.get(), modified, hasBreak);
                for (const auto &[fi, e] : node.fieldInits) {
                    (void)fi;
                    collectModifiedLocals(e.get(), modified, hasBreak);
                }
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                collectModifiedLocals(node.indexExpr.get(), modified, hasBreak);
                for (const auto &arm : node.arms) collectModifiedLocals(arm.body.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                collectModifiedLocals(node.target.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                for (const auto &i : node.inputs) collectModifiedLocals(i.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr>) {
                collectModifiedLocals(node.condition.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ContractPredExpr>) {
                for (const auto &a : node.args) collectModifiedLocals(a.get(), modified, hasBreak);
            } else if constexpr (std::is_same_v<T, hir::ForallExpr>) {
                collectModifiedLocals(node.start.get(), modified, hasBreak);
                collectModifiedLocals(node.end.get(), modified, hasBreak);
                collectModifiedLocals(node.body.get(), modified, hasBreak);
            }
        },
        expr->node);
}

// Count executable statements in a `@trusted` body/block to warn on oversized TCB boundaries (W6009).
[[nodiscard]] size_t countTrustedStmts(const hir::Expr *expr, int depth = 0) {
    if (!expr || depth > 16) return 0;
    return std::visit(
        [&](const auto &node) -> size_t {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                size_t total = node.stmts.size() + (node.tail ? 1U : 0U);
                for (const auto &st : node.stmts) {
                    if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                        total += countTrustedStmts(bs->init.get(), depth + 1);
                    } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        total += countTrustedStmts(es->expr.get(), depth + 1);
                    } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                        total += countTrustedStmts(ds->action.get(), depth + 1);
                    }
                }
                if (node.tail) total += countTrustedStmts(node.tail.get(), depth + 1);
                return total;
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                return countTrustedStmts(node.thenBranch.get(), depth + 1) +
                       countTrustedStmts(node.elseBranch.get(), depth + 1);
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                return 1U + countTrustedStmts(node.body.get(), depth + 1);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                return countTrustedStmts(node.body.get(), depth + 1);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                size_t t = 0;
                for (const auto &arm : node.arms) t += countTrustedStmts(arm.body.get(), depth + 1);
                return t;
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                size_t t = 0;
                for (const auto &arm : node.arms) t += countTrustedStmts(arm.body.get(), depth + 1);
                return t;
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                size_t t = 1U;
                for (const auto &arm : node.arms) t += countTrustedStmts(arm.body.get(), depth + 1);
                return t;
            }
            return 0U;
        },
        expr->node);
}

class FnVerifier {
public:
    FnVerifier(hir::Program &program, hir::Function &fn, VcEngine &vc,
               const std::vector<FnContract> &contracts,
               const std::vector<CallSiteFacts> &callSiteFacts,
               std::vector<CallSiteFacts> &outCallSiteFacts,
               hir::FnMemorySummary &summary, FnContract &outContract,
               DiagnosticEngine &diags, bool collectCallSites,
               hir::ParMode parMode = hir::ParMode::Off)
        : program_(program), fn_(fn), vc_(vc), contracts_(contracts),
          callSiteFacts_(callSiteFacts), outCallSiteFacts_(outCallSiteFacts),
          summary_(summary), outContract_(outContract), diags_(diags),
          collectCallSites_(collectCallSites), parMode_(parMode) {}

    void run() {
        summary_.fnId = fn_.id;
        summary_.effect = hir::MemoryEffectKind::Pure;
        summary_.canTrap = false;
        summary_.hasLoop = false;
        summary_.zoneCount = 0;
        summary_.params.assign(fn_.paramTypes.size(), hir::ParamMemorySummary{});

        // Allocate deterministic object IDs:
        //   0 = null
        //   1..globals = static/extern globals
        //   next.. = local variables & parameter pointees & dynamic zone/heap allocations
        nextObjId_ = 1 + static_cast<int64_t>(program_.externGlobals.size());
        localObjIds_.resize(fn_.locals.size(), 0);
        for (size_t i = 0; i < fn_.locals.size(); ++i) {
            localObjIds_[i] = nextObjId_++;
        }

        SymState state;
        state.locals.resize(fn_.locals.size());
        state.dropLive.assign(fn_.locals.size(), arena_.mkFalse());
        state.localDeclDepth.assign(fn_.locals.size(), 1);
        state.curZoneDepth = 1;

        const CallSiteFacts *csf =
            (fn_.id < callSiteFacts_.size() && callSiteFacts_[fn_.id].callCount > 0)
                ? &callSiteFacts_[fn_.id]
                : nullptr;

        // Initialize parameters with sound type bounds, symbolic provenance, and call-site facts.
        std::vector<uint32_t> ptrParamIndices;
        for (const auto &decl : fn_.locals) {
            if (!decl.isParam || decl.id >= state.locals.size()) continue;
            const uint32_t pIdx = decl.paramIndex;
            SymVal pv = makeFreshTypedVal(decl.type, decl.name, /*userVisible=*/true,
                                          /*regionDepth=*/0, /*isParam=*/true, pIdx);
            if (pIdx < summary_.params.size()) {
                const TypeEntry &te = program_.types.get(decl.type);
                summary_.params[pIdx].isPointerOrSlice =
                    (te.kind == TypeKind::Pointer || te.kind == TypeKind::Slice ||
                     te.kind == TypeKind::Str);
            }

            // Record parameter symbol IDs for interprocedural return-expression templates.
            if (pv.intVal != kInvalidTerm && arena_.node(pv.intVal).op == SmtOp::Sym) {
                symToParam_[arena_.node(pv.intVal).symId] = pIdx;
            } else if (pv.boolVal != kInvalidTerm && arena_.node(pv.boolVal).op == SmtOp::Sym) {
                symToParam_[arena_.node(pv.boolVal).symId] = pIdx;
            }
            if (pv.ptr.valid && pv.ptr.len != kInvalidTerm &&
                arena_.node(pv.ptr.len).op == SmtOp::Sym) {
                symToSliceLenParam_[arena_.node(pv.ptr.len).symId] = pIdx;
                paramSliceLenTerm_[pIdx] = pv.ptr.len;
            }

            // `self` method receiver is guaranteed non-null by Stag's method-call semantics.
            if (pv.ptr.valid) {
                ptrParamIndices.push_back(pIdx);
                if (decl.name == "self" ||
                    (csf && pIdx < csf->paramAlwaysNonNull.size() &&
                     csf->paramAlwaysNonNull[pIdx])) {
                    pv.ptr.nonNull = arena_.mkTrue();
                }
                // Slices and `str` passed by value have valid backing memory when len > 0.
                if (pv.ptr.isSlice) {
                    pv.ptr.live = arena_.mkTrue();
                    state.pathAsserts.push_back(
                        arena_.mkImplies(arena_.mkGt(pv.ptr.len, arena_.mkZero()), pv.ptr.nonNull));
                }
            }
            if (csf && pv.intVal != kInvalidTerm) {
                if (pIdx < csf->paramConstInt.size() && csf->paramConstInt[pIdx].has_value()) {
                    state.pathAsserts.push_back(
                        arena_.mkEq(pv.intVal, arena_.mkInt(*csf->paramConstInt[pIdx])));
                } else if (pIdx < csf->paramAlwaysNonNeg.size() && csf->paramAlwaysNonNeg[pIdx]) {
                    state.pathAsserts.push_back(arena_.mkGe(pv.intVal, arena_.mkZero()));
                }
            }

            // Seed canonical SMT array memory for slice, array, and scalar-pointer parameters
            // ONLY when this function declares explicit contracts (`@requires` / `@ensures`) so
            // `forall(...)`, `old(*p)`, and `old(s[i])` connect directly to element reads/writes
            // without forcing `QF_ALIA` array theory on contract-free pure `QF_LIA` loops!
            if ((!fn_.requiresContracts.empty() || !fn_.ensuresContracts.empty()) &&
                pv.ptr.valid && pv.ptr.obj != kInvalidTerm) {
                const TypeEntry &pte = program_.types.get(decl.type);
                bool seedMem = (pv.ptr.isSlice || pv.ptr.isArray);
                if (!seedMem && pte.kind == TypeKind::Pointer) {
                    const TypeId elemTy = pte.ptrInfo.pointee;
                    seedMem = program_.types.isConcreteInt(elemTy) || program_.types.isBool(elemTy);
                }
                if (seedMem && state.arrayMem.count(pv.ptr.obj) == 0) {
                    state.arrayMem[pv.ptr.obj] =
                        arena_.mkSym(SmtSort::IntArray, decl.name + "_mem", false);
                }
            }

            state.locals[decl.id] = std::move(pv);
            if (program_.needsDrop(decl.type)) {
                state.dropLive[decl.id] = arena_.mkTrue();
            }
        }

        // Apply cross-parameter call-site facts (e.g. `idx < slice.len`, disjoint pointer params).
        if (csf) {
            for (const auto &decl : fn_.locals) {
                if (!decl.isParam) continue;
                const uint32_t pIdx = decl.paramIndex;
                if (pIdx < csf->paramAlwaysLtSliceLen.size() &&
                    csf->paramAlwaysLtSliceLen[pIdx].has_value()) {
                    const uint32_t sIdx = *csf->paramAlwaysLtSliceLen[pIdx];
                    for (const auto &sDecl : fn_.locals) {
                        if (sDecl.isParam && sDecl.paramIndex == sIdx) {
                            const SymVal &iv = state.locals[decl.id];
                            const SymVal &sv = state.locals[sDecl.id];
                            if (iv.intVal != kInvalidTerm && sv.ptr.valid &&
                                sv.ptr.len != kInvalidTerm) {
                                state.pathAsserts.push_back(arena_.mkLt(iv.intVal, sv.ptr.len));
                            }
                            break;
                        }
                    }
                }
            }
        }

        // Distinct object IDs for pointer/slice parameters that are manual noalias or proved
        // disjoint across all call sites.
        for (size_t i = 0; i < ptrParamIndices.size(); ++i) {
            for (size_t j = i + 1; j < ptrParamIndices.size(); ++j) {
                const uint32_t pi = ptrParamIndices[i];
                const uint32_t pj = ptrParamIndices[j];
                const bool manualNoAlias =
                    (pi < fn_.paramNoAlias.size() && fn_.paramNoAlias[pi]) ||
                    (pj < fn_.paramNoAlias.size() && fn_.paramNoAlias[pj]);
                const bool disjointCallers = (csf && csf->allPointerArgsDisjoint);
                if (manualNoAlias || disjointCallers) {
                    hir::LocalId li = paramLocalId(pi);
                    hir::LocalId lj = paramLocalId(pj);
                    if (li != hir::kInvalidLocalId && lj != hir::kInvalidLocalId) {
                        state.pathAsserts.push_back(
                            arena_.mkNe(state.locals[li].ptr.obj, state.locals[lj].ptr.obj));
                    }
                }
            }
        }

        // Assume explicit `@requires(expr)` preconditions on function entry (verified at call sites).
        for (const auto &reqExpr : fn_.requiresContracts) {
            assumeContractExpr(reqExpr.get(), fn_, state, nullptr);
        }

        // Snapshot function entry state (after `@requires`) so `old(expr)` in `@ensures` evaluates
        // against the exact pre-call memory and parameter state.
        entryState_ = state;
        entryState_->forallAssumptions.clear();

        // Audited `@trusted` function boundary: record in Z3 certificate, warn if oversized (> 32
        // statements), and skip internal VCs while preserving `@ensures` / drop elision / summaries.
        const bool savedTrustedSilent = vc_.isSilent();
        if (fn_.hints.trustedHint) {
            if (!savedTrustedSilent) {
                program_.z3Report.trustedBoundaries += 1;
                program_.z3Report.trustedLocations.push_back(
                    "func " + fn_.name + " (trusted function boundary)");
                const size_t stmtCount = countTrustedStmts(fn_.body.get());
                if (stmtCount > 32U) {
                    diags_.warning("W6009",
                                   "`@trusted` function `" + fn_.name + "` contains " +
                                       std::to_string(stmtCount) +
                                       " statements (exceeds recommended 32-statement TCB limit)",
                                   fn_.span, {},
                                   {"extract only the minimal unverifiable low-level operation "
                                    "into a small `@trusted { ... }` block"});
                }
            }
            vc_.setSilent(true);
        }

        // Evaluate the function body.
        SymVal tailVal;
        if (fn_.body) {
            tailVal = evalExpr(fn_.body.get(), state);
        }

        // Normal fallthrough return: check escape + prove `@ensures` + record return & drops.
        if (!state.terminated) {
            if (fn_.returnType != TypeRegistry::kUnit && fn_.returnType != TypeRegistry::kNever &&
                fn_.body) {
                checkReturnEscape(tailVal, fn_.body->span, state);
                provePostconditions(tailVal, fn_.body->span, state);
                recordReturnValue(state.pathAsserts, tailVal);
            } else if (!fn_.ensuresContracts.empty() && fn_.body) {
                provePostconditions(tailVal, fn_.body->span, state);
            }
            recordExitDrops(state);
        }
        if (fn_.hints.trustedHint) {
            vc_.setSilent(savedTrustedSilent);
        }

        // Z3-proved static DropElision for every Drop-needing local variable (Pass 2 only).
        if (!collectCallSites_) {
            for (auto &decl : fn_.locals) {
                if (!program_.needsDrop(decl.type) || exitDrops_.empty()) continue;
                bool allAlwaysLive = true;
                bool allAlwaysMoved = true;
                for (const auto &ex : exitDrops_) {
                    if (decl.id >= ex.dropLive.size()) continue;
                    const TermId dl = ex.dropLive[decl.id];
                    if (allAlwaysLive && !vc_.queryUnsat(arena_, ex.pathAsserts, dl)) {
                        allAlwaysLive = false;
                    }
                    if (allAlwaysMoved &&
                        !vc_.queryUnsat(arena_, ex.pathAsserts, arena_.mkNot(dl))) {
                        allAlwaysMoved = false;
                    }
                    if (!allAlwaysLive && !allAlwaysMoved) break;
                }
                if (allAlwaysLive) {
                    decl.dropElision = hir::DropElision::AlwaysLive;
                } else if (allAlwaysMoved) {
                    decl.dropElision = hir::DropElision::AlwaysMoved;
                } else {
                    decl.dropElision = hir::DropElision::Dynamic;
                }
            }
        }

        // Synthesize interprocedural return contract for callers (Pass 2 & recursive fixed-point).
        if (!collectCallSites_) {
            synthesizeContract();
        }

        // Finalize FnMemorySummary for CodeGen & Optimizer.
        for (size_t i = 0; i < summary_.params.size(); ++i) {
            auto &ps = summary_.params[i];
            if (ps.isPointerOrSlice && !ps.captured && !ps.returned &&
                (csf == nullptr || csf->allPointerArgsDisjoint)) {
                ps.disjointProven = (csf != nullptr && csf->allPointerArgsDisjoint);
                if (i < fn_.paramNoAlias.size() && fn_.paramNoAlias[i]) {
                    ps.noAliasProven = true;
                }
            }
        }
        summary_.usesZoneOnly = (summary_.zoneCount > 0 &&
                                 summary_.effect != hir::MemoryEffectKind::GlobalEffect);
    }

private:
    struct ExitDropSnapshot {
        std::vector<TermId> pathAsserts;
        std::vector<TermId> dropLive;
    };

    struct ReturnSnapshot {
        std::vector<TermId> pathAsserts;
        SymVal val;
    };

    struct LoopBreakContext {
        hir::LoopId loopId = hir::kInvalidLoopId;
        std::vector<SymState> breakStates;
        std::vector<SymVal> breakValues;
        std::vector<SymState> continueStates;
    };

    struct LoopMemAccess {
        TermId obj = kInvalidTerm;
        TermId idx = kInvalidTerm;
        TermId guard = kInvalidTerm; // Path guard active inside loop relative to loop entry
        std::vector<uint32_t> innerIvSyms; // Inner loop IV symbols captured by nested loop accesses
        bool isWrite = false;
        Span span;
    };

    struct LoopArrStore {
        TermId obj = kInvalidTerm;
        TermId val = kInvalidTerm;
        std::vector<TermId> pathAsserts;
    };

    [[nodiscard]] int64_t estimateElemBytes(TypeId tid) const noexcept {
        const TypeEntry &te = program_.types.get(tid);
        if (te.kind == TypeKind::Pointer) return 8;
        if (te.kind == TypeKind::Slice || te.kind == TypeKind::Str) return 16;
        if (te.kind == TypeKind::Bool) return 1;
        const uint32_t bw = program_.types.bitWidth(tid);
        if (bw > 0) return std::max<int64_t>(1, static_cast<int64_t>(bw / 8));
        return 1;
    }

    void recordLoopAccess(TermId obj, TermId idx, bool isWrite, Span span, const SymState &state) {
        if (!activeLoopAccesses_ || obj == kInvalidTerm || idx == kInvalidTerm) return;
        TermId guard = arena_.mkTrue();
        for (size_t i = activeLoopBaseAssertCount_; i < state.pathAsserts.size(); ++i) {
            guard = arena_.mkAnd(guard, state.pathAsserts[i]);
        }
        activeLoopAccesses_->push_back(LoopMemAccess{obj, idx, guard, {}, isWrite, span});
    }

    // Bounded acyclic recursive shape helpers: identify self-referential record pointer fields.
    [[nodiscard]] const std::vector<uint32_t> &recursiveSelfFields(RecordId rid) {
        static const std::vector<uint32_t> kEmpty;
        if (rid == kInvalidRecordId || rid >= program_.types.records().size()) return kEmpty;
        auto it = recSelfFieldsCache_.find(rid);
        if (it != recSelfFieldsCache_.end()) return it->second;
        std::vector<uint32_t> fields;
        const RecordDef &rd = program_.types.getRecord(rid);
        if (!rd.isUnion && !rd.isOpaque) {
            for (uint32_t fi = 0; fi < rd.fields.size(); ++fi) {
                const TypeId ft = rd.fields[fi].type;
                if (program_.types.isPointer(ft)) {
                    const TypeId pt = program_.types.get(ft).ptrInfo.pointee;
                    if (program_.types.kindOf(pt) == TypeKind::Record &&
                        program_.types.get(pt).recordId == rid) {
                        fields.push_back(fi);
                    }
                }
            }
        }
        auto [ins, _] = recSelfFieldsCache_.emplace(rid, std::move(fields));
        return ins->second;
    }

    [[nodiscard]] RecordId pointeeRecursiveRecord(TypeId ptrType) {
        if (!program_.types.isPointer(ptrType)) return kInvalidRecordId;
        const TypeId pt = program_.types.get(ptrType).ptrInfo.pointee;
        if (program_.types.kindOf(pt) != TypeKind::Record) return kInvalidRecordId;
        const RecordId rid = program_.types.get(pt).recordId;
        return recursiveSelfFields(rid).empty() ? kInvalidRecordId : rid;
    }

    [[nodiscard]] bool isSelfFieldOf(RecordId rid, uint32_t fieldIndex) {
        const auto &sf = recursiveSelfFields(rid);
        return std::find(sf.begin(), sf.end(), fieldIndex) != sf.end();
    }

    // Encode Int or Bool array element into Int sort for QF_ALIA `(Array Int Int)`.
    [[nodiscard]] TermId encodeElemToInt(const SymVal &v, TypeId elemTy) {
        if (program_.types.isConcreteInt(elemTy)) return v.intVal;
        if (program_.types.isBool(elemTy) && v.boolVal != kInvalidTerm) {
            return arena_.mkIte(v.boolVal, arena_.mkOne(), arena_.mkZero());
        }
        return kInvalidTerm;
    }

    [[nodiscard]] SymVal decodeIntToElem(TermId rawInt, TypeId elemTy) {
        SymVal v;
        v.type = elemTy;
        if (program_.types.isConcreteInt(elemTy)) {
            v.intVal = rawInt;
        } else if (program_.types.isBool(elemTy)) {
            v.boolVal = arena_.mkNe(rawInt, arena_.mkZero());
        }
        return v;
    }

    // Fast syntactic disjointness check before invoking Z3 on symbolic object IDs.
    [[nodiscard]] bool objsProvablyDisjoint(TermId a, TermId b, const SymState &state) {
        if (a == b) return false;
        int64_t ca = 0, cb = 0;
        if (arena_.isConstInt(a, ca) && arena_.isConstInt(b, cb)) {
            return ca != cb;
        }
        if (collectCallSites_ || inHoudiniTrial_) {
            return arena_.sliceForGoal(state.pathAsserts, arena_.mkNe(a, b)).triviallyProved;
        }
        return vc_.queryUnsat(arena_, state.pathAsserts, arena_.mkNe(a, b),
                              /*allowNonlinear=*/false, /*allowBv=*/false);
    }

    // Alias-aware Theory-of-Arrays store: updates `wObj` and conditionally updates any other
    // tracked array `otherObj` via `ite(wObj == otherObj, store(...), arr)` when may-alias.
    void storeArrayElementAliasAware(TermId wObj, TermId addr, const SymVal &storedVal,
                                     TypeId elemTy, SymState &state) {
        if (wObj == kInvalidTerm || addr == kInvalidTerm) return;
        const TermId valInt = encodeElemToInt(storedVal, elemTy);
        if (valInt != kInvalidTerm) {
            auto ait = state.arrayMem.find(wObj);
            TermId curArr = (ait != state.arrayMem.end())
                                ? ait->second
                                : arena_.mkSym(SmtSort::IntArray, "arr_store", false);
            state.arrayMem[wObj] = arena_.mkStore(curArr, addr, valInt);
            for (auto &[otherObj, otherArr] : state.arrayMem) {
                if (otherObj == wObj) continue;
                if (!objsProvablyDisjoint(wObj, otherObj, state)) {
                    TermId updated = arena_.mkStore(otherArr, addr, valInt);
                    otherArr = arena_.mkIte(arena_.mkEq(wObj, otherObj), updated, otherArr);
                }
            }
            // Maintain quantified element-range summaries soundly across writes!
            if (program_.types.isConcreteInt(elemTy)) {
                for (auto &[rObj, rng] : state.arrElemRange) {
                    if (rObj != wObj && objsProvablyDisjoint(wObj, rObj, state)) continue;
                    if (rng.allNonNeg &&
                        !vc_.queryUnsat(arena_, state.pathAsserts,
                                        arena_.mkGe(valInt, arena_.mkZero()))) {
                        rng.allNonNeg = false;
                    }
                    if (!rng.upperLts.empty()) {
                        rng.upperLts.erase(
                            std::remove_if(rng.upperLts.begin(), rng.upperLts.end(),
                                           [&](TermId uBnd) {
                                               return !vc_.queryUnsat(
                                                   arena_, state.pathAsserts,
                                                   arena_.mkLt(valInt, uBnd));
                                           }),
                            rng.upperLts.end());
                    }
                }
            }
            if (activeLoopArrStores_ != nullptr && program_.types.isConcreteInt(elemTy)) {
                activeLoopArrStores_->push_back(LoopArrStore{wObj, valInt, state.pathAsserts});
            }
        }
        if (program_.types.isPointer(elemTy) && storedVal.ptr.valid) {
            TermId nnInt = arena_.mkIte(storedVal.ptr.nonNull, arena_.mkOne(), arena_.mkZero());
            TermId lvInt = arena_.mkIte(storedVal.ptr.live, arena_.mkOne(), arena_.mkZero());
            auto nit = state.ptrArrayNonNull.find(wObj);
            TermId curNn = (nit != state.ptrArrayNonNull.end())
                               ? nit->second
                               : arena_.mkSym(SmtSort::IntArray, "parr_nn", false);
            state.ptrArrayNonNull[wObj] = arena_.mkStore(curNn, addr, nnInt);
            auto lit = state.ptrArrayLive.find(wObj);
            TermId curLv = (lit != state.ptrArrayLive.end())
                               ? lit->second
                               : arena_.mkSym(SmtSort::IntArray, "parr_lv", false);
            state.ptrArrayLive[wObj] = arena_.mkStore(curLv, addr, lvInt);
            for (auto &[otherObj, otherNn] : state.ptrArrayNonNull) {
                if (otherObj == wObj) continue;
                if (!objsProvablyDisjoint(wObj, otherObj, state)) {
                    otherNn = arena_.mkIte(arena_.mkEq(wObj, otherObj),
                                           arena_.mkStore(otherNn, addr, nnInt), otherNn);
                }
            }
            for (auto &[otherObj, otherLv] : state.ptrArrayLive) {
                if (otherObj == wObj) continue;
                if (!objsProvablyDisjoint(wObj, otherObj, state)) {
                    otherLv = arena_.mkIte(arena_.mkEq(wObj, otherObj),
                                           arena_.mkStore(otherLv, addr, lvInt), otherLv);
                }
            }
        }
    }

    // Alias-aware havoc of an array object (for mutable call args and loop pre-havoc).
    void havocArrayAliasAware(TermId wObj, SymState &state, const char *tag) {
        if (wObj == kInvalidTerm) return;
        for (auto &[otherObj, otherArr] : state.arrayMem) {
            if (otherObj == wObj || !objsProvablyDisjoint(wObj, otherObj, state)) {
                otherArr = arena_.mkSym(SmtSort::IntArray, tag, false);
            }
        }
        for (auto &[otherObj, otherNn] : state.ptrArrayNonNull) {
            if (otherObj == wObj || !objsProvablyDisjoint(wObj, otherObj, state)) {
                otherNn = arena_.mkSym(SmtSort::IntArray, tag, false);
            }
        }
        for (auto &[otherObj, otherLv] : state.ptrArrayLive) {
            if (otherObj == wObj || !objsProvablyDisjoint(wObj, otherObj, state)) {
                otherLv = arena_.mkSym(SmtSort::IntArray, tag, false);
            }
        }
        for (auto it = state.arrElemRange.begin(); it != state.arrElemRange.end();) {
            if (it->first == wObj || !objsProvablyDisjoint(wObj, it->first, state)) {
                it = state.arrElemRange.erase(it);
            } else {
                ++it;
            }
        }
    }

    // Pure side-effect-free evaluator for formal contract expressions (`@requires`, `@ensures`,
    // `@invariant`, `@decreases`, `@assert`). Sema has already enforced purity (E6009).
    SymVal evalPureContractExpr(const hir::Expr *expr, const hir::Function &ownerFn,
                                const SymState &st, const SymState *oldSt = nullptr) {
        if (!expr) return {};
        const TypeId tid = expr->type;
        return std::visit(
            [&](const auto &n) -> SymVal {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, hir::IntConst>) {
                    SymVal v;
                    v.type = tid;
                    if (program_.types.isSignedInt(tid) ||
                        n.bits <= static_cast<uint64_t>(kI64Max)) {
                        v.intVal = arena_.mkInt(static_cast<int64_t>(n.bits));
                    } else {
                        v.intVal = arena_.mkSym(SmtSort::Int, "c_u64_big", false);
                        arena_.addSymAxiom(v.intVal, arena_.mkGt(v.intVal, arena_.mkInt(kI64Max)));
                    }
                    return v;
                } else if constexpr (std::is_same_v<T, hir::BoolConst>) {
                    SymVal v;
                    v.type = tid;
                    v.boolVal = arena_.mkBool(n.value);
                    return v;
                } else if constexpr (std::is_same_v<T, hir::NullConst>) {
                    SymVal v;
                    v.type = tid;
                    v.ptr.valid = true;
                    v.ptr.obj = arena_.mkZero();
                    v.ptr.region = arena_.mkZero();
                    v.ptr.nonNull = arena_.mkFalse();
                    v.ptr.live = arena_.mkTrue();
                    v.ptr.offset = arena_.mkZero();
                    v.ptr.cap = arena_.mkZero();
                    v.ptr.len = arena_.mkZero();
                    v.ptr.shapeRank = arena_.mkZero();
                    v.ptr.isAcyclicRec = true;
                    return v;
                } else if constexpr (std::is_same_v<T, hir::LocalRef>) {
                    if (n.local < st.locals.size()) return st.locals[n.local];
                    return makeFreshTypedVal(tid, "c_loc", false, 0);
                } else if constexpr (std::is_same_v<T, hir::GlobalRef>) {
                    if (n.global < program_.externGlobals.size() &&
                        program_.externGlobals[n.global].init.has_value() &&
                        !program_.externGlobals[n.global].isMutable) {
                        const auto &cv = *program_.externGlobals[n.global].init;
                        SymVal v;
                        v.type = tid;
                        if (cv.kind == ConstKind::Int) {
                            v.intVal = arena_.mkInt(static_cast<int64_t>(cv.intBits));
                            return v;
                        }
                        if (cv.kind == ConstKind::Bool) {
                            v.boolVal = arena_.mkBool(cv.boolVal);
                            return v;
                        }
                    }
                    return makeFreshTypedVal(tid, "c_glob", false, 0);
                } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                    SymVal op = evalPureContractExpr(n.operand.get(), ownerFn, st, oldSt);
                    if (op.ptr.valid) {
                        if (&ownerFn == &fn_ && op.ptr.rootLocal != hir::kInvalidLocalId &&
                            op.ptr.rootLocal < st.locals.size() && op.ptr.fieldPathHash == 0 &&
                            !op.ptr.inUnion) {
                            int64_t off = 0;
                            if (arena_.isConstInt(op.ptr.offset, off) && off == 0 &&
                                st.locals[op.ptr.rootLocal].type == tid) {
                                return st.locals[op.ptr.rootLocal];
                            }
                        }
                        if (program_.types.isConcreteInt(tid) || program_.types.isBool(tid)) {
                            auto ait = st.arrayMem.find(op.ptr.obj);
                            if (ait != st.arrayMem.end()) {
                                return decodeIntToElem(
                                    arena_.mkSelect(ait->second, op.ptr.offset), tid);
                            }
                        }
                    }
                    return makeFreshTypedVal(tid, "c_deref", false, 0);
                } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                    SymVal op = evalPureContractExpr(n.operand.get(), ownerFn, st, oldSt);
                    SymVal res;
                    res.type = tid;
                    if (n.op == ast::UnaryOp::Neg && op.intVal != kInvalidTerm) {
                        res.intVal = arena_.mkNeg(op.intVal);
                    } else if (n.op == ast::UnaryOp::Not && op.boolVal != kInvalidTerm) {
                        res.boolVal = arena_.mkNot(op.boolVal);
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                    SymVal lv = evalPureContractExpr(n.lhs.get(), ownerFn, st, oldSt);
                    SymVal rv = evalPureContractExpr(n.rhs.get(), ownerFn, st, oldSt);
                    SymVal res;
                    res.type = tid;
                    if (n.op == ast::BinaryOp::LogAnd) {
                        if (lv.boolVal != kInvalidTerm && rv.boolVal != kInvalidTerm) {
                            res.boolVal = arena_.mkAnd(lv.boolVal, rv.boolVal);
                        }
                        return res;
                    }
                    if (n.op == ast::BinaryOp::LogOr) {
                        if (lv.boolVal != kInvalidTerm && rv.boolVal != kInvalidTerm) {
                            res.boolVal = arena_.mkOr(lv.boolVal, rv.boolVal);
                        }
                        return res;
                    }
                    if (lv.ptr.valid && rv.ptr.valid &&
                        (n.op == ast::BinaryOp::Eq || n.op == ast::BinaryOp::Ne)) {
                        TermId eqNull = arena_.mkAnd(arena_.mkNot(lv.ptr.nonNull),
                                                     arena_.mkNot(rv.ptr.nonNull));
                        TermId eqSame = arena_.mkAnd(
                            lv.ptr.nonNull,
                            arena_.mkAnd(rv.ptr.nonNull,
                                         arena_.mkAnd(arena_.mkEq(lv.ptr.obj, rv.ptr.obj),
                                                      arena_.mkEq(lv.ptr.offset, rv.ptr.offset))));
                        TermId eqTerm = arena_.mkOr(eqNull, eqSame);
                        res.boolVal =
                            (n.op == ast::BinaryOp::Eq) ? eqTerm : arena_.mkNot(eqTerm);
                        return res;
                    }
                    if (lv.boolVal != kInvalidTerm && rv.boolVal != kInvalidTerm) {
                        if (n.op == ast::BinaryOp::Eq) res.boolVal = arena_.mkEq(lv.boolVal, rv.boolVal);
                        else if (n.op == ast::BinaryOp::Ne) res.boolVal = arena_.mkNe(lv.boolVal, rv.boolVal);
                        return res;
                    }
                    if (lv.intVal != kInvalidTerm && rv.intVal != kInvalidTerm) {
                        switch (n.op) {
                        case ast::BinaryOp::Add: res.intVal = arena_.mkAdd(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Sub: res.intVal = arena_.mkSub(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Mul: res.intVal = arena_.mkMul(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Div: res.intVal = arena_.mkDiv(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Rem: res.intVal = arena_.mkMod(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::BitAnd: res.intVal = arena_.mkBitAnd(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::BitOr: res.intVal = arena_.mkBitOr(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::BitXor: res.intVal = arena_.mkBitXor(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Shl: res.intVal = arena_.mkBitShl(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Shr: res.intVal = arena_.mkBitAShr(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Eq: res.boolVal = arena_.mkEq(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Ne: res.boolVal = arena_.mkNe(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Lt: res.boolVal = arena_.mkLt(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Le: res.boolVal = arena_.mkLe(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Gt: res.boolVal = arena_.mkGt(lv.intVal, rv.intVal); break;
                        case ast::BinaryOp::Ge: res.boolVal = arena_.mkGe(lv.intVal, rv.intVal); break;
                        default: break;
                        }
                    }
                    return res;
                } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                    SymVal src = evalPureContractExpr(n.expr.get(), ownerFn, st, oldSt);
                    SymVal dst;
                    dst.type = tid;
                    if (program_.types.isConcreteInt(tid)) {
                        if (src.intVal != kInvalidTerm) dst.intVal = src.intVal;
                        else if (src.boolVal != kInvalidTerm) {
                            dst.intVal = arena_.mkIte(src.boolVal, arena_.mkOne(), arena_.mkZero());
                        }
                    } else if (program_.types.isBool(tid)) {
                        dst.boolVal = (src.boolVal != kInvalidTerm)
                                          ? src.boolVal
                                          : (src.intVal != kInvalidTerm
                                                 ? arena_.mkNe(src.intVal, arena_.mkZero())
                                                 : kInvalidTerm);
                    } else if (src.ptr.valid) {
                        dst.ptr = src.ptr;
                    }
                    return dst;
                } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                    SymVal base = evalPureContractExpr(n.base.get(), ownerFn, st, oldSt);
                    SymVal v;
                    v.type = tid;
                    if (n.isPtr) {
                        v.ptr = base.ptr;
                        v.ptr.isSlice = false;
                        if (v.ptr.valid && v.ptr.len != kInvalidTerm) {
                            v.ptr.cap = arena_.mkAdd(v.ptr.offset, v.ptr.len);
                        }
                    } else if (base.ptr.valid && base.ptr.len != kInvalidTerm) {
                        v.intVal = base.ptr.len;
                    }
                    return v;
                } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                    SymVal base = evalPureContractExpr(n.base.get(), ownerFn, st, oldSt);
                    if (n.autoDeref && base.ptr.valid) {
                        auto hit = st.heapNodeFields.find(base.ptr.obj);
                        if (hit != st.heapNodeFields.end()) {
                            auto fit = hit->second.find(n.fieldIndex);
                            if (fit != hit->second.end()) return fit->second;
                        }
                    } else {
                        auto fit = base.fields.find(n.fieldIndex);
                        if (fit != base.fields.end() && fit->second) return *fit->second;
                    }
                    return makeFreshTypedVal(tid, "c_fld", false, 0);
                } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                    SymVal base = evalPureContractExpr(n.base.get(), ownerFn, st, oldSt);
                    auto fit = base.fields.find(n.index);
                    if (fit != base.fields.end() && fit->second) return *fit->second;
                    return makeFreshTypedVal(tid, "c_tup", false, 0);
                } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                    SymVal base = evalPureContractExpr(n.base.get(), ownerFn, st, oldSt);
                    SymVal idx = evalPureContractExpr(n.index.get(), ownerFn, st, oldSt);
                    if (base.ptr.valid && idx.intVal != kInvalidTerm) {
                        auto ait = st.arrayMem.find(base.ptr.obj);
                        if (ait != st.arrayMem.end()) {
                            TermId sel =
                                arena_.mkSelect(ait->second, arena_.mkAdd(base.ptr.offset, idx.intVal));
                            return decodeIntToElem(sel, tid);
                        }
                    }
                    return makeFreshTypedVal(tid, "c_idx", false, 0);
                } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                    SymVal cv = evalPureContractExpr(n.condition.get(), ownerFn, st, oldSt);
                    SymVal tv = evalPureContractExpr(n.thenBranch.get(), ownerFn, st, oldSt);
                    SymVal ev = evalPureContractExpr(n.elseBranch.get(), ownerFn, st, oldSt);
                    if (cv.boolVal != kInvalidTerm) {
                        return mergeVal(cv.boolVal, tv, ev);
                    }
                    return makeFreshTypedVal(tid, "c_if", false, 0);
                } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                    if (n.tail) return evalPureContractExpr(n.tail.get(), ownerFn, st, oldSt);
                    return {};
                } else if constexpr (std::is_same_v<T, hir::ContractPredExpr>) {
                    SymVal res;
                    res.type = tid;
                    switch (n.kind) {
                    case hir::ContractPredKind::Old: {
                        if (!n.args.empty()) {
                            const SymState &srcSt = oldSt ? *oldSt : st;
                            return evalPureContractExpr(n.args[0].get(), ownerFn, srcSt, nullptr);
                        }
                        return makeFreshTypedVal(tid, "c_old", false, 0);
                    }
                    case hir::ContractPredKind::ValidPtr: {
                        if (!n.args.empty()) {
                            SymVal pv = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                            if (pv.ptr.valid) {
                                TermId inB = arena_.mkAnd(
                                    arena_.mkGe(pv.ptr.offset, arena_.mkZero()),
                                    arena_.mkLt(pv.ptr.offset, pv.ptr.cap));
                                res.boolVal =
                                    arena_.mkAnd(pv.ptr.live, arena_.mkAnd(pv.ptr.nonNull, inB));
                                return res;
                            }
                        }
                        res.boolVal = arena_.mkFalse();
                        return res;
                    }
                    case hir::ContractPredKind::ValidRange: {
                        if (n.args.size() >= 2) {
                            SymVal pv = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                            SymVal nv = evalPureContractExpr(n.args[1].get(), ownerFn, st, oldSt);
                            if (pv.ptr.valid && nv.intVal != kInvalidTerm) {
                                TermId nGe0 = arena_.mkGe(nv.intVal, arena_.mkZero());
                                TermId nGt0 = arena_.mkGt(nv.intVal, arena_.mkZero());
                                TermId rngOk = arena_.mkAnd(
                                    pv.ptr.live,
                                    arena_.mkAnd(
                                        pv.ptr.nonNull,
                                        arena_.mkAnd(
                                            arena_.mkGe(pv.ptr.offset, arena_.mkZero()),
                                            arena_.mkLe(arena_.mkAdd(pv.ptr.offset, nv.intVal),
                                                        pv.ptr.cap))));
                                res.boolVal =
                                    arena_.mkAnd(nGe0, arena_.mkImplies(nGt0, rngOk));
                                return res;
                            }
                        }
                        res.boolVal = arena_.mkFalse();
                        return res;
                    }
                    case hir::ContractPredKind::Disjoint: {
                        if (n.args.size() >= 4) {
                            SymVal p1 = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                            SymVal n1 = evalPureContractExpr(n.args[1].get(), ownerFn, st, oldSt);
                            SymVal p2 = evalPureContractExpr(n.args[2].get(), ownerFn, st, oldSt);
                            SymVal n2 = evalPureContractExpr(n.args[3].get(), ownerFn, st, oldSt);
                            if (p1.ptr.valid && p2.ptr.valid && n1.intVal != kInvalidTerm &&
                                n2.intVal != kInvalidTerm) {
                                TermId diffObj = arena_.mkNe(p1.ptr.obj, p2.ptr.obj);
                                TermId diffReg = arena_.mkNe(p1.ptr.region, p2.ptr.region);
                                TermId zero1 = arena_.mkLe(n1.intVal, arena_.mkZero());
                                TermId zero2 = arena_.mkLe(n2.intVal, arena_.mkZero());
                                TermId aBeforeB = arena_.mkLe(
                                    arena_.mkAdd(p1.ptr.offset, n1.intVal), p2.ptr.offset);
                                TermId bBeforeA = arena_.mkLe(
                                    arena_.mkAdd(p2.ptr.offset, n2.intVal), p1.ptr.offset);
                                res.boolVal = arena_.mkOr(
                                    diffObj,
                                    arena_.mkOr(diffReg,
                                                arena_.mkOr(zero1,
                                                            arena_.mkOr(zero2,
                                                                        arena_.mkOr(aBeforeB,
                                                                                    bBeforeA)))));
                                return res;
                            }
                        }
                        res.boolVal = arena_.mkFalse();
                        return res;
                    }
                    case hir::ContractPredKind::SameAlloc: {
                        if (n.args.size() >= 2) {
                            SymVal p1 = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                            SymVal p2 = evalPureContractExpr(n.args[1].get(), ownerFn, st, oldSt);
                            if (p1.ptr.valid && p2.ptr.valid) {
                                res.boolVal = arena_.mkAnd(
                                    p1.ptr.nonNull,
                                    arena_.mkAnd(p2.ptr.nonNull,
                                                 arena_.mkAnd(arena_.mkEq(p1.ptr.obj, p2.ptr.obj),
                                                              arena_.mkEq(p1.ptr.region,
                                                                          p2.ptr.region))));
                                return res;
                            }
                        }
                        res.boolVal = arena_.mkFalse();
                        return res;
                    }
                    case hir::ContractPredKind::InBounds: {
                        if (n.args.size() >= 2) {
                            SymVal pv = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                            SymVal iv = evalPureContractExpr(n.args[1].get(), ownerFn, st, oldSt);
                            if (pv.ptr.valid && iv.intVal != kInvalidTerm) {
                                TermId absIdx = arena_.mkAdd(pv.ptr.offset, iv.intVal);
                                res.boolVal = arena_.mkAnd(
                                    pv.ptr.live,
                                    arena_.mkAnd(pv.ptr.nonNull,
                                                 arena_.mkAnd(arena_.mkGe(absIdx, arena_.mkZero()),
                                                              arena_.mkLt(absIdx, pv.ptr.cap))));
                                return res;
                            }
                        }
                        res.boolVal = arena_.mkFalse();
                        return res;
                    }
                    }
                    res.boolVal = arena_.mkFalse();
                    return res;
                } else if constexpr (std::is_same_v<T, hir::ForallExpr>) {
                    // Nested `forall(...)`: evaluate via fresh Skolemization guard.
                    SymVal loV = evalPureContractExpr(n.start.get(), ownerFn, st, oldSt);
                    SymVal hiV = evalPureContractExpr(n.end.get(), ownerFn, st, oldSt);
                    SymVal res;
                    res.type = TypeRegistry::kBool;
                    if (loV.intVal == kInvalidTerm || hiV.intVal == kInvalidTerm ||
                        n.varLocal == hir::kInvalidLocalId) {
                        res.boolVal = arena_.mkFalse();
                        return res;
                    }
                    SymState skSt = st;
                    if (n.varLocal >= skSt.locals.size()) skSt.locals.resize(n.varLocal + 1U);
                    const std::string qName =
                        (n.varLocal < ownerFn.locals.size()) ? ownerFn.locals[n.varLocal].name : "i";
                    TermId sk = arena_.mkSym(SmtSort::Int, qName, true);
                    skSt.locals[n.varLocal].type = TypeRegistry::kI64;
                    skSt.locals[n.varLocal].intVal = sk;
                    TermId inRng = arena_.mkAnd(
                        arena_.mkGe(sk, loV.intVal),
                        n.inclusive ? arena_.mkLe(sk, hiV.intVal) : arena_.mkLt(sk, hiV.intVal));
                    SymVal bodyV = evalPureContractExpr(n.body.get(), ownerFn, skSt, oldSt);
                    res.boolVal = (bodyV.boolVal != kInvalidTerm)
                                      ? arena_.mkImplies(inRng, bodyV.boolVal)
                                      : arena_.mkFalse();
                    return res;
                } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                    if ((n.kind == hir::IntrinsicKind::MathMin ||
                         n.kind == hir::IntrinsicKind::MathMax) &&
                        n.args.size() >= 2) {
                        SymVal a = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                        SymVal b = evalPureContractExpr(n.args[1].get(), ownerFn, st, oldSt);
                        if (a.intVal != kInvalidTerm && b.intVal != kInvalidTerm) {
                            SymVal r;
                            r.type = tid;
                            TermId cmp = (n.kind == hir::IntrinsicKind::MathMin)
                                             ? arena_.mkLe(a.intVal, b.intVal)
                                             : arena_.mkGe(a.intVal, b.intVal);
                            r.intVal = arena_.mkIte(cmp, a.intVal, b.intVal);
                            return r;
                        }
                    } else if (n.kind == hir::IntrinsicKind::MathAbs && !n.args.empty()) {
                        SymVal a = evalPureContractExpr(n.args[0].get(), ownerFn, st, oldSt);
                        if (a.intVal != kInvalidTerm) {
                            SymVal r;
                            r.type = tid;
                            r.intVal = arena_.mkIte(arena_.mkGe(a.intVal, arena_.mkZero()),
                                                    a.intVal, arena_.mkNeg(a.intVal));
                            return r;
                        }
                    }
                    return makeFreshTypedVal(tid, "c_intr", false, 0);
                } else {
                    return makeFreshTypedVal(tid, "c_expr", false, 0);
                }
            },
            expr->node);
    }

    // Pattern-guided bounded quantifier instantiation (keeps every Z3 query pure QF_ALIA!):
    // whenever an index or offset term `idxTerm` is used, instantiate every active `forall`
    // assumption at `idxTerm` (`lo <= idxTerm < hi => pred(idxTerm)`).
    void instantiateForallAssumptions(TermId idxTerm, SymState &state) {
        if (idxTerm == kInvalidTerm || state.forallAssumptions.empty()) return;
        for (size_t fi = 0; fi < state.forallAssumptions.size(); ++fi) {
            const ForallAssumption &fa = state.forallAssumptions[fi];
            if (!fa.expr || !fa.ownerFn || !fa.snapshot) continue;
            const uint64_t dedupKey =
                (static_cast<uint64_t>(fi) << 32U) | static_cast<uint64_t>(idxTerm);
            if (!state.instantiatedForallKeys.insert(dedupKey).second) continue;

            const hir::ForallExpr &fe = *fa.expr;
            const SymState &baseSt = *fa.snapshot;
            const SymState *oldPtr = fa.oldSnapshot ? fa.oldSnapshot.get() : nullptr;
            SymVal loV = evalPureContractExpr(fe.start.get(), *fa.ownerFn, baseSt, oldPtr);
            SymVal hiV = evalPureContractExpr(fe.end.get(), *fa.ownerFn, baseSt, oldPtr);
            if (loV.intVal == kInvalidTerm || hiV.intVal == kInvalidTerm ||
                fe.varLocal == hir::kInvalidLocalId) {
                continue;
            }
            SymState instSt = baseSt;
            if (fe.varLocal >= instSt.locals.size()) instSt.locals.resize(fe.varLocal + 1U);
            instSt.locals[fe.varLocal].type = TypeRegistry::kI64;
            instSt.locals[fe.varLocal].intVal = idxTerm;
            TermId inRng = arena_.mkAnd(
                arena_.mkGe(idxTerm, loV.intVal),
                fe.inclusive ? arena_.mkLe(idxTerm, hiV.intVal) : arena_.mkLt(idxTerm, hiV.intVal));
            SymVal bodyV = evalPureContractExpr(fe.body.get(), *fa.ownerFn, instSt, oldPtr);
            if (bodyV.boolVal != kInvalidTerm) {
                state.pathAsserts.push_back(arena_.mkImplies(inRng, bodyV.boolVal));
            }
        }
    }

    // Assume a contract expression (splitting top-level `&&` and registering `forall(...)` lemmas
    // for pattern-guided instantiation alongside ordinary `pathAsserts`).
    void assumeContractExpr(const hir::Expr *expr, const hir::Function &ownerFn,
                            SymState &targetState, const SymState *evalSt = nullptr,
                            const SymState *oldSt = nullptr) {
        if (!expr) return;
        const SymState &srcSt = evalSt ? *evalSt : targetState;
        if (auto *be = std::get_if<hir::BinaryExpr>(&expr->node)) {
            if (be->op == ast::BinaryOp::LogAnd) {
                assumeContractExpr(be->lhs.get(), ownerFn, targetState, &srcSt, oldSt);
                assumeContractExpr(be->rhs.get(), ownerFn, targetState, &srcSt, oldSt);
                return;
            }
        }
        if (auto *fe = std::get_if<hir::ForallExpr>(&expr->node)) {
            auto snap = std::make_shared<SymState>(srcSt);
            snap->forallAssumptions.clear();
            snap->instantiatedForallKeys.clear();
            std::shared_ptr<SymState> oldSnap;
            if (oldSt) {
                oldSnap = std::make_shared<SymState>(*oldSt);
                oldSnap->forallAssumptions.clear();
                oldSnap->instantiatedForallKeys.clear();
            }
            targetState.forallAssumptions.push_back(
                ForallAssumption{&ownerFn, fe, std::move(snap), std::move(oldSnap)});
            return;
        }
        SymVal v = evalPureContractExpr(expr, ownerFn, srcSt, oldSt);
        if (v.boolVal != kInvalidTerm) {
            targetState.pathAsserts.push_back(v.boolVal);
        }
    }

    // Prove a contract expression (handling top-level `&&` splitting and Skolemizing `forall(...)`
    // with automatic instantiation of active `forall` assumptions at the Skolem witness!).
    bool proveContractExpr(const hir::Expr *expr, const hir::Function &ownerFn,
                           const SymState &evalSt, const SymState &assertOwnerSt,
                           hir::Z3ObligationKind kind, const std::string &desc,
                           const std::string &help, Span span,
                           const SymState *oldSt = nullptr) {
        if (!expr) return true;
        if (auto *be = std::get_if<hir::BinaryExpr>(&expr->node)) {
            if (be->op == ast::BinaryOp::LogAnd) {
                const bool lOk = proveContractExpr(be->lhs.get(), ownerFn, evalSt, assertOwnerSt,
                                                   kind, desc, help, span, oldSt);
                const bool rOk = proveContractExpr(be->rhs.get(), ownerFn, evalSt, assertOwnerSt,
                                                   kind, desc, help, span, oldSt);
                return lOk && rOk;
            }
        }
        if (auto *fe = std::get_if<hir::ForallExpr>(&expr->node)) {
            SymVal loV = evalPureContractExpr(fe->start.get(), ownerFn, evalSt, oldSt);
            SymVal hiV = evalPureContractExpr(fe->end.get(), ownerFn, evalSt, oldSt);
            if (loV.intVal == kInvalidTerm || hiV.intVal == kInvalidTerm ||
                fe->varLocal == hir::kInvalidLocalId) {
                return vc_.prove(arena_, assertOwnerSt.pathAsserts, arena_.mkFalse(), fn_.name,
                                 kind, desc, help, span);
            }
            SymState skEval = evalSt;
            if (fe->varLocal >= skEval.locals.size()) skEval.locals.resize(fe->varLocal + 1U);
            const std::string qName =
                (fe->varLocal < ownerFn.locals.size()) ? ownerFn.locals[fe->varLocal].name : "i";
            TermId sk = arena_.mkSym(SmtSort::Int, qName, true);
            skEval.locals[fe->varLocal].type = TypeRegistry::kI64;
            skEval.locals[fe->varLocal].intVal = sk;

            SymState skAssertSt = assertOwnerSt;
            skAssertSt.pathAsserts.push_back(arena_.mkGe(sk, loV.intVal));
            skAssertSt.pathAsserts.push_back(
                fe->inclusive ? arena_.mkLe(sk, hiV.intVal) : arena_.mkLt(sk, hiV.intVal));
            // Instantiate any active caller/loop `forall` assumptions at the Skolem witness `sk`!
            instantiateForallAssumptions(sk, skAssertSt);

            SymVal bodyV = evalPureContractExpr(fe->body.get(), ownerFn, skEval, oldSt);
            TermId goal = (bodyV.boolVal != kInvalidTerm) ? bodyV.boolVal : arena_.mkFalse();
            return vc_.prove(arena_, skAssertSt.pathAsserts, goal, fn_.name, kind, desc, help, span);
        }
        SymVal ev = evalPureContractExpr(expr, ownerFn, evalSt, oldSt);
        TermId goal = (ev.boolVal != kInvalidTerm) ? ev.boolVal : arena_.mkFalse();
        return vc_.prove(arena_, assertOwnerSt.pathAsserts, goal, fn_.name, kind, desc, help, span);
    }

    void provePostconditions(const SymVal &retVal, Span retSpan, const SymState &state) {
        if (fn_.ensuresContracts.empty() || fn_.hints.trustedHint || vc_.isSilent()) return;
        SymState postState = state;
        if (fn_.ensuresResultLocal != hir::kInvalidLocalId &&
            fn_.ensuresResultLocal < postState.locals.size()) {
            postState.locals[fn_.ensuresResultLocal] = retVal;
        }
        const SymState *oldPtr = entryState_.has_value() ? &(*entryState_) : nullptr;
        for (const auto &ensExpr : fn_.ensuresContracts) {
            (void)proveContractExpr(
                ensExpr.get(), fn_, postState, postState, hir::Z3ObligationKind::Postcondition,
                "return value violates `@ensures` postcondition of `" + fn_.name + "`",
                "ensure all return paths satisfy the declared `@ensures(...)` contract", retSpan,
                oldPtr);
        }
    }

    [[nodiscard]] hir::LocalId paramLocalId(uint32_t pIdx) const noexcept {
        for (const auto &d : fn_.locals) {
            if (d.isParam && d.paramIndex == pIdx) return d.id;
        }
        return hir::kInvalidLocalId;
    }

    void elevateEffect(hir::MemoryEffectKind eff) noexcept {
        if (static_cast<uint8_t>(eff) > static_cast<uint8_t>(summary_.effect)) {
            summary_.effect = eff;
        }
    }

    void addTypeAxioms(TermId sym, TypeId tid) {
        switch (tid) {
        case TypeRegistry::kI8:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkInt(-128)));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(127)));
            break;
        case TypeRegistry::kI16:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkInt(-32768)));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(32767)));
            break;
        case TypeRegistry::kI32:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkInt(-2147483648LL)));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(2147483647LL)));
            break;
        case TypeRegistry::kI64:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkInt(kI64Min)));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(kI64Max)));
            break;
        case TypeRegistry::kU8:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkZero()));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(255)));
            break;
        case TypeRegistry::kU16:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkZero()));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(65535)));
            break;
        case TypeRegistry::kU32:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkZero()));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(4294967295LL)));
            break;
        case TypeRegistry::kU64:
            arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkZero()));
            arena_.addSymAxiom(sym, arena_.mkLe(sym, arena_.mkInt(kI64Max)));
            break;
        default:
            break;
        }
    }

    SymVal makeFreshTypedVal(TypeId tid, const std::string &name, bool userVisible,
                             int32_t regionDepth, bool isParam = false, uint32_t paramIdx = 0) {
        SymVal v;
        v.type = tid;
        if (program_.types.isConcreteInt(tid)) {
            v.intVal = arena_.mkSym(SmtSort::Int, name, userVisible);
            addTypeAxioms(v.intVal, tid);
            return v;
        }
        if (program_.types.isBool(tid)) {
            v.boolVal = arena_.mkSym(SmtSort::Bool, name, userVisible);
            return v;
        }
        const TypeEntry &te = program_.types.get(tid);
        if (te.kind == TypeKind::Pointer) {
            v.ptr.valid = true;
            v.ptr.obj = arena_.mkSym(SmtSort::Int, name + ".obj", false);
            arena_.addSymAxiom(v.ptr.obj, arena_.mkGt(v.ptr.obj, arena_.mkZero()));
            v.ptr.region = arena_.mkInt(regionDepth);
            v.ptr.nonNull = arena_.mkSym(SmtSort::Bool, name + " != null", userVisible);
            v.ptr.live = arena_.mkTrue();
            v.ptr.offset = arena_.mkZero();
            // A valid non-null single-object pointer parameter has capacity >= 1.
            v.ptr.cap = arena_.mkSym(SmtSort::Int, name + ".cap", false);
            arena_.addSymAxiom(v.ptr.cap, arena_.mkGe(v.ptr.cap, arena_.mkOne()));
            v.ptr.len = arena_.mkOne();
            v.ptr.isMutable = te.ptrInfo.isMutable;
            v.ptr.fromParam = isParam;
            v.ptr.paramIdx = paramIdx;
            return v;
        }
        if (te.kind == TypeKind::Slice || te.kind == TypeKind::Str) {
            v.ptr.valid = true;
            v.ptr.obj = arena_.mkSym(SmtSort::Int, name + ".obj", false);
            arena_.addSymAxiom(v.ptr.obj, arena_.mkGt(v.ptr.obj, arena_.mkZero()));
            v.ptr.region = arena_.mkInt(regionDepth);
            v.ptr.nonNull = arena_.mkSym(SmtSort::Bool, name + ".ptr != null", false);
            v.ptr.live = arena_.mkTrue();
            v.ptr.offset = arena_.mkZero();
            v.ptr.len = arena_.mkSym(SmtSort::Int, name + ".len", userVisible);
            arena_.addSymAxiom(v.ptr.len, arena_.mkGe(v.ptr.len, arena_.mkZero()));
            arena_.addSymAxiom(v.ptr.len, arena_.mkLe(v.ptr.len, arena_.mkInt(kI64Max)));
            v.ptr.cap = v.ptr.len;
            v.ptr.isMutable = (te.kind == TypeKind::Slice && te.sliceInfo.isMutable);
            v.ptr.isSlice = true;
            v.ptr.fromParam = isParam;
            v.ptr.paramIdx = paramIdx;
            return v;
        }
        if (te.kind == TypeKind::Array) {
            v.ptr.valid = true;
            v.ptr.obj = arena_.mkInt(nextObjId_++);
            v.ptr.region = arena_.mkInt(regionDepth);
            v.ptr.nonNull = arena_.mkTrue();
            v.ptr.live = arena_.mkTrue();
            v.ptr.offset = arena_.mkZero();
            const int64_t n = static_cast<int64_t>(te.arrayInfo.length);
            v.ptr.len = arena_.mkInt(n);
            v.ptr.cap = arena_.mkInt(n);
            v.ptr.isArray = true;
            v.ptr.fromParam = isParam;
            v.ptr.paramIdx = paramIdx;
            return v;
        }
        if (te.kind == TypeKind::FnPtr) {
            v.ptr.valid = true;
            v.ptr.obj = arena_.mkSym(SmtSort::Int, name + ".fn", false);
            v.ptr.region = arena_.mkZero();
            v.ptr.nonNull = arena_.mkTrue();
            v.ptr.live = arena_.mkTrue();
            v.ptr.offset = arena_.mkZero();
            v.ptr.cap = arena_.mkOne();
            v.ptr.len = arena_.mkOne();
            return v;
        }
        if (te.kind == TypeKind::Record && te.recordId != kInvalidRecordId &&
            te.recordId < program_.types.records().size()) {
            const RecordDef &rd = program_.types.getRecord(te.recordId);
            if (!rd.isOpaque && rd.fields.size() <= 16) {
                for (uint32_t fi = 0; fi < rd.fields.size(); ++fi) {
                    auto fv = std::make_shared<SymVal>(makeFreshTypedVal(
                        rd.fields[fi].type, name + "." + rd.fields[fi].name, userVisible,
                        regionDepth, isParam, paramIdx));
                    v.fields[fi] = std::move(fv);
                }
            }
        }
        return v;
    }

    PtrInfo mergePtr(TermId cond, const PtrInfo &a, const PtrInfo &b) {
        if (!a.valid && !b.valid) return {};
        if (!a.valid) return b;
        if (!b.valid) return a;
        PtrInfo r;
        r.valid = true;
        r.obj = arena_.mkIte(cond, a.obj, b.obj);
        r.region = arena_.mkIte(cond, a.region, b.region);
        r.nonNull = arena_.mkIte(cond, a.nonNull, b.nonNull);
        r.live = arena_.mkIte(cond, a.live, b.live);
        r.offset = arena_.mkIte(cond, a.offset, b.offset);
        r.cap = arena_.mkIte(cond, a.cap, b.cap);
        r.len = arena_.mkIte(cond, a.len, b.len);
        r.isAcyclicRec = a.isAcyclicRec && b.isAcyclicRec;
        if (a.shapeRank != kInvalidTerm && b.shapeRank != kInvalidTerm) {
            r.shapeRank = arena_.mkIte(cond, a.shapeRank, b.shapeRank);
        } else if (a.shapeRank != kInvalidTerm || b.shapeRank != kInvalidTerm) {
            r.shapeRank = (a.shapeRank != kInvalidTerm) ? a.shapeRank : b.shapeRank;
        }
        r.isMutable = a.isMutable || b.isMutable;
        r.isSlice = a.isSlice || b.isSlice;
        r.isArray = a.isArray && b.isArray;
        r.fromParam = a.fromParam && b.fromParam && (a.paramIdx == b.paramIdx);
        r.paramIdx = r.fromParam ? a.paramIdx : 0;
        r.fieldPathHash = (a.fieldPathHash == b.fieldPathHash) ? a.fieldPathHash : 0;
        r.inUnion = a.inUnion || b.inUnion;
        r.rootLocal = (a.rootLocal == b.rootLocal) ? a.rootLocal : hir::kInvalidLocalId;
        r.zoneId = (a.zoneId == b.zoneId) ? a.zoneId : hir::kInvalidZoneId;
        return r;
    }

    SymVal mergeVal(TermId cond, const SymVal &a, const SymVal &b) {
        SymVal r;
        r.type = (a.type != TypeRegistry::kError) ? a.type : b.type;
        if (a.intVal != kInvalidTerm && b.intVal != kInvalidTerm) {
            r.intVal = arena_.mkIte(cond, a.intVal, b.intVal);
        } else {
            r.intVal = (a.intVal != kInvalidTerm) ? a.intVal : b.intVal;
        }
        if (a.boolVal != kInvalidTerm && b.boolVal != kInvalidTerm) {
            r.boolVal = arena_.mkIte(cond, a.boolVal, b.boolVal);
        } else {
            r.boolVal = (a.boolVal != kInvalidTerm) ? a.boolVal : b.boolVal;
        }
        if (a.choiceTag != kInvalidTerm && b.choiceTag != kInvalidTerm) {
            r.choiceTag = arena_.mkIte(cond, a.choiceTag, b.choiceTag);
        } else {
            r.choiceTag = (a.choiceTag != kInvalidTerm) ? a.choiceTag : b.choiceTag;
        }
        r.ptr = mergePtr(cond, a.ptr, b.ptr);
        r.activeUnionField = (a.activeUnionField == b.activeUnionField) ? a.activeUnionField
                                                                        : std::nullopt;
        // Preserve fields tracked on either branch (never drop precision when one branch mutates).
        for (const auto &[fi, fa] : a.fields) {
            if (!fa) continue;
            auto ib = b.fields.find(fi);
            if (ib != b.fields.end() && ib->second) {
                r.fields[fi] = std::make_shared<SymVal>(mergeVal(cond, *fa, *ib->second));
            } else {
                SymVal fb = makeFreshTypedVal(fa->type, "fld_else", false, 0);
                r.fields[fi] = std::make_shared<SymVal>(mergeVal(cond, *fa, fb));
            }
        }
        for (const auto &[fi, fb] : b.fields) {
            if (!fb || r.fields.count(fi) != 0) continue;
            SymVal fa = makeFreshTypedVal(fb->type, "fld_then", false, 0);
            r.fields[fi] = std::make_shared<SymVal>(mergeVal(cond, fa, *fb));
        }
        return r;
    }

    void mergeStates(TermId cond, const SymState &tState, const SymState &fState, SymState &dst) {
        for (size_t i = 0; i < dst.locals.size(); ++i) {
            dst.locals[i] = mergeVal(cond, tState.locals[i], fState.locals[i]);
            dst.dropLive[i] = arena_.mkIte(cond, tState.dropLive[i], fState.dropLive[i]);
        }
        // Merge Theory-of-Arrays memory maps path-sensitively via `ite(cond, tArr, fArr)`!
        auto mergeArrayMap = [&](const std::unordered_map<TermId, TermId> &tMap,
                                 const std::unordered_map<TermId, TermId> &fMap,
                                 const std::unordered_map<TermId, TermId> &baseMap) {
            std::unordered_map<TermId, TermId> merged;
            for (const auto &[objTerm, tArr] : tMap) {
                auto fi = fMap.find(objTerm);
                if (fi != fMap.end()) {
                    merged[objTerm] = arena_.mkIte(cond, tArr, fi->second);
                } else {
                    auto di = baseMap.find(objTerm);
                    merged[objTerm] =
                        (di != baseMap.end()) ? arena_.mkIte(cond, tArr, di->second) : tArr;
                }
            }
            for (const auto &[objTerm, fArr] : fMap) {
                if (merged.count(objTerm) != 0) continue;
                auto di = baseMap.find(objTerm);
                merged[objTerm] =
                    (di != baseMap.end()) ? arena_.mkIte(cond, di->second, fArr) : fArr;
            }
            return merged;
        };
        dst.arrayMem = mergeArrayMap(tState.arrayMem, fState.arrayMem, dst.arrayMem);
        dst.ptrArrayNonNull =
            mergeArrayMap(tState.ptrArrayNonNull, fState.ptrArrayNonNull, dst.ptrArrayNonNull);
        dst.ptrArrayLive =
            mergeArrayMap(tState.ptrArrayLive, fState.ptrArrayLive, dst.ptrArrayLive);
        // Intersect quantified element-range summaries soundly across control-flow merges.
        std::unordered_map<TermId, ArrayElemRange> mergedRanges;
        for (const auto &[objTerm, tRng] : tState.arrElemRange) {
            auto fi = fState.arrElemRange.find(objTerm);
            if (fi == fState.arrElemRange.end()) continue;
            ArrayElemRange out;
            out.allNonNeg = tRng.allNonNeg && fi->second.allNonNeg;
            for (TermId b : tRng.upperLts) {
                if (std::find(fi->second.upperLts.begin(), fi->second.upperLts.end(), b) !=
                    fi->second.upperLts.end()) {
                    out.upperLts.push_back(b);
                }
            }
            if (out.allNonNeg || !out.upperLts.empty()) {
                mergedRanges[objTerm] = std::move(out);
            }
        }
        dst.arrElemRange = std::move(mergedRanges);
        // Merge tracked recursive heap/zone node fields path-sensitively.
        std::unordered_map<TermId, std::unordered_map<uint32_t, SymVal>> mergedHeap;
        for (const auto &[objTerm, tFields] : tState.heapNodeFields) {
            auto fi = fState.heapNodeFields.find(objTerm);
            for (const auto &[fidx, tVal] : tFields) {
                if (fi != fState.heapNodeFields.end()) {
                    auto ffit = fi->second.find(fidx);
                    if (ffit != fi->second.end()) {
                        mergedHeap[objTerm][fidx] = mergeVal(cond, tVal, ffit->second);
                        continue;
                    }
                }
                auto bi = dst.heapNodeFields.find(objTerm);
                if (bi != dst.heapNodeFields.end()) {
                    auto bfit = bi->second.find(fidx);
                    if (bfit != bi->second.end()) {
                        mergedHeap[objTerm][fidx] = mergeVal(cond, tVal, bfit->second);
                        continue;
                    }
                }
                mergedHeap[objTerm][fidx] = tVal;
            }
        }
        for (const auto &[objTerm, fFields] : fState.heapNodeFields) {
            for (const auto &[fidx, fVal] : fFields) {
                if (mergedHeap[objTerm].count(fidx) != 0) continue;
                auto bi = dst.heapNodeFields.find(objTerm);
                if (bi != dst.heapNodeFields.end()) {
                    auto bfit = bi->second.find(fidx);
                    if (bfit != bi->second.end()) {
                        mergedHeap[objTerm][fidx] = mergeVal(cond, bfit->second, fVal);
                        continue;
                    }
                }
                mergedHeap[objTerm][fidx] = fVal;
            }
        }
        dst.heapNodeFields = std::move(mergedHeap);
        // Merge escaped object sets via union (conservative: escaped on either path => escaped).
        for (TermId eo : tState.escapedObjs) dst.escapedObjs.insert(eo);
        for (TermId eo : fState.escapedObjs) dst.escapedObjs.insert(eo);
        // Preserve common bounded `forall(...)` assumptions active on both merged branches.
        std::vector<ForallAssumption> mergedForalls;
        for (const auto &tf : tState.forallAssumptions) {
            for (const auto &ff : fState.forallAssumptions) {
                if (tf.expr == ff.expr && tf.snapshot == ff.snapshot) {
                    mergedForalls.push_back(tf);
                    break;
                }
            }
        }
        dst.forallAssumptions = std::move(mergedForalls);
        dst.instantiatedForallKeys.clear();
        dst.terminated = false;
    }

    void checkPtrReadable(const PtrInfo &p, Span span, const SymState &state,
                          const std::string &context, bool checkBounds = true) {
        if (!p.valid) return;
        // 1. Live / region / zone lifetime check (E4012)
        vc_.prove(arena_, state.pathAsserts, p.live, fn_.name, hir::Z3ObligationKind::ZoneLifetime,
                  context + " requires a live allocation (use-after-free or expired zone)",
                  "ensure the pointer does not outlive its lexical `zone` or `free()` call", span);
        // 2. Non-null dereference check (E4013)
        vc_.prove(arena_, state.pathAsserts, p.nonNull, fn_.name, hir::Z3ObligationKind::NullDeref,
                  context + " requires a provably non-null pointer",
                  "guard the dereference with `if ptr != null { ... }` before accessing memory",
                  span);
        // 3. Spatial capacity bounds check (E4014)
        if (checkBounds && p.offset != kInvalidTerm && p.cap != kInvalidTerm) {
            TermId inBounds =
                arena_.mkAnd(arena_.mkGe(p.offset, arena_.mkZero()), arena_.mkLt(p.offset, p.cap));
            vc_.prove(arena_, state.pathAsserts, inBounds, fn_.name,
                      hir::Z3ObligationKind::PtrOffsetBounds,
                      context + " requires pointer offset within [0, capacity)",
                      "verify pointer offset stays strictly below allocation capacity before "
                      "dereferencing",
                      span);
        }
    }

    void checkValueRegionEscape(const SymVal &val, TermId maxRegion, Span span,
                                const SymState &state, const std::string &context) {
        if (val.ptr.valid && val.ptr.region != kInvalidTerm) {
            // Null pointer (nonNull == false) cannot dangle; otherwise region <= maxRegion.
            TermId ok =
                arena_.mkImplies(val.ptr.nonNull, arena_.mkLe(val.ptr.region, maxRegion));
            vc_.prove(arena_, state.pathAsserts, ok, fn_.name, hir::Z3ObligationKind::RegionEscape,
                      context + " leaks a pointer or slice from a shorter-lived region",
                      "copy values into an outer allocation or return by value instead of escaping "
                      "a stack/zone pointer",
                      span);
        }
        for (const auto &[fi, fv] : val.fields) {
            (void)fi;
            if (fv) checkValueRegionEscape(*fv, maxRegion, span, state, context);
        }
    }

    void checkReturnEscape(const SymVal &val, Span span, const SymState &state) {
        checkValueRegionEscape(val, arena_.mkZero(), span, state, "return value");
        if (val.ptr.valid && val.ptr.fromParam && val.ptr.paramIdx < summary_.params.size()) {
            summary_.params[val.ptr.paramIdx].returned = true;
        }
    }

    void checkDisjointPtrPair(const PtrInfo &a, const PtrInfo &b, TermId lenA, TermId lenB,
                              hir::Z3ObligationKind kind, const std::string &desc, Span span,
                              const SymState &state) {
        if (!a.valid || !b.valid) return;
        // Static non-union distinct fields of the same record are always disjoint.
        if (!a.inUnion && !b.inUnion && a.fieldPathHash != 0 && b.fieldPathHash != 0 &&
            a.fieldPathHash != b.fieldPathHash) {
            return;
        }
        TermId diffObj = arena_.mkNe(a.obj, b.obj);
        TermId diffRegion = arena_.mkNe(a.region, b.region);
        TermId zeroA = arena_.mkLe(lenA, arena_.mkZero());
        TermId zeroB = arena_.mkLe(lenB, arena_.mkZero());
        TermId aBeforeB = arena_.mkLe(arena_.mkAdd(a.offset, lenA), b.offset);
        TermId bBeforeA = arena_.mkLe(arena_.mkAdd(b.offset, lenB), a.offset);
        TermId disjoint = arena_.mkOr(
            diffObj,
            arena_.mkOr(diffRegion,
                        arena_.mkOr(zeroA, arena_.mkOr(zeroB, arena_.mkOr(aBeforeB, bBeforeA)))));
        vc_.prove(arena_, state.pathAsserts, disjoint, fn_.name, kind, desc,
                  "ensure mutable pointer/slice ranges refer to distinct objects or non-overlapping "
                  "index intervals",
                  span);
    }

    void recordReturnValue(const std::vector<TermId> &pathAsserts, const SymVal &val) {
        if (inHoudiniTrial_) return;
        returns_.push_back(ReturnSnapshot{pathAsserts, val});
    }

    void recordExitDrops(const SymState &state) {
        if (vc_.isSilent()) return;
        exitDrops_.push_back(ExitDropSnapshot{state.pathAsserts, state.dropLive});
    }

    void invalidateZonePointers(SymVal &val, hir::ZoneId zid) {
        if (val.ptr.valid && val.ptr.zoneId == zid) {
            val.ptr.live = arena_.mkFalse();
        }
        for (auto &[fi, fv] : val.fields) {
            (void)fi;
            if (fv) invalidateZonePointers(*fv, zid);
        }
    }

    void assumeFreshObjDistinct(TermId freshObj, SymState &state) {
        std::unordered_set<TermId> seen;
        auto visit = [&](auto &self, const SymVal &val) -> void {
            if (val.ptr.valid && val.ptr.obj != kInvalidTerm && val.ptr.obj != freshObj) {
                int64_t existingConst = 0;
                if (!arena_.isConstInt(val.ptr.obj, existingConst) &&
                    seen.insert(val.ptr.obj).second) {
                    state.pathAsserts.push_back(arena_.mkNe(val.ptr.obj, freshObj));
                }
            }
            for (const auto &[fi, fv] : val.fields) {
                (void)fi;
                if (fv) self(self, *fv);
            }
        };
        for (const auto &lv : state.locals) {
            visit(visit, lv);
        }
    }

    void assumeExternPtrDistinctFromUnescaped(TermId extObj, SymState &state) {
        int64_t extConst = 0;
        if (arena_.isConstInt(extObj, extConst)) return;
        std::unordered_set<TermId> seen;
        auto visit = [&](auto &self, const SymVal &val) -> void {
            if (val.ptr.valid && val.ptr.obj != kInvalidTerm && val.ptr.obj != extObj) {
                int64_t existingConst = 0;
                if (arena_.isConstInt(val.ptr.obj, existingConst) &&
                    state.escapedObjs.count(val.ptr.obj) == 0 &&
                    seen.insert(val.ptr.obj).second) {
                    state.pathAsserts.push_back(arena_.mkNe(extObj, val.ptr.obj));
                }
            }
            for (const auto &[fi, fv] : val.fields) {
                (void)fi;
                if (fv) self(self, *fv);
            }
        };
        for (const auto &lv : state.locals) {
            visit(visit, lv);
        }
    }

    void invalidateFreedObj(SymVal &val, TermId freedObj, TermId cond = kInvalidTerm) {
        if (val.ptr.valid && val.ptr.obj != kInvalidTerm) {
            TermId match = arena_.mkEq(val.ptr.obj, freedObj);
            TermId trigger = (cond != kInvalidTerm) ? arena_.mkAnd(cond, match) : match;
            val.ptr.live = arena_.mkIte(trigger, arena_.mkFalse(), val.ptr.live);
        }
        for (auto &[fi, fv] : val.fields) {
            (void)fi;
            if (fv) invalidateFreedObj(*fv, freedObj, cond);
        }
    }

    // Evaluate an lvalue expression and return its address `PtrInfo`.
    PtrInfo evalLValueAddr(const hir::Expr *expr, SymState &state, bool isMutAddr) {
        if (!expr) return {};
        if (auto *lr = std::get_if<hir::LocalRef>(&expr->node)) {
            PtrInfo p;
            p.valid = true;
            p.obj = arena_.mkInt(localObjIds_[lr->local]);
            p.region = arena_.mkInt(state.localDeclDepth[lr->local]);
            p.nonNull = arena_.mkTrue();
            p.live = arena_.mkTrue();
            p.offset = arena_.mkZero();
            const TypeEntry &te = program_.types.get(expr->type);
            if (te.kind == TypeKind::Array) {
                p.cap = arena_.mkInt(static_cast<int64_t>(te.arrayInfo.length));
                p.len = p.cap;
            } else {
                p.cap = arena_.mkOne();
                p.len = arena_.mkOne();
            }
            p.isMutable = isMutAddr;
            p.rootLocal = lr->local;
            return p;
        }
        if (auto *gr = std::get_if<hir::GlobalRef>(&expr->node)) {
            PtrInfo p;
            p.valid = true;
            p.obj = arena_.mkInt(1 + static_cast<int64_t>(gr->global));
            p.region = arena_.mkZero();
            p.nonNull = arena_.mkTrue();
            p.live = arena_.mkTrue();
            p.offset = arena_.mkZero();
            const TypeEntry &te = program_.types.get(expr->type);
            p.cap = (te.kind == TypeKind::Array)
                        ? arena_.mkInt(static_cast<int64_t>(te.arrayInfo.length))
                        : arena_.mkOne();
            p.len = p.cap;
            p.isMutable = isMutAddr;
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            return p;
        }
        if (auto *dr = std::get_if<hir::DerefExpr>(&expr->node)) {
            SymVal pv = evalExpr(dr->operand.get(), state);
            checkPtrReadable(pv.ptr, expr->span, state, "address of dereferenced pointer");
            pv.ptr.isMutable = isMutAddr;
            return pv.ptr;
        }
        if (auto *fa = std::get_if<hir::FieldAccessExpr>(&expr->node)) {
            PtrInfo base = fa->autoDeref ? evalExpr(fa->base.get(), state).ptr
                                         : evalLValueAddr(fa->base.get(), state, isMutAddr);
            if (fa->autoDeref) {
                checkPtrReadable(base, expr->span, state, "field address through pointer");
            }
            const bool isUnion = (fa->recordId != kInvalidRecordId &&
                                  fa->recordId < program_.types.records().size() &&
                                  program_.types.getRecord(fa->recordId).isUnion);
            base.inUnion = base.inUnion || isUnion;
            if (!base.inUnion) {
                base.fieldPathHash =
                    base.fieldPathHash * 131 + static_cast<int64_t>(fa->fieldIndex) + 1;
            } else {
                base.fieldPathHash = 0;
            }
            base.isMutable = isMutAddr;
            return base;
        }
        if (auto *ti = std::get_if<hir::TupleIndexExpr>(&expr->node)) {
            PtrInfo base = ti->autoDeref ? evalExpr(ti->base.get(), state).ptr
                                         : evalLValueAddr(ti->base.get(), state, isMutAddr);
            if (ti->autoDeref) {
                checkPtrReadable(base, expr->span, state, "tuple element address through pointer");
            }
            if (!base.inUnion) {
                base.fieldPathHash = base.fieldPathHash * 131 + static_cast<int64_t>(ti->index) + 1;
            }
            base.isMutable = isMutAddr;
            return base;
        }
        if (auto *ix = std::get_if<hir::IndexExpr>(&expr->node)) {
            SymVal baseVal = evalExpr(ix->base.get(), state);
            ++inIndexExpr_;
            SymVal idxVal = evalExpr(ix->index.get(), state);
            --inIndexExpr_;
            TermId len = resolveContainerLen(baseVal, ix->containerType);
            checkIndexBounds(baseVal, idxVal, len, ix->autoDeref, expr->span, state);
            PtrInfo p = baseVal.ptr;
            if (!p.valid) {
                p = evalLValueAddr(ix->base.get(), state, isMutAddr);
            }
            if (idxVal.intVal != kInvalidTerm) {
                p.offset = arena_.mkAdd(p.offset, idxVal.intVal);
            }
            p.cap = (len != kInvalidTerm) ? len : p.cap;
            p.len = arena_.mkOne();
            p.isSlice = false;
            p.isMutable = isMutAddr;
            return p;
        }
        // Rvalue temporary (e.g. `&self` on rvalue).
        (void)evalExpr(expr, state);
        PtrInfo tmp;
        tmp.valid = true;
        tmp.obj = arena_.mkInt(nextObjId_++);
        tmp.region = arena_.mkInt(state.curZoneDepth);
        tmp.nonNull = arena_.mkTrue();
        tmp.live = arena_.mkTrue();
        tmp.offset = arena_.mkZero();
        tmp.cap = arena_.mkOne();
        tmp.len = arena_.mkOne();
        tmp.isMutable = isMutAddr;
        return tmp;
    }

    TermId resolveContainerLen(const SymVal &baseVal, TypeId containerType) {
        TypeId ct = containerType;
        if (program_.types.isPointer(ct)) {
            ct = program_.types.get(ct).ptrInfo.pointee;
        }
        const TypeEntry &te = program_.types.get(ct);
        if (te.kind == TypeKind::Array) {
            return arena_.mkInt(static_cast<int64_t>(te.arrayInfo.length));
        }
        if (baseVal.ptr.valid && baseVal.ptr.len != kInvalidTerm) {
            return baseVal.ptr.len;
        }
        TermId sym = arena_.mkSym(SmtSort::Int, "container.len", true);
        arena_.addSymAxiom(sym, arena_.mkGe(sym, arena_.mkZero()));
        return sym;
    }

    void checkIndexBounds(const SymVal &baseVal, const SymVal &idxVal, TermId len, bool autoDeref,
                          Span span, const SymState &state) {
        if (baseVal.ptr.valid) {
            if (autoDeref) {
                checkPtrReadable(baseVal.ptr, span, state, "auto-dereferenced container index",
                                 false);
            } else {
                vc_.prove(arena_, state.pathAsserts, baseVal.ptr.live, fn_.name,
                          hir::Z3ObligationKind::ZoneLifetime,
                          "indexing container requires a live backing allocation",
                          "ensure the slice or array has not escaped its `zone`", span);
            }
            if (baseVal.ptr.fromParam && baseVal.ptr.paramIdx < summary_.params.size()) {
                summary_.params[baseVal.ptr.paramIdx].reads = true;
                elevateEffect(hir::MemoryEffectKind::ArgMemRead);
            }
        }
        TermId idx = idxVal.intVal;
        if (idx == kInvalidTerm) {
            idx = arena_.mkSym(SmtSort::Int, "index", true);
        }
        checkTermArithOverflow(idx, span, state);

        // Inject exact linear-factorization tautology lemmas for 2D / strided indices
        // (`r * stride + c` or `r * stride`) so Z3 proves `grid[r * cols + c] < rows * cols`
        // in milliseconds without NIA timeouts:
        //   (0 <= r && r <= R - 1 && 0 <= s) => r * s <= (R - 1) * s
        std::vector<TermId> asserts = state.pathAsserts;
        auto injectMulBoundLemmas = [&](TermId mulTerm) {
            if (mulTerm == kInvalidTerm) return;
            const SmtNode &mn = arena_.node(mulTerm);
            if (mn.op != SmtOp::Mul) return;
            const TermId fac[2] = {mn.a, mn.b};
            // Non-negativity tautology: (a >= 0 && b >= 0) => a * b >= 0
            asserts.push_back(arena_.mkImplies(
                arena_.mkAnd(arena_.mkGe(fac[0], arena_.mkZero()),
                             arena_.mkGe(fac[1], arena_.mkZero())),
                arena_.mkGe(mulTerm, arena_.mkZero())));
            for (int side = 0; side < 2; ++side) {
                const TermId r = fac[side];
                const TermId s = fac[1 - side];
                for (TermId pa : state.pathAsserts) {
                    const SmtNode &pn = arena_.node(pa);
                    TermId rHi = kInvalidTerm;
                    if (pn.op == SmtOp::Lt && pn.a == r) {
                        rHi = arena_.mkSub(pn.b, arena_.mkOne());
                    } else if (pn.op == SmtOp::Le && pn.a == r) {
                        rHi = pn.b;
                    } else if (pn.op == SmtOp::Gt && pn.b == r) {
                        rHi = arena_.mkSub(pn.a, arena_.mkOne());
                    } else if (pn.op == SmtOp::Ge && pn.b == r) {
                        rHi = pn.a;
                    }
                    if (rHi != kInvalidTerm) {
                        TermId prem = arena_.mkAnd(
                            arena_.mkAnd(arena_.mkGe(r, arena_.mkZero()), arena_.mkLe(r, rHi)),
                            arena_.mkGe(s, arena_.mkZero()));
                        TermId concl = arena_.mkLe(mulTerm, arena_.mkMul(rHi, s));
                        asserts.push_back(arena_.mkImplies(prem, concl));
                    }
                }
            }
        };
        auto scanIdxTerms = [&](TermId t, int depth, auto &&self) -> void {
            if (t == kInvalidTerm || depth > 4) return;
            const SmtNode &nd = arena_.node(t);
            if (nd.op == SmtOp::Mul) {
                injectMulBoundLemmas(t);
                self(nd.a, depth + 1, self);
                self(nd.b, depth + 1, self);
            } else if (nd.op == SmtOp::Add || nd.op == SmtOp::Sub) {
                self(nd.a, depth + 1, self);
                self(nd.b, depth + 1, self);
            }
        };
        scanIdxTerms(idx, 0, scanIdxTerms);

        TermId goal = arena_.mkAnd(arena_.mkGe(idx, arena_.mkZero()), arena_.mkLt(idx, len));
        vc_.prove(arena_, asserts, goal, fn_.name, hir::Z3ObligationKind::IndexBounds,
                  "index expression must satisfy 0 <= index < length",
                  "guard indexing with `if idx >= 0 && idx < container.len { ... }` or iterate "
                  "over `0..container.len`",
                  span);
    }

    void checkIndexOverflow(TermId exprTerm, Span span, const SymState &state,
                            const std::string &opDesc) {
        if ((inIndexExpr_ <= 0 && !vc_.options().checkAllOverflow) || exprTerm == kInvalidTerm) {
            return;
        }
        int64_t c = 0;
        if (arena_.isConstInt(exprTerm, c)) return;

        // Sound LIA fast-path for multiplication `a * b`:
        // Since 3,037,000,499^2 = 9,223,372,030,926,249,001 <= INT64_MAX, proving linear
        // operand bounds `|a| <= 3037000499 && |b| <= 3037000499` in pure QF_LIA immediately
        // proves `INT64_MIN <= a * b <= INT64_MAX` without invoking nonlinear arithmetic (NIA).
        constexpr int64_t kSqrtI64Max = 3037000499LL;
        std::vector<TermId> localAsserts;
        const std::vector<TermId> *assertsPtr = &state.pathAsserts;
        const SmtNode &node = arena_.node(exprTerm);
        if (node.op == SmtOp::Mul) {
            const TermId a = node.a;
            const TermId b = node.b;
            TermId safeLin = arena_.mkAnd(
                arena_.mkAnd(arena_.mkGe(a, arena_.mkInt(-kSqrtI64Max)),
                             arena_.mkLe(a, arena_.mkInt(kSqrtI64Max))),
                arena_.mkAnd(arena_.mkGe(b, arena_.mkInt(-kSqrtI64Max)),
                             arena_.mkLe(b, arena_.mkInt(kSqrtI64Max))));
            if (vc_.queryUnsat(arena_, state.pathAsserts, safeLin, /*allowNonlinear=*/false)) {
                vc_.prove(arena_, state.pathAsserts, arena_.mkTrue(), fn_.name,
                          hir::Z3ObligationKind::IndexOverflow,
                          (inIndexExpr_ > 0 ? "index/offset " : "signed arithmetic ") + opDesc +
                              " must not overflow 64-bit signed integer range",
                          "rewrite midpoint as `lo + (hi - lo) / 2` or bound operands before "
                          "arithmetic",
                          span);
                return;
            }
            TermId bothNonNeg =
                arena_.mkAnd(arena_.mkGe(a, arena_.mkZero()), arena_.mkGe(b, arena_.mkZero()));
            if (vc_.queryUnsat(arena_, state.pathAsserts, bothNonNeg, /*allowNonlinear=*/false)) {
                localAsserts = state.pathAsserts;
                localAsserts.push_back(arena_.mkGe(exprTerm, arena_.mkZero()));
                assertsPtr = &localAsserts;
            }
        }

        TermId inRange = arena_.mkAnd(arena_.mkGe(exprTerm, arena_.mkInt(kI64Min)),
                                      arena_.mkLe(exprTerm, arena_.mkInt(kI64Max)));
        vc_.prove(arena_, *assertsPtr, inRange, fn_.name, hir::Z3ObligationKind::IndexOverflow,
                  (inIndexExpr_ > 0 ? "index/offset " : "signed arithmetic ") + opDesc +
                      " must not overflow 64-bit signed integer range",
                  "rewrite midpoint as `lo + (hi - lo) / 2` or bound operands before arithmetic",
                  span);
    }

    // Exact C/LLVM truncation-toward-zero integer division & remainder (fixes Euclidean mod gap
    // for negative dividends!) plus division-by-zero & signed INT_MIN / -1 trap checks (E4017).
    TermId evalTruncDivMod(TermId lhs, TermId rhs, TypeId tid, bool isDiv, Span span,
                           const SymState &state) {
        summary_.canTrap = true;
        vc_.prove(arena_, state.pathAsserts, arena_.mkNe(rhs, arena_.mkZero()), fn_.name,
                  hir::Z3ObligationKind::IndexDivZero,
                  "integer division/remainder requires a provably non-zero divisor",
                  "guard the operation with `if divisor != 0 { ... }`", span);

        if (program_.types.isSignedInt(tid)) {
            int64_t minVal = kI64Min;
            if (tid == TypeRegistry::kI8) minVal = -128;
            else if (tid == TypeRegistry::kI16) minVal = -32768;
            else if (tid == TypeRegistry::kI32) minVal = -2147483648LL;
            TermId notMinDivNeg1 =
                arena_.mkNot(arena_.mkAnd(arena_.mkEq(lhs, arena_.mkInt(minVal)),
                                          arena_.mkEq(rhs, arena_.mkInt(-1))));
            vc_.prove(arena_, state.pathAsserts, notMinDivNeg1, fn_.name,
                      hir::Z3ObligationKind::IndexOverflow,
                      "signed division/remainder must not compute INT_MIN / -1",
                      "ensure dividend != MIN or divisor != -1 before dividing", span);
        }

        // 1. Constant folding (exact C++ truncation toward zero)
        int64_t ca = 0, cb = 0;
        if (arena_.isConstInt(lhs, ca) && arena_.isConstInt(rhs, cb) && cb != 0 &&
            !(ca == kI64Min && cb == -1)) {
            return arena_.mkInt(isDiv ? (ca / cb) : (ca % cb));
        }

        // 2. Fast path: if `lhs >= 0 && rhs > 0` AND `rhs` is constant, Euclidean div/mod is
        // exact pure QF_LIA! For symbolic `rhs`, fall through to step 4 so the linear remainder
        // bound `|r| < |rhs|` stays pure QF_LIA (proves Euclidean `gcd` termination in <1ms!).
        if (arena_.isConstInt(rhs, cb) && cb > 0 &&
            vc_.queryUnsat(arena_, state.pathAsserts, arena_.mkGe(lhs, arena_.mkZero()))) {
            return isDiv ? arena_.mkDiv(lhs, rhs) : arena_.mkMod(lhs, rhs);
        }

        // 3. Exact pure QF_LIA piecewise truncation formula for any constant divisor `cb != 0`!
        if (arena_.isConstInt(rhs, cb) && cb != 0 && cb != kI64Min) {
            const int64_t absC = (cb > 0) ? cb : -cb;
            TermId cTerm = arena_.mkInt(absC);
            if (isDiv) {
                TermId posQ = arena_.mkDiv(lhs, cTerm);
                TermId negQ = arena_.mkNeg(arena_.mkDiv(arena_.mkNeg(lhs), cTerm));
                TermId magQ = arena_.mkIte(arena_.mkGe(lhs, arena_.mkZero()), posQ, negQ);
                return (cb > 0) ? magQ : arena_.mkNeg(magQ);
            }
            TermId posR = arena_.mkMod(lhs, cTerm);
            TermId negR = arena_.mkNeg(arena_.mkMod(arena_.mkNeg(lhs), cTerm));
            return arena_.mkIte(arena_.mkGe(lhs, arena_.mkZero()), posR, negR);
        }

        // 4. General symbolic divisor: emit pure linear remainder bounds separately from nonlinear
        // `lhs == rhs * q + r` so CEGAR's QF_LIA pass sees `|r| < |rhs|` directly!
        TermId q = arena_.mkSym(SmtSort::Int, "tdiv", false);
        TermId r = arena_.mkSym(SmtSort::Int, "tmod", false);
        addTypeAxioms(q, tid);
        addTypeAxioms(r, tid);
        TermId eqDef = arena_.mkEq(lhs, arena_.mkAdd(arena_.mkMul(rhs, q), r));
        TermId rPosPos = arena_.mkImplies(
            arena_.mkAnd(arena_.mkGe(lhs, arena_.mkZero()), arena_.mkGt(rhs, arena_.mkZero())),
            arena_.mkAnd(arena_.mkGe(r, arena_.mkZero()), arena_.mkLt(r, rhs)));
        TermId rPosNeg = arena_.mkImplies(
            arena_.mkAnd(arena_.mkGe(lhs, arena_.mkZero()), arena_.mkLt(rhs, arena_.mkZero())),
            arena_.mkAnd(arena_.mkGe(r, arena_.mkZero()), arena_.mkLt(r, arena_.mkNeg(rhs))));
        TermId rNegPos = arena_.mkImplies(
            arena_.mkAnd(arena_.mkLt(lhs, arena_.mkZero()), arena_.mkGt(rhs, arena_.mkZero())),
            arena_.mkAnd(arena_.mkGt(r, arena_.mkNeg(rhs)), arena_.mkLe(r, arena_.mkZero())));
        TermId rNegNeg = arena_.mkImplies(
            arena_.mkAnd(arena_.mkLt(lhs, arena_.mkZero()), arena_.mkLt(rhs, arena_.mkZero())),
            arena_.mkAnd(arena_.mkGt(r, rhs), arena_.mkLe(r, arena_.mkZero())));
        TermId linearBoundsAx =
            arena_.mkAnd(rPosPos, arena_.mkAnd(rPosNeg, arena_.mkAnd(rNegPos, rNegNeg)));
        if (isDiv) {
            arena_.addSymAxiom(q, linearBoundsAx);
            arena_.addSymAxiom(q, eqDef);
            return q;
        }
        arena_.addSymAxiom(r, linearBoundsAx);
        arena_.addSymAxiom(r, eqDef);
        return r;
    }

    // Verify local arithmetic sub-terms feeding an index/slice/pointer-offset expression
    // (such as `mid := (lo + hi) / 2` or `i * cols + j`) while respecting `Ite` branch guards,
    // never traversing into boolean conditions, and bounding depth to avoid walking unrelated
    // program-history DAGs.
    void checkTermArithOverflow(TermId root, Span span, const SymState &state) {
        if (root == kInvalidTerm || vc_.budgetExhausted()) return;
        struct ArithFrame {
            TermId term = kInvalidTerm;
            uint32_t depth = 0;
            std::vector<TermId> extraGuards;
        };
        constexpr uint32_t kMaxArithDepth = 3U;
        constexpr uint32_t kMaxChecksPerIndex = 6U;
        std::vector<ArithFrame> stack;
        stack.push_back(ArithFrame{root, 0U, {}});
        std::unordered_set<TermId> visited;
        uint32_t checksIssued = 0U;
        while (!stack.empty() && checksIssued < kMaxChecksPerIndex && !vc_.budgetExhausted()) {
            ArithFrame cur = std::move(stack.back());
            stack.pop_back();
            if (cur.term == kInvalidTerm || cur.term >= arena_.nodeCount() ||
                cur.depth > kMaxArithDepth || !visited.insert(cur.term).second) {
                continue;
            }
            // Copy node by value: mkAnd/mkGe/mkLe below can reallocate `arena_.nodes_`.
            const SmtNode n = arena_.node(cur.term);
            if (n.op == SmtOp::Add || n.op == SmtOp::Sub || n.op == SmtOp::Mul ||
                n.op == SmtOp::Neg) {
                ++checksIssued;
                const char *opName = (n.op == SmtOp::Add)   ? "addition"
                                     : (n.op == SmtOp::Sub) ? "subtraction"
                                     : (n.op == SmtOp::Mul) ? "multiplication"
                                                            : "negation";
                TermId inRange = arena_.mkAnd(arena_.mkGe(cur.term, arena_.mkInt(kI64Min)),
                                              arena_.mkLe(cur.term, arena_.mkInt(kI64Max)));
                if (cur.extraGuards.empty()) {
                    vc_.prove(arena_, state.pathAsserts, inRange, fn_.name,
                              hir::Z3ObligationKind::IndexOverflow,
                              std::string("index/offset ") + opName +
                                  " must not overflow 64-bit signed integer range",
                              "rewrite midpoint as `lo + (hi - lo) / 2` or bound operands before "
                              "arithmetic",
                              span);
                } else {
                    std::vector<TermId> guardedAsserts = state.pathAsserts;
                    guardedAsserts.insert(guardedAsserts.end(), cur.extraGuards.begin(),
                                          cur.extraGuards.end());
                    vc_.prove(arena_, guardedAsserts, inRange, fn_.name,
                              hir::Z3ObligationKind::IndexOverflow,
                              std::string("index/offset ") + opName +
                                  " must not overflow 64-bit signed integer range",
                              "rewrite midpoint as `lo + (hi - lo) / 2` or bound operands before "
                              "arithmetic",
                              span);
                }
                if (cur.depth < kMaxArithDepth) {
                    if (n.a != kInvalidTerm) {
                        stack.push_back(ArithFrame{n.a, cur.depth + 1U, cur.extraGuards});
                    }
                    if (n.b != kInvalidTerm) {
                        stack.push_back(ArithFrame{n.b, cur.depth + 1U, cur.extraGuards});
                    }
                }
            } else if (n.op == SmtOp::Div || n.op == SmtOp::Mod || n.op == SmtOp::BitAnd ||
                       n.op == SmtOp::BitOr || n.op == SmtOp::BitXor || n.op == SmtOp::BitShl ||
                       n.op == SmtOp::BitAShr) {
                if (cur.depth < kMaxArithDepth) {
                    if (n.a != kInvalidTerm) {
                        stack.push_back(ArithFrame{n.a, cur.depth + 1U, cur.extraGuards});
                    }
                    if (n.b != kInvalidTerm) {
                        stack.push_back(ArithFrame{n.b, cur.depth + 1U, cur.extraGuards});
                    }
                }
            } else if (n.op == SmtOp::Ite && cur.depth < kMaxArithDepth) {
                // Propagate the `ite` branch guard into value arms and never inspect the
                // boolean condition `n.a` as an index arithmetic term!
                if (n.b != kInvalidTerm) {
                    std::vector<TermId> gThen = cur.extraGuards;
                    if (n.a != kInvalidTerm) gThen.push_back(n.a);
                    stack.push_back(ArithFrame{n.b, cur.depth + 1U, std::move(gThen)});
                }
                if (n.c != kInvalidTerm) {
                    std::vector<TermId> gElse = cur.extraGuards;
                    if (n.a != kInvalidTerm) gElse.push_back(arena_.mkNot(n.a));
                    stack.push_back(ArithFrame{n.c, cur.depth + 1U, std::move(gElse)});
                }
            }
        }
    }

    // Advanced Octagonal Houdini invariant synthesizer + linear ranking termination prover
    // + Z3 two-iteration LoopCarriedIndep data-race prover.
    SymVal verifyLoop(const hir::LoopExpr &loop, TypeId loopResultType, Span loopSpan,
                      SymState &state) {
        summary_.hasLoop = true;
        std::unordered_set<hir::LocalId> modified;
        bool hasBreak = false;
        collectModifiedLocals(loop.body.get(), modified, hasBreak);
        collectModifiedLocals(loop.condition.get(), modified, hasBreak);

        // Snapshot pre-loop symbolic values for all modified locals.
        std::vector<hir::LocalId> modList(modified.begin(), modified.end());
        std::sort(modList.begin(), modList.end());
        std::unordered_map<hir::LocalId, SymVal> preVals;
        for (hir::LocalId lid : modList) {
            if (lid < state.locals.size()) {
                preVals[lid] = state.locals[lid];
            }
        }

        // Create fresh symbolic state for the arbitrary loop iteration.
        SymState loopBase = state;
        // Conservatively havoc mutable array contents that may be written inside the loop
        // (preserving read-only array/slice contents so lookup-table indexing stays exact!).
        std::unordered_set<TermId> writtenArrayObjs;
        std::function<void(const hir::Expr *)> findWrittenArrays = [&](const hir::Expr *e) {
            if (!e) return;
            auto markObj = [&](const hir::Expr *baseExpr) {
                if (!baseExpr) return;
                if (auto *lr = std::get_if<hir::LocalRef>(&baseExpr->node)) {
                    if (lr->local < state.locals.size() && state.locals[lr->local].ptr.valid &&
                        state.locals[lr->local].ptr.obj != kInvalidTerm) {
                        writtenArrayObjs.insert(state.locals[lr->local].ptr.obj);
                    }
                } else if (auto *po = std::get_if<hir::PtrOffsetExpr>(&baseExpr->node)) {
                    if (auto *plr = std::get_if<hir::LocalRef>(&po->base->node)) {
                        if (plr->local < state.locals.size() &&
                            state.locals[plr->local].ptr.valid &&
                            state.locals[plr->local].ptr.obj != kInvalidTerm) {
                            writtenArrayObjs.insert(state.locals[plr->local].ptr.obj);
                        }
                    }
                } else if (auto *sp = std::get_if<hir::SlicePropExpr>(&baseExpr->node)) {
                    if (auto *slr = std::get_if<hir::LocalRef>(&sp->base->node)) {
                        if (slr->local < state.locals.size() &&
                            state.locals[slr->local].ptr.valid &&
                            state.locals[slr->local].ptr.obj != kInvalidTerm) {
                            writtenArrayObjs.insert(state.locals[slr->local].ptr.obj);
                        }
                    }
                }
            };
            std::visit(
                [&](const auto &nd) {
                    using T = std::decay_t<decltype(nd)>;
                    if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (nd.target) {
                            if (auto *ix = std::get_if<hir::IndexExpr>(&nd.target->node)) {
                                markObj(ix->base.get());
                            } else if (auto *dr = std::get_if<hir::DerefExpr>(&nd.target->node)) {
                                markObj(dr->operand.get());
                            }
                        }
                        findWrittenArrays(nd.value.get());
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        if ((nd.kind == hir::IntrinsicKind::PtrWrite ||
                             nd.kind == hir::IntrinsicKind::PtrWriteUnaligned ||
                             nd.kind == hir::IntrinsicKind::PtrWriteVolatile ||
                             nd.kind == hir::IntrinsicKind::PtrWriteNonTemporal ||
                             nd.kind == hir::IntrinsicKind::MemCopy ||
                             nd.kind == hir::IntrinsicKind::MemMove ||
                             nd.kind == hir::IntrinsicKind::MemSet ||
                             nd.kind == hir::IntrinsicKind::MemZeroSecure ||
                             nd.kind == hir::IntrinsicKind::SimdStore ||
                             nd.kind == hir::IntrinsicKind::SimdStoreUnaligned ||
                             nd.kind == hir::IntrinsicKind::SimdStoreNonTemporal ||
                             nd.kind == hir::IntrinsicKind::SimdScatter ||
                             nd.kind == hir::IntrinsicKind::AtomicStoreSeqCst ||
                             nd.kind == hir::IntrinsicKind::AtomicStoreRelease ||
                             nd.kind == hir::IntrinsicKind::AtomicStoreRelaxed ||
                             nd.kind == hir::IntrinsicKind::AtomicCasSeqCst ||
                             nd.kind == hir::IntrinsicKind::AtomicXchgSeqCst ||
                             nd.kind == hir::IntrinsicKind::AtomicFetchAdd ||
                             nd.kind == hir::IntrinsicKind::AtomicFetchSub ||
                             nd.kind == hir::IntrinsicKind::AtomicFetchAnd ||
                             nd.kind == hir::IntrinsicKind::AtomicFetchOr ||
                             nd.kind == hir::IntrinsicKind::AtomicFetchXor) &&
                            !nd.args.empty()) {
                            markObj(nd.args[0].get());
                        }
                        for (const auto &a : nd.args) findWrittenArrays(a.get());
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        for (const auto &a : nd.args) {
                            if (a && ((program_.types.isSlice(a->type) &&
                                       program_.types.get(a->type).sliceInfo.isMutable) ||
                                      (program_.types.isPointer(a->type) &&
                                       program_.types.get(a->type).ptrInfo.isMutable))) {
                                markObj(a.get());
                            }
                            findWrittenArrays(a.get());
                        }
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : nd.stmts) {
                            if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                                findWrittenArrays(bs->init.get());
                            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                findWrittenArrays(es->expr.get());
                            }
                        }
                        findWrittenArrays(nd.tail.get());
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        findWrittenArrays(nd.thenBranch.get());
                        findWrittenArrays(nd.elseBranch.get());
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        findWrittenArrays(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        findWrittenArrays(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : nd.arms) findWrittenArrays(arm.body.get());
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        for (const auto &arm : nd.arms) findWrittenArrays(arm.body.get());
                    }
                },
                e->node);
        };
        findWrittenArrays(loop.body.get());
        // Snapshot pre-loop array element ranges before havoc so we can synthesize
        // quantified array-content range invariants across initializing loops!
        std::unordered_map<TermId, ArrayElemRange> preArrRanges = state.arrElemRange;
        for (TermId oid : writtenArrayObjs) {
            havocArrayAliasAware(oid, loopBase, "arr_loop");
        }

        std::unordered_map<hir::LocalId, TermId> iterIntSyms;
        struct PtrStepSym {
            hir::LocalId lid;
            TermId offSym;
            TermId preOff;
        };
        std::vector<PtrStepSym> iterPtrSyms;
        std::unordered_map<hir::LocalId, TermId> iterBoolSyms;

        // Synthesize candidate inductive invariants for Octagonal + Implicational Houdini refinement.
        struct CandidateInv {
            TermId preFormula = kInvalidTerm;
            std::function<TermId(const SymState &)> buildPost;
            bool active = true;
            bool kIndEligible = false; // Eligible for 2-step k-induction under `--z3-deep`
        };
        std::vector<CandidateInv> candidates;

        // Collect locals actually referenced by this loop (plus whether the loop contains any
        // function calls) so we avoid generating useless invariant bounds for dozens of unrelated
        // outer locals and avoid O(R^depth) nested Houdini blowup!
        std::unordered_set<hir::LocalId> referencedLocals;
        bool loopHasCall = false;
        std::function<void(const hir::Expr *)> scanLoopRefs = [&](const hir::Expr *e) {
            if (!e) return;
            std::visit(
                [&](const auto &nd) {
                    using T = std::decay_t<decltype(nd)>;
                    if constexpr (std::is_same_v<T, hir::LocalRef>) {
                        referencedLocals.insert(nd.local);
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        loopHasCall = true;
                        for (const auto &a : nd.args) scanLoopRefs(a.get());
                    } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                        loopHasCall = true;
                        scanLoopRefs(nd.callee.get());
                        for (const auto &a : nd.args) scanLoopRefs(a.get());
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : nd.stmts) {
                            if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                                scanLoopRefs(bs->init.get());
                            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                scanLoopRefs(es->expr.get());
                            } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                                scanLoopRefs(ds->action.get());
                            }
                        }
                        scanLoopRefs(nd.tail.get());
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        scanLoopRefs(nd.condition.get());
                        scanLoopRefs(nd.thenBranch.get());
                        scanLoopRefs(nd.elseBranch.get());
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        scanLoopRefs(nd.condition.get());
                        scanLoopRefs(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        scanLoopRefs(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : nd.arms) {
                            scanLoopRefs(arm.condition.get());
                            scanLoopRefs(arm.body.get());
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        scanLoopRefs(nd.subject.get());
                        for (const auto &arm : nd.arms) scanLoopRefs(arm.body.get());
                    } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                        scanLoopRefs(nd.lhs.get());
                        scanLoopRefs(nd.rhs.get());
                    } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        scanLoopRefs(nd.target.get());
                        scanLoopRefs(nd.value.get());
                    } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                        scanLoopRefs(nd.operand.get());
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        scanLoopRefs(nd.operand.get());
                    } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                        scanLoopRefs(nd.operand.get());
                    } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                        scanLoopRefs(nd.expr.get());
                    } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                        scanLoopRefs(nd.base.get());
                        scanLoopRefs(nd.index.get());
                    } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                        scanLoopRefs(nd.base.get());
                        scanLoopRefs(nd.start.get());
                        scanLoopRefs(nd.end.get());
                    } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                        scanLoopRefs(nd.base.get());
                    } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                        scanLoopRefs(nd.base.get());
                    } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                        scanLoopRefs(nd.base.get());
                    } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                        scanLoopRefs(nd.base.get());
                        scanLoopRefs(nd.offset.get());
                    } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                        for (const auto &a : nd.args) scanLoopRefs(a.get());
                    } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                        scanLoopRefs(nd.arg0.get());
                        scanLoopRefs(nd.arg1.get());
                    } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                        scanLoopRefs(nd.value.get());
                    } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                        scanLoopRefs(nd.value.get());
                    } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                        scanLoopRefs(nd.indexExpr.get());
                        for (const auto &arm : nd.arms) scanLoopRefs(arm.body.get());
                    } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                        scanLoopRefs(nd.target.get());
                    } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                        for (const auto &i : nd.inputs) scanLoopRefs(i.get());
                    } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr>) {
                        scanLoopRefs(nd.condition.get());
                    } else if constexpr (std::is_same_v<T, hir::ContractPredExpr>) {
                        for (const auto &a : nd.args) scanLoopRefs(a.get());
                    } else if constexpr (std::is_same_v<T, hir::ForallExpr>) {
                        scanLoopRefs(nd.start.get());
                        scanLoopRefs(nd.end.get());
                        scanLoopRefs(nd.body.get());
                    }
                },
                e->node);
        };
        scanLoopRefs(loop.condition.get());
        scanLoopRefs(loop.body.get());

        // True when evaluating an inner loop inside an outer loop's Houdini trial OR during
        // Pass 1 call-site collection: use fast lightweight invariant synthesis to eliminate
        // exponential O(R^depth) nested Houdini blowup and avoid paying full Houdini cost twice!
        const bool fastNestedTrial = inHoudiniTrial_ || collectCallSites_;

        // Precisely collect which record fields are actually assigned inside this loop so
        // unmodified fields of large structs (e.g., 20-field VM/CPU state records) are preserved
        // identically without creating O(F^2) spurious Houdini symbols and Z3 queries!
        std::unordered_map<hir::LocalId, std::unordered_set<uint32_t>> modRecFields;
        std::unordered_set<hir::LocalId> wholeRecMod;
        std::function<void(const hir::Expr *)> scanModRecFields = [&](const hir::Expr *e) {
            if (!e) return;
            std::visit(
                [&](const auto &nd) {
                    using T = std::decay_t<decltype(nd)>;
                    if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (nd.target) {
                            if (const auto *fa = std::get_if<hir::FieldAccessExpr>(&nd.target->node)) {
                                if (!fa->autoDeref && fa->base) {
                                    if (const auto *lr = std::get_if<hir::LocalRef>(&fa->base->node)) {
                                        modRecFields[lr->local].insert(fa->fieldIndex);
                                    }
                                }
                            } else if (const auto *lr = std::get_if<hir::LocalRef>(&nd.target->node)) {
                                wholeRecMod.insert(lr->local);
                            }
                        }
                        scanModRecFields(nd.value.get());
                    } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                        if (nd.operand) {
                            if (const auto *lr = std::get_if<hir::LocalRef>(&nd.operand->node)) {
                                wholeRecMod.insert(lr->local);
                            } else if (const auto *fa =
                                           std::get_if<hir::FieldAccessExpr>(&nd.operand->node)) {
                                if (!fa->autoDeref && fa->base) {
                                    if (const auto *blr =
                                            std::get_if<hir::LocalRef>(&fa->base->node)) {
                                        modRecFields[blr->local].insert(fa->fieldIndex);
                                    }
                                }
                            }
                        }
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : nd.stmts) {
                            if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                                scanModRecFields(bs->init.get());
                            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                scanModRecFields(es->expr.get());
                            }
                        }
                        scanModRecFields(nd.tail.get());
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        scanModRecFields(nd.condition.get());
                        scanModRecFields(nd.thenBranch.get());
                        scanModRecFields(nd.elseBranch.get());
                    } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                        scanModRecFields(nd.condition.get());
                        scanModRecFields(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : nd.arms) {
                            scanModRecFields(arm.condition.get());
                            scanModRecFields(arm.body.get());
                        }
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        scanModRecFields(nd.subject.get());
                        for (const auto &arm : nd.arms) scanModRecFields(arm.body.get());
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        scanModRecFields(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                        for (const auto &a : nd.args) scanModRecFields(a.get());
                    }
                },
                e->node);
        };
        scanModRecFields(loop.body.get());

        // Collect loop-invariant upper bounds relevant to this loop: prioritize guard/break
        // comparison bounds first, then referenced slice lengths and referenced unmodified locals.
        const size_t maxInvBounds = fastNestedTrial ? 4U : (vc_.options().deepMode ? 18U : 10U);
        std::vector<TermId> invariantBounds;
        auto pushInvBound = [&](TermId b) {
            if (b == kInvalidTerm || invariantBounds.size() >= maxInvBounds) return;
            if (std::find(invariantBounds.begin(), invariantBounds.end(), b) ==
                invariantBounds.end()) {
                invariantBounds.push_back(b);
            }
        };
        // Extract constant and loop-invariant comparison bounds directly from `loop.condition`
        // and top-level `if cond { break }` guards!
        std::vector<const hir::BinaryExpr *> guardComparisons;
        std::function<void(const hir::Expr *)> collectGuardCmps = [&](const hir::Expr *ce) {
            if (!ce) return;
            if (auto *be = std::get_if<hir::BinaryExpr>(&ce->node)) {
                if (be->op == ast::BinaryOp::LogAnd || be->op == ast::BinaryOp::LogOr) {
                    collectGuardCmps(be->lhs.get());
                    collectGuardCmps(be->rhs.get());
                } else if (be->op == ast::BinaryOp::Lt || be->op == ast::BinaryOp::Le ||
                           be->op == ast::BinaryOp::Gt || be->op == ast::BinaryOp::Ge ||
                           be->op == ast::BinaryOp::Ne) {
                    guardComparisons.push_back(be);
                }
            }
        };
        if (loop.condition) {
            collectGuardCmps(loop.condition.get());
        }
        // Also collect `if cond { break }` guards from infinite `loop { ... }` bodies!
        std::vector<const hir::BinaryExpr *> breakNegCmps;
        if (loop.body) {
            if (auto *blk = std::get_if<hir::BlockExpr>(&loop.body->node)) {
                for (const auto &st : blk->stmts) {
                    const hir::Expr *se = nullptr;
                    if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) se = es->expr.get();
                    if (!se) continue;
                    if (auto *ife = std::get_if<hir::IfExpr>(&se->node)) {
                        bool thenIsBreak = false;
                        if (ife->thenBranch) {
                            if (std::holds_alternative<hir::BreakExpr>(ife->thenBranch->node)) {
                                thenIsBreak = true;
                            } else if (auto *tb = std::get_if<hir::BlockExpr>(
                                           &ife->thenBranch->node)) {
                                if (tb->tail &&
                                    std::holds_alternative<hir::BreakExpr>(tb->tail->node)) {
                                    thenIsBreak = true;
                                } else if (!tb->stmts.empty()) {
                                    if (auto *bes = std::get_if<hir::ExprStmt>(
                                            &tb->stmts.back().node)) {
                                        if (bes->expr && std::holds_alternative<hir::BreakExpr>(
                                                             bes->expr->node)) {
                                            thenIsBreak = true;
                                        }
                                    }
                                }
                            }
                        }
                        if (thenIsBreak && ife->condition) {
                            if (auto *be = std::get_if<hir::BinaryExpr>(&ife->condition->node)) {
                                if (be->op == ast::BinaryOp::Lt || be->op == ast::BinaryOp::Le ||
                                    be->op == ast::BinaryOp::Gt || be->op == ast::BinaryOp::Ge ||
                                    be->op == ast::BinaryOp::Eq) {
                                    breakNegCmps.push_back(be);
                                }
                            }
                        }
                    }
                }
            }
        }
        auto extractInvTermFromExpr = [&](const hir::Expr *e) -> TermId {
            if (!e) return kInvalidTerm;
            if (auto *ic = std::get_if<hir::IntConst>(&e->node)) {
                if (program_.types.isSignedInt(e->type) ||
                    ic->bits <= static_cast<uint64_t>(kI64Max)) {
                    return arena_.mkInt(static_cast<int64_t>(ic->bits));
                }
                return kInvalidTerm;
            }
            std::unordered_set<hir::LocalId> touched;
            bool dummyBrk = false;
            collectModifiedLocals(e, touched, dummyBrk);
            // Check if expression depends on any loop-modified local.
            bool dependsOnMod = false;
            std::function<void(const hir::Expr *)> checkDep = [&](const hir::Expr *cur) {
                if (!cur || dependsOnMod) return;
                if (auto *lr = std::get_if<hir::LocalRef>(&cur->node)) {
                    if (modified.count(lr->local) != 0) dependsOnMod = true;
                } else if (auto *be = std::get_if<hir::BinaryExpr>(&cur->node)) {
                    checkDep(be->lhs.get());
                    checkDep(be->rhs.get());
                } else if (auto *sp = std::get_if<hir::SlicePropExpr>(&cur->node)) {
                    checkDep(sp->base.get());
                } else if (auto *fa = std::get_if<hir::FieldAccessExpr>(&cur->node)) {
                    checkDep(fa->base.get());
                } else if (auto *ue = std::get_if<hir::UnaryExpr>(&cur->node)) {
                    checkDep(ue->operand.get());
                }
            };
            checkDep(e);
            if (dependsOnMod) return kInvalidTerm;
            const bool savedSil = vc_.isSilent();
            vc_.setSilent(true);
            SymState tmpSt = state;
            TermId t = evalExpr(e, tmpSt).intVal;
            vc_.setSilent(savedSil);
            return t;
        };
        for (const hir::BinaryExpr *be : guardComparisons) {
            pushInvBound(extractInvTermFromExpr(be->lhs.get()));
            pushInvBound(extractInvTermFromExpr(be->rhs.get()));
        }
        for (const hir::BinaryExpr *be : breakNegCmps) {
            pushInvBound(extractInvTermFromExpr(be->lhs.get()));
            pushInvBound(extractInvTermFromExpr(be->rhs.get()));
        }
        // Add referenced slice lengths, referenced unmodified integer locals, and referenced
        // immutable record fields (plus any slice parameters used after the loop).
        for (size_t i = 0; i < state.locals.size() && invariantBounds.size() < maxInvBounds; ++i) {
            const hir::LocalId lid = static_cast<hir::LocalId>(i);
            if (modified.count(lid) != 0) continue;
            const bool isRef = (referencedLocals.count(lid) != 0);
            if (state.locals[i].ptr.valid && state.locals[i].ptr.len != kInvalidTerm &&
                (isRef || fn_.locals[i].isParam)) {
                pushInvBound(state.locals[i].ptr.len);
            } else if (!isRef) {
                continue;
            } else if (program_.types.isConcreteInt(fn_.locals[i].type) &&
                       state.locals[i].intVal != kInvalidTerm) {
                pushInvBound(state.locals[i].intVal);
            } else if (!state.locals[i].fields.empty()) {
                for (const auto &[fi, fv] : state.locals[i].fields) {
                    (void)fi;
                    if (fv && fv->intVal != kInvalidTerm) pushInvBound(fv->intVal);
                    if (fv && fv->ptr.valid && fv->ptr.len != kInvalidTerm) {
                        pushInvBound(fv->ptr.len);
                    }
                }
            }
        }

        // Scan loop body for non-unit constant strides (`v += S`, `v -= S`, `v = v + S` with
        // `S in {2, 4, 8, 16}`) so modular parity/alignment candidates `(v - preV) % S == 0` are
        // ONLY emitted for variables that genuinely step by `S` (zero wasted `mod` constraints on
        // unit-stride loops!).
        std::unordered_map<hir::LocalId, std::vector<int64_t>> detectedStrides;
        std::function<void(const hir::Expr *)> scanStrides = [&](const hir::Expr *e) {
            if (!e) return;
            auto recordStep = [&](hir::LocalId lid, int64_t step) {
                if (step < 0 && step != kI64Min) step = -step;
                if (step == 2 || step == 4 || step == 8 || step == 16) {
                    auto &vec = detectedStrides[lid];
                    if (std::find(vec.begin(), vec.end(), step) == vec.end()) {
                        vec.push_back(step);
                    }
                }
            };
            std::visit(
                [&](const auto &nd) {
                    using T = std::decay_t<decltype(nd)>;
                    if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                        if (nd.target && nd.value) {
                            if (auto *lr = std::get_if<hir::LocalRef>(&nd.target->node)) {
                                if (nd.op == ast::AssignOp::AddAssign ||
                                    nd.op == ast::AssignOp::SubAssign) {
                                    if (auto *ic = std::get_if<hir::IntConst>(&nd.value->node)) {
                                        recordStep(lr->local, static_cast<int64_t>(ic->bits));
                                    }
                                } else if (nd.op == ast::AssignOp::Assign) {
                                    if (auto *be = std::get_if<hir::BinaryExpr>(&nd.value->node)) {
                                        if (be->op == ast::BinaryOp::Add ||
                                            be->op == ast::BinaryOp::Sub) {
                                            if (auto *ic = std::get_if<hir::IntConst>(&be->rhs->node)) {
                                                recordStep(lr->local, static_cast<int64_t>(ic->bits));
                                            } else if (be->op == ast::BinaryOp::Add) {
                                                if (auto *lic = std::get_if<hir::IntConst>(&be->lhs->node)) {
                                                    recordStep(lr->local,
                                                               static_cast<int64_t>(lic->bits));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        scanStrides(nd.value.get());
                    } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                        for (const auto &st : nd.stmts) {
                            if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                                scanStrides(bs->init.get());
                            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                                scanStrides(es->expr.get());
                            }
                        }
                        scanStrides(nd.tail.get());
                    } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                        scanStrides(nd.thenBranch.get());
                        scanStrides(nd.elseBranch.get());
                    } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                        scanStrides(nd.body.get());
                    } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                        for (const auto &arm : nd.arms) scanStrides(arm.body.get());
                    } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                        for (const auto &arm : nd.arms) scanStrides(arm.body.get());
                    }
                },
                e->node);
        };
        scanStrides(loop.body.get());

        auto candHoldsAtEntry = [&](TermId f) -> bool {
            if (arena_.sliceForGoal(state.pathAsserts, f).triviallyProved) return true;
            if (collectCallSites_) return false;
            return vc_.queryUnsat(arena_, state.pathAsserts, f, /*allowNonlinear=*/false,
                                  /*allowBv=*/false);
        };

        for (hir::LocalId lid : modList) {
            if (lid >= fn_.locals.size()) continue;
            const auto &decl = fn_.locals[lid];
            const SymVal &pre = preVals[lid];
            if (program_.types.isConcreteInt(decl.type) && pre.intVal != kInvalidTerm) {
                TermId sym = arena_.mkSym(SmtSort::Int, decl.name, /*userVisible=*/true);
                addTypeAxioms(sym, decl.type);
                loopBase.locals[lid].intVal = sym;
                loopBase.locals[lid].type = decl.type;
                iterIntSyms[lid] = sym;

                const TermId preV = pre.intVal;
                // Candidate 1: Monotone lower bound `v >= v_init`
                candidates.push_back(CandidateInv{
                    arena_.mkGe(sym, preV),
                    [this, lid, preV](const SymState &st) {
                        return (st.locals[lid].intVal != kInvalidTerm)
                                   ? arena_.mkGe(st.locals[lid].intVal, preV)
                                   : arena_.mkFalse();
                    },
                    true, true});
                // Candidate 2: Monotone upper bound `v <= v_init`
                candidates.push_back(CandidateInv{
                    arena_.mkLe(sym, preV),
                    [this, lid, preV](const SymState &st) {
                        return (st.locals[lid].intVal != kInvalidTerm)
                                   ? arena_.mkLe(st.locals[lid].intVal, preV)
                                   : arena_.mkFalse();
                    },
                    true, true});
                // Candidate 3: Non-negativity `v >= 0`, positive `v >= 1` (1-based heaps/halving),
                // and countdown lower bound `v >= -1`
                if (candHoldsAtEntry(arena_.mkGe(preV, arena_.mkZero()))) {
                    candidates.push_back(CandidateInv{
                        arena_.mkGe(sym, arena_.mkZero()),
                        [this, lid](const SymState &st) {
                            return (st.locals[lid].intVal != kInvalidTerm)
                                       ? arena_.mkGe(st.locals[lid].intVal, arena_.mkZero())
                                       : arena_.mkFalse();
                        },
                        true, true});
                }
                if (candHoldsAtEntry(arena_.mkGe(preV, arena_.mkOne()))) {
                    candidates.push_back(CandidateInv{
                        arena_.mkGe(sym, arena_.mkOne()),
                        [this, lid](const SymState &st) {
                            return (st.locals[lid].intVal != kInvalidTerm)
                                       ? arena_.mkGe(st.locals[lid].intVal, arena_.mkOne())
                                       : arena_.mkFalse();
                        },
                        true, false});
                }
                if (candHoldsAtEntry(arena_.mkGe(preV, arena_.mkInt(-1)))) {
                    candidates.push_back(CandidateInv{
                        arena_.mkGe(sym, arena_.mkInt(-1)),
                        [this, lid](const SymState &st) {
                            return (st.locals[lid].intVal != kInvalidTerm)
                                       ? arena_.mkGe(st.locals[lid].intVal, arena_.mkInt(-1))
                                       : arena_.mkFalse();
                        },
                        true, false});
                }
                // Candidate 3b: Signed `v > INT_MIN` guard (preserves non-INT_MIN precondition
                // across loops such as Euclidean `gcd` so `x % y` never traps on `INT_MIN / -1`).
                if (decl.type == TypeRegistry::kI64 &&
                    candHoldsAtEntry(arena_.mkGt(preV, arena_.mkInt(kI64Min)))) {
                    candidates.push_back(CandidateInv{
                        arena_.mkGt(sym, arena_.mkInt(kI64Min)),
                        [this, lid](const SymState &st) {
                            return (st.locals[lid].intVal != kInvalidTerm)
                                       ? arena_.mkGt(st.locals[lid].intVal, arena_.mkInt(kI64Min))
                                       : arena_.mkFalse();
                        },
                        true, false});
                }
                // Candidate 4: Octagonal upper bounds `v <= L`, strict `v < L`, and sentinel-or-
                // valid-index `v == -1 || (0 <= v < L)` (proves early-break search loops!).
                for (TermId bnd : invariantBounds) {
                    if (candHoldsAtEntry(arena_.mkLe(preV, bnd))) {
                        candidates.push_back(CandidateInv{
                            arena_.mkLe(sym, bnd),
                            [this, lid, bnd](const SymState &st) {
                                return (st.locals[lid].intVal != kInvalidTerm)
                                           ? arena_.mkLe(st.locals[lid].intVal, bnd)
                                           : arena_.mkFalse();
                            },
                            true, true});
                    }
                    if (candHoldsAtEntry(arena_.mkLt(preV, bnd))) {
                        candidates.push_back(CandidateInv{
                            arena_.mkLt(sym, bnd),
                            [this, lid, bnd](const SymState &st) {
                                return (st.locals[lid].intVal != kInvalidTerm)
                                           ? arena_.mkLt(st.locals[lid].intVal, bnd)
                                           : arena_.mkFalse();
                            },
                            true, true});
                    }
                    int64_t preC = 0;
                    if (arena_.isConstInt(preV, preC) && preC == -1) {
                        TermId preOpt = arena_.mkOr(
                            arena_.mkEq(sym, arena_.mkInt(-1)),
                            arena_.mkAnd(arena_.mkGe(sym, arena_.mkZero()), arena_.mkLt(sym, bnd)));
                        candidates.push_back(CandidateInv{
                            preOpt,
                            [this, lid, bnd](const SymState &st) {
                                TermId v = st.locals[lid].intVal;
                                if (v == kInvalidTerm) return arena_.mkFalse();
                                return arena_.mkOr(
                                    arena_.mkEq(v, arena_.mkInt(-1)),
                                    arena_.mkAnd(arena_.mkGe(v, arena_.mkZero()),
                                                 arena_.mkLt(v, bnd)));
                            },
                            true, true});
                    }
                }
                // Candidate 5: Exact stride-targeted modular parity `(v - v_init) % S == 0`
                // emitted ONLY when the loop body steps `v` by constant `S in {2, 4, 8, 16}`.
                auto strideIt = detectedStrides.find(lid);
                if (strideIt != detectedStrides.end()) {
                    for (int64_t step : strideIt->second) {
                        candidates.push_back(CandidateInv{
                            arena_.mkEq(arena_.mkMod(arena_.mkSub(sym, preV), arena_.mkInt(step)),
                                        arena_.mkZero()),
                            [this, lid, preV, step](const SymState &st) {
                                if (st.locals[lid].intVal == kInvalidTerm) return arena_.mkFalse();
                                return arena_.mkEq(
                                    arena_.mkMod(arena_.mkSub(st.locals[lid].intVal, preV),
                                                 arena_.mkInt(step)),
                                    arena_.mkZero());
                            },
                            true, false});
                    }
                }
            } else if (program_.types.isBool(decl.type) && pre.boolVal != kInvalidTerm) {
                TermId bsym = arena_.mkSym(SmtSort::Bool, decl.name, true);
                loopBase.locals[lid].boolVal = bsym;
                loopBase.locals[lid].type = decl.type;
                iterBoolSyms[lid] = bsym;
            } else if (program_.types.isSlice(decl.type) || program_.types.isStr(decl.type)) {
                SymVal fresh =
                    makeFreshTypedVal(decl.type, decl.name, true, state.localDeclDepth[lid]);
                if (pre.ptr.valid) {
                    fresh.ptr.obj = pre.ptr.obj;
                    fresh.ptr.region = pre.ptr.region;
                    fresh.ptr.live = pre.ptr.live;
                    fresh.ptr.cap = pre.ptr.cap;
                    fresh.ptr.fromParam = pre.ptr.fromParam;
                    fresh.ptr.paramIdx = pre.ptr.paramIdx;
                    TermId offSym = arena_.mkSym(SmtSort::Int, decl.name + ".off", false);
                    arena_.addSymAxiom(offSym, arena_.mkGe(offSym, arena_.mkZero()));
                    fresh.ptr.offset = offSym;
                    const TermId preCap = pre.ptr.cap;
                    candidates.push_back(CandidateInv{
                        arena_.mkLe(arena_.mkAdd(fresh.ptr.offset, fresh.ptr.len), preCap),
                        [this, lid, preCap](const SymState &st) {
                            if (!st.locals[lid].ptr.valid) return arena_.mkFalse();
                            return arena_.mkLe(
                                arena_.mkAdd(st.locals[lid].ptr.offset, st.locals[lid].ptr.len),
                                preCap);
                        },
                        true, false});
                }
                loopBase.locals[lid] = std::move(fresh);
            } else if (program_.types.isPointer(decl.type)) {
                SymVal fresh =
                    makeFreshTypedVal(decl.type, decl.name, true, state.localDeclDepth[lid]);
                if (pre.ptr.valid) {
                    const bool isRecPtr = (pointeeRecursiveRecord(decl.type) != kInvalidRecordId);
                    if (!isRecPtr) {
                        fresh.ptr.obj = pre.ptr.obj;
                        // Raw pointer stepping (`p = ptr_offset(p, k)`): model symbolic offset
                        // with Houdini bounds & coupled index invariants!
                        if (pre.ptr.offset != kInvalidTerm) {
                            TermId offSym = arena_.mkSym(SmtSort::Int, decl.name + ".off", false);
                            fresh.ptr.offset = offSym;
                            const TermId preOff = pre.ptr.offset;
                            const TermId preCap = pre.ptr.cap;
                            if (vc_.queryUnsat(arena_, state.pathAsserts,
                                               arena_.mkGe(preOff, arena_.mkZero()))) {
                                candidates.push_back(CandidateInv{
                                    arena_.mkGe(offSym, arena_.mkZero()),
                                    [this, lid](const SymState &st) {
                                        return (st.locals[lid].ptr.valid &&
                                                st.locals[lid].ptr.offset != kInvalidTerm)
                                                   ? arena_.mkGe(st.locals[lid].ptr.offset,
                                                                 arena_.mkZero())
                                                   : arena_.mkFalse();
                                    },
                                    true, true});
                            }
                            candidates.push_back(CandidateInv{
                                arena_.mkGe(offSym, preOff),
                                [this, lid, preOff](const SymState &st) {
                                    return (st.locals[lid].ptr.valid &&
                                            st.locals[lid].ptr.offset != kInvalidTerm)
                                               ? arena_.mkGe(st.locals[lid].ptr.offset, preOff)
                                               : arena_.mkFalse();
                                },
                                true, true});
                            if (preCap != kInvalidTerm &&
                                vc_.queryUnsat(arena_, state.pathAsserts,
                                               arena_.mkLe(preOff, preCap))) {
                                candidates.push_back(CandidateInv{
                                    arena_.mkLe(offSym, preCap),
                                    [this, lid, preCap](const SymState &st) {
                                        return (st.locals[lid].ptr.valid &&
                                                st.locals[lid].ptr.offset != kInvalidTerm)
                                                   ? arena_.mkLe(st.locals[lid].ptr.offset, preCap)
                                                   : arena_.mkFalse();
                                    },
                                    true, true});
                            }
                            iterPtrSyms.push_back(PtrStepSym{lid, offSym, preOff});
                        }
                    }
                    fresh.ptr.region = pre.ptr.region;
                    fresh.ptr.live = pre.ptr.live;
                    fresh.ptr.cap = pre.ptr.cap;
                    fresh.ptr.fromParam = pre.ptr.fromParam;
                    fresh.ptr.paramIdx = pre.ptr.paramIdx;
                    if (isRecPtr && pre.ptr.isAcyclicRec) {
                        fresh.ptr.isAcyclicRec = true;
                        fresh.ptr.shapeRank =
                            arena_.mkSym(SmtSort::Int, decl.name + ".rank", false);
                        arena_.addSymAxiom(fresh.ptr.shapeRank,
                                           arena_.mkGe(fresh.ptr.shapeRank, arena_.mkZero()));
                        arena_.addSymAxiom(
                            fresh.ptr.shapeRank,
                            arena_.mkImplies(fresh.ptr.nonNull,
                                             arena_.mkGe(fresh.ptr.shapeRank, arena_.mkOne())));
                        // Preserve liveness across acyclic linked-list traversal when live on entry.
                        if (vc_.queryUnsat(arena_, state.pathAsserts, pre.ptr.live)) {
                            TermId liveSym =
                                arena_.mkSym(SmtSort::Bool, decl.name + ".live", false);
                            fresh.ptr.live = liveSym;
                            candidates.push_back(CandidateInv{
                                liveSym,
                                [this, lid](const SymState &st) {
                                    return st.locals[lid].ptr.valid ? st.locals[lid].ptr.live
                                                                    : arena_.mkFalse();
                                },
                                true, false});
                        }
                    }
                    const TermId preNonNull = pre.ptr.nonNull;
                    candidates.push_back(CandidateInv{
                        preNonNull == arena_.mkTrue() ? fresh.ptr.nonNull : arena_.mkTrue(),
                        [this, lid, preNonNull](const SymState &st) {
                            if (preNonNull != arena_.mkTrue()) return arena_.mkTrue();
                            return st.locals[lid].ptr.valid ? st.locals[lid].ptr.nonNull
                                                            : arena_.mkFalse();
                        },
                        preNonNull == arena_.mkTrue(), false});
                }
                loopBase.locals[lid] = std::move(fresh);
            } else if (program_.types.get(decl.type).kind == TypeKind::Record &&
                       !pre.fields.empty()) {
                // Local record with mutated integer fields (e.g. `cursor.pos < cursor.len`):
                // preserve unmodified fields directly (0 symbols, 0 queries) and synthesize
                // Houdini bounds ONLY for fields actually modified in this loop!
                SymVal recFresh = pre;
                const RecordDef &rd =
                    program_.types.getRecord(program_.types.get(decl.type).recordId);
                const bool allFieldsMod = (wholeRecMod.count(lid) != 0);
                const auto mfIt = modRecFields.find(lid);
                std::vector<std::pair<uint32_t, TermId>> fieldSyms;
                for (uint32_t fi = 0; fi < rd.fields.size(); ++fi) {
                    if (!allFieldsMod &&
                        (mfIt == modRecFields.end() || mfIt->second.count(fi) == 0)) {
                        continue; // Field is untouched in loop -> keep exact pre-loop value!
                    }
                    auto fit = pre.fields.find(fi);
                    if (fit == pre.fields.end() || !fit->second) continue;
                    const TypeId fty = rd.fields[fi].type;
                    if (!program_.types.isConcreteInt(fty) ||
                        fit->second->intVal == kInvalidTerm) {
                        continue;
                    }
                    const TermId preF = fit->second->intVal;
                    TermId fSym = arena_.mkSym(SmtSort::Int, decl.name + "." + rd.fields[fi].name,
                                               true);
                    addTypeAxioms(fSym, fty);
                    SymVal fv = *fit->second;
                    fv.intVal = fSym;
                    recFresh.fields[fi] = std::make_shared<SymVal>(std::move(fv));
                    fieldSyms.emplace_back(fi, fSym);
                    if (fastNestedTrial) continue;

                    // `rec.f == preF` (preserves unmodified fields automatically!)
                    candidates.push_back(CandidateInv{
                        arena_.mkEq(fSym, preF),
                        [this, lid, fi, preF](const SymState &st) {
                            auto it = st.locals[lid].fields.find(fi);
                            if (it == st.locals[lid].fields.end() || !it->second ||
                                it->second->intVal == kInvalidTerm) {
                                return arena_.mkFalse();
                            }
                            return arena_.mkEq(it->second->intVal, preF);
                        },
                        true, false});
                    candidates.push_back(CandidateInv{
                        arena_.mkGe(fSym, preF),
                        [this, lid, fi, preF](const SymState &st) {
                            auto it = st.locals[lid].fields.find(fi);
                            if (it == st.locals[lid].fields.end() || !it->second ||
                                it->second->intVal == kInvalidTerm) {
                                return arena_.mkFalse();
                            }
                            return arena_.mkGe(it->second->intVal, preF);
                        },
                        true, false});
                    if (vc_.queryUnsat(arena_, state.pathAsserts,
                                       arena_.mkGe(preF, arena_.mkZero()))) {
                        candidates.push_back(CandidateInv{
                            arena_.mkGe(fSym, arena_.mkZero()),
                            [this, lid, fi](const SymState &st) {
                                auto it = st.locals[lid].fields.find(fi);
                                if (it == st.locals[lid].fields.end() || !it->second ||
                                    it->second->intVal == kInvalidTerm) {
                                    return arena_.mkFalse();
                                }
                                return arena_.mkGe(it->second->intVal, arena_.mkZero());
                            },
                            true, true});
                    }
                    for (TermId bnd : invariantBounds) {
                        if (vc_.queryUnsat(arena_, state.pathAsserts, arena_.mkLe(preF, bnd))) {
                            candidates.push_back(CandidateInv{
                                arena_.mkLe(fSym, bnd),
                                [this, lid, fi, bnd](const SymState &st) {
                                    auto it = st.locals[lid].fields.find(fi);
                                    if (it == st.locals[lid].fields.end() || !it->second ||
                                        it->second->intVal == kInvalidTerm) {
                                        return arena_.mkFalse();
                                    }
                                    return arena_.mkLe(it->second->intVal, bnd);
                                },
                                true, false});
                        }
                    }
                }
                // Cross-field ordering inside same record (`rec.pos <= rec.limit`)
                if (!fastNestedTrial && fieldSyms.size() <= 8U) {
                for (size_t a = 0; a < fieldSyms.size(); ++a) {
                    for (size_t b = 0; b < fieldSyms.size(); ++b) {
                        if (a == b) continue;
                        const uint32_t fa = fieldSyms[a].first;
                        const uint32_t fb = fieldSyms[b].first;
                        if (vc_.queryUnsat(
                                arena_, state.pathAsserts,
                                arena_.mkLe(pre.fields.at(fa)->intVal, pre.fields.at(fb)->intVal))) {
                            candidates.push_back(CandidateInv{
                                arena_.mkLe(fieldSyms[a].second, fieldSyms[b].second),
                                [this, lid, fa, fb](const SymState &st) {
                                    auto ita = st.locals[lid].fields.find(fa);
                                    auto itb = st.locals[lid].fields.find(fb);
                                    if (ita == st.locals[lid].fields.end() || !ita->second ||
                                        itb == st.locals[lid].fields.end() || !itb->second ||
                                        ita->second->intVal == kInvalidTerm ||
                                        itb->second->intVal == kInvalidTerm) {
                                        return arena_.mkFalse();
                                    }
                                    return arena_.mkLe(ita->second->intVal, itb->second->intVal);
                                },
                                true, false});
                        }
                    }
                }
                }
                loopBase.locals[lid] = std::move(recFresh);
            }
        }

        // Cross-variable coupled, implicational, octagonal, and 3-variable additive candidates:
        // 0. Coupled raw-pointer stepping invariants (`p.off - preOff == stride * (i - iPre)`)
        for (const auto &ps : iterPtrSyms) {
            const hir::LocalId lid = ps.lid;
            const TermId offSym = ps.offSym;
            const TermId preOff = ps.preOff;
            for (const auto &[iLid, iSym] : iterIntSyms) {
                const TermId iPre = preVals[iLid].intVal;
                for (int64_t stride : {1LL, 2LL, 4LL, 8LL}) {
                    const TermId scaledSym =
                        (stride == 1LL)
                            ? arena_.mkSub(iSym, iPre)
                            : arena_.mkMul(arena_.mkInt(stride), arena_.mkSub(iSym, iPre));
                    candidates.push_back(CandidateInv{
                        arena_.mkEq(arena_.mkSub(offSym, preOff), scaledSym),
                        [this, lid, preOff, iLid, iPre, stride](const SymState &st) {
                            if (!st.locals[lid].ptr.valid ||
                                st.locals[lid].ptr.offset == kInvalidTerm ||
                                st.locals[iLid].intVal == kInvalidTerm) {
                                return arena_.mkFalse();
                            }
                            TermId diff = arena_.mkSub(st.locals[iLid].intVal, iPre);
                            TermId rhs = (stride == 1LL)
                                             ? diff
                                             : arena_.mkMul(arena_.mkInt(stride), diff);
                            return arena_.mkEq(arena_.mkSub(st.locals[lid].ptr.offset, preOff),
                                               rhs);
                        },
                        true, stride == 1LL});
                }
                candidates.push_back(CandidateInv{
                    arena_.mkLe(arena_.mkSub(offSym, preOff), arena_.mkSub(iSym, iPre)),
                    [this, lid, preOff, iLid, iPre](const SymState &st) {
                        if (!st.locals[lid].ptr.valid ||
                            st.locals[lid].ptr.offset == kInvalidTerm ||
                            st.locals[iLid].intVal == kInvalidTerm) {
                            return arena_.mkFalse();
                        }
                        return arena_.mkLe(arena_.mkSub(st.locals[lid].ptr.offset, preOff),
                                           arena_.mkSub(st.locals[iLid].intVal, iPre));
                    },
                    true, false});
            }
        }

        // 1. Inclusive `for` loop invariant: `(!_for_done) => _for_cur <= _for_end`
        hir::LocalId incDoneLid = hir::kInvalidLocalId;
        hir::LocalId incCurLid = hir::kInvalidLocalId;
        TermId incEndVal = kInvalidTerm;
        for (const auto &[bLid, bSym] : iterBoolSyms) {
            if (fn_.locals[bLid].name.find("_for_done") == std::string::npos) continue;
            for (const auto &[iLid, iSym] : iterIntSyms) {
                if (fn_.locals[iLid].name.find("_for_cur") == std::string::npos) continue;
                for (const auto &endDecl : fn_.locals) {
                    if (endDecl.name.find("_for_end") != std::string::npos &&
                        endDecl.id < state.locals.size() &&
                        state.locals[endDecl.id].intVal != kInvalidTerm) {
                        const TermId endVal = state.locals[endDecl.id].intVal;
                        const TermId initCond = arena_.mkImplies(
                            arena_.mkNot(preVals[bLid].boolVal),
                            arena_.mkLe(preVals[iLid].intVal, endVal));
                        if (vc_.queryUnsat(arena_, state.pathAsserts, initCond)) {
                            incDoneLid = bLid;
                            incCurLid = iLid;
                            incEndVal = endVal;
                            candidates.push_back(CandidateInv{
                                arena_.mkImplies(arena_.mkNot(bSym), arena_.mkLe(iSym, endVal)),
                                [this, bLid, iLid, endVal](const SymState &st) {
                                    if (st.locals[bLid].boolVal == kInvalidTerm ||
                                        st.locals[iLid].intVal == kInvalidTerm) {
                                        return arena_.mkFalse();
                                    }
                                    return arena_.mkImplies(
                                        arena_.mkNot(st.locals[bLid].boolVal),
                                        arena_.mkLe(st.locals[iLid].intVal, endVal));
                                },
                                true, true});
                        }
                    }
                }
            }
        }

        // 1b. Implicational invariants (`flag => 0 <= v < L` and `!flag => v == v_init`):
        // Proves search/best-index patterns (`var found = false; var best = 0; ... if found { a[best] }`)!
        if (!fastNestedTrial && !iterBoolSyms.empty() && !iterIntSyms.empty() &&
            iterBoolSyms.size() <= 4 && iterIntSyms.size() <= 8) {
            for (const auto &[bLid, bSym] : iterBoolSyms) {
                if (fn_.locals[bLid].name.find("_for_done") != std::string::npos) continue;
                const TermId bPre = preVals[bLid].boolVal;
                for (const auto &[vLid, vSym] : iterIntSyms) {
                    const TermId vPre = preVals[vLid].intVal;
                    if (vc_.queryUnsat(arena_, state.pathAsserts,
                                       arena_.mkImplies(bPre, arena_.mkGe(vPre, arena_.mkZero())))) {
                        candidates.push_back(CandidateInv{
                            arena_.mkImplies(bSym, arena_.mkGe(vSym, arena_.mkZero())),
                            [this, bLid, vLid](const SymState &st) {
                                if (st.locals[bLid].boolVal == kInvalidTerm ||
                                    st.locals[vLid].intVal == kInvalidTerm) {
                                    return arena_.mkFalse();
                                }
                                return arena_.mkImplies(
                                    st.locals[bLid].boolVal,
                                    arena_.mkGe(st.locals[vLid].intVal, arena_.mkZero()));
                            },
                            true, true});
                    }
                    for (TermId bnd : invariantBounds) {
                        if (vc_.queryUnsat(arena_, state.pathAsserts,
                                           arena_.mkImplies(bPre, arena_.mkLt(vPre, bnd)))) {
                            candidates.push_back(CandidateInv{
                                arena_.mkImplies(bSym, arena_.mkLt(vSym, bnd)),
                                [this, bLid, vLid, bnd](const SymState &st) {
                                    if (st.locals[bLid].boolVal == kInvalidTerm ||
                                        st.locals[vLid].intVal == kInvalidTerm) {
                                        return arena_.mkFalse();
                                    }
                                    return arena_.mkImplies(st.locals[bLid].boolVal,
                                                            arena_.mkLt(st.locals[vLid].intVal, bnd));
                                },
                                true, true});
                        }
                    }
                }
            }
        }

        // 2. Coupled & Octagonal two-variable invariants (`v - v_init <= i - i_init`,
        // `v1 <= v2`, `v1 <= v2 + 1`, `v1 + v2 == v1_init + v2_init`, `v1 + v2 <= B`).
        if (!fastNestedTrial && iterIntSyms.size() >= 2 &&
            iterIntSyms.size() <= (vc_.options().deepMode ? 12U : 8U)) {
            for (const auto &[vLid, vSym] : iterIntSyms) {
                for (const auto &[iLid, iSym] : iterIntSyms) {
                    if (vLid == iLid) continue;
                    const TermId vPre = preVals[vLid].intVal;
                    const TermId iPre = preVals[iLid].intVal;
                    candidates.push_back(CandidateInv{
                        arena_.mkLe(arena_.mkSub(vSym, vPre), arena_.mkSub(iSym, iPre)),
                        [this, vLid, iLid, vPre, iPre](const SymState &st) {
                            if (st.locals[vLid].intVal == kInvalidTerm ||
                                st.locals[iLid].intVal == kInvalidTerm) {
                                return arena_.mkFalse();
                            }
                            return arena_.mkLe(arena_.mkSub(st.locals[vLid].intVal, vPre),
                                               arena_.mkSub(st.locals[iLid].intVal, iPre));
                        },
                        true, true});
                    // Direct relational ordering `v <= i` and off-by-one `v <= i + 1`
                    // (proves binary search `lo <= hi + 1`, partitioning, and sliding windows!).
                    if (vc_.queryUnsat(arena_, state.pathAsserts, arena_.mkLe(vPre, iPre))) {
                        candidates.push_back(CandidateInv{
                            arena_.mkLe(vSym, iSym),
                            [this, vLid, iLid](const SymState &st) {
                                if (st.locals[vLid].intVal == kInvalidTerm ||
                                    st.locals[iLid].intVal == kInvalidTerm) {
                                    return arena_.mkFalse();
                                }
                                return arena_.mkLe(st.locals[vLid].intVal, st.locals[iLid].intVal);
                            },
                            true, true});
                    }
                    if (vc_.queryUnsat(arena_, state.pathAsserts,
                                       arena_.mkLe(vPre, arena_.mkAdd(iPre, arena_.mkOne())))) {
                        candidates.push_back(CandidateInv{
                            arena_.mkLe(vSym, arena_.mkAdd(iSym, arena_.mkOne())),
                            [this, vLid, iLid](const SymState &st) {
                                if (st.locals[vLid].intVal == kInvalidTerm ||
                                    st.locals[iLid].intVal == kInvalidTerm) {
                                    return arena_.mkFalse();
                                }
                                return arena_.mkLe(
                                    st.locals[vLid].intVal,
                                    arena_.mkAdd(st.locals[iLid].intVal, arena_.mkOne()));
                            },
                            true, false});
                    }
                    if (vLid < iLid) {
                        // Two-pointer sum conservation `v1 + v2 == v1_init + v2_init`
                        const TermId sumInit = arena_.mkAdd(vPre, iPre);
                        candidates.push_back(CandidateInv{
                            arena_.mkEq(arena_.mkAdd(vSym, iSym), sumInit),
                            [this, vLid, iLid, sumInit](const SymState &st) {
                                if (st.locals[vLid].intVal == kInvalidTerm ||
                                    st.locals[iLid].intVal == kInvalidTerm) {
                                    return arena_.mkFalse();
                                }
                                return arena_.mkEq(
                                    arena_.mkAdd(st.locals[vLid].intVal, st.locals[iLid].intVal),
                                    sumInit);
                            },
                            true, true});
                        // Octagonal sum upper bound `v1 + v2 <= B` (merge / partitioning buffers!)
                        for (TermId bnd : invariantBounds) {
                            if (vc_.queryUnsat(arena_, state.pathAsserts,
                                               arena_.mkLe(sumInit, bnd))) {
                                candidates.push_back(CandidateInv{
                                    arena_.mkLe(arena_.mkAdd(vSym, iSym), bnd),
                                    [this, vLid, iLid, bnd](const SymState &st) {
                                        if (st.locals[vLid].intVal == kInvalidTerm ||
                                            st.locals[iLid].intVal == kInvalidTerm) {
                                            return arena_.mkFalse();
                                        }
                                        return arena_.mkLe(arena_.mkAdd(st.locals[vLid].intVal,
                                                                        st.locals[iLid].intVal),
                                                           bnd);
                                    },
                                    true, false});
                            }
                        }
                    }
                }
            }
        }

        // 2b. Three-variable additive invariants (`k == i + j` and `k <= i + j`):
        // Proves merge-sort / merge-two-slices (`while i < a.len && j < b.len { dst[k] = ...; k += 1 }`)!
        if (!fastNestedTrial && iterIntSyms.size() >= 3 &&
            iterIntSyms.size() <= (vc_.options().deepMode ? 8U : 6U)) {
            std::vector<std::pair<hir::LocalId, TermId>> ivVec(iterIntSyms.begin(),
                                                               iterIntSyms.end());
            for (size_t a = 0; a < ivVec.size(); ++a) {
                for (size_t b = a + 1; b < ivVec.size(); ++b) {
                    for (size_t c = 0; c < ivVec.size(); ++c) {
                        if (c == a || c == b) continue;
                        const hir::LocalId lA = ivVec[a].first;
                        const hir::LocalId lB = ivVec[b].first;
                        const hir::LocalId lC = ivVec[c].first;
                        const TermId preSum = arena_.mkAdd(preVals[lA].intVal, preVals[lB].intVal);
                        const TermId preC = preVals[lC].intVal;
                        if (vc_.queryUnsat(arena_, state.pathAsserts, arena_.mkEq(preC, preSum))) {
                            candidates.push_back(CandidateInv{
                                arena_.mkEq(ivVec[c].second,
                                            arena_.mkAdd(ivVec[a].second, ivVec[b].second)),
                                [this, lA, lB, lC](const SymState &st) {
                                    if (st.locals[lA].intVal == kInvalidTerm ||
                                        st.locals[lB].intVal == kInvalidTerm ||
                                        st.locals[lC].intVal == kInvalidTerm) {
                                        return arena_.mkFalse();
                                    }
                                    return arena_.mkEq(
                                        st.locals[lC].intVal,
                                        arena_.mkAdd(st.locals[lA].intVal, st.locals[lB].intVal));
                                },
                                true, true});
                        } else if (vc_.queryUnsat(arena_, state.pathAsserts,
                                                  arena_.mkLe(preC, preSum))) {
                            candidates.push_back(CandidateInv{
                                arena_.mkLe(ivVec[c].second,
                                            arena_.mkAdd(ivVec[a].second, ivVec[b].second)),
                                [this, lA, lB, lC](const SymState &st) {
                                    if (st.locals[lA].intVal == kInvalidTerm ||
                                        st.locals[lB].intVal == kInvalidTerm ||
                                        st.locals[lC].intVal == kInvalidTerm) {
                                        return arena_.mkFalse();
                                    }
                                    return arena_.mkLe(
                                        st.locals[lC].intVal,
                                        arena_.mkAdd(st.locals[lA].intVal, st.locals[lB].intVal));
                                },
                                true, false});
                        }
                    }
                }
            }
        }

        // Explicit user `@invariant(expr)` contracts: prove initiation at loop entry,
        // assume during Houdini & body verification, and prove consecution on every back-edge!
        std::vector<TermId> userInvPre;
        for (const auto &invExpr : loop.invariants) {
            if (!vc_.isSilent()) {
                (void)proveContractExpr(
                    invExpr.get(), fn_, state, state, hir::Z3ObligationKind::LoopInvariant,
                    "loop `@invariant` does not hold on loop entry (initiation)",
                    "ensure the invariant holds before entering the loop", invExpr->span);
            }
            const size_t preAssertCount = loopBase.pathAsserts.size();
            assumeContractExpr(invExpr.get(), fn_, loopBase, &loopBase, nullptr);
            for (size_t ai = preAssertCount; ai < loopBase.pathAsserts.size(); ++ai) {
                userInvPre.push_back(loopBase.pathAsserts[ai]);
            }
            loopBase.pathAsserts.resize(preAssertCount);
        }

        // Exact Batch-Conjunction + Binary-Split Houdini fixed-point loop (silent mode):
        // Tests all active candidates in ONE conjunction query per back-edge first (turning the
        // fixed-point round from O(N) queries into O(1) query!) and binary-splits only on failure.
        const bool prevSilent = vc_.isSilent();
        const bool prevHoudini = inHoudiniTrial_;
        vc_.setSilent(true);
        inHoudiniTrial_ = true;
        const int maxHoudiniRounds =
            (collectCallSites_ && !loopHasCall)
                ? 0
                : (collectCallSites_ ? 1 : (fastNestedTrial ? 2 : (vc_.options().deepMode ? 16 : 10)));
        if (collectCallSites_ && !loopHasCall) {
            for (auto &c : candidates) c.active = false;
        }
        for (int round = 0; round < maxHoudiniRounds; ++round) {
            if (vc_.budgetExhausted()) break;
            SymState trial = loopBase;
            for (TermId uinv : userInvPre) trial.pathAsserts.push_back(uinv);
            for (const auto &c : candidates) {
                if (c.active) trial.pathAsserts.push_back(c.preFormula);
            }
            if (loop.condition) {
                SymVal condVal = evalExpr(loop.condition.get(), trial);
                if (condVal.boolVal != kInvalidTerm) {
                    trial.pathAsserts.push_back(condVal.boolVal);
                }
            }
            loopStack_.push_back(LoopBreakContext{loop.id, {}, {}, {}});
            if (loop.body) {
                (void)evalExpr(loop.body.get(), trial);
            }
            LoopBreakContext ctx = std::move(loopStack_.back());
            loopStack_.pop_back();

            std::vector<const SymState *> backEdges;
            if (!trial.terminated) backEdges.push_back(&trial);
            for (const auto &cs : ctx.continueStates) backEdges.push_back(&cs);

            bool prunedAny = false;
            for (const SymState *be : backEdges) {
                if (vc_.budgetExhausted()) break;
                std::vector<size_t> activeIdxs;
                std::vector<TermId> postGoals;
                activeIdxs.reserve(candidates.size());
                postGoals.reserve(candidates.size());
                for (size_t ci = 0; ci < candidates.size(); ++ci) {
                    if (!candidates[ci].active) continue;
                    activeIdxs.push_back(ci);
                    postGoals.push_back(candidates[ci].buildPost(*be));
                }
                if (activeIdxs.empty()) continue;

                std::function<void(size_t, size_t)> pruneRange = [&](size_t lo, size_t hi) {
                    if (lo >= hi || vc_.budgetExhausted()) return;
                    TermId conj = postGoals[lo];
                    for (size_t k = lo + 1; k < hi; ++k) {
                        conj = arena_.mkAnd(conj, postGoals[k]);
                    }
                    if (vc_.queryUnsat(arena_, be->pathAsserts, conj)) {
                        return; // Entire batch proved simultaneously!
                    }
                    if (hi - lo == 1) {
                        candidates[activeIdxs[lo]].active = false;
                        prunedAny = true;
                        return;
                    }
                    const size_t mid = lo + (hi - lo) / 2;
                    pruneRange(lo, mid);
                    pruneRange(mid, hi);
                };
                pruneRange(0, activeIdxs.size());
            }
            if (!prunedAny) break;
        }

        // Deep-mode 2-step k-induction recovery (`--z3-deep`):
        // If any key candidate was pruned by 1-induction (e.g. two-phase/alternating loops),
        // test whether it holds at iteration 0 AND 1 (base case) and whether `I(s0) && I(s1) => I(s2)`!
        if (!fastNestedTrial && vc_.options().deepMode && !vc_.budgetExhausted()) {
            std::vector<size_t> kCandidates;
            for (size_t ci = 0; ci < candidates.size() && kCandidates.size() < 8; ++ci) {
                if (!candidates[ci].active && candidates[ci].kIndEligible) {
                    kCandidates.push_back(ci);
                }
            }
            if (!kCandidates.empty()) {
                // Base case step 1: execute 1 concrete symbolic step from `state` (entry).
                SymState base1 = state;
                bool base1Reachable = true;
                if (loop.condition) {
                    SymVal cv0 = evalExpr(loop.condition.get(), base1);
                    if (cv0.boolVal != kInvalidTerm) {
                        if (vc_.queryUnsat(arena_, base1.pathAsserts, arena_.mkNot(cv0.boolVal))) {
                            base1Reachable = false;
                        } else {
                            base1.pathAsserts.push_back(cv0.boolVal);
                        }
                    }
                }
                std::vector<SymState> base1BackEdges;
                if (base1Reachable && loop.body) {
                    loopStack_.push_back(LoopBreakContext{loop.id, {}, {}, {}});
                    (void)evalExpr(loop.body.get(), base1);
                    LoopBreakContext bCtx = std::move(loopStack_.back());
                    loopStack_.pop_back();
                    if (!base1.terminated) base1BackEdges.push_back(std::move(base1));
                    for (auto &cs : bCtx.continueStates) base1BackEdges.push_back(std::move(cs));
                }

                // Filter to candidates that pass base case (entry + 1 step).
                std::vector<size_t> baseOk;
                for (size_t ci : kCandidates) {
                    bool ok = true;
                    for (const auto &b1 : base1BackEdges) {
                        if (!vc_.queryUnsat(arena_, b1.pathAsserts, candidates[ci].buildPost(b1))) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) baseOk.push_back(ci);
                }

                // 2-step induction check: assume proved 1-inductive + candidate at s0, step to s1,
                // assume candidate at s1, step to s2, prove candidate at s2!
                for (size_t ci : baseOk) {
                    if (vc_.budgetExhausted()) break;
                    SymState step1 = loopBase;
                    for (TermId uinv : userInvPre) step1.pathAsserts.push_back(uinv);
                    for (const auto &c : candidates) {
                        if (c.active) step1.pathAsserts.push_back(c.preFormula);
                    }
                    step1.pathAsserts.push_back(candidates[ci].preFormula);
                    if (loop.condition) {
                        SymVal cv1 = evalExpr(loop.condition.get(), step1);
                        if (cv1.boolVal != kInvalidTerm) step1.pathAsserts.push_back(cv1.boolVal);
                    }
                    loopStack_.push_back(LoopBreakContext{loop.id, {}, {}, {}});
                    if (loop.body) (void)evalExpr(loop.body.get(), step1);
                    LoopBreakContext s1Ctx = std::move(loopStack_.back());
                    loopStack_.pop_back();
                    std::vector<SymState> s1Edges;
                    if (!step1.terminated) s1Edges.push_back(std::move(step1));
                    for (auto &cs : s1Ctx.continueStates) s1Edges.push_back(std::move(cs));

                    bool step2Ok = !s1Edges.empty();
                    for (auto &s1 : s1Edges) {
                        // Assume candidate holds at s1 (`I(s1)`), execute second step to s2.
                        s1.pathAsserts.push_back(candidates[ci].buildPost(s1));
                        if (loop.condition) {
                            SymVal cv2 = evalExpr(loop.condition.get(), s1);
                            if (cv2.boolVal != kInvalidTerm) s1.pathAsserts.push_back(cv2.boolVal);
                        }
                        loopStack_.push_back(LoopBreakContext{loop.id, {}, {}, {}});
                        if (loop.body) (void)evalExpr(loop.body.get(), s1);
                        LoopBreakContext s2Ctx = std::move(loopStack_.back());
                        loopStack_.pop_back();
                        std::vector<const SymState *> s2Edges;
                        if (!s1.terminated) s2Edges.push_back(&s1);
                        for (const auto &cs : s2Ctx.continueStates) s2Edges.push_back(&cs);
                        for (const SymState *s2 : s2Edges) {
                            if (!vc_.queryUnsat(arena_, s2->pathAsserts,
                                                candidates[ci].buildPost(*s2))) {
                                step2Ok = false;
                                break;
                            }
                        }
                        if (!step2Ok) break;
                    }
                    if (step2Ok) {
                        candidates[ci].active = true;
                    }
                }
            }
        }

        inHoudiniTrial_ = prevHoudini;
        vc_.setSilent(prevSilent);

        // Final verified pass over condition and body with ONLY the mathematically proved
        // inductive invariants (and user `@invariant`s)! Also record accesses for LoopCarriedIndep
        // and array element stores for quantified array-content range synthesis.
        SymState verifiedBody = loopBase;
        std::vector<TermId> provedInvPre;
        for (TermId uinv : userInvPre) {
            verifiedBody.pathAsserts.push_back(uinv);
            provedInvPre.push_back(uinv);
        }
        for (const auto &c : candidates) {
            if (c.active) {
                verifiedBody.pathAsserts.push_back(c.preFormula);
                provedInvPre.push_back(c.preFormula);
            }
        }
        TermId condTerm = arena_.mkTrue();
        if (loop.condition) {
            SymVal cv = evalExpr(loop.condition.get(), verifiedBody);
            if (cv.boolVal != kInvalidTerm) condTerm = cv.boolVal;
        }
        verifiedBody.pathAsserts.push_back(condTerm);

        const bool trackForDataRace =
            !vc_.isSilent() && (loop.hints.parHint == hir::ParHintKind::Parallel ||
                                parMode_ != hir::ParMode::Off || activeLoopAccesses_ != nullptr);
        std::vector<LoopMemAccess> loopAccesses;
        std::vector<LoopMemAccess> *savedAccesses = activeLoopAccesses_;
        const size_t savedBaseAssertCount = activeLoopBaseAssertCount_;
        if (trackForDataRace) {
            activeLoopAccesses_ = &loopAccesses;
            activeLoopBaseAssertCount_ = verifiedBody.pathAsserts.size();
        }
        std::vector<LoopArrStore> loopArrStores;
        std::vector<LoopArrStore> *savedArrStores = activeLoopArrStores_;
        if (!writtenArrayObjs.empty()) {
            activeLoopArrStores_ = &loopArrStores;
        }

        loopStack_.push_back(LoopBreakContext{loop.id, {}, {}, {}});
        if (loop.body) {
            (void)evalExpr(loop.body.get(), verifiedBody);
        }
        LoopBreakContext finalCtx = std::move(loopStack_.back());
        loopStack_.pop_back();
        activeLoopAccesses_ = savedAccesses;
        activeLoopBaseAssertCount_ = savedBaseAssertCount;
        activeLoopArrStores_ = savedArrStores;

        // Synthesize quantified Array Content Range Invariants for arrays initialized/updated
        // inside this loop (`forall k: 0 <= arr[k] < B`), proving indirect indexing `buf[lut[i]]`!
        std::unordered_map<TermId, ArrayElemRange> provedLoopArrRanges;
        if (!fastNestedTrial && !writtenArrayObjs.empty() && !loopArrStores.empty()) {
            for (TermId oid : writtenArrayObjs) {
                auto pit = preArrRanges.find(oid);
                if (pit == preArrRanges.end() || !pit->second.allNonNeg) continue;
                bool storesForObj = false;
                bool allStoresNonNeg = true;
                for (const auto &stRec : loopArrStores) {
                    if (stRec.obj != oid && objsProvablyDisjoint(oid, stRec.obj, state)) continue;
                    storesForObj = true;
                    if (!vc_.queryUnsat(arena_, stRec.pathAsserts,
                                        arena_.mkGe(stRec.val, arena_.mkZero()))) {
                        allStoresNonNeg = false;
                        break;
                    }
                }
                if (storesForObj && allStoresNonNeg) {
                    ArrayElemRange rng;
                    rng.allNonNeg = true;
                    // Check whether all elements (both pre-loop zero/init and every loop store)
                    // also satisfy `< B` for an invariant bound `B`!
                    for (TermId bnd : invariantBounds) {
                        bool preOk =
                            (std::find(pit->second.upperLts.begin(), pit->second.upperLts.end(),
                                       bnd) != pit->second.upperLts.end());
                        if (!preOk) {
                            // If pre-loop array was constant-zero (`z.alloc` / `[0; N]`),
                            // `0 < B` suffices for initiation!
                            auto amIt = state.arrayMem.find(oid);
                            if (amIt != state.arrayMem.end() &&
                                arena_.node(amIt->second).op == SmtOp::ConstArray) {
                                TermId initElem = arena_.node(amIt->second).a;
                                preOk = vc_.queryUnsat(arena_, state.pathAsserts,
                                                       arena_.mkLt(initElem, bnd));
                            }
                        }
                        if (!preOk) continue;
                        bool allLtBnd = true;
                        for (const auto &stRec : loopArrStores) {
                            if (stRec.obj != oid && objsProvablyDisjoint(oid, stRec.obj, state)) {
                                continue;
                            }
                            if (!vc_.queryUnsat(arena_, stRec.pathAsserts,
                                                arena_.mkLt(stRec.val, bnd))) {
                                allLtBnd = false;
                                break;
                            }
                        }
                        if (allLtBnd) {
                            rng.upperLts.push_back(bnd);
                        }
                    }
                    provedLoopArrRanges[oid] = rng;
                }
            }
        }

        // Collect all back-edges (fallthrough + `continue` paths) for invariant consecution &
        // termination proofs.
        std::vector<const SymState *> allBackEdges;
        if (!verifiedBody.terminated) allBackEdges.push_back(&verifiedBody);
        for (const auto &cs : finalCtx.continueStates) allBackEdges.push_back(&cs);

        // Prove Consecution of every explicit user `@invariant(expr)` on all back-edges!
        if (!vc_.isSilent() && !loop.invariants.empty()) {
            for (const auto &invExpr : loop.invariants) {
                for (const SymState *be : allBackEdges) {
                    (void)proveContractExpr(
                        invExpr.get(), fn_, *be, *be, hir::Z3ObligationKind::LoopInvariant,
                        "loop `@invariant` is not preserved across loop iteration "
                        "(consecution)",
                        "strengthen the invariant or ensure all loop paths maintain it",
                        invExpr->span);
                }
            }
        }

        // If this loop is nested inside an outer tracked `@parallel` loop, forward all inner
        // accesses to the outer loop with inner IVs & bounds attached so the outer loop proves
        // nested 2D independence (`r1 != r2 => r1*C + c1 != r2*C + c2`)!
        if (savedAccesses != nullptr && !loopAccesses.empty()) {
            TermId innerDomain = condTerm;
            for (TermId inv : provedInvPre) innerDomain = arena_.mkAnd(innerDomain, inv);
            // Also include any outer-to-inner guard relative to the enclosing loop entry.
            TermId outerRelGuard = arena_.mkTrue();
            for (size_t i = savedBaseAssertCount; i < loopBase.pathAsserts.size(); ++i) {
                outerRelGuard = arena_.mkAnd(outerRelGuard, loopBase.pathAsserts[i]);
            }
            innerDomain = arena_.mkAnd(outerRelGuard, innerDomain);
            std::vector<uint32_t> myIterSyms;
            for (const auto &[lid, sym] : iterIntSyms) {
                (void)lid;
                myIterSyms.push_back(arena_.node(sym).symId);
            }
            for (const auto &[lid, sym] : iterBoolSyms) {
                (void)lid;
                myIterSyms.push_back(arena_.node(sym).symId);
            }
            for (auto acc : loopAccesses) {
                acc.guard = arena_.mkAnd(innerDomain, acc.guard);
                for (uint32_t sid : myIterSyms) acc.innerIvSyms.push_back(sid);
                savedAccesses->push_back(std::move(acc));
            }
        }

        // --- Upgraded Loop Termination Prover (User @decreases, Conjunct/Break-Guard Linear,
        //     Two-Pointer, Merge-Sum, Halving, Modulo, Shape, and 2/3-Component Lexicographic) ---
        if (!vc_.isSilent()) {
            hir::Z3LoopReportRecord loopRec;
            loopRec.fnName = fn_.name;
            loopRec.loopId = loop.id;

            const auto &backEdges = allBackEdges;

            std::vector<TermId> entryAsserts = loopBase.pathAsserts;
            for (TermId inv : provedInvPre) entryAsserts.push_back(inv);
            entryAsserts.push_back(condTerm);

            // A loop with zero reachable back-edges executes at most once and trivially terminates!
            if (backEdges.empty()) {
                loopRec.terminationProved = true;
                loopRec.rankingDesc = "0 (no back-edge)";
            }

            // Priority 0: Explicit user `@decreases(expr)` contracts!
            if (!loopRec.terminationProved && !loop.decreases.empty()) {
                bool allUserDecOk = true;
                for (const auto &decExpr : loop.decreases) {
                    SymVal preDv = evalPureContractExpr(decExpr.get(), fn_, loopBase);
                    TermId preD = preDv.intVal;
                    if (preD == kInvalidTerm) {
                        allUserDecOk = false;
                        continue;
                    }
                    const bool nnOk = vc_.prove(
                        arena_, entryAsserts, arena_.mkGe(preD, arena_.mkZero()), fn_.name,
                        hir::Z3ObligationKind::Termination,
                        "loop `@decreases` measure must be non-negative while the loop continues",
                        "ensure the `@decreases(...)` expression is >= 0 on every iteration",
                        decExpr->span);
                    if (!nnOk) allUserDecOk = false;
                    for (const SymState *be : backEdges) {
                        SymVal postDv = evalPureContractExpr(decExpr.get(), fn_, *be);
                        TermId postD =
                            (postDv.intVal != kInvalidTerm) ? postDv.intVal : arena_.mkInt(kI64Max);
                        const bool decOk = vc_.prove(
                            arena_, be->pathAsserts, arena_.mkLt(postD, preD), fn_.name,
                            hir::Z3ObligationKind::Termination,
                            "loop `@decreases` measure does not strictly decrease on every "
                            "iteration",
                            "ensure every loop back-edge strictly reduces the `@decreases(...)` "
                            "measure",
                            decExpr->span);
                        if (!decOk) allUserDecOk = false;
                    }
                }
                if (allUserDecOk) {
                    loopRec.terminationProved = true;
                    loopRec.rankingDesc = "@decreases(...)";
                }
            }

            struct RankCand {
                std::string desc;
                TermId preRank = kInvalidTerm;
                std::function<TermId(const SymState &)> buildPostRank;
            };
            std::vector<RankCand> rankCands;
            std::unordered_set<TermId> seenRankPre;
            auto pushRankCand = [&](std::string desc, TermId preR,
                                    std::function<TermId(const SymState &)> buildPost) {
                if (preR == kInvalidTerm || !seenRankPre.insert(preR).second) return;
                rankCands.push_back(RankCand{std::move(desc), preR, std::move(buildPost)});
            };

            if (!loopRec.terminationProved) {
                // Candidate A: Inclusive `for` loop ranking function
                if (incDoneLid != hir::kInvalidLocalId && incCurLid != hir::kInvalidLocalId &&
                    incEndVal != kInvalidTerm) {
                    TermId preR = arena_.mkIte(
                        iterBoolSyms[incDoneLid], arena_.mkZero(),
                        arena_.mkAdd(arena_.mkSub(incEndVal, iterIntSyms[incCurLid]),
                                     arena_.mkOne()));
                    pushRankCand(
                        "for_end - for_cur + 1", preR,
                        [this, incDoneLid, incCurLid, incEndVal](const SymState &st) {
                            return arena_.mkIte(
                                st.locals[incDoneLid].boolVal, arena_.mkZero(),
                                arena_.mkAdd(arena_.mkSub(incEndVal, st.locals[incCurLid].intVal),
                                             arena_.mkOne()));
                        });
                }

                // Candidate B: From ALL guard comparisons (split across `&&` / `||`) AND
                // `if cond { break }` guards inside `loop { ... }`!
                std::vector<RankCand> guardRankParts;
                auto addGuardCmpRank = [&](const hir::BinaryExpr *be, bool negated) {
                    ast::BinaryOp op = be->op;
                    if (negated) {
                        switch (op) {
                        case ast::BinaryOp::Lt: op = ast::BinaryOp::Ge; break;
                        case ast::BinaryOp::Le: op = ast::BinaryOp::Gt; break;
                        case ast::BinaryOp::Gt: op = ast::BinaryOp::Le; break;
                        case ast::BinaryOp::Ge: op = ast::BinaryOp::Lt; break;
                        case ast::BinaryOp::Eq: op = ast::BinaryOp::Ne; break;
                        default: return;
                        }
                    }
                    const bool isLt = (op == ast::BinaryOp::Lt);
                    const bool isLe = (op == ast::BinaryOp::Le);
                    const bool isGt = (op == ast::BinaryOp::Gt);
                    const bool isGe = (op == ast::BinaryOp::Ge);
                    const bool isNe = (op == ast::BinaryOp::Ne);
                    if (!isLt && !isLe && !isGt && !isGe && !isNe) return;

                    vc_.setSilent(true);
                    SymState tmpPre = loopBase;
                    TermId lhsPre = evalExpr(be->lhs.get(), tmpPre).intVal;
                    TermId rhsPre = evalExpr(be->rhs.get(), tmpPre).intVal;
                    vc_.setSilent(prevSilent);
                    if (lhsPre == kInvalidTerm || rhsPre == kInvalidTerm) return;

                    auto makeRank = [this, isLt, isLe, isGt, isGe](TermId l, TermId r) -> TermId {
                        if (isLt) return arena_.mkSub(r, l);
                        if (isLe) return arena_.mkAdd(arena_.mkSub(r, l), arena_.mkOne());
                        if (isGt) return arena_.mkSub(l, r);
                        if (isGe) return arena_.mkAdd(arena_.mkSub(l, r), arena_.mkOne());
                        TermId diff = arena_.mkSub(r, l);
                        return arena_.mkIte(arena_.mkGe(diff, arena_.mkZero()), diff,
                                            arena_.mkNeg(diff));
                    };
                    std::string desc = (isLt)   ? "rhs - lhs"
                                       : (isLe) ? "rhs - lhs + 1"
                                       : (isGt) ? "lhs - rhs"
                                       : (isGe) ? "lhs - rhs + 1"
                                                : "|rhs - lhs|";
                    TermId preR = makeRank(lhsPre, rhsPre);
                    auto postFn = [this, be, makeRank, prevSilent](const SymState &st) {
                        vc_.setSilent(true);
                        SymState copy = st;
                        TermId l = evalExpr(be->lhs.get(), copy).intVal;
                        TermId r = evalExpr(be->rhs.get(), copy).intVal;
                        vc_.setSilent(prevSilent);
                        if (l == kInvalidTerm || r == kInvalidTerm) return arena_.mkInt(kI64Max);
                        return makeRank(l, r);
                    };
                    if (guardRankParts.size() < 6) {
                        guardRankParts.push_back(RankCand{desc, preR, postFn});
                    }
                    pushRankCand(std::move(desc), preR, std::move(postFn));
                };
                for (const hir::BinaryExpr *be : guardComparisons) addGuardCmpRank(be, false);
                for (const hir::BinaryExpr *be : breakNegCmps) addGuardCmpRank(be, true);

                // Candidate B2: Merge-loop sum of clamped remaining distances
                // `max(0, r1) + max(0, r2)` — proves both `while i < n && j < m` AND
                // `while i < n || j < m` merge/zip loops automatically!
                for (size_t a = 0; a < guardRankParts.size(); ++a) {
                    for (size_t b = a + 1; b < guardRankParts.size(); ++b) {
                        const RankCand &g1 = guardRankParts[a];
                        const RankCand &g2 = guardRankParts[b];
                        TermId c1 = arena_.mkIte(arena_.mkGe(g1.preRank, arena_.mkZero()),
                                                 g1.preRank, arena_.mkZero());
                        TermId c2 = arena_.mkIte(arena_.mkGe(g2.preRank, arena_.mkZero()),
                                                 g2.preRank, arena_.mkZero());
                        TermId preSum = arena_.mkAdd(c1, c2);
                        auto fn1 = g1.buildPostRank;
                        auto fn2 = g2.buildPostRank;
                        pushRankCand(
                            "max(0," + g1.desc + ") + max(0," + g2.desc + ")", preSum,
                            [this, fn1, fn2](const SymState &st) {
                                TermId p1 = fn1(st);
                                TermId p2 = fn2(st);
                                TermId k1 = arena_.mkIte(arena_.mkGe(p1, arena_.mkZero()), p1,
                                                         arena_.mkZero());
                                TermId k2 = arena_.mkIte(arena_.mkGe(p2, arena_.mkZero()), p2,
                                                         arena_.mkZero());
                                return arena_.mkAdd(k1, k2);
                            });
                    }
                }

                // Candidate C1: Halving / bit-shift / division / countdown (`R = v`),
                // modulo-shrinking (`R = |v|` for Euclidean `gcd`), and `B - v` bound distances!
                for (const auto &[lid, sym] : iterIntSyms) {
                    const std::string &vname = fn_.locals[lid].name;
                    pushRankCand(vname, sym, [this, lid](const SymState &st) {
                        return (st.locals[lid].intVal != kInvalidTerm) ? st.locals[lid].intVal
                                                                       : arena_.mkInt(kI64Max);
                    });
                    TermId absPre =
                        arena_.mkIte(arena_.mkGe(sym, arena_.mkZero()), sym, arena_.mkNeg(sym));
                    pushRankCand("|" + vname + "|", absPre, [this, lid](const SymState &st) {
                        TermId v = st.locals[lid].intVal;
                        if (v == kInvalidTerm) return arena_.mkInt(kI64Max);
                        return arena_.mkIte(arena_.mkGe(v, arena_.mkZero()), v, arena_.mkNeg(v));
                    });
                    for (size_t bi = 0; bi < invariantBounds.size() && bi < 6; ++bi) {
                        TermId bnd = invariantBounds[bi];
                        TermId dist = arena_.mkSub(bnd, sym);
                        pushRankCand("bound - " + vname, dist,
                                     [this, lid, bnd](const SymState &st) {
                                         TermId v = st.locals[lid].intVal;
                                         return (v != kInvalidTerm) ? arena_.mkSub(bnd, v)
                                                                    : arena_.mkInt(kI64Max);
                                     });
                    }
                }

                // Candidate C1b: Two-pointer distance (`v2 - v1`, `v2 - v1 + 1`) & additive sum
                // (`v1 + v2`) for converging pointers (`lo`, `hi`) and paired countdowns!
                if (iterIntSyms.size() >= 2 && iterIntSyms.size() <= 6) {
                    std::vector<std::pair<hir::LocalId, TermId>> ivs(iterIntSyms.begin(),
                                                                     iterIntSyms.end());
                    for (size_t a = 0; a < ivs.size(); ++a) {
                        for (size_t b = a + 1; b < ivs.size(); ++b) {
                            const hir::LocalId lA = ivs[a].first;
                            const hir::LocalId lB = ivs[b].first;
                            const TermId sA = ivs[a].second;
                            const TermId sB = ivs[b].second;
                            const std::string &nA = fn_.locals[lA].name;
                            const std::string &nB = fn_.locals[lB].name;
                            pushRankCand(nB + " - " + nA, arena_.mkSub(sB, sA),
                                         [this, lA, lB](const SymState &st) {
                                             if (st.locals[lA].intVal == kInvalidTerm ||
                                                 st.locals[lB].intVal == kInvalidTerm) {
                                                 return arena_.mkInt(kI64Max);
                                             }
                                             return arena_.mkSub(st.locals[lB].intVal,
                                                                 st.locals[lA].intVal);
                                         });
                            pushRankCand(nA + " - " + nB, arena_.mkSub(sA, sB),
                                         [this, lA, lB](const SymState &st) {
                                             if (st.locals[lA].intVal == kInvalidTerm ||
                                                 st.locals[lB].intVal == kInvalidTerm) {
                                                 return arena_.mkInt(kI64Max);
                                             }
                                             return arena_.mkSub(st.locals[lA].intVal,
                                                                 st.locals[lB].intVal);
                                         });
                            pushRankCand(nA + " + " + nB, arena_.mkAdd(sA, sB),
                                         [this, lA, lB](const SymState &st) {
                                             if (st.locals[lA].intVal == kInvalidTerm ||
                                                 st.locals[lB].intVal == kInvalidTerm) {
                                                 return arena_.mkInt(kI64Max);
                                             }
                                             return arena_.mkAdd(st.locals[lA].intVal,
                                                                 st.locals[lB].intVal);
                                         });
                        }
                    }
                }

                // Candidate C2: Acyclic recursive shape rank (`cur.shapeRank` for linked lists)!
                        for (hir::LocalId lid : modList) {
                    if (lid >= loopBase.locals.size()) continue;
                    const PtrInfo &p = loopBase.locals[lid].ptr;
                    if (p.valid && p.isAcyclicRec && p.shapeRank != kInvalidTerm) {
                        pushRankCand(
                            fn_.locals[lid].name + ".depth", p.shapeRank,
                            [this, lid](const SymState &st) {
                                const PtrInfo &sp = st.locals[lid].ptr;
                                return (sp.valid && sp.shapeRank != kInvalidTerm)
                                           ? sp.shapeRank
                                           : arena_.mkInt(kI64Max);
                            });
                    }
                }

                // Check non-negativity: holds if `entryAsserts => preRank >= 0`, OR for `loop { ... }`
                // if EVERY surviving back-edge path satisfies `preRank >= 0` (meaning any step that
                // does not `break` starts from a non-negative rank!).
                auto isRankNonNeg = [&](const RankCand &rc) -> bool {
                    if (vc_.queryUnsat(arena_, entryAsserts,
                                       arena_.mkGe(rc.preRank, arena_.mkZero()))) {
                        return true;
                    }
                    if (!loop.condition && !backEdges.empty()) {
                        for (const SymState *be : backEdges) {
                            if (!vc_.queryUnsat(arena_, be->pathAsserts,
                                                arena_.mkGe(rc.preRank, arena_.mkZero()))) {
                                return false;
                            }
                        }
                        return true;
                    }
                    return false;
                };

                // Try single-component ranking functions first.
                std::vector<const RankCand *> nonNegCands;
                for (const auto &rc : rankCands) {
                    if (!isRankNonNeg(rc)) continue;
                    nonNegCands.push_back(&rc);
                    bool decreasesAll = !backEdges.empty() || (loop.condition != nullptr);
                    for (const SymState *be : backEdges) {
                        TermId postR = rc.buildPostRank(*be);
                        if (!vc_.queryUnsat(arena_, be->pathAsserts,
                                            arena_.mkLt(postR, rc.preRank))) {
                            decreasesAll = false;
                            break;
                        }
                    }
                    if (decreasesAll) {
                        loopRec.terminationProved = true;
                        loopRec.rankingDesc = rc.desc;
                        break;
                    }
                }

                // Candidate D: 2-component Lexicographic Ranking Functions `(R1, R2)`!
                const size_t maxLex2 = vc_.options().deepMode ? 14U : 10U;
                if (!loopRec.terminationProved && nonNegCands.size() >= 2) {
                    const size_t lim = std::min(nonNegCands.size(), maxLex2);
                    for (size_t a = 0; a < lim && !loopRec.terminationProved; ++a) {
                        for (size_t b = 0; b < lim; ++b) {
                            if (a == b) continue;
                            const RankCand *r1 = nonNegCands[a];
                            const RankCand *r2 = nonNegCands[b];
                            bool lexOk = true;
                            for (const SymState *be : backEdges) {
                                TermId p1 = r1->buildPostRank(*be);
                                TermId p2 = r2->buildPostRank(*be);
                                TermId lexDec = arena_.mkOr(
                                    arena_.mkLt(p1, r1->preRank),
                                    arena_.mkAnd(arena_.mkEq(p1, r1->preRank),
                                                 arena_.mkLt(p2, r2->preRank)));
                                if (!vc_.queryUnsat(arena_, be->pathAsserts, lexDec)) {
                                    lexOk = false;
                                    break;
                                }
                            }
                            if (lexOk) {
                                loopRec.terminationProved = true;
                                loopRec.rankingDesc = "lex(" + r1->desc + ", " + r2->desc + ")";
                                break;
                            }
                        }
                    }
                }

                // Candidate D2 (Deep mode `--z3-deep`): 3-component Lexicographic `(R1, R2, R3)`!
                if (!loopRec.terminationProved && vc_.options().deepMode &&
                    !vc_.budgetExhausted() && nonNegCands.size() >= 3) {
                    const size_t lim3 = std::min<size_t>(nonNegCands.size(), 8U);
                    for (size_t a = 0; a < lim3 && !loopRec.terminationProved; ++a) {
                        for (size_t b = 0; b < lim3 && !loopRec.terminationProved; ++b) {
                            if (a == b) continue;
                            for (size_t c = 0; c < lim3; ++c) {
                                if (c == a || c == b) continue;
                                const RankCand *r1 = nonNegCands[a];
                                const RankCand *r2 = nonNegCands[b];
                                const RankCand *r3 = nonNegCands[c];
                                bool lexOk = true;
                                for (const SymState *be : backEdges) {
                                    TermId p1 = r1->buildPostRank(*be);
                                    TermId p2 = r2->buildPostRank(*be);
                                    TermId p3 = r3->buildPostRank(*be);
                                    TermId eq1 = arena_.mkEq(p1, r1->preRank);
                                    TermId eq2 = arena_.mkEq(p2, r2->preRank);
                                    TermId lexDec = arena_.mkOr(
                                        arena_.mkLt(p1, r1->preRank),
                                        arena_.mkOr(
                                            arena_.mkAnd(eq1, arena_.mkLt(p2, r2->preRank)),
                                            arena_.mkAnd(arena_.mkAnd(eq1, eq2),
                                                         arena_.mkLt(p3, r3->preRank))));
                                    if (!vc_.queryUnsat(arena_, be->pathAsserts, lexDec)) {
                                        lexOk = false;
                                        break;
                                    }
                                }
                                if (lexOk) {
                                    loopRec.terminationProved = true;
                                    loopRec.rankingDesc = "lex(" + r1->desc + ", " + r2->desc +
                                                          ", " + r3->desc + ")";
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            if (vc_.options().proveTermination && !loopRec.terminationProved) {
                std::string modSummary;
                        for (hir::LocalId lid : modList) {
                    if (lid >= fn_.locals.size()) continue;
                    if (!modSummary.empty()) modSummary += ", ";
                    modSummary += fn_.locals[lid].name;
                }
                std::vector<DiagnosticNote> termNotes;
                if (!modSummary.empty()) {
                    termNotes.push_back(DiagnosticNote{"loop-modified variables: " + modSummary,
                                                       loopSpan});
                }
                std::vector<std::string> termHelps = {
                    "provide an explicit `@decreases(expr)` measure or ensure every back-edge "
                    "strictly decreases a non-negative progress measure"};
                if (!vc_.options().deepMode) {
                    termHelps.push_back(
                        "re-run with `--z3-deep` to enable 2-step k-induction and 3-component "
                        "lexicographic ranking synthesis");
                }
                diags_.error("E4018",
                             "Z3 formal verifier could not prove termination of loop #" +
                                 std::to_string(loop.id) + " in `" + fn_.name + "`",
                             loopSpan, std::move(termNotes), std::move(termHelps));
            }

            // --- Upgraded Z3 Two-Iteration Loop-Carried Independence / Data-Race Prover ---
            // Supports flat loops, strided/affine indices, guarded conditional writes, pointer
            // dereferences (`*ptr_offset(p, i)`), and nested 2D loops!
            if (trackForDataRace && !loopAccesses.empty() &&
                (loop.hints.parHint == hir::ParHintKind::Parallel ||
                 parMode_ != hir::ParMode::Off)) {
                uint32_t ivSymId = std::numeric_limits<uint32_t>::max();
                for (const auto &[lid, sym] : iterIntSyms) {
                    if (fn_.locals[lid].name.find("_for_cur") != std::string::npos ||
                        fn_.locals[lid].name.find("_for_idx") != std::string::npos) {
                        ivSymId = arena_.node(sym).symId;
                        break;
                    }
                }
                if (ivSymId == std::numeric_limits<uint32_t>::max() && iterIntSyms.size() == 1) {
                    ivSymId = arena_.node(iterIntSyms.begin()->second).symId;
                }

                if (ivSymId != std::numeric_limits<uint32_t>::max()) {
                    loopRec.dataRaceChecked = true;
                    loopRec.dataRaceFree = true;
                    TermId k1 = arena_.mkSym(SmtSort::Int, "k1", true);
                    TermId k2 = arena_.mkSym(SmtSort::Int, "k2", true);
                    std::vector<TermId> twoIterAsserts = loopBase.pathAsserts;
                    for (TermId inv : provedInvPre) {
                        twoIterAsserts.push_back(arena_.substituteSym(inv, ivSymId, k1));
                        twoIterAsserts.push_back(arena_.substituteSym(inv, ivSymId, k2));
                    }
                    twoIterAsserts.push_back(arena_.substituteSym(condTerm, ivSymId, k1));
                    twoIterAsserts.push_back(arena_.substituteSym(condTerm, ivSymId, k2));
                    twoIterAsserts.push_back(arena_.mkNe(k1, k2));

                    for (size_t i = 0; i < loopAccesses.size(); ++i) {
                        if (!loopAccesses[i].isWrite) continue;
                        std::unordered_map<uint32_t, TermId> map1;
                        map1[ivSymId] = k1;
                        for (uint32_t isym : loopAccesses[i].innerIvSyms) {
                            if (map1.count(isym) == 0) {
                                map1[isym] = arena_.mkSym(SmtSort::Int, "inner1", true);
                            }
                        }
                        TermId wObj1 = arena_.substituteSyms(loopAccesses[i].obj, map1);
                        TermId wIdx1 = arena_.substituteSyms(loopAccesses[i].idx, map1);
                        TermId wGuard1 = arena_.substituteSyms(loopAccesses[i].guard, map1);

                        for (size_t j = 0; j < loopAccesses.size(); ++j) {
                            std::unordered_map<uint32_t, TermId> map2;
                            map2[ivSymId] = k2;
                            for (uint32_t isym : loopAccesses[j].innerIvSyms) {
                                if (map2.count(isym) == 0) {
                                    map2[isym] = arena_.mkSym(SmtSort::Int, "inner2", true);
                                }
                            }
                            TermId aObj2 = arena_.substituteSyms(loopAccesses[j].obj, map2);
                            TermId aIdx2 = arena_.substituteSyms(loopAccesses[j].idx, map2);
                            TermId aGuard2 = arena_.substituteSyms(loopAccesses[j].guard, map2);

                            TermId bothActive = arena_.mkAnd(wGuard1, aGuard2);
                            TermId noRace = arena_.mkImplies(
                                bothActive,
                                arena_.mkOr(arena_.mkNe(wObj1, aObj2),
                                            arena_.mkNe(wIdx1, aIdx2)));
                            if (loop.hints.parHint == hir::ParHintKind::Parallel) {
                                const bool ok = vc_.prove(
                                    arena_, twoIterAsserts, noRace, fn_.name,
                                    hir::Z3ObligationKind::LoopCarriedIndep,
                                    "`@parallel` loop has a loop-carried data race between "
                                    "distinct iterations k1 and k2",
                                    "eliminate loop-carried memory dependencies or remove "
                                    "`@parallel`",
                                    loopAccesses[i].span);
                                if (!ok) loopRec.dataRaceFree = false;
                            } else {
                                if (!vc_.queryUnsat(arena_, twoIterAsserts, noRace)) {
                                    loopRec.dataRaceFree = false;
                                }
                            }
                        }
                    }
                }
            }

            vc_.recordLoopReport(std::move(loopRec));
        }

        // Construct post-loop state & merged break result value:
        // Merge normal `!cond` exit (when reachable) with all `break` exit states soundly!
        SymVal loopResult;
        loopResult.type = loopResultType;

        SymState normExit = loopBase;
        for (const auto &[oid, rng] : provedLoopArrRanges) {
            normExit.arrElemRange[oid] = rng;
        }
        for (auto &bs : finalCtx.breakStates) {
            for (const auto &[oid, rng] : provedLoopArrRanges) {
                if (bs.arrElemRange.count(oid) == 0) bs.arrElemRange[oid] = rng;
            }
        }
        for (TermId uinv : userInvPre) normExit.pathAsserts.push_back(uinv);
        for (const auto &c : candidates) {
            if (c.active) normExit.pathAsserts.push_back(c.preFormula);
        }
        if (loop.condition) {
            vc_.setSilent(true);
            SymVal exitCv = evalExpr(loop.condition.get(), normExit);
            vc_.setSilent(prevSilent);
            if (exitCv.boolVal != kInvalidTerm) {
                normExit.pathAsserts.push_back(arena_.mkNot(exitCv.boolVal));
            }
        }

        if (finalCtx.breakStates.empty()) {
            if (!loop.condition) {
                // Infinite `loop` with zero reachable `break` exits never falls through.
                state = std::move(normExit);
                state.terminated = true;
            } else {
                state = std::move(normExit);
            }
            return loopResult;
        }

        // Merge all break states (and their break values), plus `normExit` if loop has a guard!
        std::vector<SymState> exitStates;
        std::vector<SymVal> exitVals;
        if (loop.condition) {
            exitStates.push_back(std::move(normExit));
            exitVals.push_back(loopResult);
        }
        for (size_t i = 0; i < finalCtx.breakStates.size(); ++i) {
            exitStates.push_back(std::move(finalCtx.breakStates[i]));
            exitVals.push_back((i < finalCtx.breakValues.size()) ? std::move(finalCtx.breakValues[i])
                                                                 : loopResult);
        }

        if (exitStates.size() == 1) {
            state = std::move(exitStates[0]);
            state.terminated = false;
            return exitVals[0];
        }

        SymState accState = std::move(exitStates.back());
        accState.terminated = false;
        SymVal accVal = std::move(exitVals.back());
        for (int i = static_cast<int>(exitStates.size()) - 2; i >= 0; --i) {
            TermId pick = arena_.mkSym(SmtSort::Bool, "loop_exit", false);
            SymState merged = loopBase;
            merged.pathAsserts = loopBase.pathAsserts;
            for (TermId uinv : userInvPre) merged.pathAsserts.push_back(uinv);
            for (const auto &c : candidates) {
                if (c.active) merged.pathAsserts.push_back(c.preFormula);
            }
            TermId lhsConj = arena_.mkTrue();
            for (size_t k = loopBase.pathAsserts.size();
                 k < exitStates[static_cast<size_t>(i)].pathAsserts.size(); ++k) {
                lhsConj = arena_.mkAnd(lhsConj, exitStates[static_cast<size_t>(i)].pathAsserts[k]);
            }
            TermId rhsConj = arena_.mkTrue();
            for (size_t k = loopBase.pathAsserts.size(); k < accState.pathAsserts.size(); ++k) {
                rhsConj = arena_.mkAnd(rhsConj, accState.pathAsserts[k]);
            }
            merged.pathAsserts.push_back(arena_.mkImplies(pick, lhsConj));
            merged.pathAsserts.push_back(arena_.mkImplies(arena_.mkNot(pick), rhsConj));
            mergeStates(pick, exitStates[static_cast<size_t>(i)], accState, merged);
            accVal = mergeVal(pick, exitVals[static_cast<size_t>(i)], accVal);
            accState = std::move(merged);
        }
        state = std::move(accState);
        state.terminated = false;
        return accVal;
    }

    SymVal evalExpr(const hir::Expr *expr, SymState &state) {
        if (!expr) return {};
        return std::visit(
            [&](const auto &node) -> SymVal { return evalNode(node, expr->type, expr->span, state); },
            expr->node);
    }

    SymVal evalNode(const hir::IntConst &n, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        if (program_.types.isSignedInt(tid)) {
            v.intVal = arena_.mkInt(static_cast<int64_t>(n.bits));
        } else if (n.bits <= static_cast<uint64_t>(kI64Max)) {
            v.intVal = arena_.mkInt(static_cast<int64_t>(n.bits));
        } else {
            // Sound modeling for unsigned 64-bit literals > INT64_MAX: never misrepresent as
            // INT64_MAX; emit a strictly positive symbolic integer exceeding INT64_MAX.
            v.intVal = arena_.mkSym(SmtSort::Int, "u64_big_const", false);
            arena_.addSymAxiom(v.intVal, arena_.mkGt(v.intVal, arena_.mkInt(kI64Max)));
        }
        return v;
    }

    SymVal evalNode(const hir::FloatConst &, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::BoolConst &n, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        v.boolVal = arena_.mkBool(n.value);
        return v;
    }

    SymVal evalNode(const hir::UnitConst &, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::NullConst &, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        v.ptr.valid = true;
        v.ptr.obj = arena_.mkZero();
        v.ptr.region = arena_.mkZero();
        v.ptr.nonNull = arena_.mkFalse();
        v.ptr.live = arena_.mkTrue();
        v.ptr.offset = arena_.mkZero();
        v.ptr.cap = arena_.mkZero();
        v.ptr.len = arena_.mkZero();
        v.ptr.shapeRank = arena_.mkZero();
        v.ptr.isAcyclicRec = true;
        return v;
    }

    SymVal evalNode(const hir::StrConst &n, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        v.ptr.valid = true;
        // Immutable static string literals occupy distinct negative object IDs, provably
        // disjoint from all mutable heap/stack/zone/parameter objects (which have obj > 0).
        v.ptr.obj = arena_.mkInt(-(nextObjId_++));
        v.ptr.region = arena_.mkZero();
        v.ptr.nonNull = arena_.mkTrue();
        v.ptr.live = arena_.mkTrue();
        v.ptr.offset = arena_.mkZero();
        const int64_t sz = static_cast<int64_t>(n.value.size());
        v.ptr.cap = arena_.mkInt(sz);
        v.ptr.len = arena_.mkInt(sz);
        v.ptr.isSlice = true;
        return v;
    }

    SymVal evalNode(const hir::LocalRef &n, TypeId tid, Span span, SymState &state) {
        if (n.local >= state.locals.size()) return makeFreshTypedVal(tid, "local", false, 1);
        const auto &decl = fn_.locals[n.local];
        if (program_.needsDrop(decl.type)) {
            vc_.prove(arena_, state.pathAsserts, state.dropLive[n.local], fn_.name,
                      hir::Z3ObligationKind::MoveOwnership,
                      "local `" + decl.name + "` was already moved or dropped on a reachable path",
                      "avoid using `" + decl.name + "` after moving it, or reinitialize it first",
                      span);
            if (n.isMove) {
                state.dropLive[n.local] = arena_.mkFalse();
            }
        }
        return state.locals[n.local];
    }

    SymVal evalNode(const hir::GlobalRef &n, TypeId tid, Span, SymState &) {
        elevateEffect(hir::MemoryEffectKind::GlobalEffect);
        const std::string gname = (n.global < program_.externGlobals.size())
                                      ? program_.externGlobals[n.global].name
                                      : "global";
        SymVal v = makeFreshTypedVal(tid, gname, true, /*regionDepth=*/0);
        if (n.global < program_.externGlobals.size() &&
            program_.externGlobals[n.global].init.has_value()) {
            const ConstValue &cv = *program_.externGlobals[n.global].init;
            if (cv.kind == ConstKind::Int) {
                v.intVal = arena_.mkInt(static_cast<int64_t>(cv.intBits));
            } else if (cv.kind == ConstKind::Bool) {
                v.boolVal = arena_.mkBool(cv.boolVal);
            }
        }
        if (v.ptr.valid) {
            v.ptr.obj = arena_.mkInt(1 + static_cast<int64_t>(n.global));
            v.ptr.region = arena_.mkZero();
        }
        return v;
    }

    SymVal evalNode(const hir::FnRef &, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        v.ptr.valid = true;
        v.ptr.obj = arena_.mkInt(nextObjId_++);
        v.ptr.region = arena_.mkZero();
        v.ptr.nonNull = arena_.mkTrue();
        v.ptr.live = arena_.mkTrue();
        v.ptr.offset = arena_.mkZero();
        v.ptr.cap = arena_.mkOne();
        v.ptr.len = arena_.mkOne();
        return v;
    }

    SymVal evalNode(const hir::UnaryExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal op = evalExpr(n.operand.get(), state);
        SymVal res;
        res.type = tid;
        switch (n.op) {
        case ast::UnaryOp::Neg:
            if (op.intVal != kInvalidTerm) {
                res.intVal = arena_.mkNeg(op.intVal);
                checkIndexOverflow(res.intVal, span, state, "negation");
            }
            break;
        case ast::UnaryOp::Pos:
            res = op;
            break;
        case ast::UnaryOp::Not:
            if (op.boolVal != kInvalidTerm) res.boolVal = arena_.mkNot(op.boolVal);
            break;
        case ast::UnaryOp::BitNot:
            if (program_.types.isConcreteInt(tid)) {
                if (op.intVal != kInvalidTerm) {
                    if (program_.types.isSignedInt(tid)) {
                        // Exact two's-complement identity: ~x == -x - 1
                        res.intVal = arena_.mkSub(arena_.mkNeg(op.intVal), arena_.mkOne());
                    } else {
                        const uint32_t bw = program_.types.bitWidth(tid);
                        if (bw > 0 && bw < 64) {
                            const int64_t mask = static_cast<int64_t>((1ULL << bw) - 1ULL);
                            res.intVal = arena_.mkSub(arena_.mkInt(mask), op.intVal);
                        } else {
                            res.intVal = arena_.mkSym(SmtSort::Int, "bitnot", false);
                            addTypeAxioms(res.intVal, tid);
                        }
                    }
                } else {
                    res.intVal = arena_.mkSym(SmtSort::Int, "bitnot", false);
                    addTypeAxioms(res.intVal, tid);
                }
            }
            break;
        }
        return res;
    }

    SymVal evalNode(const hir::AddrOfExpr &n, TypeId tid, Span, SymState &state) {
        const bool isMut = program_.types.isPointer(tid) && program_.types.get(tid).ptrInfo.isMutable;
        SymVal v;
        v.type = tid;
        v.ptr = evalLValueAddr(n.operand.get(), state, isMut);
        return v;
    }

    SymVal evalNode(const hir::DerefExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal pv = evalExpr(n.operand.get(), state);
        checkPtrReadable(pv.ptr, span, state, "pointer dereference");
        if (pv.ptr.fromParam && pv.ptr.paramIdx < summary_.params.size()) {
            summary_.params[pv.ptr.paramIdx].reads = true;
            elevateEffect(hir::MemoryEffectKind::ArgMemRead);
        } else {
            elevateEffect(hir::MemoryEffectKind::ReadOnly);
        }
        if (pv.ptr.valid) {
            recordLoopAccess(pv.ptr.obj, pv.ptr.offset, false, span, state);
            if (program_.types.isConcreteInt(tid) || program_.types.isBool(tid)) {
                auto ait = state.arrayMem.find(pv.ptr.obj);
                if (ait != state.arrayMem.end()) {
                    return decodeIntToElem(arena_.mkSelect(ait->second, pv.ptr.offset), tid);
                }
            }
        }
        // If dereferencing `&local` directly, preserve local's tracked value when single-element.
        if (pv.ptr.rootLocal != hir::kInvalidLocalId && pv.ptr.rootLocal < state.locals.size() &&
            pv.ptr.fieldPathHash == 0 && !pv.ptr.inUnion) {
            int64_t off = 0;
            if (arena_.isConstInt(pv.ptr.offset, off) && off == 0 &&
                state.locals[pv.ptr.rootLocal].type == tid) {
                return state.locals[pv.ptr.rootLocal];
            }
        }
        return makeFreshTypedVal(tid, "deref", false, 0);
    }

    void applyBitfieldRangeAxiom(const hir::FieldAccessExpr &n, TypeId tid, SymVal &val,
                                 SymState &state) {
        if (val.intVal == kInvalidTerm || n.recordId == kInvalidRecordId ||
            n.recordId >= program_.types.records().size()) {
            return;
        }
        const RecordDef &rd = program_.types.getRecord(n.recordId);
        if (n.fieldIndex >= rd.fields.size()) return;
        const RecordFieldInfo &fi = rd.fields[n.fieldIndex];
        if (!fi.isBitfield || fi.bitWidth == 0 || fi.bitWidth >= 64) return;
        if (program_.types.isUnsignedInt(tid)) {
            const int64_t hi = static_cast<int64_t>((1ULL << fi.bitWidth) - 1ULL);
            TermId loT = arena_.mkGe(val.intVal, arena_.mkZero());
            TermId hiT = arena_.mkLe(val.intVal, arena_.mkInt(hi));
            arena_.addSymAxiom(val.intVal, loT);
            arena_.addSymAxiom(val.intVal, hiT);
            state.pathAsserts.push_back(loT);
            state.pathAsserts.push_back(hiT);
        } else if (program_.types.isSignedInt(tid)) {
            const int64_t half = static_cast<int64_t>(1ULL << (fi.bitWidth - 1U));
            TermId loT = arena_.mkGe(val.intVal, arena_.mkInt(-half));
            TermId hiT = arena_.mkLe(val.intVal, arena_.mkInt(half - 1));
            arena_.addSymAxiom(val.intVal, loT);
            arena_.addSymAxiom(val.intVal, hiT);
            state.pathAsserts.push_back(loT);
            state.pathAsserts.push_back(hiT);
        }
    }

    SymVal evalNode(const hir::FieldAccessExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal base = evalExpr(n.base.get(), state);
        if (n.autoDeref) {
            checkPtrReadable(base.ptr, span, state, "field access through pointer");
            if (base.ptr.fromParam && base.ptr.paramIdx < summary_.params.size()) {
                summary_.params[base.ptr.paramIdx].reads = true;
                elevateEffect(hir::MemoryEffectKind::ArgMemRead);
            }
            // Dereference `&local` if exact match
            if (base.ptr.rootLocal != hir::kInvalidLocalId &&
                base.ptr.rootLocal < state.locals.size()) {
                auto it = state.locals[base.ptr.rootLocal].fields.find(n.fieldIndex);
                if (it != state.locals[base.ptr.rootLocal].fields.end() && it->second) {
                    SymVal out = *it->second;
                    applyBitfieldRangeAxiom(n, tid, out, state);
                    return out;
                }
            }
            // Check exact tracked heap/zone node fields (bounded recursive shape analysis).
            if (base.ptr.valid && base.ptr.obj != kInvalidTerm) {
                auto hit = state.heapNodeFields.find(base.ptr.obj);
                if (hit != state.heapNodeFields.end()) {
                    auto fit = hit->second.find(n.fieldIndex);
                    if (fit != hit->second.end()) {
                        SymVal out = fit->second;
                        applyBitfieldRangeAxiom(n, tid, out, state);
                        return out;
                    }
                }
                // Acyclic recursive link traversal (`cur.next`): preserves liveness & region,
                // and strictly lowers acyclic shape depth (`0 <= next.rank < cur.rank`)!
                if (base.ptr.isAcyclicRec && isSelfFieldOf(n.recordId, n.fieldIndex) &&
                    program_.types.isPointer(tid)) {
                    SymVal nextPtr = makeFreshTypedVal(tid, "node.next", false, 0);
                    nextPtr.ptr.region = base.ptr.region;
                    nextPtr.ptr.live = base.ptr.live;
                    nextPtr.ptr.isAcyclicRec = true;
                    nextPtr.ptr.shapeRank = arena_.mkSym(SmtSort::Int, "next.rank", false);
                    arena_.addSymAxiom(nextPtr.ptr.shapeRank,
                                       arena_.mkGe(nextPtr.ptr.shapeRank, arena_.mkZero()));
                    if (base.ptr.shapeRank != kInvalidTerm) {
                        arena_.addSymAxiom(
                            nextPtr.ptr.shapeRank,
                            arena_.mkLt(nextPtr.ptr.shapeRank, base.ptr.shapeRank));
                    }
                    arena_.addSymAxiom(
                        nextPtr.ptr.shapeRank,
                        arena_.mkImplies(nextPtr.ptr.nonNull,
                                         arena_.mkGe(nextPtr.ptr.shapeRank, arena_.mkOne())));
                    return nextPtr;
                }
            }
        } else {
            const bool isUnion = (n.recordId != kInvalidRecordId &&
                                  n.recordId < program_.types.records().size() &&
                                  program_.types.getRecord(n.recordId).isUnion);
            if (!isUnion ||
                (base.activeUnionField.has_value() && *base.activeUnionField == n.fieldIndex)) {
                auto it = base.fields.find(n.fieldIndex);
                if (it != base.fields.end() && it->second) {
                    SymVal out = *it->second;
                    applyBitfieldRangeAxiom(n, tid, out, state);
                    return out;
                }
            }
        }
        std::string fieldLabel = "field";
        if (n.recordId != kInvalidRecordId && n.recordId < program_.types.records().size()) {
            const RecordDef &rd = program_.types.getRecord(n.recordId);
            if (n.fieldIndex < rd.fields.size()) {
                fieldLabel = rd.fields[n.fieldIndex].name;
            }
        }
        SymVal fresh = makeFreshTypedVal(tid, fieldLabel, false, 0);
        applyBitfieldRangeAxiom(n, tid, fresh, state);
        return fresh;
    }

    SymVal evalNode(const hir::TupleLitExpr &n, TypeId tid, Span, SymState &state) {
        SymVal v;
        v.type = tid;
        for (uint32_t i = 0; i < n.elements.size(); ++i) {
            v.fields[i] = std::make_shared<SymVal>(evalExpr(n.elements[i].get(), state));
        }
        return v;
    }

    SymVal evalNode(const hir::TupleIndexExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal base = evalExpr(n.base.get(), state);
        if (n.autoDeref) {
            checkPtrReadable(base.ptr, span, state, "tuple element access through pointer");
        } else {
            auto it = base.fields.find(n.index);
            if (it != base.fields.end() && it->second) return *it->second;
        }
        return makeFreshTypedVal(tid, "tuple_elem", false, 0);
    }

    SymVal evalNode(const hir::SlicePropExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal base = evalExpr(n.base.get(), state);
        if (n.autoDeref) {
            checkPtrReadable(base.ptr, span, state, "slice property access through pointer");
        }
        if (n.isPtr) {
            SymVal v;
            v.type = tid;
            v.ptr = base.ptr;
            v.ptr.isSlice = false;
            if (v.ptr.valid && v.ptr.len != kInvalidTerm) {
                v.ptr.cap = arena_.mkAdd(v.ptr.offset, v.ptr.len);
            }
            return v;
        }
        SymVal v;
        v.type = tid;
        if (base.ptr.valid && base.ptr.len != kInvalidTerm) {
            v.intVal = base.ptr.len;
        } else {
            v.intVal = arena_.mkSym(SmtSort::Int, "slice.len", true);
            arena_.addSymAxiom(v.intVal, arena_.mkGe(v.intVal, arena_.mkZero()));
        }
        return v;
    }

    SymVal evalNode(const hir::IndexExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal base = evalExpr(n.base.get(), state);
        ++inIndexExpr_;
        SymVal idx = evalExpr(n.index.get(), state);
        --inIndexExpr_;
        if (idx.intVal != kInvalidTerm) {
            instantiateForallAssumptions(idx.intVal, state);
        }
        TermId len = resolveContainerLen(base, n.containerType);
        checkIndexBounds(base, idx, len, n.autoDeref, span, state);
        if (base.ptr.valid && idx.intVal != kInvalidTerm) {
            TermId addr = arena_.mkAdd(base.ptr.offset, idx.intVal);
            if (addr != idx.intVal) {
                instantiateForallAssumptions(addr, state);
            }
            recordLoopAccess(base.ptr.obj, addr, false, span, state);
            // Alias-aware Theory of Arrays: read Int, Bool, or Pointer element properties!
            if (program_.types.isConcreteInt(tid) || program_.types.isBool(tid)) {
                auto it = state.arrayMem.find(base.ptr.obj);
                if (it == state.arrayMem.end() && !state.forallAssumptions.empty() &&
                    base.ptr.obj != kInvalidTerm) {
                    TermId freshArr = arena_.mkSym(SmtSort::IntArray, "arr_read", false);
                    it = state.arrayMem.emplace(base.ptr.obj, freshArr).first;
                }
                if (it != state.arrayMem.end()) {
                    TermId sel = arena_.mkSelect(it->second, addr);
                    auto rit = state.arrElemRange.find(base.ptr.obj);
                    if (rit != state.arrElemRange.end() && program_.types.isConcreteInt(tid)) {
                        if (rit->second.allNonNeg) {
                            state.pathAsserts.push_back(arena_.mkGe(sel, arena_.mkZero()));
                        }
                        for (TermId uBnd : rit->second.upperLts) {
                            state.pathAsserts.push_back(arena_.mkLt(sel, uBnd));
                        }
                    }
                    return decodeIntToElem(sel, tid);
                }
                auto rit = state.arrElemRange.find(base.ptr.obj);
                if (rit != state.arrElemRange.end() && program_.types.isConcreteInt(tid)) {
                    SymVal ev = makeFreshTypedVal(tid, "elem", false, 0);
                    if (rit->second.allNonNeg) {
                        arena_.addSymAxiom(ev.intVal, arena_.mkGe(ev.intVal, arena_.mkZero()));
                    }
                    for (TermId uBnd : rit->second.upperLts) {
                        arena_.addSymAxiom(ev.intVal, arena_.mkLt(ev.intVal, uBnd));
                    }
                    return ev;
                }
            } else if (program_.types.isPointer(tid)) {
                auto nit = state.ptrArrayNonNull.find(base.ptr.obj);
                auto lit = state.ptrArrayLive.find(base.ptr.obj);
                if (nit != state.ptrArrayNonNull.end() || lit != state.ptrArrayLive.end()) {
                    SymVal v = makeFreshTypedVal(tid, "ptr_elem", false, 0);
                    if (nit != state.ptrArrayNonNull.end()) {
                        v.ptr.nonNull =
                            arena_.mkNe(arena_.mkSelect(nit->second, addr), arena_.mkZero());
                    }
                    if (lit != state.ptrArrayLive.end()) {
                        v.ptr.live =
                            arena_.mkNe(arena_.mkSelect(lit->second, addr), arena_.mkZero());
                    }
                    return v;
                }
            }
        }
        return makeFreshTypedVal(tid, "elem", false, 0);
    }

    SymVal evalNode(const hir::SliceExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal base = evalExpr(n.base.get(), state);
        if (n.autoDeref) {
            checkPtrReadable(base.ptr, span, state, "auto-dereferenced slice operation", false);
        } else if (base.ptr.valid) {
            vc_.prove(arena_, state.pathAsserts, base.ptr.live, fn_.name,
                      hir::Z3ObligationKind::ZoneLifetime,
                      "slicing container requires a live backing allocation",
                      "ensure the base container has not escaped its `zone`", span);
        }
        TermId baseLen = resolveContainerLen(base, n.baseContainerType);
        ++inIndexExpr_;
        TermId lo = n.start ? evalExpr(n.start.get(), state).intVal : arena_.mkZero();
        TermId hi = n.end ? evalExpr(n.end.get(), state).intVal : baseLen;
        --inIndexExpr_;
        if (lo == kInvalidTerm) lo = arena_.mkSym(SmtSort::Int, "slice_lo", true);
        if (hi == kInvalidTerm) hi = arena_.mkSym(SmtSort::Int, "slice_hi", true);

        TermId boundsGoal =
            n.inclusive
                ? arena_.mkAnd(arena_.mkGe(lo, arena_.mkZero()),
                               arena_.mkAnd(arena_.mkLe(lo, hi), arena_.mkLt(hi, baseLen)))
                : arena_.mkAnd(arena_.mkGe(lo, arena_.mkZero()),
                               arena_.mkAnd(arena_.mkLe(lo, hi), arena_.mkLe(hi, baseLen)));
        vc_.prove(arena_, state.pathAsserts, boundsGoal, fn_.name,
                  hir::Z3ObligationKind::SliceBounds,
                  n.inclusive ? "inclusive slice range must satisfy 0 <= start <= end < length"
                              : "slice range must satisfy 0 <= start <= end <= length",
                  "guard slice bounds before slicing so start <= end and end stays within length",
                  span);

        SymVal res;
        res.type = tid;
        res.ptr = base.ptr;
        if (!res.ptr.valid) {
            res.ptr = evalLValueAddr(n.base.get(), state,
                                     program_.types.isSlice(tid) &&
                                         program_.types.get(tid).sliceInfo.isMutable);
        }
        res.ptr.valid = true;
        res.ptr.offset = arena_.mkAdd(res.ptr.offset, lo);
        res.ptr.len = n.inclusive ? arena_.mkAdd(arena_.mkSub(hi, lo), arena_.mkOne())
                                  : arena_.mkSub(hi, lo);
        res.ptr.cap = arena_.mkAdd(res.ptr.offset, res.ptr.len);
        res.ptr.isSlice = true;
        res.ptr.isArray = false;
        res.ptr.isMutable =
            program_.types.isSlice(tid) && program_.types.get(tid).sliceInfo.isMutable;
        return res;
    }

    SymVal evalNode(const hir::RecordLitExpr &n, TypeId tid, Span, SymState &state) {
        SymVal v;
        v.type = tid;
        for (const auto &[fi, fe] : n.fieldInits) {
            v.fields[fi] = std::make_shared<SymVal>(evalExpr(fe.get(), state));
        }
        return v;
    }

    SymVal evalNode(const hir::ChoiceLitExpr &n, TypeId tid, Span, SymState &state) {
        SymVal v;
        v.type = tid;
        v.choiceTag = arena_.mkInt(static_cast<int64_t>(n.variantIndex));
        if (n.tuplePayload) {
            v.fields[0] = std::make_shared<SymVal>(evalExpr(n.tuplePayload.get(), state));
        }
        for (const auto &[fi, fe] : n.fieldInits) {
            v.fields[fi] = std::make_shared<SymVal>(evalExpr(fe.get(), state));
        }
        return v;
    }

    SymVal evalNode(const hir::ArrayLitExpr &n, TypeId tid, Span, SymState &state) {
        std::vector<SymVal> elems;
        elems.reserve(n.elements.size());
        for (const auto &e : n.elements) elems.push_back(evalExpr(e.get(), state));
        const int64_t objId = nextObjId_++;
        SymVal v;
        v.type = tid;
        v.ptr.valid = true;
        v.ptr.obj = arena_.mkInt(objId);
        v.ptr.region = arena_.mkInt(state.curZoneDepth);
        v.ptr.nonNull = arena_.mkTrue();
        v.ptr.live = arena_.mkTrue();
        v.ptr.offset = arena_.mkZero();
        const int64_t len = static_cast<int64_t>(n.elements.size());
        v.ptr.cap = arena_.mkInt(len);
        v.ptr.len = arena_.mkInt(len);
        v.ptr.isArray = true;

        // Theory of Arrays: track exact element values for Int, Bool, and Pointer array literals.
        const TypeEntry &te = program_.types.get(tid);
        if (te.kind == TypeKind::Array && elems.size() <= 64) {
            const TypeId elemTy = te.arrayInfo.element;
            if (program_.types.isConcreteInt(elemTy) || program_.types.isBool(elemTy)) {
                TermId arr = arena_.mkSym(SmtSort::IntArray, "arr_lit", false);
                for (size_t i = 0; i < elems.size(); ++i) {
                    TermId ev = encodeElemToInt(elems[i], elemTy);
                    if (ev != kInvalidTerm) {
                        arr = arena_.mkStore(arr, arena_.mkInt(static_cast<int64_t>(i)), ev);
                    }
                }
                state.arrayMem[v.ptr.obj] = arr;
                if (program_.types.isConcreteInt(elemTy)) {
                    bool allNn = !elems.empty();
                    for (const auto &el : elems) {
                        if (el.intVal == kInvalidTerm ||
                            !vc_.queryUnsat(arena_, state.pathAsserts,
                                            arena_.mkGe(el.intVal, arena_.mkZero()))) {
                            allNn = false;
                            break;
                        }
                    }
                    if (allNn) state.arrElemRange[v.ptr.obj].allNonNeg = true;
                }
            } else if (program_.types.isPointer(elemTy)) {
                TermId nnArr = arena_.mkSym(SmtSort::IntArray, "parr_lit_nn", false);
                TermId lvArr = arena_.mkSym(SmtSort::IntArray, "parr_lit_lv", false);
                for (size_t i = 0; i < elems.size(); ++i) {
                    if (elems[i].ptr.valid) {
                        TermId idxT = arena_.mkInt(static_cast<int64_t>(i));
                        nnArr = arena_.mkStore(
                            nnArr, idxT,
                            arena_.mkIte(elems[i].ptr.nonNull, arena_.mkOne(), arena_.mkZero()));
                        lvArr = arena_.mkStore(
                            lvArr, idxT,
                            arena_.mkIte(elems[i].ptr.live, arena_.mkOne(), arena_.mkZero()));
                    }
                }
                state.ptrArrayNonNull[v.ptr.obj] = nnArr;
                state.ptrArrayLive[v.ptr.obj] = lvArr;
            }
        }
        return v;
    }

    SymVal evalNode(const hir::ArrayRepeatExpr &n, TypeId tid, Span, SymState &state) {
        SymVal elemVal = evalExpr(n.value.get(), state);
        const int64_t objId = nextObjId_++;
        SymVal v;
        v.type = tid;
        v.ptr.valid = true;
        v.ptr.obj = arena_.mkInt(objId);
        v.ptr.region = arena_.mkInt(state.curZoneDepth);
        v.ptr.nonNull = arena_.mkTrue();
        v.ptr.live = arena_.mkTrue();
        v.ptr.offset = arena_.mkZero();
        const int64_t len = static_cast<int64_t>(n.count);
        v.ptr.cap = arena_.mkInt(len);
        v.ptr.len = arena_.mkInt(len);
        v.ptr.isArray = true;
        const TypeEntry &te = program_.types.get(tid);
        if (te.kind == TypeKind::Array) {
            const TypeId elemTy = te.arrayInfo.element;
            TermId ev = encodeElemToInt(elemVal, elemTy);
            if (ev != kInvalidTerm) {
                state.arrayMem[v.ptr.obj] = arena_.mkConstArray(ev);
                if (program_.types.isConcreteInt(elemTy) &&
                    vc_.queryUnsat(arena_, state.pathAsserts, arena_.mkGe(ev, arena_.mkZero()))) {
                    state.arrElemRange[v.ptr.obj].allNonNeg = true;
                }
            } else if (program_.types.isPointer(elemTy) && elemVal.ptr.valid) {
                state.ptrArrayNonNull[v.ptr.obj] = arena_.mkConstArray(
                    arena_.mkIte(elemVal.ptr.nonNull, arena_.mkOne(), arena_.mkZero()));
                state.ptrArrayLive[v.ptr.obj] = arena_.mkConstArray(
                    arena_.mkIte(elemVal.ptr.live, arena_.mkOne(), arena_.mkZero()));
            }
        }
        return v;
    }

    SymVal evalNode(const hir::BinaryExpr &n, TypeId tid, Span span, SymState &state) {
        // Short-circuit boolean operators propagate LHS path conditions into RHS!
        if (n.op == ast::BinaryOp::LogAnd) {
            SymVal lv = evalExpr(n.lhs.get(), state);
            TermId lb = (lv.boolVal != kInvalidTerm) ? lv.boolVal
                                                    : arena_.mkSym(SmtSort::Bool, "lhs", false);
            SymState rhsState = state;
            rhsState.pathAsserts.push_back(lb);
            SymVal rv = evalExpr(n.rhs.get(), rhsState);
            TermId rb = (rv.boolVal != kInvalidTerm) ? rv.boolVal
                                                    : arena_.mkSym(SmtSort::Bool, "rhs", false);
            SymVal res;
            res.type = tid;
            res.boolVal = arena_.mkAnd(lb, rb);
            return res;
        }
        if (n.op == ast::BinaryOp::LogOr) {
            SymVal lv = evalExpr(n.lhs.get(), state);
            TermId lb = (lv.boolVal != kInvalidTerm) ? lv.boolVal
                                                    : arena_.mkSym(SmtSort::Bool, "lhs", false);
            SymState rhsState = state;
            rhsState.pathAsserts.push_back(arena_.mkNot(lb));
            SymVal rv = evalExpr(n.rhs.get(), rhsState);
            TermId rb = (rv.boolVal != kInvalidTerm) ? rv.boolVal
                                                    : arena_.mkSym(SmtSort::Bool, "rhs", false);
            SymVal res;
            res.type = tid;
            res.boolVal = arena_.mkOr(lb, rb);
            return res;
        }

        SymVal lv = evalExpr(n.lhs.get(), state);
        SymVal rv = evalExpr(n.rhs.get(), state);
        SymVal res;
        res.type = tid;

        // Pointer null & equality comparisons (`p == null`, `p != null`, `p == q`).
        if ((n.op == ast::BinaryOp::Eq || n.op == ast::BinaryOp::Ne) &&
            (lv.ptr.valid || rv.ptr.valid)) {
            const bool lhsIsNull = std::holds_alternative<hir::NullConst>(n.lhs->node);
            const bool rhsIsNull = std::holds_alternative<hir::NullConst>(n.rhs->node);
            if (rhsIsNull && lv.ptr.valid) {
                res.boolVal = (n.op == ast::BinaryOp::Eq) ? arena_.mkNot(lv.ptr.nonNull)
                                                          : lv.ptr.nonNull;
                return res;
            }
            if (lhsIsNull && rv.ptr.valid) {
                res.boolVal = (n.op == ast::BinaryOp::Eq) ? arena_.mkNot(rv.ptr.nonNull)
                                                          : rv.ptr.nonNull;
                return res;
            }
            if (lv.ptr.valid && rv.ptr.valid) {
                TermId eq = arena_.mkAnd(arena_.mkEq(lv.ptr.obj, rv.ptr.obj),
                                         arena_.mkEq(lv.ptr.offset, rv.ptr.offset));
                res.boolVal = (n.op == ast::BinaryOp::Eq) ? eq : arena_.mkNot(eq);
                return res;
            }
        }

        // Boolean comparisons
        if ((n.op == ast::BinaryOp::Eq || n.op == ast::BinaryOp::Ne) &&
            lv.boolVal != kInvalidTerm && rv.boolVal != kInvalidTerm) {
            TermId eq = arena_.mkEq(lv.boolVal, rv.boolVal);
            res.boolVal = (n.op == ast::BinaryOp::Eq) ? eq : arena_.mkNot(eq);
            return res;
        }

        // Integer arithmetic & comparisons
        if (lv.intVal != kInvalidTerm && rv.intVal != kInvalidTerm) {
            switch (n.op) {
            case ast::BinaryOp::Add:
                res.intVal = arena_.mkAdd(lv.intVal, rv.intVal);
                checkIndexOverflow(res.intVal, span, state, "addition");
                return res;
            case ast::BinaryOp::Sub:
                res.intVal = arena_.mkSub(lv.intVal, rv.intVal);
                checkIndexOverflow(res.intVal, span, state, "subtraction");
                return res;
            case ast::BinaryOp::Mul:
                res.intVal = arena_.mkMul(lv.intVal, rv.intVal);
                checkIndexOverflow(res.intVal, span, state, "multiplication");
                return res;
            case ast::BinaryOp::Div:
            case ast::BinaryOp::Rem:
                res.intVal = evalTruncDivMod(lv.intVal, rv.intVal, tid,
                                             n.op == ast::BinaryOp::Div, span, state);
                return res;
            case ast::BinaryOp::Eq:
                res.boolVal = arena_.mkEq(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::Ne:
                res.boolVal = arena_.mkNe(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::Lt:
                res.boolVal = arena_.mkLt(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::Le:
                res.boolVal = arena_.mkLe(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::Gt:
                res.boolVal = arena_.mkGt(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::Ge:
                res.boolVal = arena_.mkGe(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::BitAnd:
                res.intVal = arena_.mkBitAnd(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::BitOr:
                res.intVal = arena_.mkBitOr(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::BitXor:
                res.intVal = arena_.mkBitXor(lv.intVal, rv.intVal);
                return res;
            case ast::BinaryOp::Shl:
            case ast::BinaryOp::Shr: {
                const int64_t bw = static_cast<int64_t>(program_.types.bitWidth(tid));
                const int64_t maxShift = (bw > 0) ? bw : 64;
                TermId shiftOk = arena_.mkAnd(arena_.mkGe(rv.intVal, arena_.mkZero()),
                                              arena_.mkLt(rv.intVal, arena_.mkInt(maxShift)));
                vc_.prove(arena_, state.pathAsserts, shiftOk, fn_.name,
                          hir::Z3ObligationKind::IndexOverflow,
                          "bit shift amount must satisfy 0 <= shift < bit-width",
                          "mask or guard shift count within [0, bit_width - 1]", span);
                res.intVal = (n.op == ast::BinaryOp::Shl) ? arena_.mkBitShl(lv.intVal, rv.intVal)
                                                          : arena_.mkBitAShr(lv.intVal, rv.intVal);
                return res;
            }
            default:
                if (program_.types.isConcreteInt(tid)) {
                    res.intVal = arena_.mkSym(SmtSort::Int, "bitop", false);
                    addTypeAxioms(res.intVal, tid);
                }
                return res;
            }
        }

        if (program_.types.isBool(tid)) {
            res.boolVal = arena_.mkSym(SmtSort::Bool, "cmp", false);
        } else if (program_.types.isConcreteInt(tid)) {
            res.intVal = arena_.mkSym(SmtSort::Int, "arith", false);
            addTypeAxioms(res.intVal, tid);
        }
        return res;
    }

    SymVal evalNode(const hir::AssignExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal rhs = evalExpr(n.value.get(), state);

        auto applyCompound = [&](const SymVal &cur) -> SymVal {
            if (n.op == ast::AssignOp::Assign) return rhs;
            SymVal out = cur;
            if (cur.intVal == kInvalidTerm || rhs.intVal == kInvalidTerm) {
                if (program_.types.isConcreteInt(cur.type)) {
                    out.intVal = arena_.mkSym(SmtSort::Int, "compound", false);
                    addTypeAxioms(out.intVal, cur.type);
                }
                return out;
            }
            switch (n.op) {
            case ast::AssignOp::AddAssign:
                out.intVal = arena_.mkAdd(cur.intVal, rhs.intVal);
                checkIndexOverflow(out.intVal, span, state, "addition");
                break;
            case ast::AssignOp::SubAssign:
                out.intVal = arena_.mkSub(cur.intVal, rhs.intVal);
                checkIndexOverflow(out.intVal, span, state, "subtraction");
                break;
            case ast::AssignOp::MulAssign:
                out.intVal = arena_.mkMul(cur.intVal, rhs.intVal);
                checkIndexOverflow(out.intVal, span, state, "multiplication");
                break;
            case ast::AssignOp::DivAssign:
            case ast::AssignOp::RemAssign:
                out.intVal = evalTruncDivMod(cur.intVal, rhs.intVal, cur.type,
                                             n.op == ast::AssignOp::DivAssign, span, state);
                break;
            case ast::AssignOp::BitAndAssign:
                out.intVal = arena_.mkBitAnd(cur.intVal, rhs.intVal);
                break;
            case ast::AssignOp::BitOrAssign:
                out.intVal = arena_.mkBitOr(cur.intVal, rhs.intVal);
                break;
            case ast::AssignOp::BitXorAssign:
                out.intVal = arena_.mkBitXor(cur.intVal, rhs.intVal);
                break;
            case ast::AssignOp::ShlAssign:
            case ast::AssignOp::ShrAssign: {
                const int64_t bw = static_cast<int64_t>(program_.types.bitWidth(cur.type));
                const int64_t maxShift = (bw > 0) ? bw : 64;
                TermId shiftOk = arena_.mkAnd(arena_.mkGe(rhs.intVal, arena_.mkZero()),
                                              arena_.mkLt(rhs.intVal, arena_.mkInt(maxShift)));
                vc_.prove(arena_, state.pathAsserts, shiftOk, fn_.name,
                          hir::Z3ObligationKind::IndexOverflow,
                          "compound bit shift amount must satisfy 0 <= shift < bit-width",
                          "mask or guard shift count within [0, bit_width - 1]", span);
                out.intVal = (n.op == ast::AssignOp::ShlAssign)
                                 ? arena_.mkBitShl(cur.intVal, rhs.intVal)
                                 : arena_.mkBitAShr(cur.intVal, rhs.intVal);
                break;
            }
            default:
                out.intVal = arena_.mkSym(SmtSort::Int, "compound_bit", false);
                addTypeAxioms(out.intVal, cur.type);
                break;
            }
            return out;
        };

        if (auto *lr = std::get_if<hir::LocalRef>(&n.target->node)) {
            if (lr->local < state.locals.size()) {
                SymVal newVal = applyCompound(state.locals[lr->local]);
                const int32_t declDepth = state.localDeclDepth[lr->local];
                checkValueRegionEscape(newVal, arena_.mkInt(declDepth), span, state,
                                       "assignment to `" + fn_.locals[lr->local].name + "`");
                state.locals[lr->local] = std::move(newVal);
                if (program_.needsDrop(fn_.locals[lr->local].type)) {
                    state.dropLive[lr->local] = arena_.mkTrue();
                }
            }
        } else if (auto *gr = std::get_if<hir::GlobalRef>(&n.target->node)) {
            (void)gr;
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            checkValueRegionEscape(rhs, arena_.mkZero(), span, state,
                                   "assignment to static global");
        } else if (auto *dr = std::get_if<hir::DerefExpr>(&n.target->node)) {
            SymVal pv = evalExpr(dr->operand.get(), state);
            checkPtrReadable(pv.ptr, span, state, "write through dereferenced pointer");
            if (pv.ptr.valid) {
                recordLoopAccess(pv.ptr.obj, pv.ptr.offset, true, span, state);
                checkValueRegionEscape(rhs, pv.ptr.region, span, state,
                                       "store through pointer");
                if (pv.ptr.fromParam && pv.ptr.paramIdx < summary_.params.size()) {
                    summary_.params[pv.ptr.paramIdx].writes = true;
                    elevateEffect(hir::MemoryEffectKind::ArgMemReadWrite);
                } else {
                    elevateEffect(hir::MemoryEffectKind::GlobalEffect);
                }
                if (pv.ptr.rootLocal != hir::kInvalidLocalId &&
                    pv.ptr.rootLocal < state.locals.size() && pv.ptr.fieldPathHash == 0) {
                    int64_t off = 0;
                    if (arena_.isConstInt(pv.ptr.offset, off) && off == 0 &&
                        state.locals[pv.ptr.rootLocal].type == n.target->type) {
                        state.locals[pv.ptr.rootLocal] =
                            applyCompound(state.locals[pv.ptr.rootLocal]);
                    }
                } else {
                    SymVal curElem;
                    curElem.type = n.target->type;
                    auto ait = state.arrayMem.find(pv.ptr.obj);
                    if (ait != state.arrayMem.end()) {
                        curElem = decodeIntToElem(arena_.mkSelect(ait->second, pv.ptr.offset),
                                                  n.target->type);
                    }
                    SymVal storedElem = applyCompound(curElem);
                    storeArrayElementAliasAware(pv.ptr.obj, pv.ptr.offset, storedElem,
                                                n.target->type, state);
                }
            }
        } else if (auto *ix = std::get_if<hir::IndexExpr>(&n.target->node)) {
            SymVal base = evalExpr(ix->base.get(), state);
            ++inIndexExpr_;
            SymVal idx = evalExpr(ix->index.get(), state);
            --inIndexExpr_;
            TermId len = resolveContainerLen(base, ix->containerType);
            checkIndexBounds(base, idx, len, ix->autoDeref, span, state);
            if (base.ptr.valid && idx.intVal != kInvalidTerm) {
                TermId addr = arena_.mkAdd(base.ptr.offset, idx.intVal);
                recordLoopAccess(base.ptr.obj, addr, true, span, state);
                checkValueRegionEscape(rhs, base.ptr.region, span, state,
                                       "indexed element store");
                if (base.ptr.fromParam && base.ptr.paramIdx < summary_.params.size()) {
                    summary_.params[base.ptr.paramIdx].writes = true;
                    elevateEffect(hir::MemoryEffectKind::ArgMemReadWrite);
                }
                // Alias-aware Theory of Arrays store for Int, Bool, and Pointer elements!
                SymVal curElem;
                curElem.type = n.target->type;
                auto ait = state.arrayMem.find(base.ptr.obj);
                if (ait != state.arrayMem.end()) {
                    curElem = decodeIntToElem(arena_.mkSelect(ait->second, addr), n.target->type);
                }
                SymVal storedElem = applyCompound(curElem);
                storeArrayElementAliasAware(base.ptr.obj, addr, storedElem, n.target->type, state);
            }
        } else if (auto *fa = std::get_if<hir::FieldAccessExpr>(&n.target->node)) {
            if (fa->autoDeref) {
                SymVal pv = evalExpr(fa->base.get(), state);
                checkPtrReadable(pv.ptr, span, state, "field store through pointer");
                if (pv.ptr.valid) {
                    checkValueRegionEscape(rhs, pv.ptr.region, span, state,
                                           "field store through pointer");
                    if (pv.ptr.fromParam && pv.ptr.paramIdx < summary_.params.size()) {
                        summary_.params[pv.ptr.paramIdx].writes = true;
                        elevateEffect(hir::MemoryEffectKind::ArgMemReadWrite);
                    }
                    // Update tracked heap/zone node field and bounded acyclic shape rank!
                    if (pv.ptr.obj != kInvalidTerm) {
                        SymVal curField;
                        auto hit = state.heapNodeFields.find(pv.ptr.obj);
                        if (hit != state.heapNodeFields.end()) {
                            auto fit = hit->second.find(fa->fieldIndex);
                            if (fit != hit->second.end()) curField = fit->second;
                        }
                        SymVal newField = applyCompound(curField);
                        state.heapNodeFields[pv.ptr.obj][fa->fieldIndex] = newField;
                        if (isSelfFieldOf(fa->recordId, fa->fieldIndex) && newField.ptr.valid) {
                            // Writing a self-pointer field may introduce a cycle unless proved
                            // `pv.obj != newField.obj` and `newField` is acyclic!
                            const bool disjoint =
                                objsProvablyDisjoint(pv.ptr.obj, newField.ptr.obj, state);
                            const bool stillAcyclic = disjoint && newField.ptr.isAcyclicRec;
                            TermId newRank =
                                (stillAcyclic && newField.ptr.shapeRank != kInvalidTerm)
                                    ? arena_.mkIte(newField.ptr.nonNull,
                                                   arena_.mkAdd(newField.ptr.shapeRank,
                                                                arena_.mkOne()),
                                                   arena_.mkOne())
                                    : kInvalidTerm;
                            for (auto &lv : state.locals) {
                                if (lv.ptr.valid && lv.ptr.obj == pv.ptr.obj) {
                                    lv.ptr.isAcyclicRec = stillAcyclic;
                                    lv.ptr.shapeRank = newRank;
                                }
                            }
                        }
                    }
                }
            } else if (auto *baseLr = std::get_if<hir::LocalRef>(&fa->base->node)) {
                if (baseLr->local < state.locals.size()) {
                    const bool isUnion = (fa->recordId != kInvalidRecordId &&
                                          fa->recordId < program_.types.records().size() &&
                                          program_.types.getRecord(fa->recordId).isUnion);
                    SymVal curField;
                    auto it = state.locals[baseLr->local].fields.find(fa->fieldIndex);
                    if (it != state.locals[baseLr->local].fields.end() && it->second) {
                        curField = *it->second;
                    }
                    SymVal newField = applyCompound(curField);
                    checkValueRegionEscape(newField,
                                           arena_.mkInt(state.localDeclDepth[baseLr->local]), span,
                                           state, "record field assignment");
                    if (isUnion) {
                        // Writing an `extern union` field overwrites all overlapping sibling bytes.
                        state.locals[baseLr->local].fields.clear();
                        state.locals[baseLr->local].activeUnionField = fa->fieldIndex;
                    }
                    state.locals[baseLr->local].fields[fa->fieldIndex] =
                        std::make_shared<SymVal>(std::move(newField));
                }
            } else {
                (void)evalExpr(fa->base.get(), state);
            }
        } else {
            (void)evalExpr(n.target.get(), state);
        }

        SymVal unit;
        unit.type = tid;
        return unit;
    }

    SymVal evalNode(const hir::CastExpr &n, TypeId tid, Span, SymState &state) {
        SymVal src = evalExpr(n.expr.get(), state);
        SymVal dst;
        dst.type = tid;
        if (program_.types.isConcreteInt(tid)) {
            if (src.intVal != kInvalidTerm) {
                // Exact widening or same-signedness cast preserves mathematical integer value
                // when source fits target range.
                const bool widening =
                    program_.types.isConcreteInt(src.type) &&
                    ((program_.types.isSignedInt(src.type) ==
                          program_.types.isSignedInt(tid) &&
                      program_.types.bitWidth(src.type) <= program_.types.bitWidth(tid)) ||
                     (program_.types.isUnsignedInt(src.type) &&
                      program_.types.isSignedInt(tid) &&
                      program_.types.bitWidth(src.type) < program_.types.bitWidth(tid)));
                if (widening) {
                    dst.intVal = src.intVal;
                } else {
                    int64_t c = 0;
                    if (arena_.isConstInt(src.intVal, c)) {
                        // Exact two's-complement constant cast truncation/reinterpretation.
                        const uint64_t rawBits = static_cast<uint64_t>(c);
                        int64_t wrapped = c;
                        bool fitsI64 = true;
                        switch (tid) {
                        case TypeRegistry::kI8: wrapped = static_cast<int8_t>(rawBits); break;
                        case TypeRegistry::kI16: wrapped = static_cast<int16_t>(rawBits); break;
                        case TypeRegistry::kI32: wrapped = static_cast<int32_t>(rawBits); break;
                        case TypeRegistry::kI64: wrapped = static_cast<int64_t>(rawBits); break;
                        case TypeRegistry::kU8: wrapped = static_cast<uint8_t>(rawBits); break;
                        case TypeRegistry::kU16: wrapped = static_cast<uint16_t>(rawBits); break;
                        case TypeRegistry::kU32: wrapped = static_cast<uint32_t>(rawBits); break;
                        case TypeRegistry::kU64:
                            if (rawBits <= static_cast<uint64_t>(kI64Max)) {
                                wrapped = static_cast<int64_t>(rawBits);
                            } else {
                                fitsI64 = false;
                            }
                            break;
                        default: break;
                        }
                        if (fitsI64) {
                            dst.intVal = arena_.mkInt(wrapped);
                        } else {
                            dst.intVal = arena_.mkSym(SmtSort::Int, "cast_u64_big", false);
                            arena_.addSymAxiom(dst.intVal,
                                               arena_.mkGt(dst.intVal, arena_.mkInt(kI64Max)));
                        }
                    } else if (program_.types.isUnsignedInt(tid) &&
                               program_.types.isSignedInt(src.type)) {
                        // Sound: when src >= 0, cast to wider/equal unsigned preserves value.
                        dst.intVal = arena_.mkSym(SmtSort::Int, "cast_u", false);
                        addTypeAxioms(dst.intVal, tid);
                        arena_.addSymAxiom(
                            dst.intVal,
                            arena_.mkImplies(arena_.mkGe(src.intVal, arena_.mkZero()),
                                             arena_.mkEq(dst.intVal, src.intVal)));
                    } else {
                        // Exact in-range narrowing preservation: if Z3 proves `src.intVal` already
                        // fits inside `[min(tid), max(tid)]`, preserve the exact term with zero
                        // Fast path: lossless widening integer casts (e.g. u8->u64, i32->i64)
                        // ALWAYS preserve exact value with zero Z3 queries!
                        bool preserved = false;
                        const TypeId srcTy = n.expr ? n.expr->type : TypeRegistry::kError;
                        const uint32_t srcBits = program_.types.bitWidth(srcTy);
                        const uint32_t dstBits = program_.types.bitWidth(tid);
                        const bool srcUnsigned = program_.types.isUnsignedInt(srcTy);
                        const bool dstUnsigned = program_.types.isUnsignedInt(tid);
                        if (program_.types.isConcreteInt(srcTy) &&
                            ((srcUnsigned == dstUnsigned && srcBits <= dstBits) ||
                             (srcUnsigned && !dstUnsigned && srcBits < dstBits))) {
                            dst.intVal = src.intVal;
                            preserved = true;
                        }
                        if (!preserved) {
                            int64_t loB = 0, hiB = 0;
                            bool hasBounds = true;
                            switch (tid) {
                            case TypeRegistry::kI8: loB = -128; hiB = 127; break;
                            case TypeRegistry::kI16: loB = -32768; hiB = 32767; break;
                            case TypeRegistry::kI32: loB = -2147483648LL; hiB = 2147483647LL; break;
                            case TypeRegistry::kI64: loB = kI64Min; hiB = kI64Max; break;
                            case TypeRegistry::kU8: loB = 0; hiB = 255; break;
                            case TypeRegistry::kU16: loB = 0; hiB = 65535; break;
                            case TypeRegistry::kU32: loB = 0; hiB = 4294967295LL; break;
                            case TypeRegistry::kU64: loB = 0; hiB = kI64Max; break;
                            default: hasBounds = false; break;
                            }
                            if (hasBounds) {
                                TermId fits = arena_.mkAnd(arena_.mkGe(src.intVal, arena_.mkInt(loB)),
                                                           arena_.mkLe(src.intVal, arena_.mkInt(hiB)));
                                if (arena_.sliceForGoal(state.pathAsserts, fits).triviallyProved ||
                                    (!collectCallSites_ && !inHoudiniTrial_ &&
                                     vc_.queryUnsat(arena_, state.pathAsserts, fits,
                                                    /*allowNonlinear=*/false, /*allowBv=*/false))) {
                                    dst.intVal = src.intVal;
                                    preserved = true;
                                }
                            }
                        }
                        if (!preserved) {
                            dst.intVal = arena_.mkSym(SmtSort::Int, "cast", false);
                            addTypeAxioms(dst.intVal, tid);
                        }
                    }
                }
            } else if (src.boolVal != kInvalidTerm) {
                dst.intVal = arena_.mkIte(src.boolVal, arena_.mkOne(), arena_.mkZero());
            } else {
                dst.intVal = arena_.mkSym(SmtSort::Int, "cast", false);
                addTypeAxioms(dst.intVal, tid);
            }
            return dst;
        }
        if (program_.types.isPointer(tid)) {
            if (src.ptr.valid) {
                dst.ptr = src.ptr;
                dst.ptr.isMutable = program_.types.get(tid).ptrInfo.isMutable;
                // Scale element capacity and offset when reinterpreting pointer element widths
                // (e.g., `*i64` cap=4 -> `*u8` cap=32 bytes, or `malloc(32)` `*mut u8` -> `*mut i64` cap=4).
                if (program_.types.isPointer(src.type)) {
                    auto estimateBytes = [&](TypeId pt, auto &&self) -> uint64_t {
                        const TypeEntry &te = program_.types.get(pt);
                        switch (te.kind) {
                        case TypeKind::I8:
                        case TypeKind::U8:
                        case TypeKind::Bool: return 1ULL;
                        case TypeKind::I16:
                        case TypeKind::U16: return 2ULL;
                        case TypeKind::I32:
                        case TypeKind::U32:
                        case TypeKind::F32: return 4ULL;
                        case TypeKind::I64:
                        case TypeKind::U64:
                        case TypeKind::F64:
                        case TypeKind::Pointer:
                        case TypeKind::FnPtr: return 8ULL;
                        case TypeKind::Str:
                        case TypeKind::Slice: return 16ULL;
                        case TypeKind::Array:
                            return te.arrayInfo.length * self(te.arrayInfo.element, self);
                        case TypeKind::Vector:
                            return static_cast<uint64_t>(te.vecInfo.lanes) *
                                   self(te.vecInfo.element, self);
                        case TypeKind::Record: {
                            const RecordDef &rd = program_.types.getRecord(te.recordId);
                            if (rd.hasExplicitCLayout && rd.cSizeBytes > 0) {
                                return rd.cSizeBytes;
                            }
                            if (rd.isOpaque || rd.isZeroSized) return 0ULL;
                            uint64_t total = 0;
                            for (const auto &f : rd.fields) {
                                const uint64_t fs = self(f.type, self);
                                if (rd.isUnion) total = std::max(total, fs);
                                else total += fs;
                            }
                            return total;
                        }
                        default:
                            return 0ULL;
                        }
                    };
                    const uint64_t srcBytes =
                        estimateBytes(program_.types.get(src.type).ptrInfo.pointee, estimateBytes);
                    const uint64_t dstBytes =
                        estimateBytes(program_.types.get(tid).ptrInfo.pointee, estimateBytes);
                    if (srcBytes > 0 && dstBytes > 0 && srcBytes != dstBytes) {
                        auto scaleTerm = [&](TermId t) -> TermId {
                            if (t == kInvalidTerm) return kInvalidTerm;
                            if (srcBytes > dstBytes && (srcBytes % dstBytes) == 0ULL) {
                                return arena_.mkMul(
                                    t, arena_.mkInt(static_cast<int64_t>(srcBytes / dstBytes)));
                            }
                            if (dstBytes > srcBytes && (dstBytes % srcBytes) == 0ULL) {
                                return arena_.mkDiv(
                                    t, arena_.mkInt(static_cast<int64_t>(dstBytes / srcBytes)));
                            }
                            return arena_.mkDiv(
                                arena_.mkMul(t, arena_.mkInt(static_cast<int64_t>(srcBytes))),
                                arena_.mkInt(static_cast<int64_t>(dstBytes)));
                        };
                        dst.ptr.cap = scaleTerm(src.ptr.cap);
                        dst.ptr.offset = scaleTerm(src.ptr.offset);
                        if (src.ptr.len != kInvalidTerm) {
                            dst.ptr.len = scaleTerm(src.ptr.len);
                        }
                    }
                }
            } else {
                dst = makeFreshTypedVal(tid, "ptr_cast", false, 0);
            }
            return dst;
        }
        if (program_.types.isSlice(tid) || program_.types.isStr(tid)) {
            if (src.ptr.valid) {
                dst.ptr = src.ptr;
                dst.ptr.isSlice = true;
                dst.ptr.isArray = false;
                dst.ptr.isMutable =
                    program_.types.isSlice(tid) && program_.types.get(tid).sliceInfo.isMutable;
            } else {
                dst = makeFreshTypedVal(tid, "slice_cast", false, 0);
            }
            return dst;
        }
        if (program_.types.isBool(tid)) {
            if (src.boolVal != kInvalidTerm) {
                dst.boolVal = src.boolVal;
            } else if (src.intVal != kInvalidTerm) {
                dst.boolVal = arena_.mkNe(src.intVal, arena_.mkZero());
            } else {
                dst.boolVal = arena_.mkSym(SmtSort::Bool, "cast_b", false);
            }
            return dst;
        }
        return dst;
    }

    SymVal evalNode(const hir::CallExpr &n, TypeId tid, Span span, SymState &state) {
        std::vector<SymVal> args;
        args.reserve(n.args.size());
        for (const auto &a : n.args) {
            args.push_back(evalExpr(a.get(), state));
        }

        const std::string calleeName =
            (n.callee < program_.functions.size()) ? program_.functions[n.callee].name : "extern";
        const bool calleeIsExtern =
            (n.callee < program_.functions.size()) ? program_.functions[n.callee].isExtern : true;

        // 1. Pairwise pointer/slice argument disjointness check (E4015) whenever at least one
        // argument is mutable (`*mut T` or `[]mut T`) for Stag functions.
        // For `extern "C"` functions, C11 permits aliasing between arbitrary pointer parameters
        // unless restricted by function semantics (`memcpy`/`strcpy`/`strncpy` are checked explicitly
        // via RawMemOverlap below, while `memmove`/`fwrite`/`fread`/`EVP_DigestInit_ex` allow
        // distinct or overlapping C pointers per ISO C11).
        bool callDisjoint = true;
        if (!calleeIsExtern) {
            for (size_t i = 0; i < args.size(); ++i) {
                if (!args[i].ptr.valid) continue;
                for (size_t j = i + 1; j < args.size(); ++j) {
                    if (!args[j].ptr.valid) continue;
                    if (!args[i].ptr.isMutable && !args[j].ptr.isMutable) continue;
                    TermId lenI = (args[i].ptr.isSlice || args[i].ptr.isArray) ? args[i].ptr.len
                                                                               : arena_.mkOne();
                    TermId lenJ = (args[j].ptr.isSlice || args[j].ptr.isArray) ? args[j].ptr.len
                                                                               : arena_.mkOne();
                    const size_t beforeErr = diags_.errorCount();
                    checkDisjointPtrPair(
                        args[i].ptr, args[j].ptr, lenI, lenJ,
                        hir::Z3ObligationKind::CallArgDisjoint,
                        "call to `" + calleeName +
                            "` passes potentially overlapping mutable arguments",
                        span, state);
                    if (diags_.errorCount() > beforeErr) callDisjoint = false;
                }
            }
        }

        // Record call-site facts for interprocedural precondition propagation.
        if (collectCallSites_ && !inHoudiniTrial_ && n.callee < outCallSiteFacts_.size() &&
            !calleeIsExtern) {
            CallSiteFacts &cf = outCallSiteFacts_[n.callee];
            const bool firstCall = (cf.callCount == 0);
            cf.callCount += 1;
            if (firstCall) {
                cf.paramAlwaysNonNull.assign(args.size(), true);
                cf.paramAlwaysNonNeg.assign(args.size(), true);
                cf.paramConstInt.assign(args.size(), std::nullopt);
                cf.paramAlwaysLtSliceLen.assign(args.size(), std::nullopt);
            }
            if (!callDisjoint) cf.allPointerArgsDisjoint = false;
            for (size_t i = 0; i < args.size() && i < cf.paramAlwaysNonNull.size(); ++i) {
                if (args[i].ptr.valid) {
                    if (cf.paramAlwaysNonNull[i] &&
                        !vc_.queryUnsat(arena_, state.pathAsserts, args[i].ptr.nonNull,
                                        /*allowNonlinear=*/false, /*allowBv=*/false)) {
                        cf.paramAlwaysNonNull[i] = false;
                    }
                } else {
                    cf.paramAlwaysNonNull[i] = false;
                }
                if (args[i].intVal != kInvalidTerm) {
                    int64_t c = 0;
                    if (arena_.isConstInt(args[i].intVal, c)) {
                        if (firstCall) {
                            cf.paramConstInt[i] = c;
                        } else if (!cf.paramConstInt[i].has_value() || *cf.paramConstInt[i] != c) {
                            cf.paramConstInt[i] = std::nullopt;
                        }
                    } else {
                        cf.paramConstInt[i] = std::nullopt;
                    }
                    if (cf.paramAlwaysNonNeg[i] &&
                        !vc_.queryUnsat(arena_, state.pathAsserts,
                                        arena_.mkGe(args[i].intVal, arena_.mkZero()),
                                        /*allowNonlinear=*/false, /*allowBv=*/false)) {
                        cf.paramAlwaysNonNeg[i] = false;
                    }
                    // Check if args[i] < args[j].len for some slice parameter j
                    if (firstCall) {
                        for (size_t j = 0; j < args.size(); ++j) {
                            if (i != j && args[j].ptr.valid && args[j].ptr.len != kInvalidTerm &&
                                vc_.queryUnsat(arena_, state.pathAsserts,
                                               arena_.mkLt(args[i].intVal, args[j].ptr.len),
                                               /*allowNonlinear=*/false, /*allowBv=*/false)) {
                                cf.paramAlwaysLtSliceLen[i] = static_cast<uint32_t>(j);
                                break;
                            }
                        }
                    } else if (cf.paramAlwaysLtSliceLen[i].has_value()) {
                        const uint32_t sj = *cf.paramAlwaysLtSliceLen[i];
                        if (sj >= args.size() || !args[sj].ptr.valid ||
                            args[sj].ptr.len == kInvalidTerm ||
                            !vc_.queryUnsat(arena_, state.pathAsserts,
                                           arena_.mkLt(args[i].intVal, args[sj].ptr.len),
                                           /*allowNonlinear=*/false, /*allowBv=*/false)) {
                            cf.paramAlwaysLtSliceLen[i] = std::nullopt;
                        }
                    }
                } else {
                    cf.paramAlwaysNonNeg[i] = false;
                    cf.paramConstInt[i] = std::nullopt;
                }
            }
        }

        // 2. C Standard Library & Foreign C Function Models (`malloc`, `calloc`, `realloc`, `free`,
        //    `memcpy`, `memmove`, `memset`, `memcmp`, `strlen`, `strnlen`, plus C header attributes).
        if (calleeIsExtern) {
            const hir::Function *extFn =
                (n.callee < program_.functions.size()) ? &program_.functions[n.callee] : nullptr;
            if (extFn && extFn->cAttrConst) {
                // GNU __attribute__((const)): no memory read/write effects.
            } else if (extFn && extFn->cAttrPure) {
                elevateEffect(hir::MemoryEffectKind::ReadOnly);
            } else {
                elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            }

            const std::string cHeaderSuffix =
                (extFn && extFn->isCImport && !extFn->cHeaderPath.empty())
                    ? (" from '" + extFn->cHeaderPath + "'")
                    : "";
            auto fmtCArg = [&](size_t pi) -> std::string {
                std::string s = "argument " + std::to_string(pi + 1);
                if (extFn && pi < extFn->cParamNames.size() && !extFn->cParamNames[pi].empty()) {
                    s += " ('" + extFn->cParamNames[pi] + "')";
                }
                return s;
            };

            // Enforce GNU __attribute__((nonnull(...))) / _Nonnull preconditions on imported C calls!
            if (extFn && !extFn->cParamNonNull.empty()) {
                for (size_t pi = 0; pi < args.size() && pi < extFn->cParamNonNull.size(); ++pi) {
                    if (!extFn->cParamNonNull[pi] || !args[pi].ptr.valid) continue;
                    vc_.prove(arena_, state.pathAsserts, args[pi].ptr.nonNull, fn_.name,
                              hir::Z3ObligationKind::NullDeref,
                              fmtCArg(pi) + " of C function `" + calleeName + "`" + cHeaderSuffix +
                                  " is declared `nonnull` and must not be null",
                              "check pointer != null before calling `" + calleeName + "`", span);
                    vc_.prove(arena_, state.pathAsserts, args[pi].ptr.live, fn_.name,
                              hir::Z3ObligationKind::ZoneLifetime,
                              fmtCArg(pi) + " of C function `" + calleeName + "`" + cHeaderSuffix +
                                  " must reference a live allocation",
                              "ensure allocation outlives the call to `" + calleeName + "`", span);
                }
            }

            // Always verify liveness of any pointer passed to a foreign C function (no UAF/dangling zone ptrs).
            if (calleeName != "free" && calleeName != "realloc") {
                for (size_t pi = 0; pi < args.size(); ++pi) {
                    if (!args[pi].ptr.valid) continue;
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(args[pi].ptr.nonNull, args[pi].ptr.live), fn_.name,
                              hir::Z3ObligationKind::ZoneLifetime,
                              fmtCArg(pi) + " passed to C function `" + calleeName + "`" +
                                  cHeaderSuffix +
                                  " must be live (not expired zone or freed heap memory)",
                              "keep the backing allocation alive across the C call", span);
                }
            }

            if ((calleeName == "memcpy" || calleeName == "memmove") && args.size() == 3) {
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`" + calleeName + "` byte count must be non-negative",
                          "validate byte count >= 0 before calling `" + calleeName + "`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                if (args[0].ptr.valid) {
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty, args[0].ptr.nonNull), fn_.name,
                              hir::Z3ObligationKind::NullDeref,
                              "`" + calleeName + "` destination pointer must be non-null when n > 0",
                              "check dst != null before calling `" + calleeName + "`", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(args[0].ptr.offset, cnt),
                                                     args[0].ptr.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        "`" + calleeName + "` write [offset, offset + n) exceeds destination capacity",
                        "ensure dst capacity >= dst_offset + n", span);
                }
                if (args[1].ptr.valid) {
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty, args[1].ptr.nonNull), fn_.name,
                              hir::Z3ObligationKind::NullDeref,
                              "`" + calleeName + "` source pointer must be non-null when n > 0",
                              "check src != null before calling `" + calleeName + "`", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(args[1].ptr.offset, cnt),
                                                     args[1].ptr.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        "`" + calleeName + "` read [offset, offset + n) exceeds source capacity",
                        "ensure src capacity >= src_offset + n", span);
                }
                if (calleeName == "memcpy" && args[0].ptr.valid && args[1].ptr.valid) {
                    checkDisjointPtrPair(args[0].ptr, args[1].ptr, cnt, cnt,
                                         hir::Z3ObligationKind::RawMemOverlap,
                                         "`memcpy` source and destination byte ranges must not overlap",
                                         span, state);
                }
                if (args[0].ptr.valid) havocArrayAliasAware(args[0].ptr.obj, state, "arr_memcpy");
                return args[0];
            }
            if (calleeName == "memset" && args.size() == 3) {
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`memset` byte count must be non-negative",
                          "validate byte count >= 0 before calling `memset`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                if (args[0].ptr.valid) {
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty, args[0].ptr.nonNull), fn_.name,
                              hir::Z3ObligationKind::NullDeref,
                              "`memset` destination pointer must be non-null when n > 0",
                              "check dst != null before calling `memset`", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(args[0].ptr.offset, cnt),
                                                     args[0].ptr.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        "`memset` write [offset, offset + n) exceeds destination capacity",
                        "ensure dst capacity >= dst_offset + n", span);
                    havocArrayAliasAware(args[0].ptr.obj, state, "arr_memset");
                }
                return args[0];
            }
            if (calleeName == "memcmp" && args.size() == 3) {
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`memcmp` byte count must be non-negative",
                          "validate byte count >= 0 before calling `memcmp`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                for (int pi = 0; pi < 2; ++pi) {
                    if (!args[static_cast<size_t>(pi)].ptr.valid) continue;
                    const PtrInfo &p = args[static_cast<size_t>(pi)].ptr;
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, p.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              "`memcmp` buffer pointer must be non-null when n > 0",
                              "check pointer != null before calling `memcmp`", span);
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty,
                                               arena_.mkLe(arena_.mkAdd(p.offset, cnt), p.cap)),
                              fn_.name, hir::Z3ObligationKind::RawMemBounds,
                              "`memcmp` read [offset, offset + n) exceeds buffer capacity",
                              "ensure buffer capacity >= offset + n", span);
                }
                return makeFreshTypedVal(tid, "memcmp_ret", false, 0);
            }
            if (calleeName == "strncmp" && args.size() == 3) {
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`strncmp` byte count must be non-negative",
                          "validate byte count >= 0 before calling `strncmp`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                for (int pi = 0; pi < 2; ++pi) {
                    if (!args[static_cast<size_t>(pi)].ptr.valid) continue;
                    const PtrInfo &p = args[static_cast<size_t>(pi)].ptr;
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, p.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              "`strncmp` buffer pointer must be non-null when n > 0",
                              "check pointer != null before calling `strncmp`", span);
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty,
                                               arena_.mkLe(arena_.mkAdd(p.offset, cnt), p.cap)),
                              fn_.name, hir::Z3ObligationKind::RawMemBounds,
                              "`strncmp` read [offset, offset + n) exceeds buffer capacity",
                              "ensure buffer capacity >= offset + n", span);
                }
                return makeFreshTypedVal(tid, "strncmp_ret", false, 0);
            }
            if (calleeName == "strncpy" && args.size() == 3) {
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`strncpy` byte count must be non-negative",
                          "validate byte count >= 0 before calling `strncpy`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                for (int pi = 0; pi < 2; ++pi) {
                    if (!args[static_cast<size_t>(pi)].ptr.valid) continue;
                    const PtrInfo &p = args[static_cast<size_t>(pi)].ptr;
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, p.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              "`strncpy` buffer pointer must be non-null when n > 0",
                              "check pointer != null before calling `strncpy`", span);
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty,
                                               arena_.mkLe(arena_.mkAdd(p.offset, cnt), p.cap)),
                              fn_.name, hir::Z3ObligationKind::RawMemBounds,
                              "`strncpy` range [offset, offset + n) exceeds buffer capacity",
                              "ensure buffer capacity >= offset + n", span);
                }
                if (args[0].ptr.valid && args[1].ptr.valid) {
                    checkDisjointPtrPair(args[0].ptr, args[1].ptr, cnt, cnt,
                                         hir::Z3ObligationKind::RawMemOverlap,
                                         "`strncpy` source and destination buffers must not overlap",
                                         span, state);
                }
                if (args[0].ptr.valid) havocArrayAliasAware(args[0].ptr.obj, state, "strncpy");
                return args[0];
            }
            if (calleeName == "memchr" && args.size() == 3 && args[0].ptr.valid) {
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`memchr` byte count must be non-negative",
                          "validate byte count >= 0 before calling `memchr`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                const PtrInfo &p = args[0].ptr;
                vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, p.nonNull),
                          fn_.name, hir::Z3ObligationKind::NullDeref,
                          "`memchr` buffer pointer must be non-null when n > 0",
                          "check pointer != null before calling `memchr`", span);
                vc_.prove(arena_, state.pathAsserts,
                          arena_.mkImplies(nonEmpty,
                                           arena_.mkLe(arena_.mkAdd(p.offset, cnt), p.cap)),
                          fn_.name, hir::Z3ObligationKind::RawMemBounds,
                          "`memchr` search [offset, offset + n) exceeds buffer capacity",
                          "ensure buffer capacity >= offset + n", span);
                SymVal res = makeFreshTypedVal(tid, "memchr_ret", false, 0);
                if (res.ptr.valid) {
                    res.ptr.obj = p.obj;
                    res.ptr.region = p.region;
                    res.ptr.live = p.live;
                    res.ptr.cap = p.cap;
                    res.ptr.nonNull = arena_.mkSym(SmtSort::Bool, "memchr_found", true);
                    res.ptr.offset = arena_.mkSym(SmtSort::Int, "memchr_off", false);
                    state.pathAsserts.push_back(arena_.mkImplies(
                        res.ptr.nonNull,
                        arena_.mkAnd(arena_.mkGe(res.ptr.offset, p.offset),
                                     arena_.mkLt(res.ptr.offset, arena_.mkAdd(p.offset, cnt)))));
                }
                return res;
            }
            if (calleeName == "snprintf" && args.size() >= 3) {
                TermId cnt = (args[1].intVal != kInvalidTerm) ? args[1].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`snprintf` buffer size must be non-negative",
                          "validate buffer size >= 0 before calling `snprintf`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                if (args[0].ptr.valid) {
                    const PtrInfo &dst = args[0].ptr;
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              "`snprintf` destination buffer must be non-null when size > 0",
                              "check dst != null before calling `snprintf`", span);
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty,
                                               arena_.mkLe(arena_.mkAdd(dst.offset, cnt), dst.cap)),
                              fn_.name, hir::Z3ObligationKind::RawMemBounds,
                              "`snprintf` write [offset, offset + n) exceeds destination buffer "
                              "capacity",
                              "ensure destination buffer capacity >= offset + n", span);
                    havocArrayAliasAware(dst.obj, state, "snprintf");
                }
                if (args[2].ptr.valid) {
                    vc_.prove(arena_, state.pathAsserts, args[2].ptr.nonNull, fn_.name,
                              hir::Z3ObligationKind::NullDeref,
                              "`snprintf` format string must be non-null",
                              "pass a valid non-null format string to `snprintf`", span);
                }
                return makeFreshTypedVal(tid, "snprintf_ret", false, 0);
            }
            if ((calleeName == "strlen" || calleeName == "strnlen") && !args.empty() &&
                args[0].ptr.valid) {
                vc_.prove(arena_, state.pathAsserts, args[0].ptr.nonNull, fn_.name,
                          hir::Z3ObligationKind::NullDeref,
                          "`" + calleeName + "` string pointer must be non-null",
                          "check string pointer != null before calling `" + calleeName + "`", span);
                SymVal sr = makeFreshTypedVal(tid, calleeName + "_ret", false, 0);
                if (sr.intVal != kInvalidTerm) {
                    arena_.addSymAxiom(sr.intVal, arena_.mkGe(sr.intVal, arena_.mkZero()));
                    if (calleeName == "strnlen" && args.size() >= 2 &&
                        args[1].intVal != kInvalidTerm) {
                        arena_.addSymAxiom(sr.intVal, arena_.mkLe(sr.intVal, args[1].intVal));
                    }
                }
                return sr;
            }
            if (calleeName == "malloc" && args.size() == 1) {
                TermId sz = (args[0].intVal != kInvalidTerm) ? args[0].intVal
                                                             : arena_.mkSym(SmtSort::Int, "sz", true);
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(sz, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`malloc` size argument must be non-negative",
                          "ensure the requested allocation byte count is >= 0", span);
                SymVal res;
                res.type = tid;
                res.ptr.valid = true;
                res.ptr.obj = arena_.mkInt(nextObjId_++);
                res.ptr.region = arena_.mkZero();
                // malloc may return null! Caller MUST check `p != null` before dereferencing.
                res.ptr.nonNull = arena_.mkSym(SmtSort::Bool, "malloc_nonnull", true);
                res.ptr.live = arena_.mkTrue();
                res.ptr.offset = arena_.mkZero();
                res.ptr.cap = sz;
                res.ptr.len = sz;
                res.ptr.isMutable = true;
                assumeFreshObjDistinct(res.ptr.obj, state);
                return res;
            }
            if (calleeName == "calloc" && args.size() == 2) {
                TermId cnt = (args[0].intVal != kInvalidTerm) ? args[0].intVal : arena_.mkZero();
                TermId esz = (args[1].intVal != kInvalidTerm) ? args[1].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts,
                          arena_.mkAnd(arena_.mkGe(cnt, arena_.mkZero()),
                                       arena_.mkGe(esz, arena_.mkZero())),
                          fn_.name, hir::Z3ObligationKind::RawMemBounds,
                          "`calloc` count and element size arguments must be non-negative",
                          "validate count >= 0 and element size >= 0 before calling `calloc`", span);
                TermId totalBytes = arena_.mkMul(cnt, esz);
                int64_t cc = 0, ce = 0;
                const bool constCalloc =
                    arena_.isConstInt(cnt, cc) && arena_.isConstInt(esz, ce);
                if (constCalloc || vc_.options().checkAllOverflow ||
                    vc_.queryUnsat(arena_, state.pathAsserts,
                                   arena_.mkGt(totalBytes, arena_.mkInt(kI64Max)))) {
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkLe(totalBytes, arena_.mkInt(kI64Max)), fn_.name,
                              hir::Z3ObligationKind::IndexOverflow,
                              "`calloc` byte size `count * elem_size` overflows 64-bit integer "
                              "range",
                              "guard `count <= INT64_MAX / elem_size` before calling `calloc`",
                              span);
                }
                SymVal res;
                res.type = tid;
                res.ptr.valid = true;
                res.ptr.obj = arena_.mkInt(nextObjId_++);
                res.ptr.region = arena_.mkZero();
                res.ptr.nonNull = arena_.mkSym(SmtSort::Bool, "calloc_nonnull", true);
                res.ptr.live = arena_.mkTrue();
                res.ptr.offset = arena_.mkZero();
                res.ptr.cap = totalBytes;
                res.ptr.len = cnt;
                res.ptr.isMutable = true;
                assumeFreshObjDistinct(res.ptr.obj, state);
                return res;
            }
            if (calleeName == "realloc" && args.size() == 2) {
                TermId sz = (args[1].intVal != kInvalidTerm) ? args[1].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(sz, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`realloc` size argument must be non-negative",
                          "ensure the requested reallocation size is >= 0", span);
                if (args[0].ptr.valid) {
                    TermId baseZero = (args[0].ptr.offset != kInvalidTerm)
                                          ? arena_.mkEq(args[0].ptr.offset, arena_.mkZero())
                                          : arena_.mkTrue();
                    TermId validSrc = arena_.mkImplies(
                        args[0].ptr.nonNull,
                        arena_.mkAnd(args[0].ptr.live,
                                     arena_.mkAnd(arena_.mkEq(args[0].ptr.region, arena_.mkZero()),
                                                  baseZero)));
                    vc_.prove(arena_, state.pathAsserts, validSrc, fn_.name,
                              hir::Z3ObligationKind::ZoneLifetime,
                              "`realloc` source pointer must be null or the base of a live heap "
                              "allocation (offset == 0)",
                              "only pass original live heap base pointers (or null) to `realloc`",
                              span);
                }
                SymVal res;
                res.type = tid;
                res.ptr.valid = true;
                res.ptr.obj = arena_.mkInt(nextObjId_++);
                res.ptr.region = arena_.mkZero();
                res.ptr.nonNull = arena_.mkSym(SmtSort::Bool, "realloc_nonnull", true);
                res.ptr.live = arena_.mkTrue();
                res.ptr.offset = arena_.mkZero();
                res.ptr.cap = sz;
                res.ptr.len = sz;
                res.ptr.isMutable = true;
                assumeFreshObjDistinct(res.ptr.obj, state);
                // C11 `realloc` semantics: old pointer becomes invalid ONLY if `realloc` succeeded
                // (returned non-null); if `realloc` returns null, old pointer stays live!
                if (args[0].ptr.valid) {
                    for (auto &lv : state.locals) {
                        invalidateFreedObj(lv, args[0].ptr.obj, res.ptr.nonNull);
                    }
                    for (auto &[hObj, fMap] : state.heapNodeFields) {
                        (void)hObj;
                        for (auto &[fi, fv] : fMap) {
                            (void)fi;
                            invalidateFreedObj(fv, args[0].ptr.obj, res.ptr.nonNull);
                        }
                    }
                }
                return res;
            }
            if (calleeName == "free" && args.size() == 1 && args[0].ptr.valid) {
                // free(null) is allowed in C; freeing an already-freed, stack/zone, or
                // non-base (offset != 0) heap pointer is UB!
                TermId baseZero = (args[0].ptr.offset != kInvalidTerm)
                                      ? arena_.mkEq(args[0].ptr.offset, arena_.mkZero())
                                      : arena_.mkTrue();
                TermId validFree = arena_.mkImplies(
                    args[0].ptr.nonNull,
                    arena_.mkAnd(args[0].ptr.live,
                                 arena_.mkAnd(arena_.mkEq(args[0].ptr.region, arena_.mkZero()),
                                              baseZero)));
                vc_.prove(arena_, state.pathAsserts, validFree, fn_.name,
                          hir::Z3ObligationKind::ZoneLifetime,
                          "`free` requires null or the base pointer (offset == 0) of a live heap "
                          "allocation; double-free, interior-pointer free, or stack/zone free is "
                          "invalid",
                          "only pass original live heap base pointers to `free` and do not free "
                          "the same pointer twice",
                          span);
                for (auto &lv : state.locals) {
                    invalidateFreedObj(lv, args[0].ptr.obj);
                }
                state.heapNodeFields.erase(args[0].ptr.obj);
                for (auto &[hObj, fMap] : state.heapNodeFields) {
                    (void)hObj;
                    for (auto &[fi, fv] : fMap) {
                        (void)fi;
                        invalidateFreedObj(fv, args[0].ptr.obj);
                    }
                }
                SymVal unit;
                unit.type = tid;
                return unit;
            }
        }

        // Helper to seed caller `&local` scalar values into a callee contract state's `arrayMem`
        // so `*p` and `old(*p)` resolve identically across function boundaries.
        auto seedLocalPtrArgsIntoArrayMem = [&](SymState &calleeSt) {
            for (const auto &a : args) {
                if (!a.ptr.valid || a.ptr.obj == kInvalidTerm ||
                    a.ptr.rootLocal == hir::kInvalidLocalId ||
                    a.ptr.rootLocal >= state.locals.size() || a.ptr.fieldPathHash != 0 ||
                    a.ptr.inUnion) {
                    continue;
                }
                int64_t off = 0;
                if (!arena_.isConstInt(a.ptr.offset, off) || off != 0) continue;
                const SymVal &lv = state.locals[a.ptr.rootLocal];
                TermId enc = kInvalidTerm;
                if (lv.intVal != kInvalidTerm) {
                    enc = lv.intVal;
                } else if (lv.boolVal != kInvalidTerm) {
                    enc = arena_.mkIte(lv.boolVal, arena_.mkOne(), arena_.mkZero());
                }
                if (enc != kInvalidTerm) {
                    auto ait = calleeSt.arrayMem.find(a.ptr.obj);
                    TermId baseArr = (ait != calleeSt.arrayMem.end())
                                         ? ait->second
                                         : arena_.mkSym(SmtSort::IntArray, "arg_loc_mem", false);
                    calleeSt.arrayMem[a.ptr.obj] = arena_.mkStore(baseArr, arena_.mkZero(), enc);
                }
            }
        };

        // Capture pre-call callee state for `@requires` checking and `old(...)` in `@ensures`.
        std::optional<SymState> preCallCalleeSt;
        if (n.callee < program_.functions.size()) {
            const hir::Function &calleeFn = program_.functions[n.callee];
            if (!calleeFn.requiresContracts.empty() || !calleeFn.ensuresContracts.empty()) {
                SymState calleeSt;
                calleeSt.locals.resize(calleeFn.locals.size());
                calleeSt.pathAsserts = state.pathAsserts;
                calleeSt.arrayMem = state.arrayMem;
                calleeSt.ptrArrayNonNull = state.ptrArrayNonNull;
                calleeSt.ptrArrayLive = state.ptrArrayLive;
                calleeSt.heapNodeFields = state.heapNodeFields;
                for (const auto &pl : calleeFn.locals) {
                    if (pl.isParam && pl.paramIndex < args.size() &&
                        pl.id < calleeSt.locals.size()) {
                        calleeSt.locals[pl.id] = args[pl.paramIndex];
                    }
                }
                seedLocalPtrArgsIntoArrayMem(calleeSt);
                // 2b. Verify explicit `@requires(expr)` preconditions of the callee at this call site!
                for (const auto &reqExpr : calleeFn.requiresContracts) {
                    (void)proveContractExpr(
                        reqExpr.get(), calleeFn, calleeSt, state,
                        hir::Z3ObligationKind::CalleePrecondition,
                        "call to `" + calleeFn.name +
                            "` violates its declared `@requires` precondition",
                        "ensure arguments satisfy `" + calleeFn.name +
                            "`'s `@requires(...)` contract before calling",
                        span);
                }
                if (!calleeFn.ensuresContracts.empty()) {
                    preCallCalleeSt = std::move(calleeSt);
                }
            }
        }

        // 3. Instantiate callee interprocedural contract if available.
        SymVal res = makeFreshTypedVal(tid, calleeName + "_ret", false, 0);
        // Any foreign C function returning a raw pointer may return null unless a contract proves
        // otherwise — forcing Stag callers to check `p != null` before dereferencing!
        if (calleeIsExtern && res.ptr.valid && program_.types.isPointer(tid)) {
            res.ptr.nonNull = arena_.mkSym(SmtSort::Bool, calleeName + "_nonnull", true);
        }
        if (n.callee < contracts_.size()) {
            const FnContract &c = contracts_[n.callee];
            if (c.retFromParam.has_value() && *c.retFromParam < args.size() &&
                args[*c.retFromParam].ptr.valid) {
                res.ptr = args[*c.retFromParam].ptr;
            }
            if (c.retNonNull && res.ptr.valid) {
                res.ptr.nonNull = arena_.mkTrue();
            }
            if (c.retIntTemplate.valid) {
                TermId inst = c.retIntTemplate.instantiate(arena_, args);
                if (inst != kInvalidTerm) {
                    if (program_.types.isConcreteInt(tid)) res.intVal = inst;
                    else if (program_.types.isBool(tid)) res.boolVal = inst;
                }
            } else if (c.retIntNonNeg && res.intVal != kInvalidTerm) {
                arena_.addSymAxiom(res.intVal, arena_.mkGe(res.intVal, arena_.mkZero()));
            }
            if (res.intVal != kInvalidTerm) {
                if (c.retLtSliceParam.has_value() && *c.retLtSliceParam < args.size() &&
                    args[*c.retLtSliceParam].ptr.valid &&
                    args[*c.retLtSliceParam].ptr.len != kInvalidTerm) {
                    arena_.addSymAxiom(
                        res.intVal, arena_.mkLt(res.intVal, args[*c.retLtSliceParam].ptr.len));
                }
                if (c.retOptIndexParam.has_value() && *c.retOptIndexParam < args.size() &&
                    args[*c.retOptIndexParam].ptr.valid &&
                    args[*c.retOptIndexParam].ptr.len != kInvalidTerm) {
                    TermId sLen = args[*c.retOptIndexParam].ptr.len;
                    TermId validOpt = arena_.mkOr(
                        arena_.mkEq(res.intVal, arena_.mkInt(-1)),
                        arena_.mkAnd(arena_.mkGe(res.intVal, arena_.mkZero()),
                                     arena_.mkLt(res.intVal, sLen)));
                    arena_.addSymAxiom(res.intVal, validOpt);
                }
            }
            if (c.retSliceLenTemplate.valid && res.ptr.valid) {
                TermId instLen = c.retSliceLenTemplate.instantiate(arena_, args);
                if (instLen != kInvalidTerm) {
                    res.ptr.len = instLen;
                    res.ptr.cap = instLen;
                }
            }
            if (c.isKitAxiomatic) {
                elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            }
        }
        // Track pointer arguments escaping to arbitrary extern C functions, and assert that
        // pointers returned/written by extern C calls cannot alias unescaped local allocations.
        if (calleeIsExtern) {
            const bool isNonCapturingStdlib =
                (calleeName == "memcmp" || calleeName == "strlen" || calleeName == "strnlen" ||
                 calleeName == "fread" || calleeName == "fwrite" || calleeName == "printf" ||
                 calleeName == "fprintf" || calleeName == "snprintf" || calleeName == "puts" ||
                 calleeName == "fseek" || calleeName == "ftell" || calleeName == "fclose" ||
                 calleeName == "remove" || calleeName == "qsort" || calleeName == "crc32" ||
                 calleeName == "adler32" || calleeName == "compress2" ||
                 calleeName == "uncompress" || calleeName == "SHA256");
            if (!isNonCapturingStdlib) {
                for (const auto &a : args) {
                    if (a.ptr.valid && a.ptr.obj != kInvalidTerm) {
                        state.escapedObjs.insert(a.ptr.obj);
                    }
                }
            }
            if (res.ptr.valid && res.ptr.obj != kInvalidTerm) {
                assumeExternPtrDistinctFromUnescaped(res.ptr.obj, state);
            }
        }
        // Any mutable pointer argument passed to a callee may have been written to.
        for (const auto &a : args) {
            if (a.ptr.valid && a.ptr.isMutable) {
                if (a.ptr.fromParam && a.ptr.paramIdx < summary_.params.size()) {
                    summary_.params[a.ptr.paramIdx].writes = true;
                    elevateEffect(hir::MemoryEffectKind::ArgMemReadWrite);
                }
                havocArrayAliasAware(a.ptr.obj, state, "arr_call");
                // Havoc pointed-to local value if passed by `&mut local` (supports C out-parameters
                // like `sqlite3_open(path, &mut db)`, `EVP_DigestFinal_ex(..., &mut out_len)`,
                // and `&mut struct` initializers soundly).
                if (a.ptr.rootLocal != hir::kInvalidLocalId &&
                    a.ptr.rootLocal < state.locals.size()) {
                    const auto &ld = fn_.locals[a.ptr.rootLocal];
                    if (program_.types.isConcreteInt(ld.type)) {
                        state.locals[a.ptr.rootLocal].intVal =
                            arena_.mkSym(SmtSort::Int, ld.name, true);
                        addTypeAxioms(state.locals[a.ptr.rootLocal].intVal, ld.type);
                    } else if (program_.types.isBool(ld.type)) {
                        state.locals[a.ptr.rootLocal].boolVal =
                            arena_.mkSym(SmtSort::Bool, ld.name, true);
                    } else if (program_.types.isPointer(ld.type)) {
                        SymVal outPtr = makeFreshTypedVal(ld.type, ld.name + "_out", false, 0);
                        outPtr.ptr.nonNull =
                            arena_.mkSym(SmtSort::Bool, ld.name + "_out_nonnull", true);
                        outPtr.ptr.live = arena_.mkTrue();
                        if (calleeIsExtern && outPtr.ptr.obj != kInvalidTerm) {
                            assumeExternPtrDistinctFromUnescaped(outPtr.ptr.obj, state);
                        }
                        state.locals[a.ptr.rootLocal] = std::move(outPtr);
                    } else if (program_.types.isRecord(ld.type)) {
                        const RecordDef &rd =
                            program_.types.getRecord(program_.types.get(ld.type).recordId);
                        for (auto &[fi, fv] : state.locals[a.ptr.rootLocal].fields) {
                            if (!fv || fi >= rd.fields.size()) continue;
                            const TypeId fty = rd.fields[fi].type;
                            if (program_.types.isConcreteInt(fty)) {
                                fv->intVal = arena_.mkSym(
                                    SmtSort::Int, ld.name + "." + rd.fields[fi].name, true);
                                addTypeAxioms(fv->intVal, fty);
                            } else if (program_.types.isBool(fty)) {
                                fv->boolVal = arena_.mkSym(
                                    SmtSort::Bool, ld.name + "." + rd.fields[fi].name, true);
                            } else if (program_.types.isPointer(fty)) {
                                SymVal fp = makeFreshTypedVal(
                                    fty, ld.name + "." + rd.fields[fi].name, false, 0);
                                fp.ptr.nonNull = arena_.mkSym(
                                    SmtSort::Bool, ld.name + "." + rd.fields[fi].name + "_nonnull",
                                    true);
                                *fv = std::move(fp);
                            }
                        }
                    }
                }
            } else if (a.ptr.valid && a.ptr.fromParam && a.ptr.paramIdx < summary_.params.size()) {
                summary_.params[a.ptr.paramIdx].reads = true;
                elevateEffect(hir::MemoryEffectKind::ArgMemRead);
            }
        }
        // Assume explicit `@ensures(expr)` postconditions of callee (proved in callee or audited
        // via `@trusted`), with `old(...)` evaluated against `preCallCalleeSt`!
        if (n.callee < program_.functions.size()) {
            const hir::Function &calleeFn = program_.functions[n.callee];
            if (!calleeFn.ensuresContracts.empty()) {
                SymState calleeSt;
                calleeSt.locals.resize(calleeFn.locals.size());
                calleeSt.pathAsserts = state.pathAsserts;
                calleeSt.arrayMem = state.arrayMem;
                calleeSt.ptrArrayNonNull = state.ptrArrayNonNull;
                calleeSt.ptrArrayLive = state.ptrArrayLive;
                calleeSt.heapNodeFields = state.heapNodeFields;
                for (const auto &pl : calleeFn.locals) {
                    if (pl.isParam && pl.paramIndex < args.size() &&
                        pl.id < calleeSt.locals.size()) {
                        calleeSt.locals[pl.id] = args[pl.paramIndex];
                    }
                }
                seedLocalPtrArgsIntoArrayMem(calleeSt);
                if (calleeFn.ensuresResultLocal != hir::kInvalidLocalId &&
                    calleeFn.ensuresResultLocal < calleeSt.locals.size()) {
                    calleeSt.locals[calleeFn.ensuresResultLocal] = res;
                }
                const SymState *oldPtr = preCallCalleeSt.has_value() ? &(*preCallCalleeSt) : nullptr;
                for (const auto &ensExpr : calleeFn.ensuresContracts) {
                    assumeContractExpr(ensExpr.get(), calleeFn, state, &calleeSt, oldPtr);
                }
            }
        }
        return res;
    }

    SymVal evalNode(const hir::IndirectCallExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal callee = evalExpr(n.callee.get(), state);
        if (callee.ptr.valid) {
            vc_.prove(arena_, state.pathAsserts, callee.ptr.nonNull, fn_.name,
                      hir::Z3ObligationKind::NullDeref,
                      "indirect call requires a provably non-null function pointer",
                      "ensure the function pointer is initialized and non-null before invoking it",
                      span);
        }
        std::vector<SymVal> args;
        for (const auto &a : n.args) args.push_back(evalExpr(a.get(), state));
        for (size_t i = 0; i < args.size(); ++i) {
            if (!args[i].ptr.valid) continue;
            for (size_t j = i + 1; j < args.size(); ++j) {
                if (!args[j].ptr.valid) continue;
                if (!args[i].ptr.isMutable && !args[j].ptr.isMutable) continue;
                TermId lenI = (args[i].ptr.isSlice || args[i].ptr.isArray) ? args[i].ptr.len
                                                                           : arena_.mkOne();
                TermId lenJ = (args[j].ptr.isSlice || args[j].ptr.isArray) ? args[j].ptr.len
                                                                           : arena_.mkOne();
                checkDisjointPtrPair(
                    args[i].ptr, args[j].ptr, lenI, lenJ, hir::Z3ObligationKind::CallArgDisjoint,
                    "indirect call passes potentially overlapping mutable arguments", span, state);
            }
        }
        elevateEffect(hir::MemoryEffectKind::GlobalEffect);
        return makeFreshTypedVal(tid, "icall_ret", false, 0);
    }

    SymVal evalNode(const hir::BlockExpr &n, TypeId, Span span, SymState &state) {
        const bool prevTrustedSilent = vc_.isSilent();
        if (n.isTrusted) {
            if (!prevTrustedSilent) {
                program_.z3Report.trustedBoundaries += 1;
                program_.z3Report.trustedLocations.push_back(
                    "block in func " + fn_.name + " (trusted block boundary)");
                size_t stmtCount = n.stmts.size() + (n.tail ? 1U : 0U);
                for (const auto &st : n.stmts) {
                    if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                        stmtCount += countTrustedStmts(bs->init.get());
                    } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        stmtCount += countTrustedStmts(es->expr.get());
                    } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                        stmtCount += countTrustedStmts(ds->action.get());
                    }
                }
                if (n.tail) stmtCount += countTrustedStmts(n.tail.get());
                if (stmtCount > 32U) {
                    diags_.warning("W6009",
                                   "`@trusted` block in `" + fn_.name + "` contains " +
                                       std::to_string(stmtCount) +
                                       " statements (exceeds recommended 32-statement TCB limit)",
                                   span, {},
                                   {"shrink `@trusted { ... }` to only the minimal unverifiable "
                                    "low-level operation"});
                }
            }
            vc_.setSilent(true);
        }
        std::vector<const hir::Expr *> defers;
        for (const auto &st : n.stmts) {
            if (state.terminated) break;
            if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                SymVal init = evalExpr(bs->init.get(), state);
                if (bs->local < state.locals.size()) {
                    state.localDeclDepth[bs->local] = state.curZoneDepth;
                    state.locals[bs->local] = std::move(init);
                    if (program_.needsDrop(fn_.locals[bs->local].type)) {
                        state.dropLive[bs->local] = arena_.mkTrue();
                    }
                }
            } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                (void)evalExpr(es->expr.get(), state);
            } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                defers.push_back(ds->action.get());
            }
        }
        SymVal tailVal;
        if (!state.terminated && n.tail) {
            tailVal = evalExpr(n.tail.get(), state);
        }
        // Run deferred cleanup actions in LIFO order on non-terminated block exit.
        if (!state.terminated) {
            for (auto it = defers.rbegin(); it != defers.rend(); ++it) {
                (void)evalExpr(*it, state);
            }
        }
        if (n.isTrusted) {
            vc_.setSilent(prevTrustedSilent);
        }
        return tailVal;
    }

    SymVal evalNode(const hir::IfExpr &n, TypeId tid, Span, SymState &state) {
        SymVal cv = evalExpr(n.condition.get(), state);
        TermId c = (cv.boolVal != kInvalidTerm) ? cv.boolVal
                                                : arena_.mkSym(SmtSort::Bool, "if_cond", false);

        bool cConst = false;
        if (arena_.isConstBool(c, cConst)) {
            if (cConst) {
                return evalExpr(n.thenBranch.get(), state);
            }
            if (n.elseBranch) {
                return evalExpr(n.elseBranch.get(), state);
            }
            SymVal unit;
            unit.type = TypeRegistry::kUnit;
            return unit;
        }

        auto isBranchDead = [&](const std::vector<TermId> &asserts, TermId negCond) -> bool {
            if (arena_.sliceForGoal(asserts, negCond).triviallyProved) return true;
            if (collectCallSites_ || inHoudiniTrial_) return false;
            return vc_.queryUnsat(arena_, asserts, negCond, /*allowNonlinear=*/false,
                                  /*allowBv=*/false);
        };

        SymState thenState = state;
        thenState.pathAsserts.push_back(c);
        SymVal thenVal;
        if (isBranchDead(state.pathAsserts, arena_.mkNot(c))) {
            thenState.terminated = true;
        } else {
            thenVal = evalExpr(n.thenBranch.get(), thenState);
        }

        SymState elseState = state;
        elseState.pathAsserts.push_back(arena_.mkNot(c));
        SymVal elseVal;
        if (isBranchDead(state.pathAsserts, c)) {
            elseState.terminated = true;
        } else if (n.elseBranch) {
            elseVal = evalExpr(n.elseBranch.get(), elseState);
        } else {
            elseVal.type = TypeRegistry::kUnit;
        }

        if (thenState.terminated && elseState.terminated) {
            state.terminated = true;
            SymVal nv;
            nv.type = tid;
            return nv;
        }
        if (thenState.terminated) {
            // Absorb `!c` into the continuing path!
            state = std::move(elseState);
            return elseVal;
        }
        if (elseState.terminated) {
            // Absorb `c` into the continuing path!
            state = std::move(thenState);
            return thenVal;
        }

        mergeStates(c, thenState, elseState, state);
        return mergeVal(c, thenVal, elseVal);
    }

    SymVal evalNode(const hir::WhenExpr &n, TypeId tid, Span, SymState &state) {
        SymState remState = state;
        std::vector<std::pair<TermId, SymState>> survivingStates;
        std::vector<std::pair<TermId, SymVal>> survivingVals;

        for (const auto &arm : n.arms) {
            if (remState.terminated) break;
            if (arm.isElse) {
                SymState armState = remState;
                SymVal av = evalExpr(arm.body.get(), armState);
                if (!armState.terminated) {
                    survivingStates.emplace_back(arena_.mkTrue(), std::move(armState));
                    survivingVals.emplace_back(arena_.mkTrue(), std::move(av));
                }
                remState.terminated = true;
                break;
            }
            SymVal cv = evalExpr(arm.condition.get(), remState);
            TermId c = (cv.boolVal != kInvalidTerm)
                           ? cv.boolVal
                           : arena_.mkSym(SmtSort::Bool, "when_cond", false);
            auto isArmDead = [&](const std::vector<TermId> &asserts, TermId negCond) -> bool {
                if (arena_.sliceForGoal(asserts, negCond).triviallyProved) return true;
                if (collectCallSites_ || inHoudiniTrial_) return false;
                return vc_.queryUnsat(arena_, asserts, negCond, /*allowNonlinear=*/false,
                                      /*allowBv=*/false);
            };
            if (isArmDead(remState.pathAsserts, arena_.mkNot(c))) {
                continue;
            }
            SymState armState = remState;
            armState.pathAsserts.push_back(c);
            SymVal av = evalExpr(arm.body.get(), armState);
            if (!armState.terminated) {
                survivingStates.emplace_back(c, std::move(armState));
                survivingVals.emplace_back(c, std::move(av));
            }
            if (isArmDead(remState.pathAsserts, c)) {
                remState.terminated = true;
                break;
            }
            remState.pathAsserts.push_back(arena_.mkNot(c));
        }

        if (survivingStates.empty()) {
            if (!remState.terminated) {
                state = std::move(remState);
            } else {
                state.terminated = true;
            }
            SymVal nv;
            nv.type = tid;
            return nv;
        }
        if (survivingStates.size() == 1 && remState.terminated) {
            state = std::move(survivingStates[0].second);
            return survivingVals[0].second;
        }

        // Fold surviving arms right-to-left with `ite`.
        SymState accState = survivingStates.back().second;
        SymVal accVal = survivingVals.back().second;
        for (int i = static_cast<int>(survivingStates.size()) - 2; i >= 0; --i) {
            const TermId c = survivingStates[static_cast<size_t>(i)].first;
            SymState merged = state;
            mergeStates(c, survivingStates[static_cast<size_t>(i)].second, accState, merged);
            accVal = mergeVal(c, survivingVals[static_cast<size_t>(i)].second, accVal);
            accState = std::move(merged);
        }
        state = std::move(accState);
        return accVal;
    }

    SymVal evalNode(const hir::WhenMatchExpr &n, TypeId tid, Span, SymState &state) {
        SymVal subj = evalExpr(n.subject.get(), state);
        TermId tagSym = (subj.choiceTag != kInvalidTerm)
                            ? subj.choiceTag
                            : arena_.mkSym(SmtSort::Int, "match_tag", false);
        SymState remState = state;
        std::vector<std::pair<TermId, SymState>> survivingStates;
        std::vector<std::pair<TermId, SymVal>> survivingVals;

        for (const auto &arm : n.arms) {
            if (remState.terminated) break;
            TermId armGuard = arena_.mkTrue();
            if (arm.kind == hir::MatchArmKind::Int && subj.intVal != kInvalidTerm) {
                armGuard = arena_.mkEq(subj.intVal, arena_.mkInt(static_cast<int64_t>(arm.intBits)));
            } else if (arm.kind == hir::MatchArmKind::Bool && subj.boolVal != kInvalidTerm) {
                armGuard = arena_.mkEq(subj.boolVal, arena_.mkBool(arm.boolVal));
            } else if (arm.kind == hir::MatchArmKind::ChoiceVariant) {
                armGuard =
                    arena_.mkEq(tagSym, arena_.mkInt(static_cast<int64_t>(arm.variantIndex)));
            } else if (arm.kind == hir::MatchArmKind::Str) {
                armGuard = arena_.mkSym(SmtSort::Bool, "str_match", false);
            }

            auto isMatchDead = [&](const std::vector<TermId> &asserts, TermId negCond) -> bool {
                if (arena_.sliceForGoal(asserts, negCond).triviallyProved) return true;
                if (collectCallSites_ || inHoudiniTrial_) return false;
                return vc_.queryUnsat(arena_, asserts, negCond, /*allowNonlinear=*/false,
                                      /*allowBv=*/false);
            };
            if (arm.kind != hir::MatchArmKind::Else &&
                isMatchDead(remState.pathAsserts, arena_.mkNot(armGuard))) {
                continue;
            }
            if (arm.kind == hir::MatchArmKind::Else &&
                isMatchDead(remState.pathAsserts, arena_.mkFalse())) {
                remState.terminated = true;
                break;
            }

            SymState armState = remState;
            if (arm.kind != hir::MatchArmKind::Else) {
                armState.pathAsserts.push_back(armGuard);
            }

            if (arm.tupleBindLocal.has_value() && *arm.tupleBindLocal < armState.locals.size()) {
                const hir::LocalId bl = *arm.tupleBindLocal;
                armState.localDeclDepth[bl] = armState.curZoneDepth;
                auto pit = subj.fields.find(0);
                if (pit != subj.fields.end() && pit->second &&
                    pit->second->type == fn_.locals[bl].type) {
                    armState.locals[bl] = *pit->second;
                } else {
                    armState.locals[bl] = makeFreshTypedVal(
                        fn_.locals[bl].type, fn_.locals[bl].name, true, armState.curZoneDepth);
                }
                if (program_.needsDrop(fn_.locals[bl].type)) {
                    armState.dropLive[bl] = arena_.mkTrue();
                }
            }
            for (const auto &[fi, bl] : arm.recordFieldBinds) {
                if (bl < armState.locals.size()) {
                    armState.localDeclDepth[bl] = armState.curZoneDepth;
                    auto pit = subj.fields.find(fi);
                    if (pit != subj.fields.end() && pit->second &&
                        pit->second->type == fn_.locals[bl].type) {
                        armState.locals[bl] = *pit->second;
                    } else {
                        armState.locals[bl] = makeFreshTypedVal(
                            fn_.locals[bl].type, fn_.locals[bl].name, true, armState.curZoneDepth);
                    }
                    if (program_.needsDrop(fn_.locals[bl].type)) {
                        armState.dropLive[bl] = arena_.mkTrue();
                    }
                }
            }

            SymVal av = evalExpr(arm.body.get(), armState);
            if (!armState.terminated) {
                survivingStates.emplace_back(armGuard, std::move(armState));
                survivingVals.emplace_back(armGuard, std::move(av));
            }
            if (arm.kind == hir::MatchArmKind::Else) {
                remState.terminated = true;
                break;
            }
            remState.pathAsserts.push_back(arena_.mkNot(armGuard));
        }

        if (survivingStates.empty()) {
            state.terminated = true;
            SymVal nv;
            nv.type = tid;
            return nv;
        }
        if (survivingStates.size() == 1) {
            state = std::move(survivingStates[0].second);
            return survivingVals[0].second;
        }
        SymState accState = survivingStates.back().second;
        SymVal accVal = survivingVals.back().second;
        for (int i = static_cast<int>(survivingStates.size()) - 2; i >= 0; --i) {
            const TermId c = survivingStates[static_cast<size_t>(i)].first;
            SymState merged = state;
            mergeStates(c, survivingStates[static_cast<size_t>(i)].second, accState, merged);
            accVal = mergeVal(c, survivingVals[static_cast<size_t>(i)].second, accVal);
            accState = std::move(merged);
        }
        state = std::move(accState);
        return accVal;
    }

    SymVal evalNode(const hir::LoopExpr &n, TypeId tid, Span span, SymState &state) {
        return verifyLoop(n, tid, span, state);
    }

    SymVal evalNode(const hir::BreakExpr &n, TypeId tid, Span, SymState &state) {
        SymVal bv;
        if (n.value) bv = evalExpr(n.value.get(), state);
        for (auto it = loopStack_.rbegin(); it != loopStack_.rend(); ++it) {
            if (it->loopId == n.target) {
                it->breakStates.push_back(state);
                it->breakValues.push_back(std::move(bv));
                break;
            }
        }
        state.terminated = true;
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::ContinueExpr &n, TypeId tid, Span, SymState &state) {
        for (auto it = loopStack_.rbegin(); it != loopStack_.rend(); ++it) {
            if (it->loopId == n.target) {
                it->continueStates.push_back(state);
                break;
            }
        }
        state.terminated = true;
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::ReturnExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal rv;
        if (n.value) {
            rv = evalExpr(n.value.get(), state);
            checkReturnEscape(rv, span, state);
            provePostconditions(rv, span, state);
            recordReturnValue(state.pathAsserts, rv);
        } else {
            provePostconditions(rv, span, state);
        }
        recordExitDrops(state);
        state.terminated = true;
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::DispatchExpr &n, TypeId tid, Span span, SymState &state) {
        dispatchArmCounts_[n.id] = n.arms.size();
        SymVal idx = evalExpr(n.indexExpr.get(), state);
        if (idx.intVal != kInvalidTerm) {
            TermId goal =
                arena_.mkAnd(arena_.mkGe(idx.intVal, arena_.mkZero()),
                             arena_.mkLt(idx.intVal,
                                         arena_.mkInt(static_cast<int64_t>(n.arms.size()))));
            vc_.prove(arena_, state.pathAsserts, goal, fn_.name,
                      hir::Z3ObligationKind::IndexBounds,
                      "dispatch table index must satisfy 0 <= index < arm count",
                      "range-check dispatch index before jumping", span);
        }
        for (const auto &arm : n.arms) {
            SymState armState = state;
            (void)evalExpr(arm.body.get(), armState);
        }
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::JumpExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal tgt;
        if (n.target) tgt = evalExpr(n.target.get(), state);
        if (n.isAddr) {
            if (!vc_.isSilent()) {
                diags_.error(
                    "E4018",
                    "computed indirect `jump_addr` cannot be formally verified under "
                    "`--verify-memory=z3`",
                    span, {},
                    {"use indexed `jump <index>` inside `dispatch` for automatic Z3 bounds "
                     "verification, isolate the jump inside a minimal `@trusted { ... }` block, "
                     "or pass `--z3-fallback-szsm` to fall back this function to SZSM"});
            }
        } else if (tgt.intVal != kInvalidTerm) {
            auto it = dispatchArmCounts_.find(n.targetDispatch);
            if (it != dispatchArmCounts_.end()) {
                TermId goal = arena_.mkAnd(
                    arena_.mkGe(tgt.intVal, arena_.mkZero()),
                    arena_.mkLt(tgt.intVal, arena_.mkInt(static_cast<int64_t>(it->second))));
                vc_.prove(arena_, state.pathAsserts, goal, fn_.name,
                          hir::Z3ObligationKind::IndexBounds,
                          "`jump` target index must satisfy 0 <= index < dispatch arm count",
                          "range-check the next dispatch index before executing `jump`", span);
            }
        }
        state.terminated = true;
        SymVal v;
        v.type = tid;
        return v;
    }

    SymVal evalNode(const hir::DispatchAddrExpr &, TypeId tid, Span, SymState &) {
        SymVal v;
        v.type = tid;
        v.ptr.valid = true;
        v.ptr.obj = arena_.mkInt(nextObjId_++);
        v.ptr.region = arena_.mkZero();
        v.ptr.nonNull = arena_.mkTrue();
        v.ptr.live = arena_.mkTrue();
        v.ptr.offset = arena_.mkZero();
        v.ptr.cap = arena_.mkOne();
        v.ptr.len = arena_.mkOne();
        return v;
    }

    SymVal evalNode(const hir::AsmExpr &n, TypeId tid, Span span, SymState &state) {
        for (const auto &in : n.inputs) (void)evalExpr(in.get(), state);
        elevateEffect(hir::MemoryEffectKind::GlobalEffect);
        if (!vc_.isSilent()) {
            diags_.error(
                "E4018",
                "inline assembly cannot be formally verified under `--verify-memory=z3`", span, {},
                {"replace with a Z3-verifiable intrinsic, wrap only the minimal `asm` call inside "
                 "`@trusted { ... }`, or pass `--z3-fallback-szsm` to fall back this function to "
                 "SZSM"});
        }
        return makeFreshTypedVal(tid, "asm_out", false, 0);
    }

    SymVal evalNode(const hir::ProofAssertExpr &n, TypeId tid, Span span, SymState &state) {
        // Anti-cheat proof checkpoint: prove the assertion FIRST via Z3; only after proving it
        // does it become a downstream lemma in `state` (zero runtime codegen).
        if (n.condition) {
            const SymState *oldPtr = entryState_.has_value() ? &(*entryState_) : nullptr;
            const bool proved = proveContractExpr(
                n.condition.get(), fn_, state, state, hir::Z3ObligationKind::Postcondition,
                "`@assert` formal proof checkpoint could not be proved",
                "strengthen preceding guards, `@requires`, or loop `@invariant` so Z3 can prove "
                "this assertion",
                span, oldPtr);
            if (proved) {
                assumeContractExpr(n.condition.get(), fn_, state, &state, oldPtr);
            }
        }
        SymVal u;
        u.type = tid;
        return u;
    }

    SymVal evalNode(const hir::ContractPredExpr &, TypeId tid, Span, SymState &) {
        return makeFreshTypedVal(tid, "cpred", false, 0);
    }

    SymVal evalNode(const hir::ForallExpr &, TypeId tid, Span, SymState &) {
        return makeFreshTypedVal(tid, "forall", false, 0);
    }

    SymVal evalNode(const hir::PtrOffsetExpr &n, TypeId tid, Span span, SymState &state) {
        SymVal base = evalExpr(n.base.get(), state);
        ++inIndexExpr_;
        SymVal off = evalExpr(n.offset.get(), state);
        --inIndexExpr_;
        if (off.intVal != kInvalidTerm) {
            instantiateForallAssumptions(off.intVal, state);
        }
        if (base.ptr.valid) {
            if (base.ptr.fromParam && base.ptr.paramIdx < summary_.params.size()) {
                summary_.params[base.ptr.paramIdx].usesPtrOffset = true;
            }
            checkPtrReadable(base.ptr, span, state, "pointer arithmetic (`ptr_offset`)", false);
            TermId delta = (off.intVal != kInvalidTerm) ? off.intVal : arena_.mkZero();
            TermId newOff = arena_.mkAdd(base.ptr.offset, delta);
            checkIndexOverflow(newOff, span, state, "pointer offset");
            TermId inBounds = arena_.mkAnd(arena_.mkGe(newOff, arena_.mkZero()),
                                           arena_.mkLe(newOff, base.ptr.cap));
            vc_.prove(arena_, state.pathAsserts, inBounds, fn_.name,
                      hir::Z3ObligationKind::PtrOffsetBounds,
                      "`ptr_offset` result must remain within [0, allocation capacity]",
                      "verify `0 <= offset + delta <= capacity` before advancing the pointer",
                      span);
            SymVal res;
            res.type = tid;
            res.ptr = base.ptr;
            res.ptr.offset = newOff;
            return res;
        }
        return makeFreshTypedVal(tid, "ptr_off", false, 0);
    }

    SymVal evalNode(const hir::IntrinsicExpr &n, TypeId tid, Span span, SymState &state) {
        std::vector<SymVal> args;
        args.reserve(n.args.size());
        for (const auto &a : n.args) args.push_back(evalExpr(a.get(), state));

        switch (n.kind) {
        case hir::IntrinsicKind::SliceFromRaw:
        case hir::IntrinsicKind::StrFromRaw: {
            if (args.size() >= 2) {
                TermId len = (args[1].intVal != kInvalidTerm) ? args[1].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(len, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::SliceBounds,
                          "`slice_from_raw`/`str_from_raw` length must be non-negative",
                          "ensure length >= 0 before constructing a slice from raw parts", span);
                if (args[0].ptr.valid) {
                    TermId nonEmpty = arena_.mkGt(len, arena_.mkZero());
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty, args[0].ptr.live), fn_.name,
                              hir::Z3ObligationKind::ZoneLifetime,
                              "`slice_from_raw`/`str_from_raw` pointer must reference a live "
                              "allocation when length > 0",
                              "ensure backing allocation outlives the constructed slice", span);
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(nonEmpty, args[0].ptr.nonNull), fn_.name,
                              hir::Z3ObligationKind::NullDeref,
                              "`slice_from_raw`/`str_from_raw` pointer must be non-null when "
                              "length > 0",
                              "guard with `if ptr != null { ... }` before constructing a "
                              "non-empty slice",
                              span);
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkImplies(
                                  nonEmpty,
                                  arena_.mkLe(arena_.mkAdd(args[0].ptr.offset, len),
                                              args[0].ptr.cap)),
                              fn_.name, hir::Z3ObligationKind::RawMemBounds,
                              "`slice_from_raw`/`str_from_raw` range [offset, offset + len) "
                              "exceeds backing capacity",
                              "verify `offset + len <= capacity` before creating raw slice", span);
                }
                SymVal res;
                res.type = tid;
                res.ptr = args[0].ptr;
                res.ptr.valid = true;
                res.ptr.len = len;
                res.ptr.cap = (res.ptr.offset != kInvalidTerm) ? arena_.mkAdd(res.ptr.offset, len)
                                                               : len;
                res.ptr.isSlice = true;
                res.ptr.isMutable =
                    program_.types.isSlice(tid) && program_.types.get(tid).sliceInfo.isMutable;
                return res;
            }
            break;
        }
        case hir::IntrinsicKind::PtrRead: {
            elevateEffect(hir::MemoryEffectKind::ReadOnly);
            if (!args.empty()) {
                checkPtrReadable(args[0].ptr, span, state, "`ptr_read`");
                if (args[0].ptr.valid) {
                    recordLoopAccess(args[0].ptr.obj, args[0].ptr.offset, false, span, state);
                    if (args[0].ptr.rootLocal != hir::kInvalidLocalId &&
                        args[0].ptr.rootLocal < state.locals.size() &&
                        args[0].ptr.fieldPathHash == 0 && !args[0].ptr.inUnion) {
                        int64_t off = 0;
                        if (arena_.isConstInt(args[0].ptr.offset, off) && off == 0 &&
                            state.locals[args[0].ptr.rootLocal].type == tid) {
                            return state.locals[args[0].ptr.rootLocal];
                        }
                    }
                    if (program_.types.isConcreteInt(tid) || program_.types.isBool(tid)) {
                        auto ait = state.arrayMem.find(args[0].ptr.obj);
                        if (ait != state.arrayMem.end()) {
                            return decodeIntToElem(
                                arena_.mkSelect(ait->second, args[0].ptr.offset), tid);
                        }
                    }
                }
            }
            return makeFreshTypedVal(tid, "ptr_read", false, 0);
        }
        case hir::IntrinsicKind::PtrWrite: {
            if (args.size() >= 2) {
                checkPtrReadable(args[0].ptr, span, state, "`ptr_write`");
                if (args[0].ptr.valid) {
                    recordLoopAccess(args[0].ptr.obj, args[0].ptr.offset, true, span, state);
                    checkValueRegionEscape(args[1], args[0].ptr.region, span, state,
                                           "`ptr_write` store");
                    if (args[0].ptr.rootLocal != hir::kInvalidLocalId &&
                        args[0].ptr.rootLocal < state.locals.size() &&
                        args[0].ptr.fieldPathHash == 0) {
                        int64_t off = 0;
                        if (arena_.isConstInt(args[0].ptr.offset, off) && off == 0 &&
                            state.locals[args[0].ptr.rootLocal].type == args[1].type) {
                            state.locals[args[0].ptr.rootLocal] = args[1];
                        }
                    } else {
                        storeArrayElementAliasAware(args[0].ptr.obj, args[0].ptr.offset, args[1],
                                                    args[1].type, state);
                    }
                }
            }
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::DropInPlace: {
            if (!args.empty()) {
                checkPtrReadable(args[0].ptr, span, state, "`drop_in_place`");
                if (args[0].ptr.rootLocal != hir::kInvalidLocalId &&
                    args[0].ptr.rootLocal < state.dropLive.size() &&
                    program_.needsDrop(fn_.locals[args[0].ptr.rootLocal].type)) {
                    const hir::LocalId lid = args[0].ptr.rootLocal;
                    vc_.prove(arena_, state.pathAsserts, state.dropLive[lid], fn_.name,
                              hir::Z3ObligationKind::DoubleDrop,
                              "`drop_in_place` on local `" + fn_.locals[lid].name +
                                  "` may execute a double drop",
                              "ensure `" + fn_.locals[lid].name + "` is live before dropping",
                              span);
                    state.dropLive[lid] = arena_.mkFalse();
                }
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::Forget: {
            if (!n.args.empty()) {
                if (auto *lr = std::get_if<hir::LocalRef>(&n.args[0]->node)) {
                    if (lr->local < state.dropLive.size()) {
                        state.dropLive[lr->local] = arena_.mkFalse();
                    }
                }
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::MemCopy:
        case hir::IntrinsicKind::MemMove: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (args.size() >= 3) {
                const PtrInfo &dst = args[0].ptr;
                const PtrInfo &src = args[1].ptr;
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                const char *opName =
                    (n.kind == hir::IntrinsicKind::MemCopy) ? "`mem_copy`" : "`mem_move`";
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          std::string(opName) + " element count must be non-negative",
                          "ensure count >= 0 before copying memory", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                if (dst.valid) {
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.live),
                              fn_.name, hir::Z3ObligationKind::ZoneLifetime,
                              std::string(opName) + " destination pointer must be live",
                              "ensure destination buffer outlives the copy", span);
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              std::string(opName) + " destination pointer must be non-null",
                              "check destination pointer != null when count > 0", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(dst.offset, cnt), dst.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        std::string(opName) + " destination write [offset, offset + count) "
                                              "exceeds destination capacity",
                        "ensure `dst_offset + count <= dst_capacity`", span);
                }
                if (src.valid) {
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, src.live),
                              fn_.name, hir::Z3ObligationKind::ZoneLifetime,
                              std::string(opName) + " source pointer must be live",
                              "ensure source buffer outlives the copy", span);
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, src.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              std::string(opName) + " source pointer must be non-null",
                              "check source pointer != null when count > 0", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(src.offset, cnt), src.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        std::string(opName) + " source read [offset, offset + count) exceeds "
                                              "source capacity",
                        "ensure `src_offset + count <= src_capacity`", span);
                }
                if (n.kind == hir::IntrinsicKind::MemCopy && dst.valid && src.valid) {
                    checkDisjointPtrPair(
                        dst, src, cnt, cnt, hir::Z3ObligationKind::RawMemOverlap,
                        "`mem_copy` source and destination ranges must not overlap (use "
                        "`mem_move` for overlapping copies)",
                        span, state);
                }
                if (dst.valid) {
                    TermId copiedArr = kInvalidTerm;
                    int64_t dOff = -1, sOff = -1;
                    if (src.valid && arena_.isConstInt(dst.offset, dOff) && dOff == 0 &&
                        arena_.isConstInt(src.offset, sOff) && sOff == 0 && cnt == dst.cap &&
                        cnt == src.cap) {
                        auto sit = state.arrayMem.find(src.obj);
                        if (sit != state.arrayMem.end()) copiedArr = sit->second;
                    }
                    havocArrayAliasAware(dst.obj, state, "arr_memcpy");
                    if (copiedArr != kInvalidTerm) {
                        state.arrayMem[dst.obj] = copiedArr;
                    }
                }
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::MemSet: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (args.size() >= 3) {
                const PtrInfo &dst = args[0].ptr;
                TermId cnt = (args[2].intVal != kInvalidTerm) ? args[2].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`mem_set` byte count must be non-negative",
                          "ensure count >= 0 before calling `mem_set`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                if (dst.valid) {
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.live),
                              fn_.name, hir::Z3ObligationKind::ZoneLifetime,
                              "`mem_set` destination pointer must be live",
                              "ensure destination buffer outlives `mem_set`", span);
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              "`mem_set` destination pointer must be non-null",
                              "check destination pointer != null when count > 0", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(dst.offset, cnt), dst.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        "`mem_set` write [offset, offset + count) exceeds destination capacity",
                        "ensure `dst_offset + count <= dst_capacity`", span);
                    havocArrayAliasAware(dst.obj, state, "arr_memset");
                    int64_t fillByte = -1, dOff = -1;
                    if (arena_.isConstInt(args[1].intVal, fillByte) && fillByte == 0 &&
                        arena_.isConstInt(dst.offset, dOff) && dOff == 0 && cnt == dst.cap) {
                        state.arrayMem[dst.obj] = arena_.mkConstArray(arena_.mkZero());
                    }
                }
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::Trap: {
            summary_.canTrap = true;
            state.terminated = true;
            SymVal tv;
            tv.type = tid;
            return tv;
        }
        case hir::IntrinsicKind::MathMin:
        case hir::IntrinsicKind::MathMax: {
            SymVal res;
            res.type = tid;
            if (args.size() >= 2 && args[0].intVal != kInvalidTerm &&
                args[1].intVal != kInvalidTerm) {
                TermId cmp = (n.kind == hir::IntrinsicKind::MathMin)
                                 ? arena_.mkLe(args[0].intVal, args[1].intVal)
                                 : arena_.mkGe(args[0].intVal, args[1].intVal);
                res.intVal = arena_.mkIte(cmp, args[0].intVal, args[1].intVal);
                return res;
            }
            return makeFreshTypedVal(tid, "math", false, 0);
        }
        case hir::IntrinsicKind::MathAbs: {
            SymVal res;
            res.type = tid;
            if (!args.empty() && args[0].intVal != kInvalidTerm) {
                if ((vc_.options().checkAllOverflow || inIndexExpr_ > 0) &&
                    program_.types.isSignedInt(tid)) {
                    int64_t minV = kI64Min;
                    if (tid == TypeRegistry::kI8) minV = -128;
                    else if (tid == TypeRegistry::kI16) minV = -32768;
                    else if (tid == TypeRegistry::kI32) minV = -2147483648LL;
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkNe(args[0].intVal, arena_.mkInt(minV)), fn_.name,
                              hir::Z3ObligationKind::IndexOverflow,
                              "`abs` on signed minimum value overflows target integer type",
                              "ensure argument != MIN before calling `abs`", span);
                }
                res.intVal = arena_.mkIte(arena_.mkGe(args[0].intVal, arena_.mkZero()),
                                          args[0].intVal, arena_.mkNeg(args[0].intVal));
                return res;
            }
            return makeFreshTypedVal(tid, "abs", false, 0);
        }
        case hir::IntrinsicKind::MathSqrt:
        case hir::IntrinsicKind::MathFloor:
        case hir::IntrinsicKind::MathCeil:
        case hir::IntrinsicKind::MathRound:
        case hir::IntrinsicKind::MathTrunc:
        case hir::IntrinsicKind::MathFma:
        case hir::IntrinsicKind::MathSin:
        case hir::IntrinsicKind::MathCos:
        case hir::IntrinsicKind::MathExp:
        case hir::IntrinsicKind::MathLog:
        case hir::IntrinsicKind::MathLog10:
        case hir::IntrinsicKind::MathPow:
            return makeFreshTypedVal(tid, "math", false, 0);

        // =====================================================================
        // Tier 1 Low-Level `--unsafe` Intrinsics (Full Automatic Z3 Verification)
        // =====================================================================
        case hir::IntrinsicKind::PtrReadUnaligned:
        case hir::IntrinsicKind::PtrReadVolatile:
        case hir::IntrinsicKind::PtrReadNonTemporal: {
            const bool isVolatile = (n.kind == hir::IntrinsicKind::PtrReadVolatile);
            const char *opName = (n.kind == hir::IntrinsicKind::PtrReadUnaligned)
                                     ? "`ptr_read_unaligned`"
                                     : (isVolatile ? "`ptr_read_volatile`"
                                                   : "`ptr_read_nontemporal`");
            elevateEffect(isVolatile ? hir::MemoryEffectKind::GlobalEffect
                                     : hir::MemoryEffectKind::ReadOnly);
            if (!args.empty()) {
                checkPtrReadable(args[0].ptr, span, state, opName);
                if (args[0].ptr.valid) {
                    recordLoopAccess(args[0].ptr.obj, args[0].ptr.offset, false, span, state);
                    if (!isVolatile) {
                        if (args[0].ptr.rootLocal != hir::kInvalidLocalId &&
                            args[0].ptr.rootLocal < state.locals.size() &&
                            args[0].ptr.fieldPathHash == 0 && !args[0].ptr.inUnion) {
                            int64_t off = 0;
                            if (arena_.isConstInt(args[0].ptr.offset, off) && off == 0 &&
                                state.locals[args[0].ptr.rootLocal].type == tid) {
                                return state.locals[args[0].ptr.rootLocal];
                            }
                        }
                        if (program_.types.isConcreteInt(tid) || program_.types.isBool(tid)) {
                            auto ait = state.arrayMem.find(args[0].ptr.obj);
                            if (ait != state.arrayMem.end()) {
                                return decodeIntToElem(
                                    arena_.mkSelect(ait->second, args[0].ptr.offset), tid);
                            }
                        }
                    }
                }
            }
            return makeFreshTypedVal(tid, "raw_read", false, 0);
        }
        case hir::IntrinsicKind::PtrWriteUnaligned:
        case hir::IntrinsicKind::PtrWriteVolatile:
        case hir::IntrinsicKind::PtrWriteNonTemporal: {
            const char *opName = (n.kind == hir::IntrinsicKind::PtrWriteUnaligned)
                                     ? "`ptr_write_unaligned`"
                                     : (n.kind == hir::IntrinsicKind::PtrWriteVolatile
                                            ? "`ptr_write_volatile`"
                                            : "`ptr_write_nontemporal`");
            if (args.size() >= 2) {
                checkPtrReadable(args[0].ptr, span, state, opName);
                if (args[0].ptr.valid) {
                    recordLoopAccess(args[0].ptr.obj, args[0].ptr.offset, true, span, state);
                    checkValueRegionEscape(args[1], args[0].ptr.region, span, state,
                                           std::string(opName) + " store");
                    if (args[0].ptr.rootLocal != hir::kInvalidLocalId &&
                        args[0].ptr.rootLocal < state.locals.size() &&
                        args[0].ptr.fieldPathHash == 0) {
                        int64_t off = 0;
                        if (arena_.isConstInt(args[0].ptr.offset, off) && off == 0 &&
                            state.locals[args[0].ptr.rootLocal].type == args[1].type) {
                            state.locals[args[0].ptr.rootLocal] = args[1];
                        }
                    } else {
                        storeArrayElementAliasAware(args[0].ptr.obj, args[0].ptr.offset, args[1],
                                                    args[1].type, state);
                    }
                }
            }
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::MemZeroSecure: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (args.size() >= 2) {
                const PtrInfo &dst = args[0].ptr;
                TermId cnt = (args[1].intVal != kInvalidTerm) ? args[1].intVal : arena_.mkZero();
                vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          "`mem_zero_secure` byte count must be non-negative",
                          "ensure count >= 0 before calling `mem_zero_secure`", span);
                TermId nonEmpty = arena_.mkGt(cnt, arena_.mkZero());
                if (dst.valid) {
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.live),
                              fn_.name, hir::Z3ObligationKind::ZoneLifetime,
                              "`mem_zero_secure` destination pointer must be live",
                              "ensure destination buffer outlives `mem_zero_secure`", span);
                    vc_.prove(arena_, state.pathAsserts, arena_.mkImplies(nonEmpty, dst.nonNull),
                              fn_.name, hir::Z3ObligationKind::NullDeref,
                              "`mem_zero_secure` destination pointer must be non-null",
                              "check destination pointer != null when count > 0", span);
                    vc_.prove(
                        arena_, state.pathAsserts,
                        arena_.mkImplies(nonEmpty,
                                         arena_.mkLe(arena_.mkAdd(dst.offset, cnt), dst.cap)),
                        fn_.name, hir::Z3ObligationKind::RawMemBounds,
                        "`mem_zero_secure` write [offset, offset + count) exceeds destination "
                        "capacity",
                        "ensure `dst_offset + count <= dst_capacity`", span);
                    havocArrayAliasAware(dst.obj, state, "arr_memzero");
                    int64_t dOff = -1;
                    if (arena_.isConstInt(dst.offset, dOff) && dOff == 0 && cnt == dst.cap) {
                        state.arrayMem[dst.obj] = arena_.mkConstArray(arena_.mkZero());
                    }
                }
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::PrefetchRead:
        case hir::IntrinsicKind::PrefetchWrite:
        case hir::IntrinsicKind::CpuPause:
        case hir::IntrinsicKind::CompilerFence: {
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::MemoryFence: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::Assume: {
            if (!args.empty()) {
                TermId cond =
                    (args[0].boolVal != kInvalidTerm) ? args[0].boolVal : arena_.mkFalse();
                const bool ok = vc_.prove(
                    arena_, state.pathAsserts, cond, fn_.name, hir::Z3ObligationKind::Postcondition,
                    "`assume(...)` condition must be provably true under `--verify-memory=z3`",
                    "ensure preceding guards establish the assumed condition (violated `assume` "
                    "causes undefined behavior)",
                    span);
                if (ok) state.pathAsserts.push_back(cond);
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::AssumeRange: {
            if (!args.empty() && args[0].intVal != kInvalidTerm && n.intImmediates.size() >= 2) {
                const int64_t loC = n.intImmediates[0];
                const int64_t hiC = n.intImmediates[1];
                TermId goal = arena_.mkAnd(arena_.mkGe(args[0].intVal, arena_.mkInt(loC)),
                                           arena_.mkLt(args[0].intVal, arena_.mkInt(hiC)));
                const bool ok = vc_.prove(
                    arena_, state.pathAsserts, goal, fn_.name, hir::Z3ObligationKind::IndexBounds,
                    "`assume_range` value must provably satisfy lo <= value < hi",
                    "guard value to lie within [lo, hi) before calling `assume_range`", span);
                if (ok) state.pathAsserts.push_back(goal);
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::UnreachableUnchecked: {
            vc_.prove(
                arena_, state.pathAsserts, arena_.mkFalse(), fn_.name,
                hir::Z3ObligationKind::Postcondition,
                "`unreachable_unchecked()` must be provably unreachable on all paths",
                "prove all cases are exhaustively handled before calling `unreachable_unchecked()`",
                span);
            state.terminated = true;
            SymVal nv;
            nv.type = tid;
            return nv;
        }
        case hir::IntrinsicKind::AssumeAligned:
        case hir::IntrinsicKind::ExpectLikely:
        case hir::IntrinsicKind::ExpectUnlikely:
        case hir::IntrinsicKind::BlackBox: {
            if (!args.empty()) {
                SymVal res = args[0];
                res.type = tid;
                return res;
            }
            return makeFreshTypedVal(tid, "hint_id", false, 0);
        }
        case hir::IntrinsicKind::SelectBranchless:
        case hir::IntrinsicKind::CtSelect: {
            if (args.size() >= 3 && args[0].boolVal != kInvalidTerm) {
                SymVal res = mergeVal(args[0].boolVal, args[1], args[2]);
                res.type = tid;
                return res;
            }
            return makeFreshTypedVal(tid, "sel_bl", false, 0);
        }
        case hir::IntrinsicKind::BitClz:
        case hir::IntrinsicKind::BitCtz:
        case hir::IntrinsicKind::BitPopcnt: {
            const uint32_t bw =
                (!args.empty() && program_.types.bitWidth(args[0].type) > 0)
                    ? program_.types.bitWidth(args[0].type)
                    : 64U;
            if (!args.empty() && args[0].intVal != kInvalidTerm) {
                int64_t cv = 0;
                if (arena_.isConstInt(args[0].intVal, cv)) {
                    const uint64_t mask = (bw >= 64U) ? ~0ULL : ((1ULL << bw) - 1ULL);
                    const uint64_t u = static_cast<uint64_t>(cv) & mask;
                    uint32_t cnt = 0;
                    if (n.kind == hir::IntrinsicKind::BitPopcnt) {
                        uint64_t t = u;
                        while (t != 0ULL) {
                            cnt += static_cast<uint32_t>(t & 1ULL);
                            t >>= 1U;
                        }
                    } else if (n.kind == hir::IntrinsicKind::BitClz) {
                        if (u == 0ULL) {
                            cnt = bw;
                        } else {
                            for (uint32_t b = bw; b > 0U; --b) {
                                if (((u >> (b - 1U)) & 1ULL) != 0ULL) break;
                                ++cnt;
                            }
                        }
                    } else {
                        if (u == 0ULL) {
                            cnt = bw;
                        } else {
                            for (uint32_t b = 0U; b < bw; ++b) {
                                if (((u >> b) & 1ULL) != 0ULL) break;
                                ++cnt;
                            }
                        }
                    }
                    SymVal res;
                    res.type = tid;
                    res.intVal = arena_.mkInt(static_cast<int64_t>(cnt));
                    return res;
                }
            }
            SymVal res = makeFreshTypedVal(tid, "bit_cnt", false, 0);
            if (res.intVal != kInvalidTerm) {
                arena_.addSymAxiom(res.intVal, arena_.mkGe(res.intVal, arena_.mkZero()));
                arena_.addSymAxiom(res.intVal,
                                   arena_.mkLe(res.intVal, arena_.mkInt(static_cast<int64_t>(bw))));
                if (!args.empty() && args[0].intVal != kInvalidTerm) {
                    TermId isZero = arena_.mkEq(args[0].intVal, arena_.mkZero());
                    if (n.kind == hir::IntrinsicKind::BitPopcnt) {
                        arena_.addSymAxiom(res.intVal,
                                           arena_.mkImplies(isZero, arena_.mkEq(res.intVal, arena_.mkZero())));
                        arena_.addSymAxiom(
                            res.intVal,
                            arena_.mkImplies(arena_.mkNot(isZero),
                                             arena_.mkGe(res.intVal, arena_.mkOne())));
                    } else {
                        arena_.addSymAxiom(
                            res.intVal,
                            arena_.mkImplies(isZero,
                                             arena_.mkEq(res.intVal,
                                                         arena_.mkInt(static_cast<int64_t>(bw)))));
                        arena_.addSymAxiom(
                            res.intVal,
                            arena_.mkImplies(arena_.mkNot(isZero),
                                             arena_.mkLt(res.intVal,
                                                         arena_.mkInt(static_cast<int64_t>(bw)))));
                    }
                }
            }
            return res;
        }
        case hir::IntrinsicKind::BitBswap:
        case hir::IntrinsicKind::BitReverse:
        case hir::IntrinsicKind::BitRotl:
        case hir::IntrinsicKind::BitRotr:
        case hir::IntrinsicKind::BitPdep:
        case hir::IntrinsicKind::BitPext:
            return makeFreshTypedVal(tid, "bit_op", false, 0);
        case hir::IntrinsicKind::BitCast: {
            if (program_.types.isPointer(tid)) {
                if (!vc_.isSilent()) {
                    diags_.error(
                        "E4018",
                        "`bit_cast` producing a raw pointer destroys pointer provenance and cannot "
                        "be formally verified under `--verify-memory=z3`",
                        span, {},
                        {"use typed pointer casts/offsets, isolate integer-to-pointer fabrication "
                         "inside a minimal `@trusted { ... }` block, or pass `--z3-fallback-szsm`"});
                }
                return makeFreshTypedVal(tid, "bitcast_ptr", false, 0);
            }
            return makeFreshTypedVal(tid, "bitcast_val", false, 0);
        }
        case hir::IntrinsicKind::SimdLoad:
        case hir::IntrinsicKind::SimdLoadUnaligned: {
            elevateEffect(hir::MemoryEffectKind::ReadOnly);
            const char *opName = (n.kind == hir::IntrinsicKind::SimdLoad) ? "`simd_load`"
                                                                          : "`simd_load_unaligned`";
            const TypeEntry &vte = program_.types.get(n.elemType);
            const int64_t lanes =
                (vte.kind == TypeKind::Vector && vte.vecInfo.lanes > 0)
                    ? static_cast<int64_t>(vte.vecInfo.lanes)
                    : 1;
            if (!args.empty() && args[0].ptr.valid) {
                const PtrInfo &p = args[0].ptr;
                vc_.prove(arena_, state.pathAsserts, p.live, fn_.name,
                          hir::Z3ObligationKind::ZoneLifetime,
                          std::string(opName) + " requires a live backing allocation",
                          "ensure the source buffer outlives the SIMD load", span);
                vc_.prove(arena_, state.pathAsserts, p.nonNull, fn_.name,
                          hir::Z3ObligationKind::NullDeref,
                          std::string(opName) + " requires a provably non-null pointer",
                          "guard the pointer with `if ptr != null { ... }` before SIMD load", span);
                TermId inRange = arena_.mkAnd(
                    arena_.mkGe(p.offset, arena_.mkZero()),
                    arena_.mkLe(arena_.mkAdd(p.offset, arena_.mkInt(lanes)), p.cap));
                vc_.prove(arena_, state.pathAsserts, inRange, fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          std::string(opName) + " lane range [offset, offset + " +
                              std::to_string(lanes) + ") exceeds backing capacity",
                          "ensure `offset + lanes <= capacity` before executing a SIMD load", span);
                if (p.fromParam && p.paramIdx < summary_.params.size()) {
                    summary_.params[p.paramIdx].reads = true;
                }
                const int64_t trackLanes = std::min<int64_t>(lanes, 16);
                for (int64_t l = 0; l < trackLanes; ++l) {
                    recordLoopAccess(p.obj, arena_.mkAdd(p.offset, arena_.mkInt(l)), false, span,
                                     state);
                }
            }
            return makeFreshTypedVal(tid, "simd_ld", false, 0);
        }
        case hir::IntrinsicKind::SimdStore:
        case hir::IntrinsicKind::SimdStoreUnaligned:
        case hir::IntrinsicKind::SimdStoreNonTemporal: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            const char *opName = (n.kind == hir::IntrinsicKind::SimdStore)
                                     ? "`simd_store`"
                                     : (n.kind == hir::IntrinsicKind::SimdStoreUnaligned
                                            ? "`simd_store_unaligned`"
                                            : "`simd_store_nontemporal`");
            const TypeEntry &vte = program_.types.get(n.elemType);
            const int64_t lanes =
                (vte.kind == TypeKind::Vector && vte.vecInfo.lanes > 0)
                    ? static_cast<int64_t>(vte.vecInfo.lanes)
                    : 1;
            if (!args.empty() && args[0].ptr.valid) {
                const PtrInfo &p = args[0].ptr;
                vc_.prove(arena_, state.pathAsserts, p.live, fn_.name,
                          hir::Z3ObligationKind::ZoneLifetime,
                          std::string(opName) + " requires a live backing allocation",
                          "ensure the destination buffer outlives the SIMD store", span);
                vc_.prove(arena_, state.pathAsserts, p.nonNull, fn_.name,
                          hir::Z3ObligationKind::NullDeref,
                          std::string(opName) + " requires a provably non-null pointer",
                          "guard the pointer with `if ptr != null { ... }` before SIMD store",
                          span);
                TermId inRange = arena_.mkAnd(
                    arena_.mkGe(p.offset, arena_.mkZero()),
                    arena_.mkLe(arena_.mkAdd(p.offset, arena_.mkInt(lanes)), p.cap));
                vc_.prove(arena_, state.pathAsserts, inRange, fn_.name,
                          hir::Z3ObligationKind::RawMemBounds,
                          std::string(opName) + " lane range [offset, offset + " +
                              std::to_string(lanes) + ") exceeds destination capacity",
                          "ensure `offset + lanes <= capacity` before executing a SIMD store",
                          span);
                if (p.fromParam && p.paramIdx < summary_.params.size()) {
                    summary_.params[p.paramIdx].writes = true;
                }
                const int64_t trackLanes = std::min<int64_t>(lanes, 16);
                for (int64_t l = 0; l < trackLanes; ++l) {
                    recordLoopAccess(p.obj, arena_.mkAdd(p.offset, arena_.mkInt(l)), true, span,
                                     state);
                }
                havocArrayAliasAware(p.obj, state, "arr_simd_st");
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::SimdBitmask: {
            SymVal res = makeFreshTypedVal(tid, "simd_mask", false, 0);
            if (res.intVal != kInvalidTerm && !args.empty()) {
                const TypeEntry &mte = program_.types.get(args[0].type);
                const uint32_t lanes =
                    (mte.kind == TypeKind::Vector && mte.vecInfo.lanes > 0 &&
                     mte.vecInfo.lanes <= 62U)
                        ? mte.vecInfo.lanes
                        : 62U;
                arena_.addSymAxiom(res.intVal, arena_.mkGe(res.intVal, arena_.mkZero()));
                arena_.addSymAxiom(res.intVal,
                                   arena_.mkLt(res.intVal, arena_.mkInt(1LL << lanes)));
            }
            return res;
        }
        case hir::IntrinsicKind::SimdSplat:
        case hir::IntrinsicKind::SimdFromArray:
        case hir::IntrinsicKind::SimdToArray:
        case hir::IntrinsicKind::SimdEq:
        case hir::IntrinsicKind::SimdNe:
        case hir::IntrinsicKind::SimdLt:
        case hir::IntrinsicKind::SimdLe:
        case hir::IntrinsicKind::SimdGt:
        case hir::IntrinsicKind::SimdGe:
        case hir::IntrinsicKind::SimdSelect:
        case hir::IntrinsicKind::SimdAny:
        case hir::IntrinsicKind::SimdAll:
        case hir::IntrinsicKind::SimdFma:
        case hir::IntrinsicKind::SimdSqrt:
        case hir::IntrinsicKind::SimdAbs:
        case hir::IntrinsicKind::SimdMin:
        case hir::IntrinsicKind::SimdMax:
        case hir::IntrinsicKind::SimdFloor:
        case hir::IntrinsicKind::SimdCeil:
        case hir::IntrinsicKind::SimdAddSat:
        case hir::IntrinsicKind::SimdSubSat:
        case hir::IntrinsicKind::SimdReduceAdd:
        case hir::IntrinsicKind::SimdReduceMul:
        case hir::IntrinsicKind::SimdReduceMin:
        case hir::IntrinsicKind::SimdReduceMax:
        case hir::IntrinsicKind::SimdReduceAnd:
        case hir::IntrinsicKind::SimdReduceOr:
        case hir::IntrinsicKind::SimdReduceXor:
        case hir::IntrinsicKind::SimdShuffle:
        case hir::IntrinsicKind::SimdBitcast:
            return makeFreshTypedVal(tid, "simd_op", false, 0);
        case hir::IntrinsicKind::SimdGather:
        case hir::IntrinsicKind::SimdScatter: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (!vc_.isSilent()) {
                diags_.error(
                    "E4018",
                    std::string(n.kind == hir::IntrinsicKind::SimdGather ? "`simd_gather`"
                                                                         : "`simd_scatter`") +
                        " indexed per-lane memory access cannot be automatically bounded under "
                        "`--verify-memory=z3`",
                    span, {},
                    {"use contiguous `simd_load`/`simd_store` or scalar indexed loops, wrap the "
                     "minimal gather/scatter inside `@trusted { ... }`, or pass "
                     "`--z3-fallback-szsm`"});
            }
            return makeFreshTypedVal(tid, "simd_gs", false, 0);
        }
        case hir::IntrinsicKind::AtomicLoadSeqCst:
        case hir::IntrinsicKind::AtomicLoadAcquire:
        case hir::IntrinsicKind::AtomicLoadRelaxed: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (!args.empty()) {
                checkPtrReadable(args[0].ptr, span, state, "`atomic_load`");
            }
            // Return fresh typed value: concurrent threads may update the target concurrently.
            return makeFreshTypedVal(tid, "atomic_ld", false, 0);
        }
        case hir::IntrinsicKind::AtomicStoreSeqCst:
        case hir::IntrinsicKind::AtomicStoreRelease:
        case hir::IntrinsicKind::AtomicStoreRelaxed: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (args.size() >= 2) {
                checkPtrReadable(args[0].ptr, span, state, "`atomic_store`");
                if (args[0].ptr.valid) {
                    checkValueRegionEscape(args[1], args[0].ptr.region, span, state,
                                           "`atomic_store`");
                    havocArrayAliasAware(args[0].ptr.obj, state, "arr_atomic_st");
                }
            }
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::AtomicCasSeqCst: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (args.size() >= 3) {
                checkPtrReadable(args[0].ptr, span, state, "`atomic_cas_seqcst`");
                if (args[0].ptr.valid) {
                    checkValueRegionEscape(args[2], args[0].ptr.region, span, state,
                                           "`atomic_cas_seqcst`");
                    havocArrayAliasAware(args[0].ptr.obj, state, "arr_atomic_cas");
                }
            }
            SymVal res = makeFreshTypedVal(tid, "atomic_cas", false, 0);
            const TypeEntry &tte = program_.types.get(tid);
            if (tte.kind == TypeKind::Tuple && tte.tupleInfo.elements.size() == 2) {
                res.fields[0] = std::make_shared<SymVal>(
                    makeFreshTypedVal(tte.tupleInfo.elements[0], "cas_old", false, 0));
                res.fields[1] = std::make_shared<SymVal>(
                    makeFreshTypedVal(tte.tupleInfo.elements[1], "cas_ok", false, 0));
            }
            return res;
        }
        case hir::IntrinsicKind::AtomicXchgSeqCst:
        case hir::IntrinsicKind::AtomicFetchAdd:
        case hir::IntrinsicKind::AtomicFetchSub:
        case hir::IntrinsicKind::AtomicFetchAnd:
        case hir::IntrinsicKind::AtomicFetchOr:
        case hir::IntrinsicKind::AtomicFetchXor: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            if (args.size() >= 2) {
                checkPtrReadable(args[0].ptr, span, state, "atomic read-modify-write");
                if (args[0].ptr.valid) {
                    checkValueRegionEscape(args[1], args[0].ptr.region, span, state,
                                           "atomic read-modify-write");
                    havocArrayAliasAware(args[0].ptr.obj, state, "arr_atomic_rmw");
                }
            }
            return makeFreshTypedVal(tid, "atomic_rmw", false, 0);
        }
        case hir::IntrinsicKind::ErrorTracePush:
        case hir::IntrinsicKind::ErrorTraceClear: {
            elevateEffect(hir::MemoryEffectKind::GlobalEffect);
            SymVal u;
            u.type = tid;
            return u;
        }
        case hir::IntrinsicKind::ErrorTraceDepth:
        case hir::IntrinsicKind::ErrorTraceLine: {
            elevateEffect(hir::MemoryEffectKind::ReadOnly);
            SymVal r = makeFreshTypedVal(tid, "err_trace_i64", false, 0);
            if (r.intVal != kInvalidTerm) {
                arena_.addSymAxiom(r.intVal, arena_.mkGe(r.intVal, arena_.mkZero()));
            }
            return r;
        }
        case hir::IntrinsicKind::ErrorTraceFile:
        case hir::IntrinsicKind::ErrorTraceFunc: {
            elevateEffect(hir::MemoryEffectKind::ReadOnly);
            SymVal r = makeFreshTypedVal(tid, "err_trace_str", false, 0);
            r.ptr.valid = true;
            r.ptr.obj = arena_.mkInt(nextObjId_++);
            r.ptr.region = arena_.mkZero();
            r.ptr.nonNull = arena_.mkTrue();
            r.ptr.live = arena_.mkTrue();
            r.ptr.offset = arena_.mkZero();
            r.ptr.len = arena_.mkInt(0);
            r.ptr.cap = arena_.mkInt(0);
            r.ptr.isSlice = true;
            return r;
        }
        }
        return makeFreshTypedVal(tid, "intr", false, 0);
    }

    SymVal evalNode(const hir::ZoneExpr &n, TypeId, Span span, SymState &state) {
        summary_.zoneCount += 1;
        const int32_t prevDepth = state.curZoneDepth;
        const int32_t thisDepth = prevDepth + 1;
        state.curZoneDepth = thisDepth;
        state.zoneLive[n.id] = arena_.mkTrue();

        SymVal bodyVal = evalExpr(n.body.get(), state);

        // On zone exit, verify no pointer/slice with region >= thisDepth escapes!
        if (!state.terminated) {
            checkValueRegionEscape(bodyVal, arena_.mkInt(prevDepth), span, state,
                                   "zone `" + n.name + "` result");
            for (size_t i = 0; i < state.locals.size(); ++i) {
                if (state.localDeclDepth[i] <= prevDepth &&
                    (state.locals[i].ptr.valid || !state.locals[i].fields.empty())) {
                    checkValueRegionEscape(state.locals[i], arena_.mkInt(prevDepth), span, state,
                                           "outer local `" + fn_.locals[i].name + "` after zone `" +
                                               n.name + "`");
                }
            }
        }

        // Invalidate all allocations owned by this zone.
        state.zoneLive[n.id] = arena_.mkFalse();
        for (auto &lv : state.locals) {
            invalidateZonePointers(lv, n.id);
        }
        for (auto &[hObj, fMap] : state.heapNodeFields) {
            (void)hObj;
            for (auto &[fi, fv] : fMap) {
                (void)fi;
                invalidateZonePointers(fv, n.id);
            }
        }
        invalidateZonePointers(bodyVal, n.id);
        state.curZoneDepth = prevDepth;
        return bodyVal;
    }

    SymVal evalNode(const hir::ZoneOpExpr &n, TypeId tid, Span span, SymState &state) {
        auto zit = state.zoneLive.find(n.zoneId);
        TermId zLive = (zit != state.zoneLive.end()) ? zit->second : arena_.mkFalse();
        vc_.prove(arena_, state.pathAsserts, zLive, fn_.name, hir::Z3ObligationKind::ZoneLifetime,
                  "zone allocation targets an expired or inactive lexical `zone`",
                  "allocate only inside the lexical scope of the zone", span);

        switch (n.kind) {
        case hir::ZoneOpKind::New: {
            SymVal initVal;
            if (n.arg0) initVal = evalExpr(n.arg0.get(), state);
            SymVal res;
            res.type = tid;
            res.ptr.valid = true;
            res.ptr.obj = arena_.mkInt(nextObjId_++);
            res.ptr.region = arena_.mkInt(state.curZoneDepth);
            res.ptr.nonNull = arena_.mkTrue();
            res.ptr.live = arena_.mkTrue();
            res.ptr.offset = arena_.mkZero();
            res.ptr.cap = arena_.mkOne();
            res.ptr.len = arena_.mkOne();
            res.ptr.isMutable = true;
            res.ptr.zoneId = n.zoneId;
            // Track initial fields & compute acyclic recursive shape rank for `z.new(Node{...})`!
            for (const auto &[fi, fv] : initVal.fields) {
                if (fv) state.heapNodeFields[res.ptr.obj][fi] = *fv;
            }
            const RecordId recId = pointeeRecursiveRecord(tid);
            if (recId != kInvalidRecordId) {
                bool allSelfAcyclic = true;
                TermId maxChildRank = arena_.mkZero();
                for (uint32_t sfi : recursiveSelfFields(recId)) {
                    auto fit = initVal.fields.find(sfi);
                    if (fit != initVal.fields.end() && fit->second && fit->second->ptr.valid) {
                        const PtrInfo &cp = fit->second->ptr;
                        if (!cp.isAcyclicRec || cp.shapeRank == kInvalidTerm) {
                            allSelfAcyclic = false;
                            break;
                        }
                        TermId childDepth =
                            arena_.mkIte(cp.nonNull, cp.shapeRank, arena_.mkZero());
                        maxChildRank = arena_.mkIte(arena_.mkGe(childDepth, maxChildRank),
                                                    childDepth, maxChildRank);
                    }
                }
                if (allSelfAcyclic) {
                    res.ptr.isAcyclicRec = true;
                    res.ptr.shapeRank = arena_.mkAdd(maxChildRank, arena_.mkOne());
                }
            }
            return res;
        }
        case hir::ZoneOpKind::AllocZeroed:
        case hir::ZoneOpKind::Fill: {
            ++inIndexExpr_;
            SymVal cntVal = evalExpr(n.arg0.get(), state);
            --inIndexExpr_;
            SymVal fillVal;
            if (n.arg1) fillVal = evalExpr(n.arg1.get(), state);
            TermId cnt = (cntVal.intVal != kInvalidTerm) ? cntVal.intVal : arena_.mkZero();
            checkTermArithOverflow(cnt, span, state);
            vc_.prove(arena_, state.pathAsserts, arena_.mkGe(cnt, arena_.mkZero()), fn_.name,
                      hir::Z3ObligationKind::RawMemBounds,
                      "zone slice allocation count must be non-negative",
                      "guard allocation size with `if n >= 0 { ... }` before calling "
                      "`z.alloc`/`z.fill`",
                      span);
            const int64_t elemBytes = estimateTypeBytes(n.elemType);
            if (elemBytes > 1) {
                TermId totalBytes = arena_.mkMul(cnt, arena_.mkInt(elemBytes));
                int64_t constCnt = 0;
                const bool isConstCnt = arena_.isConstInt(cnt, constCnt);
                if (isConstCnt || vc_.options().checkAllOverflow ||
                    vc_.queryUnsat(arena_, state.pathAsserts,
                                   arena_.mkGt(totalBytes, arena_.mkInt(kI64Max)))) {
                    vc_.prove(arena_, state.pathAsserts,
                              arena_.mkLe(totalBytes, arena_.mkInt(kI64Max)), fn_.name,
                              hir::Z3ObligationKind::IndexOverflow,
                              "zone allocation byte size `count * sizeof(T)` overflows 64-bit "
                              "signed integer range",
                              "bound allocation count to `count <= INT64_MAX / sizeof(T)` before "
                              "calling `z.alloc`/`z.fill`",
                              span);
                }
            }
            const int64_t objId = nextObjId_++;
            SymVal res;
            res.type = tid;
            res.ptr.valid = true;
            res.ptr.obj = arena_.mkInt(objId);
            res.ptr.region = arena_.mkInt(state.curZoneDepth);
            res.ptr.nonNull = arena_.mkTrue();
            res.ptr.live = arena_.mkTrue();
            res.ptr.offset = arena_.mkZero();
            res.ptr.cap = cnt;
            res.ptr.len = cnt;
            res.ptr.isMutable = true;
            res.ptr.isSlice = true;
            res.ptr.zoneId = n.zoneId;
            if (program_.types.isConcreteInt(n.elemType) || program_.types.isBool(n.elemType)) {
                if (n.kind == hir::ZoneOpKind::AllocZeroed) {
                    state.arrayMem[res.ptr.obj] = arena_.mkConstArray(arena_.mkZero());
                    state.arrElemRange[res.ptr.obj] = ArrayElemRange{true, {}};
                } else {
                    TermId fv = encodeElemToInt(fillVal, n.elemType);
                    if (fv != kInvalidTerm) {
                        state.arrayMem[res.ptr.obj] = arena_.mkConstArray(fv);
                        if (vc_.queryUnsat(arena_, state.pathAsserts,
                                           arena_.mkGe(fv, arena_.mkZero()))) {
                            state.arrElemRange[res.ptr.obj] = ArrayElemRange{true, {}};
                        }
                    }
                }
            } else if (program_.types.isPointer(n.elemType)) {
                if (n.kind == hir::ZoneOpKind::AllocZeroed) {
                    state.ptrArrayNonNull[res.ptr.obj] = arena_.mkConstArray(arena_.mkZero());
                    state.ptrArrayLive[res.ptr.obj] = arena_.mkConstArray(arena_.mkOne());
                } else if (fillVal.ptr.valid) {
                    state.ptrArrayNonNull[res.ptr.obj] = arena_.mkConstArray(
                        arena_.mkIte(fillVal.ptr.nonNull, arena_.mkOne(), arena_.mkZero()));
                    state.ptrArrayLive[res.ptr.obj] = arena_.mkConstArray(
                        arena_.mkIte(fillVal.ptr.live, arena_.mkOne(), arena_.mkZero()));
                }
            }
            return res;
        }
        case hir::ZoneOpKind::CopySlice: {
            SymVal src = evalExpr(n.arg0.get(), state);
            if (src.ptr.valid) {
                vc_.prove(arena_, state.pathAsserts, src.ptr.live, fn_.name,
                          hir::Z3ObligationKind::ZoneLifetime,
                          "`z.copy_slice` source slice must reference a live allocation",
                          "ensure the source slice is still live before copying", span);
            }
            TermId len =
                (src.ptr.valid && src.ptr.len != kInvalidTerm) ? src.ptr.len : arena_.mkZero();
            SymVal res;
            res.type = tid;
            res.ptr.valid = true;
            res.ptr.obj = arena_.mkInt(nextObjId_++);
            res.ptr.region = arena_.mkInt(state.curZoneDepth);
            res.ptr.nonNull = arena_.mkTrue();
            res.ptr.live = arena_.mkTrue();
            res.ptr.offset = arena_.mkZero();
            res.ptr.cap = len;
            res.ptr.len = len;
            res.ptr.isMutable = true;
            res.ptr.isSlice = true;
            res.ptr.zoneId = n.zoneId;
            if (src.ptr.valid) {
                int64_t sOff = -1;
                if (arena_.isConstInt(src.ptr.offset, sOff) && sOff == 0) {
                    auto ait = state.arrayMem.find(src.ptr.obj);
                    if (ait != state.arrayMem.end()) state.arrayMem[res.ptr.obj] = ait->second;
                    auto rit = state.arrElemRange.find(src.ptr.obj);
                    if (rit != state.arrElemRange.end()) {
                        state.arrElemRange[res.ptr.obj] = rit->second;
                    }
                    auto nit = state.ptrArrayNonNull.find(src.ptr.obj);
                    if (nit != state.ptrArrayNonNull.end()) {
                        state.ptrArrayNonNull[res.ptr.obj] = nit->second;
                    }
                    auto lit = state.ptrArrayLive.find(src.ptr.obj);
                    if (lit != state.ptrArrayLive.end()) {
                        state.ptrArrayLive[res.ptr.obj] = lit->second;
                    }
                }
            }
            return res;
        }
        case hir::ZoneOpKind::Used: {
            SymVal res;
            res.type = tid;
            res.intVal = arena_.mkSym(SmtSort::Int, "zone_used", false);
            arena_.addSymAxiom(res.intVal, arena_.mkGe(res.intVal, arena_.mkZero()));
            return res;
        }
        }
        return makeFreshTypedVal(tid, "zone_op", false, state.curZoneDepth);
    }

    void synthesizeContract() {
        outContract_.verified = true;
        if (returns_.empty()) return;

        // 1. Check if every return path returns a provably non-null pointer/slice.
        bool allNonNull = true;
        std::optional<uint32_t> commonParam;
        bool sameParam = true;
        for (const auto &r : returns_) {
            if (!r.val.ptr.valid ||
                !vc_.queryUnsat(arena_, r.pathAsserts, r.val.ptr.nonNull)) {
                allNonNull = false;
            }
            if (r.val.ptr.valid && r.val.ptr.fromParam) {
                if (!commonParam.has_value()) commonParam = r.val.ptr.paramIdx;
                else if (*commonParam != r.val.ptr.paramIdx) sameParam = false;
            } else {
                sameParam = false;
            }
        }
        outContract_.retNonNull = allNonNull;
        if (sameParam && commonParam.has_value()) {
            outContract_.retFromParam = commonParam;
        }

        // 2. Synthesize exact return Int/Bool expression template across return paths (e.g. clamp).
        if (program_.types.isConcreteInt(fn_.returnType) ||
            program_.types.isBool(fn_.returnType)) {
            TermId combined = kInvalidTerm;
            bool ok = true;
            for (int i = static_cast<int>(returns_.size()) - 1; i >= 0; --i) {
                const auto &r = returns_[static_cast<size_t>(i)];
                TermId rv = program_.types.isConcreteInt(fn_.returnType) ? r.val.intVal
                                                                         : r.val.boolVal;
                if (rv == kInvalidTerm) {
                    ok = false;
                    break;
                }
                if (combined == kInvalidTerm) {
                    combined = rv;
                } else {
                    TermId cond = arena_.mkTrue();
                    for (TermId pa : r.pathAsserts) cond = arena_.mkAnd(cond, pa);
                    combined = arena_.mkIte(cond, rv, combined);
                }
            }
            if (ok && combined != kInvalidTerm) {
                outContract_.retIntTemplate =
                    extractTemplate(arena_, combined, symToParam_, symToSliceLenParam_);
            }
            if (program_.types.isConcreteInt(fn_.returnType)) {
                bool allNonNeg = true;
                for (const auto &r : returns_) {
                    if (r.val.intVal == kInvalidTerm ||
                        !vc_.queryUnsat(arena_, r.pathAsserts,
                                        arena_.mkGe(r.val.intVal, arena_.mkZero()))) {
                        allNonNeg = false;
                        break;
                    }
                }
                outContract_.retIntNonNeg = allNonNeg;

                // Check slice-index relational postconditions against slice parameters:
                // 1) `ret < param[k].len`
                // 2) `ret == -1 || (0 <= ret < param[k].len)` (e.g. recursive binary search!)
                outContract_.retLtSliceParam.reset();
                outContract_.retOptIndexParam.reset();
                for (const auto &[pIdx, pLen] : paramSliceLenTerm_) {

                    bool allLt = true;
                    bool allOptIdx = true;
                    for (const auto &r : returns_) {
                        if (r.val.intVal == kInvalidTerm) {
                            allLt = false;
                            allOptIdx = false;
                            break;
                        }
                        if (allLt &&
                            !vc_.queryUnsat(arena_, r.pathAsserts, arena_.mkLt(r.val.intVal, pLen))) {
                            allLt = false;
                        }
                        if (allOptIdx) {
                            TermId optGoal = arena_.mkOr(
                                arena_.mkEq(r.val.intVal, arena_.mkInt(-1)),
                                arena_.mkAnd(arena_.mkGe(r.val.intVal, arena_.mkZero()),
                                             arena_.mkLt(r.val.intVal, pLen)));
                            if (!vc_.queryUnsat(arena_, r.pathAsserts, optGoal)) {
                                allOptIdx = false;
                            }
                        }
                        if (!allLt && !allOptIdx) break;
                    }
                    if (allLt && !outContract_.retLtSliceParam.has_value()) {
                        outContract_.retLtSliceParam = pIdx;
                    }
                    if (allOptIdx && !outContract_.retOptIndexParam.has_value()) {
                        outContract_.retOptIndexParam = pIdx;
                    }
                }
            }
        }

        // 3. Synthesize return slice length template if single/consistent expression.
        if (program_.types.isSlice(fn_.returnType) || program_.types.isStr(fn_.returnType)) {
            if (returns_.size() == 1 && returns_[0].val.ptr.valid &&
                returns_[0].val.ptr.len != kInvalidTerm) {
                outContract_.retSliceLenTemplate = extractTemplate(
                    arena_, returns_[0].val.ptr.len, symToParam_, symToSliceLenParam_);
            }
        }
    }

    int64_t estimateTypeBytes(TypeId tid, int depth = 0) const {
        if (depth > 8 || program_.types.isZeroSized(tid)) return 0;
        if (program_.types.isConcreteInt(tid) || program_.types.isConcreteFloat(tid)) {
            const uint32_t bw = program_.types.bitWidth(tid);
            return (bw >= 8) ? static_cast<int64_t>(bw / 8U) : 1;
        }
        if (program_.types.isBool(tid)) return 1;
        if (program_.types.isPointer(tid) || program_.types.isFnPtr(tid)) return 8;
        if (program_.types.isSlice(tid) || program_.types.isStr(tid)) return 16;
        const TypeEntry &te = program_.types.get(tid);
        if (te.kind == TypeKind::Array) {
            const int64_t eb = estimateTypeBytes(te.arrayInfo.element, depth + 1);
            if (eb <= 0 || te.arrayInfo.length == 0) return 0;
            if (te.arrayInfo.length >
                static_cast<uint64_t>(kI64Max / std::max<int64_t>(1, eb))) {
                return kI64Max;
            }
            return static_cast<int64_t>(te.arrayInfo.length) * eb;
        }
        if (te.kind == TypeKind::Vector) {
            return static_cast<int64_t>(te.vecInfo.lanes) *
                   estimateTypeBytes(te.vecInfo.element, depth + 1);
        }
        if (te.kind == TypeKind::Tuple) {
            int64_t total = 0;
            for (TypeId el : te.tupleInfo.elements) {
                const int64_t eb = estimateTypeBytes(el, depth + 1);
                total = (total > kI64Max - eb) ? kI64Max : (total + eb);
            }
            return std::max<int64_t>(1, total);
        }
        if (te.kind == TypeKind::Record && te.recordId < program_.types.records().size()) {
            const auto &rec = program_.types.getRecord(te.recordId);
            int64_t total = 0;
            for (const auto &f : rec.fields) {
                const int64_t fb = estimateTypeBytes(f.type, depth + 1);
                if (rec.isUnion) total = std::max(total, fb);
                else total = (total > kI64Max - fb) ? kI64Max : (total + fb);
            }
            return std::max<int64_t>(1, total);
        }
        return 8;
    }

    hir::Program &program_;
    hir::Function &fn_;
    VcEngine &vc_;
    const std::vector<FnContract> &contracts_;
    const std::vector<CallSiteFacts> &callSiteFacts_;
    std::vector<CallSiteFacts> &outCallSiteFacts_;
    hir::FnMemorySummary &summary_;
    FnContract &outContract_;
    DiagnosticEngine &diags_;
    bool collectCallSites_ = false;
    hir::ParMode parMode_ = hir::ParMode::Off;
    bool inHoudiniTrial_ = false;

    SmtArena arena_;
    int64_t nextObjId_ = 1;
    int32_t inIndexExpr_ = 0;
    std::vector<int64_t> localObjIds_;
    std::unordered_map<uint32_t, uint32_t> symToParam_;
    std::unordered_map<uint32_t, uint32_t> symToSliceLenParam_;
    std::unordered_map<uint32_t, TermId> paramSliceLenTerm_;
    std::vector<ExitDropSnapshot> exitDrops_;
    std::vector<ReturnSnapshot> returns_;
    std::vector<LoopBreakContext> loopStack_;
    std::vector<LoopMemAccess> *activeLoopAccesses_ = nullptr;
    size_t activeLoopBaseAssertCount_ = 0;
    std::vector<LoopArrStore> *activeLoopArrStores_ = nullptr;
    std::unordered_map<RecordId, std::vector<uint32_t>> recSelfFieldsCache_;
    std::optional<SymState> entryState_;
    std::unordered_map<hir::DispatchId, size_t> dispatchArmCounts_;
};

// ============================================================================
// Layer 5: Call-Graph Reachability, Topological Ordering & Kit Classification
// ============================================================================

void collectCallees(const hir::Expr *expr, std::vector<hir::FnId> &out,
                    std::unordered_set<hir::FnId> &addrTaken) {
    if (!expr) return;
    std::visit(
        [&](const auto &node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::CallExpr>) {
                out.push_back(node.callee);
                for (const auto &a : node.args) collectCallees(a.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::FnRef>) {
                out.push_back(node.fn);
                addrTaken.insert(node.fn);
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                collectCallees(node.callee.get(), out, addrTaken);
                for (const auto &a : node.args) collectCallees(a.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                for (const auto &st : node.stmts) {
                    if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                        collectCallees(bs->init.get(), out, addrTaken);
                    } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        collectCallees(es->expr.get(), out, addrTaken);
                    } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                        collectCallees(ds->action.get(), out, addrTaken);
                    }
                }
                collectCallees(node.tail.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                collectCallees(node.condition.get(), out, addrTaken);
                collectCallees(node.thenBranch.get(), out, addrTaken);
                collectCallees(node.elseBranch.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                for (const auto &arm : node.arms) {
                    collectCallees(arm.condition.get(), out, addrTaken);
                    collectCallees(arm.body.get(), out, addrTaken);
                }
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                collectCallees(node.subject.get(), out, addrTaken);
                for (const auto &arm : node.arms) collectCallees(arm.body.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                collectCallees(node.condition.get(), out, addrTaken);
                collectCallees(node.body.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                collectCallees(node.body.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                collectCallees(node.operand.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                collectCallees(node.operand.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                collectCallees(node.operand.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                collectCallees(node.lhs.get(), out, addrTaken);
                collectCallees(node.rhs.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                collectCallees(node.target.get(), out, addrTaken);
                collectCallees(node.value.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                collectCallees(node.expr.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                collectCallees(node.value.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                collectCallees(node.value.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                collectCallees(node.base.get(), out, addrTaken);
                collectCallees(node.index.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                collectCallees(node.base.get(), out, addrTaken);
                collectCallees(node.start.get(), out, addrTaken);
                collectCallees(node.end.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                collectCallees(node.base.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                collectCallees(node.base.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                collectCallees(node.base.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                collectCallees(node.base.get(), out, addrTaken);
                collectCallees(node.offset.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                for (const auto &a : node.args) collectCallees(a.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                collectCallees(node.arg0.get(), out, addrTaken);
                collectCallees(node.arg1.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                for (const auto &e : node.elements) collectCallees(e.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                for (const auto &e : node.elements) collectCallees(e.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                collectCallees(node.value.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                for (const auto &[fi, e] : node.fieldInits) {
                    (void)fi;
                    collectCallees(e.get(), out, addrTaken);
                }
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                collectCallees(node.tuplePayload.get(), out, addrTaken);
                for (const auto &[fi, e] : node.fieldInits) {
                    (void)fi;
                    collectCallees(e.get(), out, addrTaken);
                }
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                collectCallees(node.indexExpr.get(), out, addrTaken);
                for (const auto &arm : node.arms) collectCallees(arm.body.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                collectCallees(node.target.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                for (const auto &i : node.inputs) collectCallees(i.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ProofAssertExpr>) {
                collectCallees(node.condition.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ContractPredExpr>) {
                for (const auto &a : node.args) collectCallees(a.get(), out, addrTaken);
            } else if constexpr (std::is_same_v<T, hir::ForallExpr>) {
                collectCallees(node.start.get(), out, addrTaken);
                collectCallees(node.end.get(), out, addrTaken);
                collectCallees(node.body.get(), out, addrTaken);
            }
        },
        expr->node);
}

// Detect Tier 3 constructs (unverifiable by Z3 outside `@trusted` blocks) for opt-in surgical
// per-function fallback under `--z3-fallback-szsm`.
[[nodiscard]] bool findUnverifiableOutsideTrusted(const hir::Expr *expr, const TypeRegistry &types,
                                                  std::string &reasonOut) {
    if (!expr) return false;
    return std::visit(
        [&](const auto &node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, hir::BlockExpr>) {
                if (node.isTrusted) return false;
                for (const auto &st : node.stmts) {
                    if (auto *bs = std::get_if<hir::BindingStmt>(&st.node)) {
                        if (findUnverifiableOutsideTrusted(bs->init.get(), types, reasonOut)) {
                            return true;
                        }
                    } else if (auto *es = std::get_if<hir::ExprStmt>(&st.node)) {
                        if (findUnverifiableOutsideTrusted(es->expr.get(), types, reasonOut)) {
                            return true;
                        }
                    } else if (auto *ds = std::get_if<hir::DeferStmt>(&st.node)) {
                        if (findUnverifiableOutsideTrusted(ds->action.get(), types, reasonOut)) {
                            return true;
                        }
                    }
                }
                return findUnverifiableOutsideTrusted(node.tail.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::AsmExpr>) {
                reasonOut = "inline `asm`";
                return true;
            } else if constexpr (std::is_same_v<T, hir::JumpExpr>) {
                if (node.isAddr) {
                    reasonOut = "computed `jump_addr`";
                    return true;
                }
                return findUnverifiableOutsideTrusted(node.target.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::IntrinsicExpr>) {
                if (node.kind == hir::IntrinsicKind::SimdGather) {
                    reasonOut = "`simd_gather`";
                    return true;
                }
                if (node.kind == hir::IntrinsicKind::SimdScatter) {
                    reasonOut = "`simd_scatter`";
                    return true;
                }
                if (node.kind == hir::IntrinsicKind::BitCast && types.isPointer(expr->type)) {
                    reasonOut = "pointer-producing `bit_cast`";
                    return true;
                }
                for (const auto &a : node.args) {
                    if (findUnverifiableOutsideTrusted(a.get(), types, reasonOut)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::IfExpr>) {
                return findUnverifiableOutsideTrusted(node.condition.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.thenBranch.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.elseBranch.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::WhenExpr>) {
                for (const auto &arm : node.arms) {
                    if (findUnverifiableOutsideTrusted(arm.condition.get(), types, reasonOut) ||
                        findUnverifiableOutsideTrusted(arm.body.get(), types, reasonOut)) {
                        return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::WhenMatchExpr>) {
                if (findUnverifiableOutsideTrusted(node.subject.get(), types, reasonOut)) {
                    return true;
                }
                for (const auto &arm : node.arms) {
                    if (findUnverifiableOutsideTrusted(arm.body.get(), types, reasonOut)) {
                        return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::LoopExpr>) {
                return findUnverifiableOutsideTrusted(node.condition.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.body.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::ZoneExpr>) {
                return findUnverifiableOutsideTrusted(node.body.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::DispatchExpr>) {
                if (findUnverifiableOutsideTrusted(node.indexExpr.get(), types, reasonOut)) {
                    return true;
                }
                for (const auto &arm : node.arms) {
                    if (findUnverifiableOutsideTrusted(arm.body.get(), types, reasonOut)) {
                        return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::UnaryExpr>) {
                return findUnverifiableOutsideTrusted(node.operand.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::AddrOfExpr>) {
                return findUnverifiableOutsideTrusted(node.operand.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::DerefExpr>) {
                return findUnverifiableOutsideTrusted(node.operand.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::BinaryExpr>) {
                return findUnverifiableOutsideTrusted(node.lhs.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.rhs.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::AssignExpr>) {
                return findUnverifiableOutsideTrusted(node.target.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.value.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::CastExpr>) {
                return findUnverifiableOutsideTrusted(node.expr.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::ReturnExpr>) {
                return findUnverifiableOutsideTrusted(node.value.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::BreakExpr>) {
                return findUnverifiableOutsideTrusted(node.value.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::IndexExpr>) {
                return findUnverifiableOutsideTrusted(node.base.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.index.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::SliceExpr>) {
                return findUnverifiableOutsideTrusted(node.base.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.start.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.end.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::FieldAccessExpr>) {
                return findUnverifiableOutsideTrusted(node.base.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::TupleIndexExpr>) {
                return findUnverifiableOutsideTrusted(node.base.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::SlicePropExpr>) {
                return findUnverifiableOutsideTrusted(node.base.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::PtrOffsetExpr>) {
                return findUnverifiableOutsideTrusted(node.base.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.offset.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::CallExpr>) {
                for (const auto &a : node.args) {
                    if (findUnverifiableOutsideTrusted(a.get(), types, reasonOut)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::IndirectCallExpr>) {
                if (findUnverifiableOutsideTrusted(node.callee.get(), types, reasonOut)) {
                    return true;
                }
                for (const auto &a : node.args) {
                    if (findUnverifiableOutsideTrusted(a.get(), types, reasonOut)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::ZoneOpExpr>) {
                return findUnverifiableOutsideTrusted(node.arg0.get(), types, reasonOut) ||
                       findUnverifiableOutsideTrusted(node.arg1.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::TupleLitExpr>) {
                for (const auto &e : node.elements) {
                    if (findUnverifiableOutsideTrusted(e.get(), types, reasonOut)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::ArrayLitExpr>) {
                for (const auto &e : node.elements) {
                    if (findUnverifiableOutsideTrusted(e.get(), types, reasonOut)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::ArrayRepeatExpr>) {
                return findUnverifiableOutsideTrusted(node.value.get(), types, reasonOut);
            } else if constexpr (std::is_same_v<T, hir::RecordLitExpr>) {
                for (const auto &[fi, e] : node.fieldInits) {
                    (void)fi;
                    if (findUnverifiableOutsideTrusted(e.get(), types, reasonOut)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, hir::ChoiceLitExpr>) {
                if (findUnverifiableOutsideTrusted(node.tuplePayload.get(), types, reasonOut)) {
                    return true;
                }
                for (const auto &[fi, e] : node.fieldInits) {
                    (void)fi;
                    if (findUnverifiableOutsideTrusted(e.get(), types, reasonOut)) return true;
                }
                return false;
            }
            return false;
        },
        expr->node);
}

[[nodiscard]] bool isEmbeddedKitFunction(const hir::Function &fn, const SourceManager *sources) {
    if (!sources || fn.span.fileId == 0) return false;
    const SourceFile *sf = sources->getFile(fn.span.fileId);
    if (!sf) return false;
    const std::string &path = sf->path;
    return path.rfind("<kit/", 0) == 0 || path.rfind("kit:", 0) == 0;
}

[[nodiscard]] bool isRegularFileSafe(const std::string &path) noexcept {
    if (path.empty()) return false;
    std::error_code ec;
    return std::filesystem::is_regular_file(path, ec) && !ec;
}

} // namespace

std::optional<std::string> findZ3Executable(const std::string &explicitPath) {
    if (!explicitPath.empty()) {
        if (isRegularFileSafe(explicitPath)) return explicitPath;
        return std::nullopt;
    }

    if (const char *envPath = std::getenv("STAG_Z3_PATH")) {
        std::string p(envPath);
        if (isRegularFileSafe(p)) return p;
    }

    if (auto found = llvm::sys::findProgramByName("z3")) {
        if (isRegularFileSafe(*found)) return *found;
    }
#ifdef _WIN32
    if (auto foundExe = llvm::sys::findProgramByName("z3.exe")) {
        if (isRegularFileSafe(*foundExe)) return *foundExe;
    }
    std::vector<std::string> candidates = {
        "C:\\z3\\bin\\z3.exe",
        "C:\\Program Files\\z3\\bin\\z3.exe",
        "C:\\Program Files (x86)\\z3\\bin\\z3.exe",
        "C:\\msys64\\ucrt64\\bin\\z3.exe",
        "C:\\msys64\\mingw64\\bin\\z3.exe",
        "C:\\vcpkg\\installed\\x64-windows\\tools\\z3\\z3.exe",
    };
    if (const char *localAppData = std::getenv("LOCALAPPDATA")) {
        candidates.push_back(std::string(localAppData) + "\\Programs\\z3\\bin\\z3.exe");
    }
    if (const char *userProfile = std::getenv("USERPROFILE")) {
        candidates.push_back(std::string(userProfile) + "\\scoop\\shims\\z3.exe");
    }
#else
    std::vector<std::string> candidates = {
        "/usr/bin/z3",
        "/usr/local/bin/z3",
        "/opt/homebrew/bin/z3",
        "/opt/local/bin/z3",
        "/opt/z3/bin/z3",
    };
#endif

    for (const std::string &cand : candidates) {
        if (isRegularFileSafe(cand)) return cand;
    }
    return std::nullopt;
}

bool Z3MemoryVerifier::verify(hir::Program &program, const SourceManager *sources,
                              hir::ParMode parMode, const Z3VerifyOptions &options) {
    program.z3Report = hir::Z3VerificationReport{};
    program.z3Report.active = true;
    program.fnMemorySummaries.assign(program.functions.size(), hir::FnMemorySummary{});

    auto exeOpt = findZ3Executable(options.z3Path);
    if (!exeOpt.has_value()) {
        std::string msg =
            options.z3Path.empty()
                ? "Z3 solver executable was not found; `--verify-memory=z3` requires Z3 installed "
                  "on PATH or configured via `--z3-path=<path>` / `STAG_Z3_PATH`"
                : "Z3 solver executable was not found at `" + options.z3Path + "`";
        diags_.error("E4011", std::move(msg), Span{}, {},
                     {"install Z3 and add `z3` to PATH, or pass `--z3-path=<path>`"});
        return false;
    }

    // Reuse a persistent thread-local Z3 subprocess across verifications to eliminate
    // repeated process spawn overhead (5x-15x faster in tests and multi-engine fuzzing).
    static thread_local Z3Session tlsSession;
    if (!tlsSession.isAlive() || tlsSession.exePath() != *exeOpt) {
        if (!tlsSession.start(*exeOpt)) {
            diags_.error("E4011",
                         "failed to initialize Z3 solver process at `" + *exeOpt + "`", Span{}, {},
                         {"verify that `" + *exeOpt + "` is an executable Z3 binary"});
            return false;
        }
    } else {
        tlsSession.resetForNewVerification();
    }
    Z3Session &session = tlsSession;

    program.z3Report.z3Executable = *exeOpt;
    program.z3Report.z3Version = session.version();

    Z3VerifyOptions boundedOpts = options;
    boundedOpts.vcTimeoutMs = std::clamp<uint32_t>(boundedOpts.vcTimeoutMs, 50U, 60000U);
    if (boundedOpts.vcRlimit == 0) boundedOpts.vcRlimit = boundedOpts.deepMode ? 8000000U : 500000U;

    const size_t nFns = program.functions.size();
    std::vector<std::vector<hir::FnId>> callGraph(nFns);
    std::unordered_set<hir::FnId> addrTaken;
    std::vector<bool> isKitFn(nFns, false);

    for (size_t i = 0; i < nFns; ++i) {
        const auto &fn = program.functions[i];
        isKitFn[i] = isEmbeddedKitFunction(fn, sources);
        if (fn.hasBody && fn.body) {
            collectCallees(fn.body.get(), callGraph[i], addrTaken);
        }
    }

    // Reachability from user root functions (`main`, tests, and non-kit user functions).
    std::vector<bool> reachable(nFns, false);
    std::vector<hir::FnId> worklist;
    for (size_t i = 0; i < nFns; ++i) {
        const auto &fn = program.functions[i];
        if (!fn.hasBody) continue;
        if (!isKitFn[i] || fn.id == program.mainFn) {
            reachable[i] = true;
            worklist.push_back(static_cast<hir::FnId>(i));
        }
    }
    for (const auto &t : program.tests) {
        if (t.fnId < nFns && !reachable[t.fnId]) {
            reachable[t.fnId] = true;
            worklist.push_back(t.fnId);
        }
    }
    while (!worklist.empty()) {
        const hir::FnId cur = worklist.back();
        worklist.pop_back();
        for (hir::FnId callee : callGraph[cur]) {
            if (callee < nFns && !reachable[callee]) {
                reachable[callee] = true;
                worklist.push_back(callee);
            }
        }
    }

    // Bottom-up topological sort (callees before callers) for contract synthesis.
    std::vector<hir::FnId> bottomUpOrder;
    std::vector<uint8_t> visitState(nFns, 0);
    auto dfs = [&](auto &self, hir::FnId u) -> void {
        if (u >= nFns || visitState[u] != 0) return;
        visitState[u] = 1;
        for (hir::FnId v : callGraph[u]) {
            if (v < nFns && reachable[v]) self(self, v);
        }
        visitState[u] = 2;
        bottomUpOrder.push_back(u);
    };
    for (size_t i = 0; i < nFns; ++i) {
        if (reachable[i] && visitState[i] == 0) {
            dfs(dfs, static_cast<hir::FnId>(i));
        }
    }

    // Classify embedded `<kit/...>` functions with axiomatic sound contracts so user code
    // importing `kit.io` / `kit.mem` verifies cleanly without failing on C FFI internals.
    std::vector<FnContract> contracts(nFns);
    for (size_t i = 0; i < nFns; ++i) {
        program.fnMemorySummaries[i].fnId = static_cast<hir::FnId>(i);
        program.fnMemorySummaries[i].isAddressTaken = (addrTaken.count(static_cast<hir::FnId>(i)) != 0);
        program.fnMemorySummaries[i].params.assign(program.functions[i].paramTypes.size(),
                                                   hir::ParamMemorySummary{});
        if (isKitFn[i]) {
            contracts[i].isKitAxiomatic = true;
            contracts[i].verified = true;
            const std::string &kName = program.functions[i].name;
            // Standard Kit checked indexing / string-slice accessors either trap on OOB or
            // return a guaranteed non-null live reference.
            if (kName.find("::index") != std::string::npos ||
                kName.find(".index") != std::string::npos ||
                kName.find("::as_str") != std::string::npos ||
                kName.find("::as_slice") != std::string::npos ||
                kName.find("::as_bytes") != std::string::npos) {
                contracts[i].retNonNull = true;
            }
            program.fnMemorySummaries[i].effect = hir::MemoryEffectKind::GlobalEffect;
        }
    }

    VcEngine vcEngine(session, diags_, program.z3Report, boundedOpts);
    std::ostream *verboseOs =
        boundedOpts.verbose ? (boundedOpts.verboseStream ? boundedOpts.verboseStream : &std::cerr)
                            : nullptr;
    const auto verifyWallStart = std::chrono::steady_clock::now();
    auto wallMsSince = [](std::chrono::steady_clock::time_point t0) noexcept -> double {
        return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0)
            .count();
    };
    size_t totalUserFns = 0;
    for (hir::FnId fid : bottomUpOrder) {
        const auto &fn = program.functions[fid];
        if (fn.hasBody && !fn.isExtern && !isKitFn[fid]) ++totalUserFns;
    }
    if (verboseOs) {
        *verboseOs << "[z3] solver: " << program.z3Report.z3Executable;
        if (!program.z3Report.z3Version.empty()) {
            *verboseOs << " (Z3 " << program.z3Report.z3Version << ")";
        }
        *verboseOs << " | user functions: " << totalUserFns
                   << " | timeout: " << boundedOpts.vcTimeoutMs
                   << " ms | rlimit: " << boundedOpts.vcRlimit
                   << (boundedOpts.deepMode ? " | mode: deep" : " | mode: standard") << "\n"
                   << std::flush;
    }

    // Detect recursive functions (direct or mutual recursion cycles in call graph) for
    // Kleene interprocedural fixed-point contract synthesis.
    std::vector<bool> isRecursiveFn(nFns, false);
    for (size_t i = 0; i < nFns; ++i) {
        if (!reachable[i] || isKitFn[i] || !program.functions[i].hasBody) continue;
        std::vector<hir::FnId> st(callGraph[i].begin(), callGraph[i].end());
        std::unordered_set<hir::FnId> vis;
        while (!st.empty()) {
            const hir::FnId cur = st.back();
            st.pop_back();
            if (cur == i) {
                isRecursiveFn[i] = true;
                break;
            }
            if (cur >= nFns || !vis.insert(cur).second) continue;
            for (hir::FnId nxt : callGraph[cur]) st.push_back(nxt);
        }
    }

    // Opt-in surgical SZSM fallback (`--z3-fallback-szsm`) AND selective function filtering
    // (`--z3-only=<pattern>`): functions outside the `--z3-only` filter or containing Tier 3
    // unverifiable constructs under `--z3-fallback-szsm` are routed to SZSM while matching
    // functions remain formally verified by Z3.
    std::vector<bool> szsmFallbackFn(nFns, false);
    if (!boundedOpts.onlyFilters.empty()) {
        auto globMatch = [](std::string_view pat, std::string_view text) noexcept -> bool {
            size_t pi = 0, ti = 0, starP = std::string_view::npos, starT = 0;
            while (ti < text.size()) {
                if (pi < pat.size() && (pat[pi] == '?' || pat[pi] == text[ti])) {
                    ++pi;
                    ++ti;
                } else if (pi < pat.size() && pat[pi] == '*') {
                    starP = pi++;
                    starT = ti;
                } else if (starP != std::string_view::npos) {
                    pi = starP + 1;
                    ti = ++starT;
                } else {
                    return false;
                }
            }
            while (pi < pat.size() && pat[pi] == '*') ++pi;
            return pi == pat.size();
        };
        auto matchesOnly = [&](const hir::Function &fn) -> bool {
            std::string_view shortName = fn.name;
            if (size_t pos = shortName.rfind("::"); pos != std::string_view::npos) {
                shortName = shortName.substr(pos + 2);
            } else if (size_t dot = shortName.rfind('.'); dot != std::string_view::npos) {
                shortName = shortName.substr(dot + 1);
            }
            std::string fileStem;
            if (sources && fn.span.isValid()) {
                if (const SourceFile *sf = sources->getFile(fn.span.fileId)) {
                    fileStem = std::filesystem::path(sf->path).stem().string();
                }
            }
            for (const std::string &pat : boundedOpts.onlyFilters) {
                if (pat.empty()) continue;
                if (pat.find('*') != std::string::npos || pat.find('?') != std::string::npos) {
                    if (globMatch(pat, fn.name) || globMatch(pat, shortName) ||
                        (!fileStem.empty() && globMatch(pat, fileStem))) {
                        return true;
                    }
                } else {
                    if (fn.name == pat || shortName == pat ||
                        (!fileStem.empty() && fileStem == pat)) {
                        return true;
                    }
                }
            }
            return false;
        };
        for (hir::FnId fid : bottomUpOrder) {
            const auto &fn = program.functions[fid];
            if (!fn.hasBody || fn.isExtern || isKitFn[fid]) continue;
            if (!matchesOnly(fn)) {
                szsmFallbackFn[fid] = true;
                program.z3Report.szsmFallbackFnIds.push_back(fid);
                program.z3Report.szsmFallbackFunctions.push_back(
                    fn.name + " (outside --z3-only filter -> SZSM)");
                contracts[fid].isKitAxiomatic = true;
                contracts[fid].verified = false;
                program.fnMemorySummaries[fid].effect = hir::MemoryEffectKind::GlobalEffect;
            }
        }
    }
    if (boundedOpts.fallbackSzsm) {
        for (hir::FnId fid : bottomUpOrder) {
            const auto &fn = program.functions[fid];
            if (!fn.hasBody || fn.isExtern || isKitFn[fid] || fn.hints.trustedHint ||
                szsmFallbackFn[fid]) {
                continue;
            }
            std::string reason;
            if (findUnverifiableOutsideTrusted(fn.body.get(), program.types, reason)) {
                szsmFallbackFn[fid] = true;
                program.z3Report.szsmFallbackFnIds.push_back(fid);
                program.z3Report.szsmFallbackFunctions.push_back(fn.name + " (" + reason + ")");
                contracts[fid].isKitAxiomatic = true;
                contracts[fid].verified = false;
                program.fnMemorySummaries[fid].effect = hir::MemoryEffectKind::GlobalEffect;
            }
        }
    }

    // Pass 1 (silent top-down pre-pass + recursive Kleene fixed-point):
    // collect interprocedural call-site preconditions AND compute inductive contracts for
    // recursive functions (up to 3 greatest-fixed-point refinement rounds).
    std::vector<CallSiteFacts> emptyFacts(nFns);
    std::vector<CallSiteFacts> collectedFacts(nFns);
    {
        vcEngine.setSilent(true);
        std::vector<hir::FnMemorySummary> dummySummaries(nFns);
        std::vector<FnContract> preContracts = contracts;

        // Seed optimistic candidate postconditions for recursive functions (greatest fixed point).
        for (size_t i = 0; i < nFns; ++i) {
            if (!isRecursiveFn[i] || szsmFallbackFn[i]) continue;
            const auto &fn = program.functions[i];
            if (program.types.isConcreteInt(fn.returnType)) {
                preContracts[i].retIntNonNeg = true;
                for (uint32_t pi = 0; pi < fn.paramTypes.size(); ++pi) {
                    const TypeKind pk = program.types.kindOf(fn.paramTypes[pi]);
                    if (pk == TypeKind::Slice || pk == TypeKind::Str) {
                        preContracts[i].retLtSliceParam = pi;
                        preContracts[i].retOptIndexParam = pi;
                        break;
                    }
                }
            } else if (program.types.isPointer(fn.returnType) ||
                       program.types.isSlice(fn.returnType)) {
                preContracts[i].retNonNull = true;
            }
        }

        // Kleene refinement rounds for recursive SCCs (shrinking candidate set until fixed point).
        for (int iter = 0; iter < 3; ++iter) {
            bool anyChanged = false;
            for (hir::FnId fid : bottomUpOrder) {
                if (!isRecursiveFn[fid] || szsmFallbackFn[fid]) continue;
                auto &fn = program.functions[fid];
                if (!fn.hasBody || fn.isExtern || isKitFn[fid]) continue;
                FnContract nextC;
                FnVerifier fv(program, fn, vcEngine, preContracts, emptyFacts, collectedFacts,
                              dummySummaries[fid], nextC, diags_, /*collectCallSites=*/false,
                              parMode);
                fv.run();
                if (nextC.retIntNonNeg != preContracts[fid].retIntNonNeg ||
                    nextC.retNonNull != preContracts[fid].retNonNull ||
                    nextC.retLtSliceParam != preContracts[fid].retLtSliceParam ||
                    nextC.retOptIndexParam != preContracts[fid].retOptIndexParam) {
                    anyChanged = true;
                }
                preContracts[fid] = std::move(nextC);
            }
            if (!anyChanged) break;
        }
        // Carry proved recursive fixed-point contracts into Pass 2!
        for (size_t i = 0; i < nFns; ++i) {
            if (isRecursiveFn[i] && !szsmFallbackFn[i]) contracts[i] = preContracts[i];
        }

        // Collect call-site facts ONLY for functions that actually call at least one
        // non-kit, non-extern, non-recursive, non-address-taken user function (leaf functions
        // cannot contribute any call-site facts and need zero Pass 1 work!).
        std::vector<hir::FnId> pass1Fns;
        pass1Fns.reserve(bottomUpOrder.size());
        for (hir::FnId fid : bottomUpOrder) {
            const auto &fn = program.functions[fid];
            if (!fn.hasBody || fn.isExtern || isKitFn[fid] || szsmFallbackFn[fid]) continue;
            bool callsEligibleUserFn = false;
            for (hir::FnId callee : callGraph[fid]) {
                if (callee >= nFns) continue;
                const auto &cf = program.functions[callee];
                if (!cf.hasBody || cf.isExtern || isKitFn[callee] || szsmFallbackFn[callee]) continue;
                if (callee == program.mainFn || isRecursiveFn[callee] || addrTaken.count(callee) != 0) {
                    continue;
                }
                callsEligibleUserFn = true;
                break;
            }
            if (callsEligibleUserFn) pass1Fns.push_back(fid);
        }

        const auto p1Start = std::chrono::steady_clock::now();
        if (verboseOs) {
            *verboseOs << "[z3] pass 1/2: collecting call-site facts across " << pass1Fns.size()
                       << "/" << totalUserFns << " non-leaf function(s)...\n"
                       << std::flush;
        }
        size_t p1Idx = 0;
        for (hir::FnId fid : pass1Fns) {
            auto &fn = program.functions[fid];
            ++p1Idx;
            const auto fnT0 = std::chrono::steady_clock::now();
            FnVerifier fv(program, fn, vcEngine, preContracts, emptyFacts, collectedFacts,
                          dummySummaries[fid], preContracts[fid], diags_,
                          /*collectCallSites=*/true, parMode);
            fv.run();
            if (verboseOs) {
                const double fnMs = wallMsSince(fnT0);
                if (fnMs >= 100.0 || (p1Idx % 25U) == 0U || p1Idx == pass1Fns.size()) {
                    *verboseOs << "[z3] pass 1/2 [" << p1Idx << "/" << pass1Fns.size() << "] "
                               << fn.name << " (" << std::fixed << std::setprecision(1) << fnMs
                               << " ms)\n"
                               << std::flush;
                }
            }
        }
        if (verboseOs) {
            *verboseOs << "[z3] pass 1/2 complete (" << std::fixed << std::setprecision(1)
                       << wallMsSince(p1Start) << " ms)\n"
                       << std::flush;
        }
        // Zero out call-site narrowing for entry points, tests, recursive functions, and
        // address-taken functions so they MUST verify for ALL valid inputs!
        if (program.mainFn < nFns) collectedFacts[program.mainFn].callCount = 0;
        for (const auto &t : program.tests) {
            if (t.fnId < nFns) collectedFacts[t.fnId].callCount = 0;
        }
        for (hir::FnId af : addrTaken) {
            if (af < nFns) collectedFacts[af].callCount = 0;
        }
        for (size_t i = 0; i < nFns; ++i) {
            if (isRecursiveFn[i] || szsmFallbackFn[i]) collectedFacts[i].callCount = 0;
        }
        vcEngine.setSilent(false);
    }

    // Pass 2 (authoritative formal verification pass, bottom-up):
    // Verify every reachable user function and synthesize exact interprocedural contracts.
    std::vector<CallSiteFacts> ignoredFacts(nFns);
    const size_t initialErrors = diags_.errorCount();
    if (verboseOs) {
        *verboseOs << "[z3] pass 2/2: verifying " << totalUserFns << " function(s)...\n"
                   << std::flush;
    }
    size_t p2Idx = 0;
    for (hir::FnId fid : bottomUpOrder) {
        auto &fn = program.functions[fid];
        if (!fn.hasBody || fn.isExtern || isKitFn[fid]) continue;
        ++p2Idx;
        if (szsmFallbackFn[fid]) {
            if (verboseOs) {
                *verboseOs << "[z3] [" << p2Idx << "/" << totalUserFns << "] " << fn.name
                           << " -> FALLBACK (SZSM)\n"
                           << std::flush;
            }
            continue;
        }
        if (fn.hints.trustedHint) {
            if (verboseOs) {
                *verboseOs << "[z3] [" << p2Idx << "/" << totalUserFns << "] " << fn.name
                           << " -> SKIPPED (@trusted)\n"
                           << std::flush;
            }
        }
        vcEngine.resetFnVcCounter();
        const uint64_t vcsBefore = program.z3Report.totalVcs;
        const uint64_t cachedBefore = program.z3Report.cachedVcs;
        const uint64_t disprovedBefore = program.z3Report.disprovedVcs;
        const uint64_t unknownBefore = program.z3Report.unknownVcs;
        const auto fnT0 = std::chrono::steady_clock::now();

        FnVerifier fv(program, fn, vcEngine, contracts, collectedFacts, ignoredFacts,
                      program.fnMemorySummaries[fid], contracts[fid], diags_,
                      /*collectCallSites=*/false, parMode);
        fv.run();
        program.fnMemorySummaries[fid].isAddressTaken = (addrTaken.count(fid) != 0);

        const uint64_t fnVcs = program.z3Report.totalVcs - vcsBefore;
        const uint64_t fnCached = program.z3Report.cachedVcs - cachedBefore;
        const uint64_t fnDisproved = program.z3Report.disprovedVcs - disprovedBefore;
        const uint64_t fnUnknown = program.z3Report.unknownVcs - unknownBefore;

        // Standard mode (`!deepMode && autoFallbackOnUnknown`): if a function hits solver
        // timeout/unknown WITHOUT any disproved bug, automatically route that function to SZSM
        // with warning W4001 instead of aborting the entire build with E4018.
        const bool autoFallbackTriggered =
            (!boundedOpts.deepMode && boundedOpts.autoFallbackOnUnknown && fnDisproved == 0 &&
             fnUnknown > 0);
        if (autoFallbackTriggered) {
            szsmFallbackFn[fid] = true;
            program.z3Report.szsmFallbackFnIds.push_back(fid);
            program.z3Report.szsmFallbackFunctions.push_back(
                fn.name + " (Z3 solver unknown/timeout -> SZSM fallback)");
            const Span warnSpan =
                vcEngine.firstUnknownSpan().isValid() ? vcEngine.firstUnknownSpan() : fn.span;
            std::string detail = vcEngine.firstUnknownDesc().empty()
                                     ? "solver resource limit exceeded"
                                     : vcEngine.firstUnknownDesc();
            diags_.warning(
                "W4001",
                "Z3 could not decide '" + fn.name + "' within standard budget (" + detail +
                    "); automatically falling back to SZSM static analysis for this function",
                warnSpan, {},
                {"Z3 is contract-guided: add explicit preconditions (@requires, @nonnull, @bounds, "
                 "@disjoint) or loop '@invariant(...)' / '@decreases(...)' hints to prove it",
                 "rerun with '--z3-deep' for higher solver budget and strict E4018 enforcement, "
                 "or '--z3-only=" + fn.name + "' to verify this function in isolation"});
        }

        if (verboseOs && !fn.hints.trustedHint) {
            const double fnMs = wallMsSince(fnT0);
            const char *verdictStr =
                (fnDisproved > 0)
                    ? "FAILED"
                    : (autoFallbackTriggered ? "FALLBACK (SZSM)"
                                             : (fnUnknown > 0 ? "FAILED" : "VERIFIED"));
            *verboseOs << "[z3] [" << p2Idx << "/" << totalUserFns << "] " << fn.name << " -> "
                       << verdictStr << " (" << fnVcs << " VCs";
            if (fnCached > 0) *verboseOs << ", " << fnCached << " cached";
            if (fnDisproved > 0) *verboseOs << ", " << fnDisproved << " disproved";
            if (fnUnknown > 0) *verboseOs << ", " << fnUnknown << " unknown";
            *verboseOs << ", " << std::fixed << std::setprecision(1) << fnMs << " ms)\n"
                       << std::flush;
        }
    }

    if (verboseOs) {
        const auto &rep = program.z3Report;
        *verboseOs << "[z3] summary: " << rep.provedVcs << "/" << rep.totalVcs << " VCs proved ("
                   << rep.cachedVcs << " cached, " << rep.disprovedVcs << " disproved, "
                   << rep.unknownVcs << " unknown) | wall=" << std::fixed << std::setprecision(1)
                   << wallMsSince(verifyWallStart) << " ms (solver=" << rep.totalSolveMs
                   << " ms)\n"
                   << std::flush;
    }

    // Keep `tlsSession` warm across verifications (`~Z3Session` cleanly closes it on thread exit).
    return diags_.errorCount() == initialErrors;
}

void dumpZ3MemoryReport(const hir::Program &program, std::ostream &os) {
    const auto &rep = program.z3Report;
    os << "Stag Formal Z3 Memory Verification Certificate\n";
    os << "==============================================\n";
    os << "Solver:       " << rep.z3Executable;
    if (!rep.z3Version.empty()) os << " (Z3 " << rep.z3Version << ")";
    os << "\n";
    const bool hasHardUnknown = (rep.unknownVcs > 0 && rep.szsmFallbackFnIds.empty());
    os << "Status:       "
       << ((rep.disprovedVcs > 0 || hasHardUnknown)
               ? "FAILED"
               : (!rep.szsmFallbackFnIds.empty() ? "VERIFIED (with SZSM fallback)" : "VERIFIED"))
       << "\n";
    os << "Obligations:  " << rep.totalVcs << " total, " << rep.provedVcs << " proved ("
       << rep.cachedVcs << " cached, " << rep.splitVcs << " split), " << rep.disprovedVcs
       << " disproved, " << rep.unknownVcs << " unknown\n";
    if (rep.trustedBoundaries > 0) {
        os << "Trusted:      " << rep.trustedBoundaries
           << " audited `@trusted` boundary(ies) excluded from Z3 VC generation\n";
        for (const auto &loc : rep.trustedLocations) {
            os << "  @trusted: " << loc << "\n";
        }
    }
    if (!rep.szsmFallbackFunctions.empty()) {
        os << "SZSM Fallback: " << rep.szsmFallbackFunctions.size()
           << " function(s) verified via SZSM\n";
        for (const auto &fb : rep.szsmFallbackFunctions) {
            os << "  fallback: " << fb << "\n";
        }
    }
    os << "Solver time:  " << std::fixed << std::setprecision(2) << rep.totalSolveMs << " ms\n\n";

    for (const auto &fn : program.functions) {
        if (fn.isExtern || !fn.hasBody) continue;
        uint64_t fnTotal = 0;
        uint64_t fnProved = 0;
        uint64_t fnFailed = 0;
        for (const auto &ob : rep.obligations) {
            if (ob.fnName != fn.name) continue;
            ++fnTotal;
            if (ob.verdict == hir::Z3ObligationVerdict::Proved ||
                ob.verdict == hir::Z3ObligationVerdict::CachedProved) {
                ++fnProved;
            } else {
                ++fnFailed;
            }
        }
        if (fnTotal == 0 && fn.id != program.mainFn) continue;
        os << "func " << fn.name << " (" << fnProved << "/" << fnTotal << " VCs proved";
        if (fnFailed > 0) os << ", " << fnFailed << " FAILED";
        os << ")\n";
        for (const auto &decl : fn.locals) {
            if (!program.needsDrop(decl.type)) continue;
            const char *elision = "dynamic";
            if (decl.dropElision == hir::DropElision::AlwaysLive) elision = "always-live";
            else if (decl.dropElision == hir::DropElision::AlwaysMoved) elision = "always-moved";
            os << "  drop " << decl.name << ": " << elision << " (Z3-proved)\n";
        }
        for (const auto &lr : rep.loops) {
            if (lr.fnName != fn.name) continue;
            os << "  loop #" << lr.loopId << ": termination="
               << (lr.terminationProved ? ("PROVED (R=" + lr.rankingDesc + ")") : "UNPROVED");
            if (lr.dataRaceChecked) {
                os << ", data-race=" << (lr.dataRaceFree ? "FREE (Z3-proved)" : "RACE-DETECTED");
            }
            os << "\n";
        }
    }
    if (rep.disprovedVcs > 0 || rep.unknownVcs > 0) {
        os << "\nFailed Obligations:\n";
        for (const auto &ob : rep.obligations) {
            if (ob.verdict == hir::Z3ObligationVerdict::Disproved ||
                ob.verdict == hir::Z3ObligationVerdict::Unknown) {
                os << "  [" << obligationKindLabel(ob.kind) << "] " << ob.fnName << ": "
                   << ob.description << "\n";
                if (!ob.counterexample.empty()) {
                    os << "    counterexample: " << ob.counterexample << "\n";
                }
            }
        }
    }
}

void dumpZ3SmtReport(const hir::Program &program, std::ostream &os) {
    const auto &rep = program.z3Report;
    os << "; Stag Formal Z3 SMT-LIB2 Verification Transcript\n";
    os << "; Solver: " << rep.z3Executable;
    if (!rep.z3Version.empty()) os << " (Z3 " << rep.z3Version << ")";
    os << "\n";
    os << "; Total VCs: " << rep.totalVcs << " (proved=" << rep.provedVcs
       << ", cached=" << rep.cachedVcs << ", split=" << rep.splitVcs
       << ", disproved=" << rep.disprovedVcs << ", unknown=" << rep.unknownVcs << ")\n\n";

    for (size_t i = 0; i < rep.obligations.size(); ++i) {
        const auto &ob = rep.obligations[i];
        const char *verdictStr = "PROVED";
        switch (ob.verdict) {
        case hir::Z3ObligationVerdict::Proved:
            verdictStr = "PROVED";
            break;
        case hir::Z3ObligationVerdict::CachedProved:
            verdictStr = "CACHED_PROVED";
            break;
        case hir::Z3ObligationVerdict::Disproved:
            verdictStr = "DISPROVED";
            break;
        case hir::Z3ObligationVerdict::Unknown:
            verdictStr = "UNKNOWN";
            break;
        }
        os << "; ==========================================================================\n";
        os << "; VC #" << (i + 1) << " [" << obligationKindLabel(ob.kind) << "] in func "
           << ob.fnName << " -> " << verdictStr << " (" << std::fixed << std::setprecision(2)
           << ob.solveMs << " ms)\n";
        os << "; Obligation: " << ob.description << "\n";
        if (!ob.counterexample.empty()) {
            os << "; Counterexample: " << ob.counterexample << "\n";
        }
        os << "; ==========================================================================\n";
        if (!ob.smtScript.empty()) {
            os << ob.smtScript;
            if (ob.smtScript.back() != '\n') os << "\n";
        }
        os << "(check-sat)\n\n";
    }
}

} // namespace stag
