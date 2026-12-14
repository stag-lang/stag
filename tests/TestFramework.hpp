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

#include <atomic>
#include <chrono>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace stag::test {

struct TestCase {
    std::string name;
    std::function<void(bool &failed)> fn;
};

inline std::vector<TestCase> &registry() {
    static std::vector<TestCase> cases;
    return cases;
}

struct Registrar {
    Registrar(const char *name, std::function<void(bool &)> fn) {
        registry().push_back(TestCase{name, std::move(fn)});
    }
};

inline int runAllTests(unsigned defaultJobs = 1) {
    const bool showTimings = (std::getenv("STAG_TEST_TIMINGS") != nullptr);
    const char *filterEnv = std::getenv("STAG_TEST_FILTER");
    const std::string filter = filterEnv ? filterEnv : "";

    unsigned jobs = defaultJobs;
    if (const char *jobsEnv = std::getenv("STAG_TEST_JOBS"); jobsEnv && *jobsEnv) {
        const long parsed = std::strtol(jobsEnv, nullptr, 10);
        if (parsed >= 1 && parsed <= 64) {
            jobs = static_cast<unsigned>(parsed);
        }
    }

    std::vector<const TestCase *> selected;
    selected.reserve(registry().size());
    for (const auto &tc : registry()) {
        if (!filter.empty() && tc.name.find(filter) == std::string::npos) {
            continue;
        }
        selected.push_back(&tc);
    }

    std::atomic<int> passed{0};
    std::atomic<int> failed{0};

    if (jobs <= 1 || selected.size() <= 1) {
        for (const TestCase *tc : selected) {
            const auto t0 = std::chrono::steady_clock::now();
            bool tcFailed = false;
            tc->fn(tcFailed);
            const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                                std::chrono::steady_clock::now() - t0)
                                .count();
            if (tcFailed) {
                ++failed;
                std::cerr << "[FAIL] " << tc->name << " (" << ms << " ms)\n";
            } else {
                ++passed;
                if (showTimings) {
                    std::cout << "[PASS] " << tc->name << " (" << ms << " ms)\n" << std::flush;
                }
            }
        }
    } else {
        const unsigned workerCount =
            std::min<unsigned>(jobs, static_cast<unsigned>(selected.size()));
        std::atomic<size_t> nextIdx{0};
        std::mutex ioMutex;
        auto worker = [&]() {
            while (true) {
                const size_t idx = nextIdx.fetch_add(1, std::memory_order_relaxed);
                if (idx >= selected.size()) {
                    break;
                }
                const TestCase *tc = selected[idx];
                const auto t0 = std::chrono::steady_clock::now();
                bool tcFailed = false;
                tc->fn(tcFailed);
                const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                                    std::chrono::steady_clock::now() - t0)
                                    .count();
                if (tcFailed) {
                    failed.fetch_add(1, std::memory_order_relaxed);
                    std::lock_guard<std::mutex> lock(ioMutex);
                    std::cerr << "[FAIL] " << tc->name << " (" << ms << " ms)\n" << std::flush;
                } else {
                    passed.fetch_add(1, std::memory_order_relaxed);
                    if (showTimings) {
                        std::lock_guard<std::mutex> lock(ioMutex);
                        std::cout << "[PASS] " << tc->name << " (" << ms << " ms)\n" << std::flush;
                    }
                }
            }
        };
        std::vector<std::thread> threads;
        threads.reserve(workerCount);
        for (unsigned i = 0; i < workerCount; ++i) {
            threads.emplace_back(worker);
        }
        for (auto &th : threads) {
            th.join();
        }
    }

    const int p = passed.load();
    const int f = failed.load();
    std::cout << "Summary: " << p << " passed, " << f << " failed (total " << (p + f) << ")\n";
    return f == 0 ? 0 : 1;
}

} // namespace stag::test

#define STAG_CONCAT_INNER(a, b) a##b
#define STAG_CONCAT(a, b) STAG_CONCAT_INNER(a, b)

#define STAG_TEST(test_name)                                                                        \
    static void STAG_CONCAT(stag_test_fn_, test_name)(bool &stag_test_failed_);                       \
    static ::stag::test::Registrar STAG_CONCAT(stag_test_reg_, test_name)(                            \
        #test_name, STAG_CONCAT(stag_test_fn_, test_name));                                          \
    static void STAG_CONCAT(stag_test_fn_, test_name)(bool &stag_test_failed_)

#define STAG_CHECK(cond)                                                                            \
    do {                                                                                           \
        if (!(cond)) {                                                                             \
            stag_test_failed_ = true;                                                               \
            std::cerr << "  Check failed at " << __FILE__ << ":" << __LINE__ << ": " << #cond      \
                      << "\n";                                                                     \
        }                                                                                          \
    } while (0)

#define STAG_CHECK_MSG(cond, msg)                                                                   \
    do {                                                                                           \
        if (!(cond)) {                                                                             \
            stag_test_failed_ = true;                                                               \
            std::cerr << "  Check failed at " << __FILE__ << ":" << __LINE__ << ": " << #cond      \
                      << " (" << (msg) << ")\n";                                                   \
        }                                                                                          \
    } while (0)

#define STAG_REQUIRE(cond)                                                                          \
    do {                                                                                           \
        if (!(cond)) {                                                                             \
            stag_test_failed_ = true;                                                               \
            std::cerr << "  Require failed at " << __FILE__ << ":" << __LINE__ << ": " << #cond    \
                      << "\n";                                                                     \
            return;                                                                                \
        }                                                                                          \
    } while (0)

#define STAG_CHECK_EQ(actual, expected)                                                             \
    do {                                                                                           \
        const auto &a_val_ = (actual);                                                             \
        const auto &e_val_ = (expected);                                                           \
        if (!(a_val_ == e_val_)) {                                                                 \
            stag_test_failed_ = true;                                                               \
            std::cerr << "  CheckEq failed at " << __FILE__ << ":" << __LINE__ << ": " << #actual  \
                      << " != " << #expected << "\n";                                              \
        }                                                                                          \
    } while (0)
