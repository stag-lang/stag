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

#include <functional>
#include <iostream>
#include <sstream>
#include <string>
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

inline int runAllTests() {
    int passed = 0;
    int failed = 0;
    for (const auto &tc : registry()) {
        bool tcFailed = false;
        tc.fn(tcFailed);
        if (tcFailed) {
            ++failed;
            std::cerr << "[FAIL] " << tc.name << "\n";
        } else {
            ++passed;
        }
    }
    std::cout << "Summary: " << passed << " passed, " << failed << " failed (total "
              << (passed + failed) << ")\n";
    return failed == 0 ? 0 : 1;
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
