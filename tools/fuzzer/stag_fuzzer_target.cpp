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

// Engine #1: Official LLVM libFuzzer Worker (`stag_fuzzer_libfuzzer.exe`)
// Entropic coverage-guided evolutionary mutation + trace-cmp + Stag AST mutator
// + shared strict multi-oracle verification (`stag_fuzz_oracle.hpp`).

#include "stag_fuzz_oracle.hpp"
#include "stag_fuzz_synth.hpp"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

extern "C" size_t LLVMFuzzerMutate(uint8_t *Data, size_t Size, size_t MaxSize);

extern "C" int LLVMFuzzerInitialize(int * /*argc*/, char *** /*argv*/) {
    stag::fuzz::initOracleFromEnv("LIBFUZZER");
    return 0;
}

extern "C" size_t LLVMFuzzerCustomMutator(uint8_t *Data, size_t Size, size_t MaxSize,
                                          unsigned int Seed) {
    if (MaxSize == 0) return 0;

    uint64_t rng = static_cast<uint64_t>(Seed) * 6364136223846793005ULL + 1442695040888963407ULL;
    auto nextRand = [&]() -> uint64_t {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        return rng;
    };

    // 1. Structured grammar synthesizer inputs (magic byte 0x01)
    if (Size > 0 && Data[0] == 0x01) {
        const uint64_t roll = nextRand() % 100;
        if (roll < 18 && MaxSize >= 64) {
            // Materialize synthesized program to raw text so all 3 engines can mutate its syntax!
            std::string prog = stag::fuzz::synthesizeStagProgram(Data, Size);
            const size_t n = std::min(prog.size(), MaxSize);
            std::memcpy(Data, prog.data(), n);
            return n;
        }
        if (Size > 1) {
            size_t tailSize = LLVMFuzzerMutate(Data + 1, Size - 1, MaxSize - 1);
            Data[0] = 0x01;
            return tailSize + 1;
        }
        Data[0] = 0x01;
        if (MaxSize > 1) {
            size_t n = std::min<size_t>(MaxSize - 1, 32);
            for (size_t i = 0; i < n; ++i) Data[1 + i] = static_cast<uint8_t>(nextRand() & 0xFF);
            return n + 1;
        }
        return 1;
    }

    // 2. Periodically birth a fresh autonomous synthesized seed (15%)
    if (Size == 0 || (nextRand() % 100) < 15) {
        size_t len = std::min<size_t>(MaxSize, 20 + static_cast<size_t>(nextRand() % 48));
        Data[0] = 0x01;
        for (size_t i = 1; i < len; ++i) Data[i] = static_cast<uint8_t>(nextRand() & 0xFF);
        return len;
    }

    // 3. Raw Stag source mutation: 55% libFuzzer standard, 45% Stag-aware structural edits
    if ((nextRand() % 100) < 55) {
        return LLVMFuzzerMutate(Data, Size, MaxSize);
    }

    std::string s(reinterpret_cast<const char *>(Data), Size);
    static constexpr const char *kSnippets[] = {
        "\nconst func ct_f(n: i64) -> i64:\n    if n <= 1: return 1\n    return n * ct_f(n - 1)\nconst CT_X: i64 = ct_f(5)\n",
        "\nextern record CS:\n    a: i32\n    b: f64\nextern \"C\" func ext_f(x: CS) -> CS\n",
        "\nextern union CU:\n    i: i64\n    f: f64\n",
        "\n    zone z:\n        a := z.alloc[i64](8)\n        a[0] = 1\n",
        "\n    @parallel\n    @vectorize\n    for i in 0..16:\n        x := i * 2\n",
        "\n    if @likely(true):\n        _ := sizeof(i64)\n",
        "\n    match 1:\n        case 1: 2\n        else: 0\n",
        "\n    defer _ := 0\n",
        "\n    record R[T]:\n        v: T\n",
        "\n    choice C[T]:\n        None\n        Some(T)\n",
        "\n    for i in 0..=10:\n        continue\n",
        "\n    @unroll(4)\n    for i in 0i32..8i32:\n        _ := i as i64\n",
    };

    const uint64_t op = nextRand() % 4;
    if (op == 0) {
        std::vector<size_t> nlPos{0};
        for (size_t i = 0; i < s.size(); ++i) {
            if (s[i] == '\n') nlPos.push_back(i);
        }
        const size_t insAt = nlPos[nextRand() % nlPos.size()];
        const char *snip = kSnippets[nextRand() % (sizeof(kSnippets) / sizeof(kSnippets[0]))];
        s.insert(insAt, snip);
    } else if (op == 1) {
        std::vector<std::string> lines;
        size_t start = 0;
        while (start < s.size()) {
            size_t nl = s.find('\n', start);
            if (nl == std::string::npos) {
                lines.push_back(s.substr(start));
                break;
            }
            lines.push_back(s.substr(start, nl - start + 1));
            start = nl + 1;
        }
        if (!lines.empty()) {
            const size_t idx = nextRand() % lines.size();
            if ((nextRand() & 1) == 0 && lines.size() > 1) {
                lines.erase(lines.begin() + static_cast<ptrdiff_t>(idx));
            } else {
                lines.insert(lines.begin() + static_cast<ptrdiff_t>(idx), lines[idx]);
            }
            s.clear();
            for (const auto &ln : lines) s += ln;
        }
    } else if (op == 2) {
        static constexpr std::pair<const char *, const char *> kSwaps[] = {
            {"i64", "i32"},     {"i32", "u8"},       {"u64", "f64"},
            {"..", "..="},      {"..=", ".."},       {"+=", "-="},
            {"*=", "^="},       {"@parallel", "@noparallel"},
            {"[]mut ", "[]"},   {"*mut ", "*"},      {"func ", "const func "},
            {"record ", "extern record "},
        };
        const auto &[from, to] = kSwaps[nextRand() % (sizeof(kSwaps) / sizeof(kSwaps[0]))];
        if (size_t p = s.find(from); p != std::string::npos) {
            s.replace(p, std::strlen(from), to);
        } else {
            return LLVMFuzzerMutate(Data, Size, MaxSize);
        }
    } else {
        size_t n = std::min(s.size(), MaxSize);
        std::memcpy(Data, s.data(), n);
        return LLVMFuzzerMutate(Data, n, MaxSize);
    }

    const size_t outLen = std::min(s.size(), MaxSize);
    std::memcpy(Data, s.data(), outLen);
    return outLen;
}

extern "C" size_t LLVMFuzzerCustomCrossOver(const uint8_t *Data1, size_t Size1,
                                            const uint8_t *Data2, size_t Size2, uint8_t *Out,
                                            size_t MaxOutSize, unsigned int Seed) {
    if (MaxOutSize == 0 || (Size1 == 0 && Size2 == 0)) return 0;

    if (Size1 > 1 && Size2 > 1 && Data1[0] == 0x01 && Data2[0] == 0x01) {
        const size_t cut1 = 1 + (Seed % (Size1 - 1));
        const size_t cut2 = 1 + ((Seed >> 8) % (Size2 - 1));
        const size_t take1 = std::min(cut1, MaxOutSize);
        std::memcpy(Out, Data1, take1);
        const size_t rem = MaxOutSize - take1;
        const size_t take2 = std::min(Size2 - cut2, rem);
        if (take2 > 0) std::memcpy(Out + take1, Data2 + cut2, take2);
        Out[0] = 0x01;
        return take1 + take2;
    }

    std::string_view s1(reinterpret_cast<const char *>(Data1), Size1);
    std::string_view s2(reinterpret_cast<const char *>(Data2), Size2);
    size_t pos1 = Size1 / 2;
    if (size_t nl = s1.find('\n', pos1); nl != std::string_view::npos) pos1 = nl + 1;
    size_t pos2 = Size2 / 2;
    if (size_t nl = s2.find('\n', pos2); nl != std::string_view::npos) pos2 = nl + 1;

    const size_t n1 = std::min(pos1, MaxOutSize);
    std::memcpy(Out, Data1, n1);
    const size_t rem = MaxOutSize - n1;
    const size_t n2 = std::min(Size2 - pos2, rem);
    if (n2 > 0) std::memcpy(Out + n1, Data2 + pos2, n2);
    return n1 + n2;
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    stag::fuzz::executeStrictCompilerOracle(data, size);
    return 0;
}
