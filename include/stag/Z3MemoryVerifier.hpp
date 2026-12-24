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

#include "stag/Diagnostics.hpp"
#include "stag/Hir.hpp"
#include "stag/SourceManager.hpp"

#include <cstdint>
#include <optional>
#include <ostream>
#include <string>
#include <vector>

namespace stag {

struct Z3VerifyOptions {
    std::string z3Path;               // Optional explicit path to z3 executable (auto-discovered if empty)
    uint32_t vcTimeoutMs = 2000U;     // Per-VC soft solver timeout in milliseconds (bounded 50..60000)
    uint32_t vcRlimit = 500000U;      // Deterministic Z3 resource limit per VC (prevents hangs)
    uint32_t totalBudgetMs = 0U;      // Optional total wall-clock budget in ms (0 = unlimited)
    bool recordSmtTranscript = false; // Capture per-VC SMT-LIB2 scripts for `--emit=smt`
    bool strictMode = true;           // Treat `unknown` obligations after splitting as hard E4018 errors
    bool checkAllOverflow = false;    // Prove signed arithmetic overflow-free across all expressions
    bool proveTermination = false;    // Require Z3 ranking-function termination proof for all loops
    bool deepMode = false;            // `--z3-deep`: deeper splitting, k-induction, tactic portfolio, higher budget
    bool fallbackSzsm = false;        // `--z3-fallback-szsm`: per-function fallback to SZSM for unverifiable constructs
    bool autoFallbackOnUnknown = true; // Standard mode: auto-fallback to SZSM on solver timeout/unknown with W4001
    std::vector<std::string> onlyFilters; // `--z3-only=<pattern>`: verify only matching functions under Z3
    bool verbose = false;             // `-v` / `--verbose`: live per-function Z3 progress & timings
    std::ostream *verboseStream = nullptr; // Optional stream for verbose progress (defaults to std::cerr)
};

// Locate an installed Z3 solver executable using explicit path, STAG_Z3_PATH, PATH,
// and standard Windows/Linux/macOS installation directories.
[[nodiscard]] std::optional<std::string> findZ3Executable(const std::string &explicitPath = "");

// Formal SMT-backed memory safety verifier using Z3 (SMT-LIB2 over persistent IPC).
// Replaces the heuristic SZSM escape/borrow/drop-elision passes when `--verify-memory=z3`
// is enabled (strictly mutually exclusive with `--unsafe`).
//
// Formally decomposes every reachable function into minimal, Cone-of-Influence-sliced
// verification conditions (VCs) across six memory safety domains:
//   - Region & lexical zone lifetime / escape safety (E4012)
//   - Non-null & live-pointer dereference safety (E4013)
//   - Spatial bounds safety for arrays, slices, str, ptr_offset, raw memops, and zones (E4014)
//   - Exclusive mutability, non-overlapping borrows, and mem_copy separation (E4015)
//   - Path-sensitive ownership, move semantics, drop-flag elision, and double-drop safety (E4016)
//   - Address-arithmetic safety (index division-by-zero & 64-bit bounds overflow) (E4017)
//   - Strict undecidable-obligation rejection after disjunctive splitting (E4018)
class Z3MemoryVerifier {
public:
    explicit Z3MemoryVerifier(DiagnosticEngine &diags) noexcept : diags_(diags) {}

    // Execute formal Z3 memory verification and populate `program.fnMemorySummaries`
    // and `program.z3Report`. Returns true iff Z3 initialized and zero errors were emitted.
    bool verify(hir::Program &program, const SourceManager *sources,
                hir::ParMode parMode = hir::ParMode::Off,
                const Z3VerifyOptions &options = {});

private:
    DiagnosticEngine &diags_;
};

// Format formal Z3 memory verification certificate (`stagc --verify-memory=z3 --emit=mem`).
void dumpZ3MemoryReport(const hir::Program &program, std::ostream &os);

// Format complete SMT-LIB2 verification conditions and solver verdicts (`stagc --verify-memory=z3 --emit=smt`).
void dumpZ3SmtReport(const hir::Program &program, std::ostream &os);

} // namespace stag
