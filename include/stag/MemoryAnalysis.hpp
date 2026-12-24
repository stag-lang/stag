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
#include "stag/Z3MemoryVerifier.hpp"

#include <ostream>
#include <string>

namespace stag {

enum class MemoryVerifyMode : uint8_t {
    Standard = 0, // Built-in SZSM static memory and separation analyzer
    Z3,           // Formal SMT-backed Z3 memory verifier (--verify-memory=z3)
};

struct MemoryAnalysisOptions {
    MemoryVerifyMode mode = MemoryVerifyMode::Standard;
    Z3VerifyOptions z3;
};

// Stag Sealed Zone & Separation Memory Model (SZSM) + Automatic Parallelizer (v0.1.0).
//
// Runs formal interprocedural static analyses over HIR:
//   1. Interprocedural fixed-point memory effect, capture, and return-provenance inference.
//   2. Lexical Region (zone) & Stack-Escape Prover (E4001) — zero lifetime annotations.
//   3. Three-Valued Place Separation & Non-Lexical Live-Borrow Prover (E4004) with symbolic
//      disjoint slice proofs (e.g. arr[0..mid] ⊥ arr[mid..n]).
//   4. Static Drop-Flag Elision (AlwaysLive / AlwaysMoved / Dynamic).
//   5. Bernstein Loop-Carried Independence, Strict Integer-Monoid Reduction Prover,
//      Static Cost Model & Empirical Host Calibration (Phase 15 Auto-Parallelizer).
class MemoryAnalyzer {
public:
    explicit MemoryAnalyzer(DiagnosticEngine &diags) noexcept : diags_(diags) {}

    void analyze(hir::Program &program, hir::ParMode parMode = hir::ParMode::Off,
                 const MemoryAnalysisOptions &options = {},
                 const SourceManager *sources = nullptr);

private:
    DiagnosticEngine &diags_;
};

// Format human-readable formal memory & parallelism proof certificates (`stagc --emit=mem`).
void dumpMemoryReport(const hir::Program &program, std::ostream &os);

// Format detailed automatic parallelization decisions, cost estimates, and proofs (`stagc --emit=par`).
void dumpParallelReport(const hir::Program &program, std::ostream &os);

} // namespace stag
