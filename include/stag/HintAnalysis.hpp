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

#include <ostream>

namespace stag {

// Automatic optimization hint inference and manual hint validation pass.
// Runs after SZSM MemoryAnalysis & Auto-Parallelizer so it can leverage exact
// interprocedural purity, call-graph, trap-freedom, and loop-independence proofs.
//
// Emits:
//   W6001 - suspicious @inline on recursive or large function
//   W6002 - suspicious @hot / @cold contradicting call-graph or trap behavior
//   W6003 - suspicious @likely / @unlikely contradicting trap/error branch analysis
//   W6004 - @pure contradicting inferred memory/global side effects
//   W6005 - @vectorize on loop with loop-carried dependence or non-counted structure
//   W6006 - @unroll with invalid/excessive factor or on non-counted/large loop
//   W6007 - @parallel on loop that cannot be proved race-free (kept sequential for safety)
class HintAnalyzer {
public:
    explicit HintAnalyzer(DiagnosticEngine &diags) noexcept : diags_(diags) {}

    void analyze(hir::Program &program);

private:
    DiagnosticEngine &diags_;
};

void dumpHintReport(const hir::Program &program, std::ostream &os);

} // namespace stag
