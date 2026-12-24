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

#include "stag/ConstValue.hpp"
#include "stag/Diagnostics.hpp"
#include "stag/Hir.hpp"

#include <cstdint>
#include <functional>
#include <optional>

namespace stag {

struct ConstEvalLimits {
    uint64_t maxSteps = 200000ULL;
    uint32_t maxCallDepth = 64U;
    uint64_t maxCells = 1048576ULL;
    uint32_t maxTrackedLoopStates = 4096U;
    uint32_t maxMemoEntries = 8192U;
};

class ConstEvaluator {
public:
    static constexpr uint64_t kMaxSteps = 200000ULL;
    static constexpr uint32_t kMaxCallDepth = 64U;
    static constexpr uint64_t kMaxCells = 1048576ULL;

    using EnsureFnBodyFn = std::function<bool(hir::FnId)>;

    ConstEvaluator(const hir::Program &program, DiagnosticEngine &diags,
                   EnsureFnBodyFn ensureFnBody = {},
                   ConstEvalLimits limits = {}) noexcept
        : program_(program), diags_(diags), ensureFnBody_(std::move(ensureFnBody)),
          limits_(limits) {}

    [[nodiscard]] std::optional<ConstValue> evaluateExpr(const hir::Expr &expr, Span rootSpan);

private:
    const hir::Program &program_;
    DiagnosticEngine &diags_;
    EnsureFnBodyFn ensureFnBody_;
    ConstEvalLimits limits_;
};

// Opportunistic compile-time constant folding over HIR function bodies.
// Uses strict step/cell budgets, cycle detection, and silent fallback so compile speed stays
// linear and non-terminating/overflowing runtime branches remain untouched. Skips @critical scopes.
void foldProgramConstants(hir::Program &program);

} // namespace stag
