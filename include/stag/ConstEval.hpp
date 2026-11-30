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

class ConstEvaluator {
public:
    static constexpr uint64_t kMaxSteps = 200000ULL;
    static constexpr uint32_t kMaxCallDepth = 64U;

    using EnsureFnBodyFn = std::function<bool(hir::FnId)>;

    ConstEvaluator(const hir::Program &program, DiagnosticEngine &diags,
                   EnsureFnBodyFn ensureFnBody = {}) noexcept
        : program_(program), diags_(diags), ensureFnBody_(std::move(ensureFnBody)) {}

    [[nodiscard]] std::optional<ConstValue> evaluateExpr(const hir::Expr &expr, Span rootSpan);

private:
    const hir::Program &program_;
    DiagnosticEngine &diags_;
    EnsureFnBodyFn ensureFnBody_;
};

} // namespace stag
