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

#include <optional>
#include <string>
#include <string_view>

namespace stag {

// Returns the embedded C11 source of Stag's cross-platform persistent thread pool & online autotuner.
[[nodiscard]] std::string_view getEmbeddedParRuntimeSource() noexcept;

// Compiles (with persistent on-disk cache per target triple) the embedded parallel runtime object
// file and returns its path for automatic linking whenever a module uses `__stag_par_for`.
[[nodiscard]] std::optional<std::string>
ensureParRuntimeObject(const std::string &targetTriple, DiagnosticEngine &diags);

} // namespace stag
