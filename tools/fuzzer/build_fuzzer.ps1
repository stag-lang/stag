# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Stag Language Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Build the Standalone Third-Party LLVM libFuzzer + llvm-cov Hunter for Stag
# Completely separate from the main compiler build and CTest suite.
param(
    [switch]$Clean
)

$ErrorActionPreference = "Stop"
$env:PATH = "C:\msys64\ucrt64\bin;" + $env:PATH

$fuzzerDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$buildDir = Join-Path $fuzzerDir "build"

if ($Clean -and (Test-Path $buildDir)) {
    Remove-Item -Recurse -Force $buildDir
}

Write-Host "[stag-fuzzer] Configuring standalone LLVM libFuzzer + llvm-cov build..."
cmake -S $fuzzerDir -B $buildDir -G Ninja `
    -DCMAKE_C_COMPILER=clang `
    -DCMAKE_CXX_COMPILER=clang++ `
    -DCMAKE_BUILD_TYPE=RelWithDebInfo
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "[stag-fuzzer] Building instrumented compiler library, libFuzzer worker, and multi-core hunter..."
cmake --build $buildDir -j
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host ""
Write-Host "[stag-fuzzer] Build succeeded!"
Write-Host "  Run example (1,000,000 runs across all CPU cores):"
Write-Host "    $buildDir\stag-fuzz-hunter.exe --runs=1000000 --threads=auto"
