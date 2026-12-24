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

param(
    [string]$Version = "",
    [string]$BuildDir = "build",
    [string]$OutDir = "dist",
    [string]$Arch = ""
)

$ErrorActionPreference = "Stop"

$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
if (-not $Version) {
    $Version = (Get-Content -Raw (Join-Path $RepoRoot "VERSION")).Trim()
}
if (-not $Arch) {
    $Arch = if ([Environment]::Is64BitOperatingSystem) {
        if ($env:PROCESSOR_ARCHITECTURE -eq "ARM64") { "arm64" } else { "x64" }
    } else { "x86" }
}
$BuildAbs = if ([System.IO.Path]::IsPathRooted($BuildDir)) { $BuildDir } else { Join-Path $RepoRoot $BuildDir }
$OutAbs = if ([System.IO.Path]::IsPathRooted($OutDir)) { $OutDir } else { Join-Path $RepoRoot $OutDir }
$PayloadDir = Join-Path $BuildAbs "installer_payload_win"

$StagcExe = Join-Path $BuildAbs "stagc.exe"
$LspExe = Join-Path $BuildAbs "stag-lsp.exe"
if (-not (Test-Path $StagcExe) -or -not (Test-Path $LspExe)) {
    throw "stagc.exe and stag-lsp.exe must be built first in $BuildAbs"
}

Write-Host "[1/4] Building packer and Windows GUI installer stub..."
$PackExe = Join-Path $BuildAbs "stag_pack.exe"
$StubExe = Join-Path $BuildAbs "stag_win_setup_stub.exe"

& clang++ -std=c++20 -O2 -Wall -Wextra -fno-exceptions `
    (Join-Path $PSScriptRoot "stag_pack.cpp") `
    -static-libstdc++ -static-libgcc "-Wl,-Bstatic" -lwinpthread "-Wl,-Bdynamic" `
    -o $PackExe
if ($LASTEXITCODE -ne 0) { throw "Failed to build stag_pack.exe" }

& clang++ -std=c++20 -O2 -Wall -Wextra -fno-exceptions -D_WIN32_WINNT=0x0601 -DWINVER=0x0601 -mwindows -municode `
    (Join-Path $PSScriptRoot "win_setup.cpp") `
    -static -lcomctl32 -lshell32 -lole32 -ladvapi32 -lgdi32 -luser32 `
    -o $StubExe
if ($LASTEXITCODE -ne 0) { throw "Failed to build Windows installer stub" }

Write-Host "[2/4] Staging binaries and runtime DLLs..."
if (Test-Path $PayloadDir) { Remove-Item -Recurse -Force $PayloadDir }
$BinDir = Join-Path $PayloadDir "bin"
New-Item -ItemType Directory -Force -Path $BinDir | Out-Null

Copy-Item -Force $StagcExe (Join-Path $BinDir "stagc.exe")
Copy-Item -Force $LspExe (Join-Path $BinDir "stag-lsp.exe")
if (Test-Path (Join-Path $RepoRoot "LICENSE")) {
    Copy-Item -Force (Join-Path $RepoRoot "LICENSE") (Join-Path $PayloadDir "LICENSE")
}

# Resolve transitive non-system DLLs from clang++'s toolchain bin directory.
$ClangDir = Split-Path -Parent (Get-Command clang++).Source
$Queue = [System.Collections.Generic.Queue[string]]::new()
$Seen = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::OrdinalIgnoreCase)
$Queue.Enqueue($StagcExe)
$Queue.Enqueue($LspExe)
while ($Queue.Count -gt 0) {
    $cur = $Queue.Dequeue()
    $out = & objdump -p $cur 2>$null | Select-String "DLL Name:"
    foreach ($line in $out) {
        $name = ($line.Line -split "DLL Name:")[1].Trim()
        if ($Seen.Add($name)) {
            $cand = Join-Path $ClangDir $name
            if (Test-Path $cand) {
                Copy-Item -Force $cand (Join-Path $BinDir $name)
                $Queue.Enqueue($cand)
            }
        }
    }
}

Write-Host "[3/4] Packing self-contained Windows installer..."
New-Item -ItemType Directory -Force -Path $OutAbs | Out-Null
$OutExe = Join-Path $OutAbs "stag-setup-$Version-windows-$Arch.exe"
& $PackExe $StubExe $Version $PayloadDir $OutExe
if ($LASTEXITCODE -ne 0) { throw "Packing failed" }

Write-Host "[4/4] Built: $OutExe"
