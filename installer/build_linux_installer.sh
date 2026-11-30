#!/usr/bin/env bash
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

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
DEFAULT_VERSION="$(tr -d '[:space:]' < "${REPO_ROOT}/VERSION")"
VERSION="${1:-${DEFAULT_VERSION}}"
BUILD_DIR="${2:-build}"
OUT_DIR="${3:-dist}"
RAW_ARCH="${4:-$(uname -m)}"
case "${RAW_ARCH}" in
    x86_64|amd64|x64) ARCH="x64" ;;
    aarch64|arm64)    ARCH="arm64" ;;
    *)                ARCH="${RAW_ARCH}" ;;
esac

[[ "${BUILD_DIR}" = /* ]] || BUILD_DIR="${REPO_ROOT}/${BUILD_DIR}"
[[ "${OUT_DIR}" = /* ]] || OUT_DIR="${REPO_ROOT}/${OUT_DIR}"

STAGC_BIN="${BUILD_DIR}/stagc"
LSP_BIN="${BUILD_DIR}/stag-lsp"
if [[ ! -x "${STAGC_BIN}" || ! -x "${LSP_BIN}" ]]; then
    echo "Error: stagc and stag-lsp must be built first in ${BUILD_DIR}" >&2
    exit 1
fi

CXX_BIN="${CXX:-clang++}"
command -v "${CXX_BIN}" >/dev/null 2>&1 || CXX_BIN="g++"

echo "[1/4] Building packer and Linux GUI/CLI installer stub..."
PACK_BIN="${BUILD_DIR}/stag_pack"
STUB_BIN="${BUILD_DIR}/stag_linux_setup_stub"
"${CXX_BIN}" -std=c++20 -O2 -Wall -Wextra -fno-exceptions "${SCRIPT_DIR}/stag_pack.cpp" -o "${PACK_BIN}"
"${CXX_BIN}" -std=c++20 -O2 -Wall -Wextra -fno-exceptions "${SCRIPT_DIR}/linux_setup.cpp" -ldl -o "${STUB_BIN}"

echo "[2/4] Staging binaries and license..."
PAYLOAD_DIR="${BUILD_DIR}/installer_payload_linux"
rm -rf "${PAYLOAD_DIR}"
mkdir -p "${PAYLOAD_DIR}/bin"
cp "${STAGC_BIN}" "${PAYLOAD_DIR}/bin/stagc"
cp "${LSP_BIN}" "${PAYLOAD_DIR}/bin/stag-lsp"
chmod 0755 "${PAYLOAD_DIR}/bin/stagc" "${PAYLOAD_DIR}/bin/stag-lsp"
if [[ -f "${REPO_ROOT}/LICENSE" ]]; then
    cp "${REPO_ROOT}/LICENSE" "${PAYLOAD_DIR}/LICENSE"
fi

echo "[3/4] Packing self-contained Linux installer..."
mkdir -p "${OUT_DIR}"
OUT_BIN="${OUT_DIR}/stag-setup-${VERSION}-linux-${ARCH}"
"${PACK_BIN}" "${STUB_BIN}" "${VERSION}" "${PAYLOAD_DIR}" "${OUT_BIN}"
chmod 0755 "${OUT_BIN}"

echo "[4/4] Built: ${OUT_BIN}"
