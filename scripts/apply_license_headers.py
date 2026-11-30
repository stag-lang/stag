#!/usr/bin/env python3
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

"""Apply or verify Apache-2.0 SPDX license headers across Stag source files.

Usage:
    python scripts/apply_license_headers.py              # apply to current repo
    python scripts/apply_license_headers.py --check      # verify headers (CI)
    python scripts/apply_license_headers.py dir1 dir2    # apply to explicit dirs
"""

from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path

SPDX_MARKER = "SPDX-License-Identifier: Apache-2.0"

HEADER_LINES = [
    "SPDX-License-Identifier: Apache-2.0",
    "Copyright (c) 2026 Stag Language Contributors",
    "",
    'Licensed under the Apache License, Version 2.0 (the "License");',
    "you may not use this file except in compliance with the License.",
    "You may obtain a copy of the License at",
    "",
    "    http://www.apache.org/licenses/LICENSE-2.0",
    "",
    "Unless required by applicable law or agreed to in writing, software",
    'distributed under the License is distributed on an "AS IS" BASIS,',
    "WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
    "See the License for the specific language governing permissions and",
    "limitations under the License.",
]

EXCLUDED_DIRS = {
    ".git",
    "build",
    "dist",
    "out",
    "release",
    "third_party",
    "corpus",
    "crashes",
    "local",
    "profiles",
    "fuzzer_regressions",
    "node_modules",
    "snapshots",
}

COMMENT_PREFIX_BY_EXT = {
    ".c": "//",
    ".h": "//",
    ".cpp": "//",
    ".hpp": "//",
    ".cc": "//",
    ".hh": "//",
    ".stag": "//",
    ".js": "//",
    ".ts": "//",
    ".py": "#",
    ".sh": "#",
    ".ps1": "#",
    ".cmake": "#",
    ".yml": "#",
    ".yaml": "#",
    ".bat": "::",
}

COMMENT_PREFIX_BY_NAME = {
    "CMakeLists.txt": "#",
}


def get_comment_prefix(path: Path) -> str | None:
    if path.name in COMMENT_PREFIX_BY_NAME:
        return COMMENT_PREFIX_BY_NAME[path.name]
    return COMMENT_PREFIX_BY_EXT.get(path.suffix.lower())


def format_header(prefix: str, newline: str) -> str:
    rendered = []
    for line in HEADER_LINES:
        if line:
            rendered.append(f"{prefix} {line}")
        else:
            rendered.append(prefix)
    return newline.join(rendered) + newline + newline


def has_license_header(text: str) -> bool:
    head = "\n".join(text.splitlines()[:12])
    return SPDX_MARKER in head


def apply_header_to_text(text: str, prefix: str) -> str:
    newline = "\r\n" if "\r\n" in text else "\n"
    bom = ""
    if text.startswith("\ufeff"):
        bom = "\ufeff"
        text = text[1:]

    header = format_header(prefix, newline)
    lines = text.splitlines(keepends=True)

    # Preserve leading shebang (`#!/...`) or Windows batch `@echo off`.
    if lines and (
        lines[0].startswith("#!")
        or (prefix == "::" and lines[0].strip().lower() == "@echo off")
    ):
        first_line = lines[0]
        rest = "".join(lines[1:])
        return bom + first_line + header + rest.lstrip("\r\n")

    return bom + header + text.lstrip("\r\n")


def iter_target_files(roots: list[Path]) -> list[Path]:
    result: list[Path] = []
    for root in roots:
        if root.is_file():
            if get_comment_prefix(root) is not None:
                result.append(root)
            continue
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = sorted(
                d for d in dirnames if d not in EXCLUDED_DIRS and not d.startswith("build_")
            )
            for fname in sorted(filenames):
                fp = Path(dirpath) / fname
                if get_comment_prefix(fp) is not None:
                    result.append(fp)
    return result


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Apply or verify Apache-2.0 SPDX license headers."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check that all target files contain the SPDX header without modifying files.",
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help="Directories or files to process (defaults to repository root).",
    )
    args = parser.parse_args()

    if args.paths:
        roots = [Path(p).resolve() for p in args.paths]
    else:
        roots = [Path(__file__).resolve().parent.parent]

    files = iter_target_files(roots)
    missing: list[Path] = []
    updated = 0

    for fp in files:
        prefix = get_comment_prefix(fp)
        if prefix is None:
            continue
        raw = fp.read_text(encoding="utf-8")
        if has_license_header(raw):
            continue
        if args.check:
            missing.append(fp)
        else:
            fp.write_text(apply_header_to_text(raw, prefix), encoding="utf-8", newline="")
            updated += 1

    if args.check:
        if missing:
            print(f"Missing Apache-2.0 license header in {len(missing)} file(s):", file=sys.stderr)
            for fp in missing:
                print(f"  {fp}", file=sys.stderr)
            return 1
        print(f"Verified Apache-2.0 license headers across {len(files)} file(s).")
        return 0

    print(f"Updated {updated} file(s) (scanned {len(files)} file(s)).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
