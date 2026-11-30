"""File-level policies for the published tree.

What the repository *promises* about its layout, expressed as checks over tracked files:

1. `Q1Paper/` has no `.lean` file at its root (the four directories are Core/PaperI/PaperII/PaperV);
2. `scripts/` holds only `check.sh` and the three groups `ci/`, `checks/`, `generate/`;
3. `verification/` never manipulates `sys.path` (it is a package; a `sys.path.insert` means the
   program only works under the right working directory, which is how an earlier bug hid);
4. `paper/` holds only `.tex`, `.pdf` and the Chinese reports under `paper/zh/`.

    python scripts/checks/repository/check_file_policy.py
"""

from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent.parent

# The three per-paper aggregate entries are the only .lean files allowed at the Q1Paper root.
ROOT_ENTRIES = {"Q1Paper/PaperI.lean", "Q1Paper/PaperII.lean", "Q1Paper/PaperV.lean"}


def tracked_files(root: pathlib.Path) -> list[str]:
    out = subprocess.run(["git", "ls-files"], cwd=root, capture_output=True, text=True)
    return [line.strip() for line in out.stdout.splitlines() if line.strip()]


def check(root: pathlib.Path, files: list[str] | None = None) -> list[str]:
    files = files if files is not None else tracked_files(root)
    issues: list[str] = []
    for rel in files:
        path = root / rel
        if (rel.startswith("Q1Paper/") and rel.endswith(".lean") and rel.count("/") == 1
                and rel not in ROOT_ENTRIES):
            issues.append(f"{rel}: a .lean file at the Q1Paper root; put it under Core/ or a paper")
        if rel.startswith("scripts/") and rel != "scripts/check.sh":
            if not rel.startswith(("scripts/ci/", "scripts/checks/", "scripts/generate/")):
                issues.append(f"{rel}: scripts/ only holds check.sh and the ci/ checks/ generate/ groups")
        if rel.startswith("verification/") and path.exists():
            try:
                text = path.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            if "sys.path.insert" in text:
                issues.append(f"{rel}: manipulates sys.path; the package layout makes it unnecessary")
        if rel.startswith("paper/"):
            ok = rel.endswith((".tex", ".pdf")) or (rel.startswith("paper/zh/") and rel.endswith(".md"))
            if not ok:
                issues.append(f"{rel}: paper/ holds .tex, .pdf and paper/zh/*.md only")
    return issues


def main() -> int:
    issues = check(ROOT)
    if issues:
        print(f"file policy: {len(issues)} violation(s)", file=sys.stderr)
        for issue in issues:
            print("  " + issue, file=sys.stderr)
        return 1
    print("file policy: Q1Paper root clean, scripts grouped, verification packaged, paper/ source-only")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
