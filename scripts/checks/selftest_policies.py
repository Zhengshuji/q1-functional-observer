"""Negative controls for the two architecture checks.

A check that has never failed is not evidence.  This script builds a throwaway tree containing one
violation of each rule, asserts that the corresponding checker reports it, and then asserts that the
real repository is clean.  If a rule is ever weakened by accident, this fails.

    python scripts/checks/selftest_policies.py
"""

from __future__ import annotations

import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve()
ROOT = HERE.parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "checks" / "lean"))
sys.path.insert(0, str(ROOT / "scripts" / "checks" / "repository"))
from check_import_graph import check as graph_check       # noqa: E402
from check_file_policy import check as policy_check       # noqa: E402


def write(root: pathlib.Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def main() -> int:
    failures: list[str] = []

    def expect(label: str, issues: list[str], needle: str) -> None:
        if not any(needle in i for i in issues):
            failures.append(f"{label}: expected a violation mentioning {needle!r}, got {issues}")

    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)

        # 1. Paper II imports Paper I outside Bridges/PaperI/
        write(root, "Q1Paper/PaperII/Reduction/X.lean", "import Q1Paper.PaperI.API\n")
        expect("bridge rule", graph_check(root), "outside Bridges/PaperI/")

        # 2. Paper V imports Paper I
        write(root, "Q1Paper/PaperV/Y.lean", "import Q1Paper.PaperI.API\n")
        expect("independence rule", graph_check(root), "Paper V imports")

        # 3. a formal module imports research code
        write(root, "Q1Paper/PaperV/MainTheorems.lean",
              "import Q1Paper.PaperV.Research.Charts.Z\n")
        expect("research isolation", graph_check(root), "only Research/All.lean may")

        # 4. a .lean file at the Q1Paper root
        write(root, "Q1Paper/Root.lean", "\n")
        expect("root rule", policy_check(root, ["Q1Paper/Root.lean"]), "Q1Paper root")

        # 5. a flat script outside the three groups
        write(root, "scripts/adhoc.py", "\n")
        expect("scripts rule", policy_check(root, ["scripts/adhoc.py"]), "scripts/ only holds")

        # 6. a verification module that fixes sys.path
        write(root, "verification/x.py", "import sys\nsys.path.insert(0, '.')\n")
        expect("packaging rule", policy_check(root, ["verification/x.py"]), "sys.path")

        # 7. a non-source file under paper/
        write(root, "paper/notes.md", "\n")
        expect("paper rule", policy_check(root, ["paper/notes.md"]), "paper/ holds")

    real_graph = graph_check(ROOT)
    real_policy = policy_check(ROOT)
    if real_graph:
        failures.append("the repository violates its own import graph: " + "; ".join(real_graph))
    if real_policy:
        failures.append("the repository violates its own file policy: " + "; ".join(real_policy))

    if failures:
        print(f"policy selftest: {len(failures)} failure(s)", file=sys.stderr)
        for f in failures:
            print("  " + f, file=sys.stderr)
        return 1
    print("policy selftest: six violations detected, repository clean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
