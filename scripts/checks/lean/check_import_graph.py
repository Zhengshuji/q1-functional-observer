"""The import boundaries the directory layout is supposed to guarantee.

A directory tree only means something if the compiler is not free to ignore it.  These four rules
turn "Paper II reaches Paper I through the bridge" and "Paper V is independent" from a convention
into a check:

1. Paper II may import `Q1Paper.PaperI.*` only from `PaperII/Bridges/PaperI/`.
2. Paper V may not import Paper I, Paper II or Core at all.
3. Core may not import any paper (it is the basis, not a consumer).
4. Nothing outside `PaperV/Research/` may import `Q1Paper.PaperV.Research.*` — research code is
   compiled by `Research/All.lean`, never by a paper's formal chain.

    python scripts/checks/lean/check_import_graph.py
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent.parent
IMPORT_RE = re.compile(r"^import\s+(Q1Paper\S*)\s*$", re.M)

PAPERS = ("Q1Paper.PaperI.", "Q1Paper.PaperII.", "Q1Paper.PaperV.")


def module_of(rel: str) -> str:
    return rel.removesuffix(".lean").replace("/", ".")


def imports_of(path: pathlib.Path) -> list[tuple[int, str]]:
    try:
        text = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return []
    out = []
    for i, line in enumerate(text.splitlines(), start=1):
        m = IMPORT_RE.match(line)
        if m:
            out.append((i, m.group(1)))
    return out


def check(root: pathlib.Path) -> list[str]:
    issues: list[str] = []
    for path in sorted(root.glob("Q1Paper/**/*.lean")):
        rel = path.relative_to(root).as_posix()
        mod = module_of(rel)
        for line, imp in imports_of(path):
            where = f"{rel}:{line}"
            if mod.startswith("Q1Paper.PaperII.") and imp.startswith("Q1Paper.PaperI."):
                if "/PaperII/Bridges/PaperI/" not in rel:
                    issues.append(f"{where}: Paper II imports {imp} outside Bridges/PaperI/")
            if mod.startswith("Q1Paper.PaperV.") and imp.startswith(
                    ("Q1Paper.PaperI.", "Q1Paper.PaperII.", "Q1Paper.Core.")):
                issues.append(f"{where}: Paper V imports {imp}; Paper V must stay independent")
            if mod.startswith("Q1Paper.Core.") and imp.startswith(PAPERS):
                issues.append(f"{where}: Core imports {imp}; Core may not depend on a paper")
            if ".Research." in imp and "/PaperV/Research/" not in rel:
                issues.append(f"{where}: imports research module {imp}; only Research/All.lean may")
    return issues


def main() -> int:
    issues = check(ROOT)
    if issues:
        print(f"import graph: {len(issues)} violation(s)", file=sys.stderr)
        for issue in issues:
            print("  " + issue, file=sys.stderr)
        return 1
    print("import graph: Paper II -> bridge, Paper V independent, Core independent, research isolated")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
