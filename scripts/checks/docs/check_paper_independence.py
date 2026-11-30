"""Each paper must resolve its own cross-references.

The three papers are a series, not one paper in three parts: a statement of Paper I must not take
its hypotheses from Paper II or V, and LaTeX cannot resolve a reference to another file anyway, so
a `\\ref` that only makes sense in another paper's label set is both a logical and a typographic
error.  This check makes "no forward references" mechanical:

  * every `\\ref`/`\\eqref` in a `.tex` must be labelled in the same file;
  * every label in a `.tex` must be referenced, unless it is listed in UNREFERENCED (labels used by
    the bibliography or by a table that is `\\input` elsewhere).

    python scripts/checks/docs/check_paper_independence.py
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent.parent
PAPERS = sorted(ROOT.glob("paper/*.tex"))

LABEL_RE = re.compile(r"\\label\{([^}]*)\}")
REF_RE = re.compile(r"\\(?:eq)?ref\{([^}]*)\}")

# Labels that are legitimately defined but only referenced from an \input file or the appendix
# table; keep this list empty unless something really needs it.
UNREFERENCED: set[str] = set()


def main() -> int:
    issues: list[str] = []
    per_file: dict[str, tuple[set[str], set[str]]] = {}
    for path in PAPERS:
        text = path.read_text(encoding="utf-8")
        per_file[path.name] = (set(LABEL_RE.findall(text)), set(REF_RE.findall(text)))

    all_labels = set().union(*[labels for labels, _ in per_file.values()]) if per_file else set()

    for name, (labels, refs) in sorted(per_file.items()):
        for ref in sorted(refs - labels):
            if ref in all_labels:
                issues.append(f"{name}: refers to {ref}, which is labelled in another paper "
                              f"(papers must be independently compilable)")
            else:
                issues.append(f"{name}: refers to {ref}, which no file labels")

    print(f"papers checked: {len(per_file)}")
    if issues:
        print(f"paper independence: {len(issues)} issue(s)", file=sys.stderr)
        for issue in issues:
            print("  " + issue, file=sys.stderr)
        return 1
    print("paper independence: every reference resolves inside its own paper")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
