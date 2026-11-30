"""The paper's evidence table exists twice: generated in `paper/table_evidence.tex`, and copied into
the Chinese report.  The two must agree, row for row -- otherwise the Chinese report states a
different formalisation status from the paper that ships beside it.

`Q1Paper/PaperI/CLAIMS.md` is the third copy and is covered by
`scripts/generate/lean/generate_paperI_claims.py --check`, since all three come from the same table.

    python scripts/checks/docs/check_evidence_table.py
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent.parent
TEX = ROOT / "paper" / "table_evidence.tex"
ZH = ROOT / "paper" / "zh" / "paper_I_dec.zh.md"

# English cell -> Chinese cell, for the three flag columns.
FLAGS = {
    "Lean": "Lean", "Lean-cond.": "Lean-cond.", "paper-level": "论文层面",
    "literal": "字面", "abstract": "抽象", "general": "一般", "--": "–",
    "model": "模型", "bridge": "桥接",
}


def tex_rows() -> list[tuple[str, str, str, str, str]]:
    rows = []
    for line in TEX.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith(("\\begin", "\\toprule", "\\midrule", "\\bottomrule", "\\end")):
            continue
        if s.startswith("Statement &"):
            continue
        cells = [c.strip() for c in s.rstrip("\\").split("&")]
        if len(cells) != 5:
            continue
        decl = cells[4].replace("\\allowbreak{}", "").replace("\\_", "_")
        decl = re.sub(r"\$\\mathbb\{C\}\$", "ℂ", decl)
        decl = re.sub(r"\\texttt\{([^}]*)\}", r"\1", decl)
        rows.append((cells[0], cells[1], cells[2], cells[3], decl))
    return rows


def zh_rows() -> list[list[str]]:
    text = ZH.read_text(encoding="utf-8")
    start = text.index("**表 V**")
    end = text.index("## 附录 A", start)
    rows = []
    for line in text[start:end].splitlines():
        s = line.strip()
        if not s.startswith("|") or set(s) <= set("|-: "):
            continue
        cells = [c.strip() for c in s.strip("|").split("|")]
        if len(cells) != 5 or cells[0] == "陈述":
            continue
        rows.append(cells)
    return rows


def main() -> int:
    t, z = tex_rows(), zh_rows()
    issues: list[str] = []
    if len(t) != len(z):
        issues.append(f"row count: table_evidence.tex has {len(t)}, the Chinese table has {len(z)}")
    for i, (tr, zc) in enumerate(zip(t, z)):
        want = [FLAGS.get(x, x) for x in (tr[1], tr[2], tr[3])]
        got = [zc[1], zc[2], zc[3]]
        if want != got:
            issues.append(f"row {i} ({tr[0]}): flags {tr[1:4]} -> {want}, Chinese has {got}")
        zdecl = zc[4].strip("`")
        if tr[4].replace("--", "-") != zdecl.replace("–", "-"):
            issues.append(f"row {i} ({tr[0]}): declaration {tr[4]!r} vs {zdecl!r}")

    if issues:
        print(f"evidence table: {len(issues)} mismatch(es) between the paper and the Chinese report",
              file=sys.stderr)
        for issue in issues:
            print("  " + issue, file=sys.stderr)
        return 1
    print(f"evidence table: {len(t)} rows agree between paper/table_evidence.tex and paper/zh")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
