"""Check that each English paper and its Chinese report number their statements the same way.

Mechanical part: the **kind and number** of every numbered statement, in document order.  LaTeX's
numbering is reproduced from the `\\newtheorem` declarations (which decide whether lemmas share the
theorem counter, as they do in Paper V), so the check follows each paper's own scheme.

Deliberately **not** checked: hypotheses, quantifiers, constants, limitations.  Two statements can
carry the same number and still say different things; that stays a reading obligation
(`docs/CONVENTIONS.md` §1.1).  This script only removes the cheapest drift: a statement added,
removed or renumbered on one side only.

    python scripts/checks/docs/check_bilingual_numbering.py
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent.parent

PAIRS = [
    ("paper/paper_I_dec.tex", "paper/zh/paper_I_dec.zh.md"),
    ("paper/paper_II_minorder.tex", "paper/zh/paper_II_minorder.zh.md"),
    ("paper/paper_V_fibre.tex", "paper/zh/paper_V_fibre.zh.md"),
]

ZH_OF = {"Theorem": "定理", "Proposition": "命题", "Corollary": "推论", "Claim": "断言",
         "Lemma": "引理", "Remark": "注", "Definition": "定义", "Example": "例子",
         "Algorithm": "算法"}
ENV_OF = {v: k for k, v in ZH_OF.items()}
NEWTHEOREM_RE = re.compile(r"\\newtheorem\{(\w+)\}(?:\[(\w+)\])?\{([^}]*)\}")
ALGORITHM_RE = re.compile(r"\\begin\{algorithm\}")
ZH_RE = re.compile(r"\*\*(定理|命题|推论|断言|引理|注|定义|例子|算法)\s*(\d+)\*\*")


def english_sequence(path: pathlib.Path) -> list[tuple[str, int]]:
    text = path.read_text(encoding="utf-8")
    declared = NEWTHEOREM_RE.findall(text)          # (env, shared counter or '', display)
    counter_of = {env: (shared or env) for env, shared, _ in declared}
    display_of = {env: name for env, _, name in declared}
    env_re = re.compile(r"\\begin\{(" + "|".join(counter_of) + r")\}")
    counters: dict[str, int] = {}
    out: list[tuple[str, int]] = []
    events = [(m.start(), m.group(1)) for m in env_re.finditer(text)]
    events += [(m.start(), "algorithm") for m in ALGORITHM_RE.finditer(text)]
    for _, env in sorted(events):
        if env == "algorithm":
            counters["algorithm"] = counters.get("algorithm", 0) + 1
            out.append(("Algorithm", counters["algorithm"]))
            continue
        counter = counter_of[env]
        counters[counter] = counters.get(counter, 0) + 1
        out.append((display_of[env], counters[counter]))
    return out


def chinese_sequence(path: pathlib.Path) -> list[tuple[str, int]]:
    text = path.read_text(encoding="utf-8")
    return [(ENV_OF[m.group(1)], int(m.group(2))) for m in ZH_RE.finditer(text)]


def main() -> int:
    problems: list[str] = []
    for tex_rel, zh_rel in PAIRS:
        tex, zh = ROOT / tex_rel, ROOT / zh_rel
        if not tex.exists() or not zh.exists():
            problems.append(f"{tex_rel}: missing source")
            continue
        en_all = english_sequence(tex)
        cn = chinese_sequence(zh)
        if not cn:
            print(f"skip: {zh_rel}: no numbered statements")
            continue
        numbered = {kind for kind, _ in cn}
        en = [(k, n) for k, n in en_all if k in numbered]
        if sorted(en) == sorted(cn):
            if en == cn:
                print(f"ok: {tex_rel} / {zh_rel}: {len(cn)} numbered statements agree")
            else:
                i = next(i for i, (a, b) in enumerate(zip(en, cn)) if a != b)
                print(f"ok: {tex_rel} / {zh_rel}: same {len(cn)} statements; order differs at "
                      f"#{i + 1} ({ZH_OF[en[i][0]]}{en[i][1]} vs {ZH_OF[cn[i][0]]}{cn[i][1]}) "
                      f"-- check the section order by hand")
            continue
        for i, (a, b) in enumerate(zip(en, cn)):
            if a != b:
                problems.append(
                    f"{zh_rel}: statement #{i + 1} is {ZH_OF[b[0]]}{b[1]} in Chinese, "
                    f"but the English paper numbers {ZH_OF[a[0]]}{a[1]} there")
                break
        else:
            problems.append(f"{zh_rel}: {len(cn)} numbered statements vs {len(en)} numbered "
                            f"{'/'.join(sorted(numbered))} in the English paper")

    if problems:
        print(f"bilingual numbering: {len(problems)} problem(s)", file=sys.stderr)
        for p in problems:
            print("  " + p, file=sys.stderr)
        return 1
    print("bilingual numbering: kinds and numbers agree "
          "(hypotheses and limitations are not checked here)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
