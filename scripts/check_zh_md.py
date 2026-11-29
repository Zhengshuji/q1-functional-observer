#!/usr/bin/env python3
"""Sanity checks for the Chinese Markdown reports in paper/zh.

Checks, per file:
  * $$ display-math delimiters are paired, evenly spaced (blank line before the
    opening and after the closing, none inside);
  * equation tags \\tag{n} are strictly increasing and every cited "式 (n)" has one;
  * every "### x.y" subsection referenced as "x.y 节" exists;
  * Markdown tables have a consistent number of columns within each table;
  * no leftover LaTeX-only markers (\\begin{tabular}, \\label{).

Exit code 1 if a check fails.
"""
import glob
import re
import sys


def check(path):
    errs = []
    s = open(path, encoding="utf-8").read()
    lines = s.split("\n")

    # 1. display math
    in_math = False
    for i, ln in enumerate(lines):
        if ln.strip() == "$$":
            if in_math:
                in_math = False
                if i + 1 < len(lines) and lines[i + 1].strip() != "":
                    errs.append("display: no blank line after closing $$ (line %d)" % (i + 1))
            else:
                in_math = True
                if i > 0 and lines[i - 1].strip() != "":
                    errs.append("display: no blank line before opening $$ (line %d)" % (i + 1))
        elif in_math and ln.strip() == "":
            errs.append("display: blank line inside math block (line %d)" % (i + 1))
    if s.count("$$") % 2:
        errs.append("display: odd number of $$")

    # 2. equation tags
    tags = [int(n) for n in re.findall(r"\\tag\{(\d+)\}", s)]
    if tags != sorted(tags) or len(set(tags)) != len(tags):
        errs.append("tags: not strictly increasing: %s" % tags)
    cited = sorted({int(n) for n in re.findall(r"式 \((\d+)\)", s)})
    missing = [n for n in cited if n not in tags]
    if missing:
        errs.append("tags: cited but untagged: %s" % missing)

    # 3. section references
    heads = {m.group(1) + "." + m.group(2)
             for m in re.finditer(r"^#{2,3}\s+(\d+)\.(\d+)", s, re.M)}
    refs = set(re.findall(r"(\d+\.\d+) 节", s))
    unknown = sorted(refs - heads)
    if unknown:
        errs.append("sections: referenced but missing: %s" % unknown)

    # 4. tables
    cols = None
    for i, ln in enumerate(lines):
        if ln.strip().startswith("|"):
            n = len(ln.strip().strip("|").split("|"))
            if cols is None:
                cols = n
            elif n != cols:
                errs.append("table: column mismatch at line %d (%d vs %d)" % (i + 1, n, cols))
        else:
            cols = None

    # 5. leftovers
    for bad in ["\\begin{tabular}", "\\label{"]:
        if bad in s:
            errs.append("leftover LaTeX marker: %s" % bad)

    print("%-34s %5d lines  %s" % (path.split("\\")[-1].split("/")[-1], len(lines),
                                   "OK" if not errs else "FAIL"))
    for e in errs:
        print("   -", e)
    return not errs


def main():
    paths = sys.argv[1:] or [p for p in sorted(glob.glob("paper/zh/*.md"))
                             if "README" not in p]
    results = [check(p) for p in paths]
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
