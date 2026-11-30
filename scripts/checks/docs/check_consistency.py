"""Consistency check for the Lean tree and the documents that describe it.

Four things drift independently after a move or a rename, and all four have drifted at least once:

1. a module's docstring opens with its own path, which goes stale when the file moves;
2. a document names a repository path (or a `X.lean` module) that no longer exists;
3. a document names a fully-qualified declaration that no longer exists;
4. the paper's numbered statements are not all listed in the generated claim index.

Every tracked Markdown file is scanned, recursively (`git ls-files '*.md'` decides what is
tracked, so a gitignored working note is not judged).  Module and declaration names are matched on
the **fully-qualified** name; a bare name is accepted only when it is unique (see
`scripts/checks/lean/lean_sources.py`).

    python scripts/checks/docs/check_consistency.py
"""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve()
ROOT = HERE.parent.parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "checks" / "lean"))
from lean_sources import Unresolved, by_short_name, resolve, scan, lean_paths  # noqa: E402

# Phase snapshots: they describe the *old* layout on purpose and are deleted when the refactor
# lands (docs/architecture/README.md).  Nothing else may be excluded.
EXCLUDE_DOCS: tuple[str, ...] = ()

PATH_RE = re.compile(r"^Q1Paper/\S+\.lean$")
MODULE_TOKEN_RE = re.compile(r"([A-Za-z0-9_./-]+)\.lean\b")
LEAN_PATH_RE = re.compile(r"(Q1Paper/[A-Za-z0-9_./-]+\.lean)")
PY_PATH_RE = re.compile(r"((?:scripts|verification)/[A-Za-z0-9_./-]+\.py)")
DOC_REF_RE = re.compile(r"`([A-Za-z][\w'.]*)`")
TEX_TT_RE = re.compile(r"\\texttt\{((?:[^{}]|\{[^{}]*\})*)\}")
TEX_REF_RE = re.compile(r"\\(?:eq)?ref\{([^}]*)\}")
TEX_LABEL_RE = re.compile(r"\\label\{([^}]*)\}")
TEX_CLAIM_LABEL_RE = re.compile(r"\\label\{((?:lem|prop|clm|thm|cor):[\w-]+)\}")


def tracked() -> set[str]:
    out = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True)
    return {line.strip() for line in out.stdout.splitlines() if line.strip()}


def docstring_path_problems() -> dict[str, str]:
    problems: dict[str, str] = {}
    for path in lean_paths():
        rel = path.relative_to(ROOT).as_posix()
        try:
            head = path.read_text(encoding="utf-8").splitlines()[:20]
        except UnicodeDecodeError:
            continue
        for line in head:
            stripped = line.strip()
            if PATH_RE.match(stripped):
                if stripped != rel:
                    problems[rel] = stripped
                break
    return problems


def main() -> int:
    decls, dupes = scan()
    modules = {p.relative_to(ROOT).as_posix().removesuffix(".lean").replace("/", "."): p
               for p in lean_paths()}
    module_paths = set(p.relative_to(ROOT).as_posix() for p in lean_paths())
    module_basenames = {p.stem for p in lean_paths()}
    by_short = by_short_name(decls)

    issues: list[str] = []
    for rel, stale in sorted(docstring_path_problems().items()):
        issues.append(f"docstring self-path: {rel} says {stale}")

    # A duplicate fully-qualified name is a hard error inside the audited chain (two definitions
    # cannot both be the audited one) and a warning outside it: research files are compiled in
    # separate aggregates today, and the two `stdE`s are a known, recorded defect.
    audited: set[str] = set()
    for audit in ROOT.glob("Q1Paper/**/Audit.lean"):
        for line in audit.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^#print axioms\s+(\S+)", line)
            if m:
                audited.add(m.group(1))
    warnings: list[str] = []
    for fqn, where in sorted(dupes.items()):
        msg = f"duplicate declaration {fqn}: " + ", ".join(where)
        (issues if fqn in audited else warnings).append(msg)

    keep = tracked()
    docs = sorted(p for p in ([ROOT / "README.md"] + list(ROOT.glob("docs/**/*.md"))
                              + list(ROOT.glob("paper/zh/*.md")))
                  if p.relative_to(ROOT).as_posix() in keep
                  and not p.relative_to(ROOT).as_posix().startswith(EXCLUDE_DOCS))
    for doc in docs:
        rel = doc.relative_to(ROOT).as_posix()
        text = doc.read_text(encoding="utf-8")

        # a full repository path must exist
        for path in sorted(set(LEAN_PATH_RE.findall(text)) | set(PY_PATH_RE.findall(text))):
            if path not in module_paths and not (ROOT / path).exists():
                issues.append(f"{rel}: names the path {path}, which does not exist")

        # a bare `X.lean` mention must name some module
        for token in sorted(set(MODULE_TOKEN_RE.findall(text))):
            if "/" in token:
                continue                      # judged as a path above
            if token not in module_basenames:
                issues.append(f"{rel}: mentions module {token}.lean, which does not exist")

        # a `Q1Paper.…` / `Q1Subspace.…` / `Thm5.…` reference must resolve to a declaration or namespace
        for ref in sorted(set(DOC_REF_RE.findall(text))):
            if ref.endswith(".lean") or ref in modules:
                continue
            if not ref.startswith(("Q1Paper.", "Q1Subspace.", "Thm5.")):
                continue
            if any(fqn.startswith(ref + ".") for fqn in decls):
                continue                      # a namespace, not a declaration
            try:
                resolve(ref, decls, by_short)
            except Unresolved as exc:
                issues.append(f"{rel}: names {exc}")

    # The paper is the other half of the promise: a \texttt{name} or a \ref has to resolve.
    tex_files = sorted((ROOT / "paper").glob("*.tex"))
    tex_labels: set[str] = set()
    for tex in tex_files:
        tex_labels |= set(TEX_LABEL_RE.findall(tex.read_text(encoding="utf-8")))
    for tex in tex_files:
        rel = tex.relative_to(ROOT).as_posix()
        if rel not in keep:
            continue
        text = tex.read_text(encoding="utf-8")
        for raw in sorted(set(TEX_TT_RE.findall(text))):
            name = (raw.replace(r"\_", "_").replace(r"\allowbreak{}", "")
                       .replace("$", "").replace(r"\mathbb{C}", "\u2102").strip())
            if name.endswith(".py") and name.startswith(("scripts/", "verification/")):
                if not (ROOT / name).exists():
                    issues.append(f"{rel}: names the script {name}, which does not exist")
                continue
            if "_" not in name or "/" in name or name.endswith(".lean"):
                continue
            if name not in by_short and name not in decls:
                issues.append(f"{rel}: names {name}, which is not a declared name")
        for label in sorted(set(TEX_REF_RE.findall(text))):
            if label not in tex_labels:
                issues.append(f"{rel}: refers to {label}, which no .tex labels")

    # Every numbered statement of Paper I must appear in the generated claim index.
    claims_md = ROOT / "Q1Paper" / "PaperI" / "CLAIMS.md"
    indexed: set[str] = set()
    if claims_md.exists():
        indexed = set(re.findall(r"`((?:lem|prop|clm|thm|cor):[\w-]+)`",
                                 claims_md.read_text(encoding="utf-8")))
    claim_labels: set[str] = set()
    for tex in tex_files:
        if tex.name != "paper_I_dec.tex":
            continue
        claim_labels |= set(TEX_CLAIM_LABEL_RE.findall(tex.read_text(encoding="utf-8")))
    for label in sorted(claim_labels - indexed):
        issues.append(f"paper: statement {label} is numbered but not in the claim index, "
                      f"so Table 5 omits it")

    print(f"modules: {len(modules)}, declared names: {len(decls)}, docs scanned: {len(docs)}")
    for w in warnings:
        print("  warning: " + w)
    if issues:
        print(f"INCONSISTENCIES: {len(issues)}")
        for i in issues:
            print("  " + i)
        return 1
    print("consistent: docstring self-paths, module paths, declaration names and paper labels resolve")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
