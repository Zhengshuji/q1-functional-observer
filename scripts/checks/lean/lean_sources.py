"""One namespace-aware index of the Lean sources, shared by the checkers and the map generators.

The short name of a declaration is not unique: `Q1Paper.PaperI.foo` and `Q1Paper.PaperII.foo` are
different declarations with the same last component.  Every tool that answers "where is this
declaration?" or "is it audited?" must therefore key on the fully-qualified name.  Keeping the
parser here means the three tools cannot drift apart on that question.
"""

from __future__ import annotations

import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[3]          # scripts/checks/lean -> repository

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+"
    r"([A-Za-z_][\w.'!?]*)"
)
NS_OPEN = re.compile(r"^namespace\s+(\S+)\s*$")
END_RE = re.compile(r"^end(?:\s+(\S+))?\s*$")
SECTION_OPEN = re.compile(r"^section(?:\s+(\S+))?\s*$")


def lean_paths() -> list[pathlib.Path]:
    return sorted(ROOT.glob("Q1Paper/**/*.lean")) + sorted(ROOT.glob("*.lean"))


def scan() -> tuple[dict[str, tuple[str, int]], dict[str, list[str]]]:
    """Return (fqn -> (relative path, line), fqn -> [all definitions, when duplicated])."""
    decls: dict[str, tuple[str, int]] = {}
    dupes: dict[str, list[str]] = {}
    for path in lean_paths():
        rel = path.relative_to(ROOT).as_posix()
        try:
            lines = path.read_text(encoding="utf-8").splitlines()
        except UnicodeDecodeError:
            continue
        stack: list[tuple[str, str]] = []          # (kind, name)
        for i, line in enumerate(lines, start=1):
            m = NS_OPEN.match(line)
            if m:
                stack.append(("namespace", m.group(1)))
                continue
            m = SECTION_OPEN.match(line)
            if m:
                stack.append(("section", m.group(1) or ""))
                continue
            m = END_RE.match(line)
            if m:
                name = m.group(1)
                if name:
                    while stack and stack[-1][1] != name:
                        stack.pop()
                    if stack:
                        stack.pop()
                elif stack:
                    stack.pop()
                continue
            m = DECL_RE.match(line)
            if m:
                prefix = [n for kind, n in stack if kind == "namespace" and n]
                fqn = ".".join(prefix + [m.group(2)])
                if fqn in decls:
                    prev = f"{decls[fqn][0]}:{decls[fqn][1]}"
                    dupes.setdefault(fqn, [prev]).append(f"{rel}:{i}")
                    continue
                decls[fqn] = (rel, i)
    return decls, dupes


def by_short_name(decls: dict[str, tuple[str, int]]) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for fqn in decls:
        out.setdefault(fqn.rsplit(".", 1)[-1], []).append(fqn)
    return out


class Unresolved(Exception):
    pass


def resolve(name: str, decls: dict[str, tuple[str, int]], by_short: dict[str, list[str]]
            ) -> tuple[str, str, int]:
    """Map a name written in a document to (fqn, relative path, line).

    An exact fully-qualified name wins.  A bare name is accepted only when it is unique; an
    ambiguous or absent bare name is an error, never a guess.
    """
    if name in decls:
        rel, line = decls[name]
        return name, rel, line
    candidates = by_short.get(name, [])
    if len(candidates) == 1:
        rel, line = decls[candidates[0]]
        return candidates[0], rel, line
    if not candidates:
        raise Unresolved(f"{name}: no declaration with that name")
    raise Unresolved(f"{name}: ambiguous, it names {len(candidates)} declarations: "
                     + ", ".join(sorted(candidates)[:4]))
