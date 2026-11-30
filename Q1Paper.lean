import Q1Paper.PaperI
import Q1Paper.PaperII
import Q1Paper.PaperV

/-!
Q1Paper.lean

The repository's single Lean entry point: the three papers' formal chains, and nothing else.

`lake build Q1Paper` builds every module of the library (including `PaperV/Research/`, which is
compiled but not audited).  The per-paper entries are `Q1Paper.PaperI`, `Q1Paper.PaperII` and
`Q1Paper.PaperV`; Paper V's research code is `Q1Paper.PaperV.Research.All`.

This file is an aggregate, not a licence to depend across papers: the import rules are enforced by
`scripts/checks/lean/check_import_graph.py`.
-/
