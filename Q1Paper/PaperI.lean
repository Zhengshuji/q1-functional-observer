import Q1Paper.PaperI.MainTheorems

/-!
Q1Paper/PaperI.lean

Convenience entry for Paper I: importing this module loads Paper I's formal chain and nothing else.
It exists so that `lake build Q1Paper.PaperI` names the paper rather than its `MainTheorems` module.

It is a **convenience**, not a dependency edge: nothing may import it, and Paper II reaches Paper I
through `Q1Paper/PaperII/Bridges/PaperI/` (checked by `scripts/checks/lean/check_import_graph.py`).
-/
