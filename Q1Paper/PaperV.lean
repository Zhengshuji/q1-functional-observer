import Q1Paper.PaperV.MainTheorems

/-!
Q1Paper/PaperV.lean

Convenience entry for Paper V.  Importing it loads Paper V's **formal chain only** — the fibre, the
criterion, the bad set, and the algorithms of the all-free model.  The research modules
(`Research/`) and the fixed-row development (`Models/PrescribedRows/`) are deliberately outside it:
build them with `Q1Paper.PaperV.Research.All` and with the module itself.

It is a convenience, not a dependency edge: nothing may import it.
-/
