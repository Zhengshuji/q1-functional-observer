import Q1Paper.PaperV.Research.Counterexamples.Rho
import Q1Paper.PaperV.Research.Counterexamples.Thin

/-!
Q1Paper/PaperV/Research/Counterexamples/All.lean

The build entry for Paper V's two counterexample certificates.  They are kept out of
`Q1Paper/PaperV/Research/All.lean` on purpose: `Thin.lean` and
`Theorem13/ExpandedModel/Incidence/DiagonalComponents.lean` both declare `stdE` in
`Q1Paper.PaperV` (once for `Fin 4`, once for `Fin k`), so the two cannot share one
environment until one of them is renamed.  Each compiles on its own, and CI builds this
file and `Research/All.lean` separately.

Neither file is part of the formal chain: `Q1Paper/PaperV/MainTheorems.lean` does not
import them, and `Audit.lean` does not audit them.
-/
