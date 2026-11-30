/-
Q1Paper/PaperII/MainTheorems.lean

Entry point of Paper II's Lean development: the interface layer, the sandwich in
both directions (complex designs), monotonicity, saturation, the spectral lower
bound, the minimum-order theorem, and the graph-extension part of tightness.

Scope note: the statements concerning `PaperI.DEC` over `ℂ` (complex free blocks)
are the field-generic counterpart of the paper's real-design specification
`DECℂ`.  For `DECℂ` both directions are proved: the forward direction is
`decC_to_feasible` and the converse is `feasible_to_decC`, which goes through the
real-compression lemma `real_compress` in `RealDesigns/Realification.lean`.
-/

import Q1Paper.PaperII.Bridges.PaperI.API
import Q1Paper.PaperII.Bridges.PaperI.Encoding
import Q1Paper.PaperII.Reduction.Definitions
import Q1Paper.PaperII.Reduction.Sandwich.Forward
import Q1Paper.PaperII.MinimumOrder.Monotonicity.Complex
import Q1Paper.PaperII.SpectralLowerBound.Main
import Q1Paper.PaperII.Reduction.Sandwich.Converse
import Q1Paper.PaperII.MinimumOrder.Saturation.Complex
import Q1Paper.PaperII.MinimumOrder.Characterization.Complex
import Q1Paper.PaperII.Tightness.GraphConstruction.Main
import Q1Paper.PaperII.Tightness.GraphExtraction.Main
import Q1Paper.PaperII.RealDesigns.Realification
import Q1Paper.PaperII.Tightness.Characterization
import Q1Paper.PaperII.RealDesigns.Graph
import Q1Paper.PaperII.Algorithms.FIND.Lift
