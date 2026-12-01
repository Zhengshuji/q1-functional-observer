import Q1Paper.PaperV.Research.Counterexamples.DiagonalComponents
import Q1Paper.PaperV.Research.Counterexamples.Rho
import Q1Paper.PaperV.Research.Counterexamples.Thin
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.AwayChart
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.AwayEval
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartCover
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartEmbed
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartFlatten
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartIndex
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartMap
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartParam
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartPoint
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartRational
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartScale
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ParamField
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.PivotUnit
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.Specialization
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.AlgebraicDependence
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.ChartElimination
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.Dependence
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.EliminationProduct
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.ImageCoordRing
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.IncidenceFiberDim
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.MvDetDegree
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.QuotientRank

/-!
Q1Paper/PaperV/Research/All.lean

The build entry for every **research** module of Paper V: the Theorem 13 chart route and the three
counterexample certificates.

This file is deliberately separate from `Q1Paper/PaperV/MainTheorems.lean`:

* `MainTheorems` imports the **formal chain** only, and `Audit.lean` audits exactly that chain
  (93 declarations).  A module reached only from here is not covered by that audit, and must not be
  described as if it were.
* Research here means *not yet part of the paper's theorem chain*: the files exist, they compile,
  and they contain real lemmas, but they are not (yet) cited by a paper theorem whose statement the
  audit covers.

The two counterexamples used to clash with `Incidence/DiagonalComponents.lean` on the name `stdE`
(both in `Q1Paper.PaperV`), which is why there used to be two aggregate files.  `Thin.lean` now
calls its basis `stdE4`, `DiagonalComponents.lean` sits with the other certificates, and one entry
suffices.
-/
