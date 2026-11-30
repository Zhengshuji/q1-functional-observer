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
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.DiagonalComponents
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.IncidenceFiberDim
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.MvDetDegree
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Incidence.QuotientRank

/-!
Q1Paper/PaperV/Research/All.lean

The build entry for Paper V's **research** modules — the Theorem 13 chart route.

The two counterexamples are built separately, by
`Q1Paper/PaperV/Research/Counterexamples/All.lean`: `Thin.lean` and
`Incidence/DiagonalComponents.lean` both declare `stdE` in `Q1Paper.PaperV`, so importing
them into one environment fails (`environment already contains 'Q1Paper.PaperV.stdE.eq_1'`).
Each compiles on its own; the duplicate is a known defect, not something this file hides.

This file is deliberately separate from `Q1Paper/PaperV/MainTheorems.lean`:

* `MainTheorems` imports the **formal chain** only, and `Audit.lean` audits exactly that
  chain (79 declarations).  A module reached only from here is not covered by that audit,
  and must not be described as if it were.
* Research here means *not yet part of the paper's theorem chain*: the files exist, they
  compile, and they contain real lemmas, but they are not (yet) cited by a paper theorem
  whose statement the audit covers.

Before this file existed, CI and `scripts/check.sh` each listed the module names by hand,
which is why a rename could break one of them without the other noticing.
-/
