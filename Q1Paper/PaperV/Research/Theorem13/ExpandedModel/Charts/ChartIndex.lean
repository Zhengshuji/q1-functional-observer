import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.Dependence

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartIndex.lean

The parameter index type for an incidence chart:
`1 + (d'-1) + q(a-1)` parameters, split as
* `Unit` for `α`;
* `Fin (d'-1)` for the free coordinates of `v` (one projective coordinate normalised to `1`);
* `Fin q × Fin (a-1)` for the free entries of `Y` (one pivot column per row is solved).

This file only proves the cardinality; the parameterisation `y` itself is the next layer.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- Index type for the incidence-chart parameters. -/
abbrev ChartParams (q a d' : ℕ) : Type :=
  Unit ⊕ (Fin (d' - 1) ⊕ (Fin q × Fin (a - 1)))

/-- The chart index type has exactly `paramCount q a d'` elements. -/
theorem card_chartParams {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d') :
    Fintype.card (ChartParams q a d') = paramCount q a d' := by
  have hmul : q * (a - 1) = q * a - q := by
    rw [Nat.mul_sub_left_distrib]
    simp
  have hd1 : 1 ≤ d' := le_trans ha1 ha
  simp [ChartParams, paramCount, hmul]
  omega

/-- An equivalence from the chart index type to `Fin (paramCount q a d')`. -/
noncomputable def chartEquiv {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d') :
    ChartParams q a d' ≃ Fin (paramCount q a d') :=
  Fintype.equivFinOfCardEq (card_chartParams ha1 ha)

/-- The parameter variable attached to a chart index. -/
noncomputable def chartVar {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (p : ChartParams q a d') : Param ℂ (paramCount q a d') :=
  MvPolynomial.X (chartEquiv ha1 ha p)

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.card_chartParams
