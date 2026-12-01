import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ParamField
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.AlgebraicDependence

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/Dependence.lean

Assembly of the parameter-count and algebraic-dependence kernels for Theorem 13:
the incidence chart has `N = qa - q + d'` parameters, while the image lives in `qa` coordinates;
since `q > d'` and `a ≤ d'`, `N < qa`, so the `qa` image coordinates are algebraically dependent.

This file does **not** construct the chart parameterisation `y`; it packages the arithmetic and
the dependence step once `y` is given.

No `sorry`, no custom axiom.
-/

open MvPolynomial

namespace Q1Paper.PaperV

/-- Number of parameters in an incidence chart: `1 + (d'-1) + q(a-1)`. -/
def paramCount (q a d' : ℕ) : ℕ := q * a - q + d'

/-- `paramCount` is strictly smaller than the number `qa` of image coordinates. -/
theorem paramCount_lt {q a d' : ℕ} (hq : d' < q) (_ha : a ≤ d') (ha1 : 1 ≤ a) :
    paramCount q a d' < q * a := by
  unfold paramCount
  have hqa : q ≤ q * a := Nat.le_mul_of_pos_right q (Nat.lt_of_lt_of_le Nat.zero_lt_one ha1)
  omega

/-- Algebraic dependence of the `qa` image coordinates on a chart with `paramCount` parameters. -/
theorem exists_dependence_of_chart {q a d' : ℕ} (hq : d' < q) (ha : a ≤ d') (ha1 : 1 ≤ a)
    (y : Fin (q * a) → ParamFrac ℂ (paramCount q a d')) :
    ∃ F : MvPolynomial (Fin (q * a)) ℂ, F ≠ 0 ∧ MvPolynomial.aeval y F = 0 := by
  classical
  apply exists_aeval_eq_zero_of_card_gt_trdeg (K := ℂ) (L := ParamFrac ℂ (paramCount q a d'))
    (x := y)
  rw [paramFrac_trdeg]
  have hlt : (paramCount q a d' : Cardinal) < (q * a : Cardinal) := by
    exact_mod_cast paramCount_lt (q := q) (a := a) (d' := d') hq ha ha1
  simpa using hlt

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.paramCount_lt
#print axioms Q1Paper.PaperV.exists_dependence_of_chart
