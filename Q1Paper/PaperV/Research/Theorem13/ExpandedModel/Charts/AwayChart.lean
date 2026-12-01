import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.AwayEval
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartIndex
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartRational
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.PivotUnit
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartEmbed
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartMap

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/AwayChart.lean

The first layer of the `Localization.Away hw` chart field: the parameters `α` and `v` as
elements of `Away hw`, and their evaluation at a point with `hw ≠ 0`.

This is the replacement for the (impossible) full-fraction-field specialisation.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open scoped BigOperators

/-- The `Away` chart field. -/
abbrev AwayField (q a d' : ℕ) (s : Param ℂ (paramCount q a d')) : Type :=
  Localization.Away s

/-- The `α` parameter in `Away s`. -/
noncomputable def awayAlpha {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) : AwayField q a d' s :=
  algebraMap (Param ℂ (paramCount q a d')) (Localization.Away s)
    (chartVar ha1 ha (Sum.inl ()))

/-- The normalised `v` parameter in `Away s`. -/
noncomputable def awayV {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (j0 : Fin d') (j : Fin d') : AwayField q a d' s :=
  if hj : j = j0 then 1
  else algebraMap (Param ℂ (paramCount q a d')) (Localization.Away s)
    (chartVar ha1 ha (Sum.inr (Sum.inl (vIndexOf j0 (le_trans ha1 ha) j hj))))

/-- Evaluation of `awayAlpha` at a point where `s` does not vanish. -/
theorem awayLift_awayAlpha {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (φ : Param ℂ (paramCount q a d') →+* ℂ)
    (h : φ s ≠ 0) :
    awayLift s φ h (awayAlpha ha1 ha s) = φ (chartVar ha1 ha (Sum.inl ())) :=
  awayLift_eq s φ h (chartVar ha1 ha (Sum.inl ()))

/-- The pivot coordinate of `awayV` is `1`. -/
@[simp] theorem awayV_self {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (j0 : Fin d') :
    awayV ha1 ha s j0 j0 = 1 := by
  simp [awayV]

/-- Evaluation of `awayV` at a point where `s` does not vanish. -/
theorem awayLift_awayV {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (φ : Param ℂ (paramCount q a d') →+* ℂ)
    (h : φ s ≠ 0) (j0 j : Fin d') :
    awayLift s φ h (awayV ha1 ha s j0 j) =
      if hj : j = j0 then 1
      else φ (chartVar ha1 ha (Sum.inr (Sum.inl (vIndexOf j0 (le_trans ha1 ha) j hj)))) := by
  by_cases hj : j = j0
  · simp [awayV, hj]
  · simp only [awayV, dite_eq_right hj, awayLift_eq]

/-- `M v` in the `Away` chart field. -/
noncomputable def awayChartW {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (M : Fin a → Fin d' → ℂ) (j0 : Fin d') :
    Fin a → AwayField q a d' s :=
  fun r => ∑ j, algebraMap ℂ (AwayField q a d' s) (M r j) * awayV ha1 ha s j0 j

/-- `(αX - B₀) v` in the `Away` chart field. -/
noncomputable def awayChartC {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (X B0 : Fin q → Fin d' → ℂ) (j0 : Fin d') :
    Fin q → AwayField q a d' s :=
  fun i => ∑ j,
    (awayAlpha ha1 ha s * algebraMap ℂ (AwayField q a d' s) (X i j) -
      algebraMap ℂ (AwayField q a d' s) (B0 i j)) * awayV ha1 ha s j0 j

/-- The solved `Y` in the `Away` chart, with a unit pivot. -/
noncomputable def awayChartY {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (X B0 : Fin q → Fin d' → ℂ)
    (M : Fin a → Fin d' → ℂ) (j0 : Fin d') (l : Fin a)
    (hw : IsUnit (awayChartW ha1 ha s M j0 l))
    (yfree : Fin q → Fin (a - 1) → AwayField q a d' s) :
    Fin q → Fin a → AwayField q a d' s :=
  fun i => pivotSolveUnit l (awayChartW ha1 ha s M j0)
    (awayChartC ha1 ha s X B0 j0 i) hw
    (fun r => if hr : r = l then 0 else yfree i (vIndexOf l ha1 r hr))

/-- The `Away` chart rows satisfy the incidence equation. -/
theorem awayChartY_spec {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (X B0 : Fin q → Fin d' → ℂ)
    (M : Fin a → Fin d' → ℂ) (j0 : Fin d') (l : Fin a)
    (hw : IsUnit (awayChartW ha1 ha s M j0 l))
    (yfree : Fin q → Fin (a - 1) → AwayField q a d' s) :
    ∀ i, (∑ r, awayChartY ha1 ha s X B0 M j0 l hw yfree i r *
      awayChartW ha1 ha s M j0 r) = awayChartC ha1 ha s X B0 j0 i := by
  intro i
  exact pivotSolveUnit_spec l (awayChartW ha1 ha s M j0)
    (awayChartC ha1 ha s X B0 j0 i) hw
    (fun r => if hr : r = l then 0 else yfree i (vIndexOf l ha1 r hr))

/-- `awayAlpha` maps to `chartAlpha` in the fraction field. -/
theorem awayToFrac_awayAlpha {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (hs : s ≠ 0) :
    awayToFrac s hs (awayAlpha ha1 ha s) = chartAlpha ha1 ha := by
  simp [awayAlpha, chartAlpha, awayToFrac_eq]

/-- `awayV` maps to `chartV` in the fraction field. -/
theorem awayToFrac_awayV {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (hs : s ≠ 0) (j0 j : Fin d') :
    awayToFrac s hs (awayV ha1 ha s j0 j) = chartV ha1 ha j0 j := by
  by_cases hj : j = j0
  · simp [awayV, chartV, hj]
  · simp [awayV, chartV, hj, awayToFrac_eq]

/-- `awayChartW` maps to `chartW` in the fraction field. -/
theorem awayToFrac_awayChartW {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (hs : s ≠ 0)
    (M : Fin a → Fin d' → ℂ) (j0 : Fin d') (r : Fin a) :
    awayToFrac s hs (awayChartW ha1 ha s M j0 r) =
      chartW (fun r j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (M r j))
        (chartV ha1 ha j0) r := by
  simp [awayChartW, chartW, awayToFrac_awayV, map_sum, map_mul]

/-- `awayChartC` maps to `chartC` in the fraction field. -/
theorem awayToFrac_awayChartC {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (s : Param ℂ (paramCount q a d')) (hs : s ≠ 0)
    (X B0 : Fin q → Fin d' → ℂ) (j0 : Fin d') (i : Fin q) :
    awayToFrac s hs (awayChartC ha1 ha s X B0 j0 i) =
      chartC
        (fun i j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (X i j))
        (fun i j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (B0 i j))
        (chartAlpha ha1 ha) (chartV ha1 ha j0) i := by
  simp [awayChartC, chartC, awayToFrac_awayAlpha, awayToFrac_awayV,
    map_sum, map_mul, map_sub]

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.awayLift_awayAlpha
#print axioms Q1Paper.PaperV.awayLift_awayV
#print axioms Q1Paper.PaperV.awayChartY_spec
