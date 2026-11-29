import Mathlib
import Q1Paper.PaperV.AwayEval
import Q1Paper.PaperV.ChartIndex
import Q1Paper.PaperV.ChartRational

/-!
Q1Paper/PaperV/AwayChart.lean

The first layer of the `Localization.Away hw` chart field: the parameters `α` and `v` as
elements of `Away hw`, and their evaluation at a point with `hw ≠ 0`.

This is the replacement for the (impossible) full-fraction-field specialisation.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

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
  · simp only [awayV, dif_neg hj, awayLift_eq]

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.awayLift_awayAlpha
#print axioms Q1Paper.PaperV.awayLift_awayV
