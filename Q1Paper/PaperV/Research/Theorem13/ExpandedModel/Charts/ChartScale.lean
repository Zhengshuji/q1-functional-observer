import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartMap

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartScale.lean

Scaling of the projective coordinate `v` in the incidence chart: multiplying `v` by a nonzero
scalar preserves the incidence equation and normalises `v_{j0}=1`.  This is the algebraic step
behind the finite chart cover (`chartCover`).

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open scoped BigOperators

/-- Scale the projective coordinate. -/
def scaleV {K : Type*} [Mul K] {d' : ℕ} (c : K) (v : Fin d' → K) : Fin d' → K :=
  fun j => c * v j

@[simp] theorem scaleV_apply {K : Type*} [Mul K] {d' : ℕ} (c : K) (v : Fin d' → K)
    (j : Fin d') : scaleV c v j = c * v j := rfl

/-- Scaling by `(v j0)⁻¹` normalises `v j0` to `1`. -/
theorem scaleV_self {K : Type*} [Field K] {d' : ℕ} (v : Fin d' → K) (j0 : Fin d')
    (hv : v j0 ≠ 0) : scaleV (v j0)⁻¹ v j0 = 1 := by
  simp [scaleV, hv]

/-- `M (c v) = c (M v)`. -/
theorem chartW_scale {K : Type*} [Field K] {a d' : ℕ} (M : Fin a → Fin d' → K)
    (c : K) (v : Fin d' → K) :
    chartW M (scaleV c v) = fun r => c * chartW M v r := by
  funext r
  simp [chartW, scaleV, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

/-- `(αX - B₀)(c v) = c ((αX - B₀) v)`. -/
theorem chartC_scale {K : Type*} [Field K] {q d' : ℕ}
    (X B0 : Fin q → Fin d' → K) (α : K) (c : K) (v : Fin d' → K) :
    chartC X B0 α (scaleV c v) = fun i => c * chartC X B0 α v i := by
  funext i
  simp [chartC, scaleV, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

/-- Scaling by a nonzero scalar preserves the row incidence equation. -/
theorem incidence_scale_iff {K : Type*} [Field K] {q a d' : ℕ}
    (X B0 : Fin q → Fin d' → K) (M : Fin a → Fin d' → K) (α c : K)
    (v : Fin d' → K) (Y : Fin q → Fin a → K) (hc : c ≠ 0) (i : Fin q) :
    (∑ r, Y i r * chartW M (scaleV c v) r) = chartC X B0 α (scaleV c v) i ↔
      (∑ r, Y i r * chartW M v r) = chartC X B0 α v i := by
  rw [chartW_scale, chartC_scale]
  have hsum : (∑ r, Y i r * (c * chartW M v r)) =
      c * ∑ r, Y i r * chartW M v r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsum]
  constructor
  · intro h
    exact mul_left_cancel₀ hc h
  · intro h
    rw [h]

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.scaleV_self
#print axioms Q1Paper.PaperV.chartW_scale
#print axioms Q1Paper.PaperV.chartC_scale
#print axioms Q1Paper.PaperV.incidence_scale_iff
