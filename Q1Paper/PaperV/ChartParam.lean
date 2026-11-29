import Mathlib

/-!
Q1Paper/PaperV/ChartParam.lean

The row-level linear-algebra kernel of the incidence chart in Theorem 13.
For a fixed pivot index `l` with `w l ≠ 0`, the equation `∑ r, y r * w r = c` can be solved for
`y l` in terms of arbitrary free values `y r` (`r ≠ l`):
`y l = (c - ∑ r ≠ l, y r * w r) / w l`.

This is the algebraic content of the chart parameterisation; the polynomial/rational
parameterisation of `w` and `c` by `(α, v)` is the next layer.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open scoped BigOperators

/-- Solve one row equation at the pivot `l`. -/
noncomputable def pivotSolve {K : Type*} [Field K] {a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : K) (hw : w l ≠ 0) (yfree : Fin a → K) : Fin a → K :=
  fun r => if r = l then
    (c - ∑ r ∈ (Finset.univ.erase l), yfree r * w r) / w l
  else yfree r

/-- The solved row satisfies `∑ r, y r * w r = c`. -/
theorem pivotSolve_spec {K : Type*} [Field K] {a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : K) (hw : w l ≠ 0) (yfree : Fin a → K) :
    (∑ r, pivotSolve l w c hw yfree r * w r) = c := by
  classical
  let S : K := ∑ r ∈ (Finset.univ.erase l), yfree r * w r
  have hpivot : pivotSolve l w c hw yfree l * w l = c - S := by
    simp only [pivotSolve, if_pos]
    field_simp [hw]
    simp [S]
  have hfree : (∑ r ∈ (Finset.univ.erase l),
      pivotSolve l w c hw yfree r * w r) = S := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrl : r ≠ l := (Finset.mem_erase.mp hr).1
    simp [pivotSolve, hrl]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l)]
  rw [hfree, hpivot]
  ring

/-- Apply the pivot solve to all `q` rows. -/
noncomputable def chartParam {K : Type*} [Field K] {q a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : Fin q → K) (hw : w l ≠ 0)
    (yfree : Fin q → Fin a → K) : Fin q → Fin a → K :=
  fun i => pivotSolve l w (c i) hw (yfree i)

/-- Every row of the chart parameterisation satisfies its incidence equation. -/
theorem chartParam_spec {K : Type*} [Field K] {q a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : Fin q → K) (hw : w l ≠ 0)
    (yfree : Fin q → Fin a → K) :
    ∀ i, (∑ r, chartParam l w c hw yfree i r * w r) = c i := by
  intro i
  exact pivotSolve_spec l w (c i) hw (yfree i)

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.pivotSolve_spec
#print axioms Q1Paper.PaperV.chartParam_spec
