import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartParam.lean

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
    (w : Fin a → K) (c : K) (_hw : w l ≠ 0) (yfree : Fin a → K) : Fin a → K :=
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
    simp only [pivotSolve, ite_eq_left]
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

/-- **Uniqueness of the pivot solution.**  Two rows with the same sum `c` and the same free
coordinates agree everywhere. -/
theorem pivotSolve_eq_of_sum_eq {K : Type*} [Field K] {a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : K) (hw : w l ≠ 0) {Y Z : Fin a → K}
    (hY : (∑ r, Y r * w r) = c) (hZ : (∑ r, Z r * w r) = c)
    (hfree : ∀ r, r ≠ l → Y r = Z r) : Y = Z := by
  classical
  funext r
  by_cases hr : r = l
  · rw [hr]
    have hsingle : (∑ x, (Y x - Z x) * w x) = (Y l - Z l) * w l := by
      apply Finset.sum_eq_single l
      · intro x _ hxl
        rw [hfree x hxl, sub_self, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ l) hnot
    have hzero : (∑ x, (Y x - Z x) * w x) = 0 := by
      have hsub : (∑ x, (Y x - Z x) * w x) =
          (∑ x, Y x * w x) - ∑ x, Z x * w x := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hsub, hY, hZ, sub_self]
    rw [hsingle] at hzero
    have : Y l - Z l = 0 := (mul_eq_zero.mp hzero).resolve_right hw
    exact sub_eq_zero.mp this
  · exact hfree r hr

/-- **Surjectivity of the pivot chart.**  If a row `Y` satisfies `∑ r, Y r * w r = c` and
`w l ≠ 0`, then it is recovered from its free coordinates by `pivotSolve`. -/
theorem pivotSolve_surjective {K : Type*} [Field K] {a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : K) (hw : w l ≠ 0) (Y : Fin a → K)
    (hY : (∑ r, Y r * w r) = c) :
    pivotSolve l w c hw (fun r => if r = l then 0 else Y r) = Y := by
  classical
  funext r
  by_cases hr : r = l
  · rw [hr]
    simp only [pivotSolve, ite_eq_left]
    have hfree : (∑ x ∈ Finset.univ.erase l, (if x = l then 0 else Y x) * w x) =
        ∑ x ∈ Finset.univ.erase l, Y x * w x := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
      simp [hxl]
    rw [hfree]
    have hsplit : c = Y l * w l + ∑ x ∈ Finset.univ.erase l, Y x * w x := by
      rw [← hY, ← Finset.sum_erase_add _ _ (Finset.mem_univ l)]
      ring
    rw [hsplit]
    field_simp [hw]
    ring
  · simp [pivotSolve, hr]

/-- **Chart surjectivity.**  Any matrix `Y` satisfying all row equations is recovered by
`chartParam` from its free entries. -/
theorem chartParam_surjective {K : Type*} [Field K] {q a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : Fin q → K) (hw : w l ≠ 0) (Y : Fin q → Fin a → K)
    (hY : ∀ i, (∑ r, Y i r * w r) = c i) :
    chartParam l w c hw (fun i r => if r = l then 0 else Y i r) = Y := by
  funext i
  exact pivotSolve_surjective l w (c i) hw (Y i) (hY i)

/-- Every row of the chart parameterisation satisfies its incidence equation. -/
theorem chartParam_spec {K : Type*} [Field K] {q a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : Fin q → K) (hw : w l ≠ 0)
    (yfree : Fin q → Fin a → K) :
    ∀ i, (∑ r, chartParam l w c hw yfree i r * w r) = c i := by
  intro i
  exact pivotSolve_spec l w (c i) hw (yfree i)

section MatrixIdentity

variable {K : Type*} [Field K] {q a d' : ℕ}

/-- The vector `M v` in the incidence equation. -/
noncomputable def chartW (M : Fin a → Fin d' → K) (v : Fin d' → K) : Fin a → K :=
  fun r => ∑ j, M r j * v j

/-- The vector `(α X - B₀) v` in the incidence equation. -/
noncomputable def chartC (X B0 : Fin q → Fin d' → K) (α : K) (v : Fin d' → K) :
    Fin q → K :=
  fun i => ∑ j, (α * X i j - B0 i j) * v j

/-- Row identity `(αX - B₀) v = Y (M v)` for the chart parameterisation. -/
theorem chartParam_row_identity (X B0 : Fin q → Fin d' → K)
    (M : Fin a → Fin d' → K) (l : Fin a) (α : K) (v : Fin d' → K)
    (hw : chartW M v l ≠ 0) (yfree : Fin q → Fin a → K) :
    ∀ i, chartC X B0 α v i =
      ∑ r, chartParam l (chartW M v) (chartC X B0 α v) hw yfree i r * chartW M v r := by
  intro i
  exact (chartParam_spec l (chartW M v) (chartC X B0 α v) hw yfree i).symm

/-- Incidence form: `(αX - B₀ - Y M) v = 0` row by row. -/
theorem chartParam_incidence (X B0 : Fin q → Fin d' → K)
    (M : Fin a → Fin d' → K) (l : Fin a) (α : K) (v : Fin d' → K)
    (hw : chartW M v l ≠ 0) (yfree : Fin q → Fin a → K) :
    ∀ i, chartC X B0 α v i -
      ∑ r, chartParam l (chartW M v) (chartC X B0 α v) hw yfree i r * chartW M v r = 0 := by
  intro i
  rw [chartParam_row_identity X B0 M l α v hw yfree i, sub_self]

end MatrixIdentity

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.pivotSolve_spec
#print axioms Q1Paper.PaperV.pivotSolve_eq_of_sum_eq
#print axioms Q1Paper.PaperV.pivotSolve_surjective
#print axioms Q1Paper.PaperV.chartParam_spec
#print axioms Q1Paper.PaperV.chartParam_surjective
#print axioms Q1Paper.PaperV.chartParam_row_identity
#print axioms Q1Paper.PaperV.chartParam_incidence
