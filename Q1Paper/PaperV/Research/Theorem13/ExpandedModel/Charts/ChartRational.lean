import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartParam
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartIndex

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartRational.lean

Indexing utilities for the rational incidence chart:
given a pivot `j0 : Fin d'`, `vIndexOf` maps `j ≠ j0` to `Fin (d'-1)` so that
`j0.succAbove (vIndexOf ... j) = j` after the canonical cast.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- The free coordinate index of `v_j` in the projective chart `v_{j0}=1`. -/
noncomputable def vIndexOf {d' : ℕ} (j0 : Fin d') (h : 1 ≤ d')
    (j : Fin d') (hj : j ≠ j0) : Fin (d' - 1) :=
  let hn : (d' - 1) + 1 = d' := Nat.sub_add_cancel h
  let p : Fin ((d' - 1) + 1) := j0.cast hn.symm
  let x : { y : Fin ((d' - 1) + 1) // y ≠ p } :=
    ⟨j.cast hn.symm, by
      intro hx
      apply hj
      exact Fin.cast_injective hn.symm hx⟩
  (finSuccAboveEquiv p).symm x

/-- `vIndexOf` is a right inverse of `succAbove` (after the canonical cast). -/
theorem vIndexOf_spec {d' : ℕ} (j0 : Fin d') (h : 1 ≤ d')
    (j : Fin d') (hj : j ≠ j0) :
    let hn : (d' - 1) + 1 = d' := Nat.sub_add_cancel h
    (j0.cast hn.symm).succAbove (vIndexOf j0 h j hj) = j.cast hn.symm := by
  dsimp [vIndexOf]
  let hn : (d' - 1) + 1 = d' := Nat.sub_add_cancel h
  let p : Fin ((d' - 1) + 1) := j0.cast hn.symm
  let x : { y : Fin ((d' - 1) + 1) // y ≠ p } :=
    ⟨j.cast hn.symm, by
      intro hx
      apply hj
      exact Fin.cast_injective hn.symm hx⟩
  have heq := (finSuccAboveEquiv p).apply_symm_apply x
  exact congrArg Subtype.val heq

/-- Build a `v` with `v_{j0}=1` from its `d'-1` free coordinates (aligned to `Fin (n+1)`). -/
noncomputable def vOfFree {K : Type*} [One K] {n : ℕ} (j0 : Fin (n + 1))
    (vFree : Fin n → K) : Fin (n + 1) → K :=
  Fin.insertNth j0 1 vFree

@[simp] theorem vOfFree_self {K : Type*} [One K] {n : ℕ} (j0 : Fin (n + 1))
    (vFree : Fin n → K) : vOfFree j0 vFree j0 = 1 := by
  simp [vOfFree, Fin.insertNth_apply_same]

@[simp] theorem vOfFree_succAbove {K : Type*} [One K] {n : ℕ} (j0 : Fin (n + 1))
    (vFree : Fin n → K) (i : Fin n) :
    vOfFree j0 vFree (j0.succAbove i) = vFree i := by
  simp [vOfFree, Fin.insertNth_apply_succAbove]

/-- Any `v` with `v_{j0}=1` is recovered from its free coordinates. -/
theorem vOfFree_extract {K : Type*} [One K] {n : ℕ} (j0 : Fin (n + 1)) (v : Fin (n + 1) → K)
    (hv : v j0 = 1) :
    vOfFree j0 (fun i => v (j0.succAbove i)) = v := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove j0 j with rfl | ⟨i, rfl⟩
  · rw [vOfFree_self]
    exact hv.symm
  · simp

/-- Version of `vOfFree` for an arbitrary `d'` (with the canonical cast to `(d'-1)+1`). -/
noncomputable def vOfFree' {K : Type*} [One K] {d' : ℕ} (hd : 1 ≤ d')
    (j0 : Fin d') (vFree : Fin (d' - 1) → K) : Fin d' → K :=
  let hn : (d' - 1) + 1 = d' := Nat.sub_add_cancel hd
  fun j => vOfFree (j0.cast hn.symm) vFree (j.cast hn.symm)

@[simp] theorem vOfFree'_self {K : Type*} [One K] {d' : ℕ} (hd : 1 ≤ d')
    (j0 : Fin d') (vFree : Fin (d' - 1) → K) : vOfFree' hd j0 vFree j0 = 1 := by
  simp [vOfFree']

/-- Read the free coordinates of `v` (with `v_{j0}=1`). -/
noncomputable def extractVFree' {K : Type*} {d' : ℕ} (hd : 1 ≤ d')
    (j0 : Fin d') (v : Fin d' → K) : Fin (d' - 1) → K :=
  let hn : (d' - 1) + 1 = d' := Nat.sub_add_cancel hd
  fun i => v (Fin.cast hn ((j0.cast hn.symm).succAbove i))

/-- `vOfFree'` is a left inverse of `extractVFree'` on the chart `v_{j0}=1`. -/
theorem vOfFree'_extract {K : Type*} [One K] {d' : ℕ} (hd : 1 ≤ d')
    (j0 : Fin d') (v : Fin d' → K) (hv : v j0 = 1) :
    vOfFree' hd j0 (extractVFree' hd j0 v) = v := by
  funext j
  let hn : (d' - 1) + 1 = d' := Nat.sub_add_cancel hd
  let v' : Fin ((d' - 1) + 1) → K := fun x => v (Fin.cast hn x)
  have hv' : v' (j0.cast hn.symm) = 1 := by
    simpa [v'] using hv
  have h := vOfFree_extract (K := K) (n := d' - 1) (j0 := j0.cast hn.symm) (v := v') hv'
  have hj := congrFun h (j.cast hn.symm)
  simpa [vOfFree', extractVFree', v', hn] using hj

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.vIndexOf_spec
#print axioms Q1Paper.PaperV.vOfFree_extract
