import Mathlib
import Q1Paper.PaperV.ChartParam
import Q1Paper.PaperV.ChartIndex

/-!
Q1Paper/PaperV/ChartRational.lean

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

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.vIndexOf_spec
