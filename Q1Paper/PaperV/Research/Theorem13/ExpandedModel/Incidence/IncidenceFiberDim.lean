import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/IncidenceFiberDim.lean

The linear-algebra half of the incidence-fiber dimension count in Paper V, Theorem 13:
for a fixed nonzero vector `w : Fin a → ℂ`, the space of `q × a` matrices `Y` whose row
combination `Y * w` vanishes has dimension `q * (a - 1)`.

Concretely, the map `Y ↦ (i ↦ ∑ j, Y i j * w j)` is a surjective linear map from
`Fin q → Fin a → ℂ` onto `Fin q → ℂ` (surjective because `w ≠ 0`), so rank-nullity gives
the kernel dimension.

This is the `Mv ≠ 0` fiber dimension `qa - q` of the paper, before the geometric step.

No `sorry`, no custom axiom.
-/

open Module

namespace Q1Paper.PaperV

/-- Row-wise combination with a fixed vector `w`. -/
noncomputable def rowEval {q a : ℕ} (w : Fin a → ℂ) :
    (Fin q → Fin a → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun Y i := ∑ j, Y i j * w j
  map_add' Y Z := by
    funext i
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c Y := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

/-- `rowEval w` is surjective when `w ≠ 0`. -/
theorem rowEval_surjective {q a : ℕ} {w : Fin a → ℂ} (hw : w ≠ 0) :
    Function.Surjective (rowEval (q := q) w) := by
  classical
  obtain ⟨j0, hj0⟩ : ∃ j0, w j0 ≠ 0 := by
    by_contra h
    apply hw
    funext j
    exact not_not.mp (not_exists.mp h j)
  intro z
  refine ⟨fun i j => if j = j0 then z i / w j0 else 0, ?_⟩
  funext i
  simp [rowEval, hj0, Finset.sum_ite_eq']

/-- The fiber dimension `qa - q = q * (a - 1)` of the incidence map. -/
theorem finrank_ker_rowEval {q a : ℕ} {w : Fin a → ℂ} (hw : w ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (rowEval (q := q) w)) = q * (a - 1) := by
  classical
  have hsurj := rowEval_surjective (q := q) hw
  have hrange : LinearMap.range (rowEval (q := q) w) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank ℂ (LinearMap.range (rowEval (q := q) w)) = q := by
    rw [hrange, finrank_top]
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_fin]
  have hdom : Module.finrank ℂ (Fin q → Fin a → ℂ) = q * a := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker (rowEval (q := q) w)
  have hmul : q * a - q = q * (a - 1) := by
    rw [Nat.mul_sub_left_distrib]
    simp
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := Nat.eq_zero_of_not_pos h
    subst this
    exact hw (by funext j; exact Fin.elim0 j)
  omega

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.rowEval_surjective
#print axioms Q1Paper.PaperV.finrank_ker_rowEval
