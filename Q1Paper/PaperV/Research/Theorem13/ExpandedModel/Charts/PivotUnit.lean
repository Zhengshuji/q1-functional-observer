import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/PivotUnit.lean

Pivot solving over a commutative ring when the pivot is a unit (not necessarily a field).
This is the form needed for the `Localization.Away` chart, where the pivot column is inverted but
the ambient ring is not a field.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open scoped BigOperators

/-- Solve one row equation at a pivot which is a unit. -/
noncomputable def pivotSolveUnit {K : Type*} [CommRing K] {a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : K) (hw : IsUnit (w l)) (yfree : Fin a → K) : Fin a → K :=
  fun r => if r = l then
    (↑(hw.unit)⁻¹ : K) * (c - ∑ r ∈ (Finset.univ.erase l), yfree r * w r)
  else yfree r

/-- The unit-pivot solution satisfies `∑ r, y r * w r = c`. -/
theorem pivotSolveUnit_spec {K : Type*} [CommRing K] {a : ℕ} (l : Fin a)
    (w : Fin a → K) (c : K) (hw : IsUnit (w l)) (yfree : Fin a → K) :
    (∑ r, pivotSolveUnit l w c hw yfree r * w r) = c := by
  classical
  let S : K := ∑ r ∈ (Finset.univ.erase l), yfree r * w r
  have hu : (↑hw.unit : K) = w l := hw.unit_spec
  have hpivot : pivotSolveUnit l w c hw yfree l * w l = c - S := by
    simp only [pivotSolveUnit, ite_eq_left]
    dsimp only [S]
    have hw_eq : w l = (↑hw.unit : K) := hu.symm
    calc (↑(hw.unit)⁻¹ : K) * (c - S) * w l
        = (↑(hw.unit)⁻¹ : K) * (c - S) * ↑hw.unit := by
          exact congrArg (fun z => (↑(hw.unit)⁻¹ : K) * (c - S) * z) hw_eq
      _ = (↑(hw.unit)⁻¹ * ↑hw.unit) * (c - S) := by ring
      _ = 1 * (c - S) := by rw [Units.inv_mul]
      _ = c - S := one_mul _
  have hfree : (∑ r ∈ (Finset.univ.erase l),
      pivotSolveUnit l w c hw yfree r * w r) = S := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrl : r ≠ l := (Finset.mem_erase.mp hr).1
    simp [pivotSolveUnit, hrl]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l)]
  rw [hfree, hpivot]
  ring

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.pivotSolveUnit_spec
