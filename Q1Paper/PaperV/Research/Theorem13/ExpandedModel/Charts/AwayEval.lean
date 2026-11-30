import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ParamField

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/AwayEval.lean

Evaluation of an `Away` localization at a point where the inverted element is nonzero.
Unlike the full fraction field, `Localization.Away s` admits a ring homomorphism to `ℂ` whenever
`s` evaluates nonzero; this is the correct specialization domain for Theorem 13.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- Evaluate `Localization.Away s` at a point where `s` does not vanish. -/
noncomputable def awayLift {R : Type*} [CommRing R] (s : R) (φ : R →+* ℂ)
    (h : φ s ≠ 0) : Localization.Away s →+* ℂ :=
  IsLocalization.lift (M := Submonoid.powers s) (S := Localization.Away s) (g := φ) (by
    rintro ⟨_, ⟨n, rfl⟩⟩
    rw [map_pow]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero n h))

/-- The lift agrees with `φ` on the base ring. -/
theorem awayLift_eq {R : Type*} [CommRing R] (s : R) (φ : R →+* ℂ) (h : φ s ≠ 0)
    (x : R) : awayLift s φ h (algebraMap R (Localization.Away s) x) = φ x :=
  IsLocalization.lift_eq (M := Submonoid.powers s) (S := Localization.Away s) (g := φ) _ x

/-- The canonical map from `Away s` to the full fraction field. -/
noncomputable def awayToFrac {N : ℕ} (s : Param ℂ N) (hs : s ≠ 0) :
    Localization.Away s →+* ParamFrac ℂ N :=
  IsLocalization.lift (M := Submonoid.powers s) (S := Localization.Away s)
    (g := algebraMap (Param ℂ N) (ParamFrac ℂ N)) (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero n (by
        intro h
        exact hs (IsFractionRing.injective (Param ℂ N) (ParamFrac ℂ N) (by simpa using h)))))

/-- `awayToFrac` agrees with the base map. -/
theorem awayToFrac_eq {N : ℕ} (s : Param ℂ N) (hs : s ≠ 0) (x : Param ℂ N) :
    awayToFrac s hs (algebraMap (Param ℂ N) (Localization.Away s) x) =
      algebraMap (Param ℂ N) (ParamFrac ℂ N) x :=
  IsLocalization.lift_eq (M := Submonoid.powers s) (S := Localization.Away s)
    (g := algebraMap (Param ℂ N) (ParamFrac ℂ N)) _ x

/-- `awayToFrac` sends complex constants to complex constants. -/
@[simp] theorem awayToFrac_algebraMap {N : ℕ} (s : Param ℂ N) (hs : s ≠ 0) (c : ℂ) :
    awayToFrac s hs (algebraMap ℂ (Localization.Away s) c) =
      algebraMap ℂ (ParamFrac ℂ N) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (Param ℂ N) (Localization.Away s)]
  rw [awayToFrac_eq]
  rw [← IsScalarTower.algebraMap_apply ℂ (Param ℂ N) (ParamFrac ℂ N)]

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.awayLift
#print axioms Q1Paper.PaperV.awayLift_eq
#print axioms Q1Paper.PaperV.awayToFrac_eq
