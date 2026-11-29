import Mathlib

/-!
Q1Paper/PaperV/AwayEval.lean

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

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.awayLift
#print axioms Q1Paper.PaperV.awayLift_eq
