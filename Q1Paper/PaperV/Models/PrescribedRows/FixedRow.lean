import Mathlib

/-!
Q1Paper/PaperV/Models/PrescribedRows/FixedRow.lean

The fixed-row (prescribed `L_0`) layer of Theorem 13′: the fixed-row reduced pencil
`P0^red(α)`, the incidence space `A0^ker`, and the degenerate branch
`A0^ker = A^1 ⇒ uniform badness`.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open Matrix

variable {r0 r a d' k : ℕ}

/-- The fixed-row reduced pencil `(α H0 - HA0) V⁺`. -/
noncomputable def fixedP0red (H0 HA0 : Matrix (Fin r0) (Fin k) ℂ)
    (Vp : Matrix (Fin k) (Fin d') ℂ) (α : ℂ) : Matrix (Fin r0) (Fin d') ℂ :=
  (α • H0 - HA0) * Vp

/-- The fixed-row incidence space `A0^ker`. -/
noncomputable def A0ker (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ) : Set ℂ :=
  {α | ∃ v : Fin d' → ℂ, v ≠ 0 ∧ P0 α *ᵥ v = 0 ∧
    (α • X - B0) *ᵥ v = 0 ∧ M *ᵥ v = 0}

/-- Uniform badness at a fixed `α`: every free-row point has a common kernel vector. -/
def UniformBad (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ) (α : ℂ) : Prop :=
  ∀ Y : Matrix (Fin r) (Fin a) ℂ, ∃ v : Fin d' → ℂ, v ≠ 0 ∧
    P0 α *ᵥ v = 0 ∧ (α • X - B0 - Y * M) *ᵥ v = 0

/-- If every `α` lies in `A0^ker`, then any fixed `α0` is uniformly bad. -/
theorem uniformBad_of_A0ker_univ (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ)
    (h : ∀ α, α ∈ A0ker P0 X B0 M) (α0 : ℂ) : UniformBad P0 X B0 M α0 := by
  intro Y
  obtain ⟨v, hv, hP, hX, hM⟩ := h α0
  refine ⟨v, hv, hP, ?_⟩
  have hXB : (α0 • X) *ᵥ v - B0 *ᵥ v = 0 := by
    simpa [Matrix.sub_mulVec] using hX
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hXB, ← Matrix.mulVec_mulVec, hM,
    Matrix.mulVec_zero]
  simp

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.uniformBad_of_A0ker_univ
