import Q1Paper.PaperV.Models.PrescribedRows.FixedRowFibre

/-!
Q1Paper/PaperV/Models/PrescribedRows/FixedRowFibreDim.lean

§V-E, Theorem 28 (**the dimension of the fixed-row fibre**: `r · dim(T ⊓ U)`).

The fibre itself is a product of `r` cosets of `T ⊓ U` (`FixedRowFibre.lean`,
`fixedRowFibre_eq_coset`); this file supplies its direction and its dimension, mirroring
`ExpandedAllRowsFree/Fibre/Dimension.lean`.

* `fixedRowDir` — the direction: prescribed block `0`, free block in `(T ⊓ U)^r`.
* `mem_fixedRowDir` — its membership rule.
* `fixedRowDirEquiv` — the direction is `Fin r → ↥(T ⊓ U)`, row by row.
* `finrank_fixedRowDir` — **the paper's `r a = (q - r₀) a`**.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open Submodule

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module K E]

/-- **The direction of the fixed-row fibre**: the prescribed block is zero, and the free block lies
in `(T ⊓ U)^r`.  This is the subspace a point of the fibre generates it by. -/
def fixedRowDir {r0 r : ℕ} (T U : Submodule K E) : Submodule K ((Fin r0 → E) × (Fin r → E)) where
  carrier := {G | G.1 = 0 ∧ ∀ i, G.2 i ∈ T ⊓ U}
  zero_mem' := ⟨rfl, fun i => zero_mem _⟩
  add_mem' := by
    rintro G H ⟨hG1, hG2⟩ ⟨hH1, hH2⟩
    refine ⟨?_, fun i => add_mem (hG2 i) (hH2 i)⟩
    have h1 : (G + H).1 = G.1 + H.1 := rfl
    rw [h1, hG1, hH1, add_zero]
  smul_mem' := by
    rintro c G ⟨hG1, hG2⟩
    refine ⟨?_, fun i => ?_⟩
    · have h1 : (c • G).1 = c • G.1 := rfl
      rw [h1, hG1, smul_zero]
    · simpa using (T ⊓ U).smul_mem c (hG2 i)

@[simp]
theorem mem_fixedRowDir {r0 r : ℕ} {T U : Submodule K E} {G : (Fin r0 → E) × (Fin r → E)} :
    G ∈ fixedRowDir (r0 := r0) (r := r) T U ↔ G.1 = 0 ∧ ∀ i, G.2 i ∈ T ⊓ U :=
  Iff.rfl

/-- Row by row, the direction is `Fin r → ↥(T ⊓ U)`. -/
noncomputable def fixedRowDirEquiv {r0 r : ℕ} (T U : Submodule K E) :
    ↥(fixedRowDir (r0 := r0) (r := r) T U) ≃ₗ[K] (Fin r → ↥(T ⊓ U)) where
  toFun G := fun i => ⟨G.1.2 i, (G.2).2 i⟩
  invFun g := ⟨(0, fun i => (g i : E)), ⟨rfl, fun i => (g i).2⟩⟩
  map_add' G H := by
    funext i
    rfl
  map_smul' c G := by
    funext i
    rfl
  left_inv G := by
    apply Subtype.ext
    apply Prod.ext
    · exact (G.2).1.symm
    · funext i
      rfl
  right_inv g := by
    funext i
    apply Subtype.ext
    rfl

/-- **Theorem 28 (dimension).**  The direction of the fixed-row fibre has dimension `r · dim (T ⊓ U)`,
the paper's `r a = (q - r₀) a`. -/
theorem finrank_fixedRowDir {r0 r : ℕ} (T U : Submodule K E) [FiniteDimensional K E] :
    Module.finrank K ↥(fixedRowDir (r0 := r0) (r := r) T U)
      = r * Module.finrank K ↥(T ⊓ U) := by
  rw [LinearEquiv.finrank_eq (fixedRowDirEquiv (r0 := r0) (r := r) T U),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp

end Q1Paper.PaperV
