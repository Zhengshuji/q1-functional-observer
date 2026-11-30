import Q1Paper.PaperV.Models.PrescribedRows.FixedRow

/-!
Q1Paper/PaperV/Models/PrescribedRows/FixedRowA0ker.lean

§V-E, Theorem 29, first layer (**`A₀^ker` is the non-injectivity locus of the stacked fixed-row
pencil map**).

`A0ker` in `FixedRow.lean` is stated existentially: `α ∈ A₀^ker` iff some `v ≠ 0` is killed by the
three blocks `P0 α`, `α X - B0` and `M`.  The paper uses the equivalent rank form: the stacked
matrix `[P0 α; α X - B0; M]` drops rank.  This file supplies the linear map whose kernel is exactly
that common kernel, which is the object both forms talk about:

* `A0kerLM` — `v ↦ (P0 α v, (α X - B0) v, M v)`;
* `A0kerLM_apply` — its value (definitional);
* `mem_A0ker_iff_ne_bot` — `α ∈ A₀^ker` iff the kernel is nontrivial;
* `mem_A0ker_iff_not_injective` — iff the map is not injective.

The rank inequality `finrank (range) < d'` is the same statement through
`LinearMap.finrank_range_add_finrank_ker`; it is recorded in the next layer together with the
`A₀^ker = 𝔸¹` / finite dichotomy, since that is where the dimension bookkeeping is used.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open Matrix

variable {r0 r a d' : ℕ}

/-- **The stacked fixed-row pencil, as a linear map.**  `v` is sent to the triple
`(P0 α *ᵥ v, (α X - B0) *ᵥ v, M *ᵥ v)`; its kernel is the set of vectors killed by all three
blocks, i.e. the kernel of the stacked matrix `[P0 α; α X - B0; M]`. -/
noncomputable def A0kerLM (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ) (α : ℂ) :
    (Fin d' → ℂ) →ₗ[ℂ] ((Fin r0 → ℂ) × (Fin r → ℂ) × (Fin a → ℂ)) where
  toFun v := (P0 α *ᵥ v, ((α • X - B0) *ᵥ v, M *ᵥ v))
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · simp only [Matrix.mulVec_add]
    · refine Prod.ext ?_ ?_
      · simp only [Matrix.mulVec_add]
      · simp only [Matrix.mulVec_add]
  map_smul' c v := by
    refine Prod.ext ?_ ?_
    · simp only [Matrix.mulVec_smul]
    · refine Prod.ext ?_ ?_
      · simp only [Matrix.mulVec_smul]
      · simp only [Matrix.mulVec_smul]

@[simp]
theorem A0kerLM_apply (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ) (α : ℂ)
    (v : Fin d' → ℂ) :
    A0kerLM P0 X B0 M α v = (P0 α *ᵥ v, ((α • X - B0) *ᵥ v, M *ᵥ v)) :=
  rfl

/-- **Theorem 29 (L1, kernel form).**  `α` lies in `A₀^ker` exactly when the stacked map has a
nontrivial kernel. -/
theorem mem_A0ker_iff_ne_bot (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ) (α : ℂ) :
    α ∈ A0ker P0 X B0 M ↔ (A0kerLM P0 X B0 M α).ker ≠ ⊥ := by
  constructor
  · rintro ⟨v, hv, hP, hX, hM⟩ hbot
    have hmem : v ∈ (A0kerLM P0 X B0 M α).ker := by
      simp [LinearMap.mem_ker, hP, hX, hM]
    rw [hbot] at hmem
    exact hv (by simpa using hmem)
  · intro hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv' : A0kerLM P0 X B0 M α v = 0 := hv
    refine ⟨v, hv0, ?_, ?_, ?_⟩
    · simpa using congrArg Prod.fst hv'
    · simpa using congrArg (fun p : (Fin r → ℂ) × (Fin a → ℂ) => p.1) (congrArg Prod.snd hv')
    · simpa using congrArg (fun p : (Fin r → ℂ) × (Fin a → ℂ) => p.2) (congrArg Prod.snd hv')

/-- **Theorem 29 (L1, injectivity form).**  `α` lies in `A₀^ker` exactly when the stacked map is
not injective. -/
theorem mem_A0ker_iff_not_injective (P0 : ℂ → Matrix (Fin r0) (Fin d') ℂ)
    (X B0 : Matrix (Fin r) (Fin d') ℂ) (M : Matrix (Fin a) (Fin d') ℂ) (α : ℂ) :
    α ∈ A0ker P0 X B0 M ↔ ¬ Function.Injective (A0kerLM P0 X B0 M α) := by
  rw [mem_A0ker_iff_ne_bot]
  exact not_congr (LinearMap.ker_eq_bot)

end Q1Paper.PaperV
