import Q1Paper.PaperII.Bridges.PaperI.Encoding

/-!
Q1Paper/PaperII/Reduction/Definitions.lean

Paper II's own objects, as opposed to the bridge to Paper I.

* `t W₀ W` — the paper's quotient dimension `t = dim (W/W₀)`.
* `t_eq_finrank_sub` — `t = dim W − dim W₀` for `W₀ ≤ W`.
* `t_le_iff` — `t ≤ r ↔ dim W ≤ dim W₀ + r`, the hypothesis form of Claim 4.
* `DecOrder` — Paper II's decision predicate, read through `PaperI.DECℂ`.
* `IsFeasible` — feasibility of a subspace `W ≤ F × F`, and
  `isFeasible_pairRowSpace_iff`, which identifies it with the two compressed conditions.

These used to sit in `Bridges/PaperI/Encoding.lean`, next to the encoding lemmas.  They belong
here: `t`, feasibility and the decision predicate are Paper II's mathematics, not Paper I's
interface, and the bridge should carry only the conversion between the two encodings.
-/

open Module Matrix

namespace Q1Paper.PaperII

variable {K : Type*} [Field K]

/-! ### 1. The quotient dimension `t = dim (W/W₀)` -/

section Quotient

variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **The paper's `t = dim (W/W₀)`**, the quotient dimension of the sandwich. -/
noncomputable def t (W₀ W : Submodule K E) : ℕ :=
  finrank K (↥W ⧸ W₀.comap W.subtype)

/-- **`t = dim W − dim W₀`** for `W₀ ≤ W`. -/
theorem t_eq_finrank_sub {W₀ W : Submodule K E} (h : W₀ ≤ W) :
    t W₀ W = finrank K ↥W - finrank K ↥W₀ := by
  have hq := Submodule.finrank_quotient_add_finrank (R := K) (M := ↥W)
    (W₀.comap W.subtype)
  have hdim : finrank K ↥(W₀.comap W.subtype) = finrank K ↥W₀ :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe h)
  rw [t]
  omega

/-- **`t ≤ r` is the dimension bound of Claim 4**: for `W₀ ≤ W`,
`t W₀ W ≤ r ↔ dim W ≤ dim W₀ + r`. -/
theorem t_le_iff {W₀ W : Submodule K E} (h : W₀ ≤ W) {r : ℕ} :
    t W₀ W ≤ r ↔ finrank K ↥W ≤ finrank K ↥W₀ + r := by
  rw [t_eq_finrank_sub h]
  have hmono : finrank K ↥W₀ ≤ finrank K ↥W := Submodule.finrank_mono h
  omega

end Quotient

/-! ### 2. Paper II's decision predicate -/

/-- **Paper II's decision predicate**: a real observer block, ranks over `ℂ`.  This
is `PaperI.DECℂ`, given a Paper II-local name so that the claims table can refer to
it without ambiguity with Paper I's `DEC` (which quantifies over the real field). -/
abbrev DecOrder {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (r : ℕ) : Prop :=
  Q1Paper.PaperI.DECℂ C A L0 r

/-! ### 3. Feasibility of a subspace -/

section Feasible

variable {F : Type*} [AddCommGroup F] [Module K F]

/-- **Paper II's feasibility predicate on `W`**: the algebraic condition
`π₂ W ≤ π₁ W` and the spectral condition `dim (π_λ W) = dim (π₁ W)` for every `λ`.
For `W = pairRowSpace H H_A` this is exactly the pair of compressed conditions
(`isFeasible_pairRowSpace_iff`). -/
def IsFeasible (W : Submodule K (F × F)) : Prop :=
  Q1Subspace.pi2 W ≤ Q1Subspace.pi1 W ∧
    ∀ lam : K, finrank K ↥(Q1Subspace.piLam lam W) = finrank K ↥(Q1Subspace.pi1 W)

/-- **Feasibility is the pair of compressed conditions** (Claim 5). -/
theorem isFeasible_pairRowSpace_iff {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    IsFeasible (Q1Paper.pairRowSpace H HA) ↔
      PaperI.compressedAlgebraic H HA ∧ PaperI.compressedSpectral H HA := by
  have h := Q1Paper.claim5_conditions_depend_on_W (K := K) H HA
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h.1.mpr h1, h.2.mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h.1.mp h1, h.2.mp h2⟩

end Feasible

end Q1Paper.PaperII
