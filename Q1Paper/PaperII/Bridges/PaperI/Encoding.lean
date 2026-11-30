import Q1Paper.PaperII.Bridges.PaperI.API

/-!
Q1Paper/PaperII/Bridges/PaperI/Encoding.lean

The conversion between Paper I's row encoding of the compressed data and Paper II's pair encoding.

* `Mcol N A` — the compressed matrix `[N  A N]`, with columns split into the two halves by
  `Fin.addCases`.
* `Φ` — the column split `(Fin (k+k) → K) ≃ₗ (Fin k → K) × (Fin k → K)`.
* `Mcol_left`, `Mcol_right`, `Φ_apply` — the two halves and the value of `Φ` on a row.
* `Φ_vecMul` — `Φ (u * [N AN]) = (u * N, u * (A N))`, row by row.
* `map_rowSpace_Mcol` — the two encodings agree:
  `Φ '' rowSpace (L * [N AN]) = pairRowSpace (L * N) (L * (A * N))`.

Paper II's own objects — `t`, `DecOrder`, `IsFeasible` — live in
`Q1Paper/PaperII/Reduction/Definitions.lean`; this module must stay a pure bridge.

Paper II's spectral condition lives over `ℂ` (real design, complex ranks); the column-split lemmas
below are field-generic and are used at `K = ℂ`.
-/

open Module Matrix

namespace Q1Paper.PaperII

variable {K : Type*} [Field K]

/-! ### 1. The two encodings of the compressed data -/

/-- The compressed matrix `[N  A N]`, with columns indexed by `Fin (k + k)` and
split into the two halves by `Fin.addCases`. -/
def Mcol {n k : ℕ} (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin (k + k)) K :=
  fun i => Fin.addCases (fun j => N i j) (fun j => (A * N) i j)

/-- The column split `(Fin (k+k) → K) ≃ₗ (Fin k → K) × (Fin k → K)`, i.e. reading a
row of `[N  A N]` as a row pair. -/
noncomputable def Φ {k : ℕ} : ((Fin (k + k)) → K) ≃ₗ[K] ((Fin k → K) × (Fin k → K)) :=
  (LinearEquiv.funCongrLeft K K (finSumFinEquiv : Fin k ⊕ Fin k ≃ Fin (k + k))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k) K K)

/-- The left half of `Mcol`. -/
theorem Mcol_left {n k : ℕ} (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (j : Fin k) : Mcol N A i (Fin.castAdd k j) = N i j :=
  Fin.addCases_left j

/-- The right half of `Mcol`. -/
theorem Mcol_right {n k : ℕ} (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (j : Fin k) : Mcol N A i (Fin.natAdd k j) = (A * N) i j :=
  Fin.addCases_right j

/-- The value of `Φ` on a row. -/
theorem Φ_apply {k : ℕ} (g : Fin (k + k) → K) :
    Φ (K := K) g = ((fun j : Fin k => g (finSumFinEquiv (Sum.inl j))),
      (fun j : Fin k => g (finSumFinEquiv (Sum.inr j)))) := by
  apply Prod.ext <;> funext j <;> rfl

/-- **Row by row, the column split is the row pair.**  For a row vector `u`,
`Φ (u * Mcol N A) = (u * N, u * (A N))`. -/
theorem Φ_vecMul {n k : ℕ} (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (u : Fin n → K) :
    Φ (K := K) (u ᵥ* Mcol N A) = (u ᵥ* N, u ᵥ* (A * N)) := by
  rw [Φ_apply]
  apply Prod.ext
  · funext j
    show (u ᵥ* Mcol N A) (finSumFinEquiv (Sum.inl j)) = (u ᵥ* N) j
    simp only [Matrix.vecMul]
    rw [finSumFinEquiv_apply_left]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show u i * Mcol N A i (Fin.castAdd k j) = u i * N i j
    rw [Mcol_left]
  · funext j
    show (u ᵥ* Mcol N A) (finSumFinEquiv (Sum.inr j)) = (u ᵥ* (A * N)) j
    simp only [Matrix.vecMul]
    rw [finSumFinEquiv_apply_right]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show u i * Mcol N A i (Fin.natAdd k j) = u i * (A * N) i j
    rw [Mcol_right]

/-- **The two encodings agree.**  The row space of `L * [N  A N]`, read through the
column split, is the pair row space `row[L N  L A N]`. -/
theorem map_rowSpace_Mcol {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (q : Type*) [Fintype q]
    (L : Matrix q (Fin n) K) :
    Submodule.map (Φ (K := K)).toLinearMap (Q1Subspace.rowSpace (L * Mcol N A))
      = Q1Paper.pairRowSpace (L * N) (L * (A * N)) := by
  have hrow : ∀ i : q, Φ (K := K) ((L * Mcol N A) i) = ((L * N) i, (L * (A * N)) i) := by
    intro i
    show Φ (K := K) ((L i) ᵥ* Mcol N A) = ((L * N) i, (L * (A * N)) i)
    rw [Φ_vecMul]
    rfl
  rw [Q1Subspace.rowSpace, Submodule.map_span]
  have himg : (fun x : (Fin (k + k) → K) => (Φ (K := K)).toLinearMap x) ''
      Set.range (fun i : q => (L * Mcol N A) i)
      = Set.range (fun i : q => ((L * N) i, (L * (A * N)) i)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hrow i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(L * Mcol N A) i, ⟨i, rfl⟩, hrow i⟩
  rw [himg]
  rfl

end Q1Paper.PaperII
