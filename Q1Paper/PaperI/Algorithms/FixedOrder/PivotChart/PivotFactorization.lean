import Q1Paper.PaperI.Reduction.Subspace.RankFactorization

/-!
Q1Paper/PaperI/Algorithms/FixedOrder/PivotChart/PivotFactorization.lean

**Pivot-preserving rank factorisation.**

`exists_rank_factorization_of_rank` in `Reduction/Subspace/RankFactorization.lean` proves that a
matrix `H` of rank `ω` factors as `H = X * B` with one-sided inverses, and its proof internally
proves that the pivot columns of `B` are the identity — but the pivot index is not part of the
conclusion, so a consumer cannot see the normalisation the chart uses.

This file makes that data explicit: `PivotFactorization H` carries the pivot map `pivot`, states
that `X` is exactly the pivot columns of `H` (hence has rank `ω`), and states
`B.submatrix id pivot = 1`.  It is the first layer of the bridge

    PhiPoint  →  PivotChart  →  ETRSystem

from the proof of the compressed-level equivalence (`ChartComplete.PhiPoint`, which carries `B`
and `X_L` as fields) to the algorithm's variable envelope, where `B` is eliminated through the
rank-consistency system and only `X, G, x` remain as real variables.  See
`docs/architecture/FORMALIZATION_SCOPE.md` and `docs/paper_i/ALGORITHM_CORRECTNESS.md`.

The construction is the one already in `RankFactorization.lean`; only the packaging is new, so no
existing declaration or proof changes.
-/

namespace Q1Paper.PaperI.PivotChart

open Matrix
open Q1Paper.PaperI (exists_det_submatrix_ne_zero_of_rank)
open Q1Paper.PaperI.RankFactorization (exists_factor_through_cols)

variable {K : Type*} [Field K]

/-- A rank factorisation of `H` that remembers its pivot columns and the normalisation of `B` on
them.  `X` is the pivot-column block of `H` (full column rank `ω`), and `B` is the identity on
those columns. -/
structure PivotFactorization {m k ω : ℕ} (H : Matrix (Fin m) (Fin k) K) where
  /-- the pivot columns of `H` -/
  pivot : Fin ω → Fin k
  /-- the left factor, equal to the pivot columns of `H` -/
  X : Matrix (Fin m) (Fin ω) K
  /-- the right factor -/
  B : Matrix (Fin ω) (Fin k) K
  /-- `X` is the pivot-column block of `H` -/
  X_eq : X = H.submatrix id pivot
  /-- the pivot-column block has full column rank -/
  rankX : X.rank = ω
  /-- the factorisation -/
  factor : X * B = H
  /-- the normalisation used by the chart: the pivot columns of `B` are the identity -/
  pivot_identity : B.submatrix id pivot = 1

/-- **Every matrix of rank `ω` has a pivot-preserving factorisation.** -/
theorem exists_pivot_factorization {m k ω : ℕ} (H : Matrix (Fin m) (Fin k) K)
    (hrank : H.rank = ω) : Nonempty (PivotFactorization (K := K) H) := by
  classical
  -- an invertible `ω × ω` minor, with its row and column selections
  obtain ⟨ρ, κ, _hρ, _hκ, hdet⟩ := exists_det_submatrix_ne_zero_of_rank H hrank
  set M : Matrix (Fin ω) (Fin ω) K := H.submatrix ρ κ with hM
  have hdetM : M.det ≠ 0 := hdet
  set Minv : Matrix (Fin ω) (Fin ω) K := (M.det)⁻¹ • M.adjugate with hMinv
  have hMinvM : Minv * M = 1 := by
    rw [hMinv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdetM,
      one_smul]
  -- the pivot-column block has rank `ω`
  have hminor : (H.submatrix id κ).submatrix ρ id = M := by
    ext i j
    simp [hM]
  have hMrank : M.rank = ω := by
    rw [Matrix.rank_of_det_ne_zero hdetM]
    simp
  have hrankκ : (H.submatrix id κ).rank = ω := by
    apply le_antisymm
    · calc (H.submatrix id κ).rank ≤ H.rank := Matrix.rank_submatrix_le H id κ
        _ = ω := hrank
    · have h := Matrix.rank_submatrix_le (H.submatrix id κ) ρ id
      rwa [hminor, hMrank] at h
  -- factor `H` through its pivot columns
  obtain ⟨B, hHB⟩ := exists_factor_through_cols H κ hrank hrankκ
  -- the `ρ`-row slice of that factorisation
  have hMB : M * B = H.submatrix ρ id := by
    ext i j
    have h := congrFun (congrFun hHB (ρ i)) j
    rw [Matrix.mul_apply] at h
    rw [hM, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id]
    exact h
  -- hence `B` is determined by the pivot rows
  have hB_eq : B = Minv * H.submatrix ρ id := by
    rw [← Matrix.one_mul B, ← hMinvM, Matrix.mul_assoc, hMB]
  -- and its pivot columns are the identity
  have hBκ : B.submatrix id κ = 1 := by
    rw [hB_eq]
    ext i j
    rw [Matrix.submatrix_apply, id]
    have h1 : (Minv * H.submatrix ρ id) i (κ j) = (Minv * M) i j := by
      simp [Matrix.mul_apply, hM]
    rw [h1, hMinvM]
  refine ⟨⟨κ, H.submatrix id κ, B, rfl, hrankκ, ?_, hBκ⟩⟩
  exact hHB

end Q1Paper.PaperI.PivotChart
