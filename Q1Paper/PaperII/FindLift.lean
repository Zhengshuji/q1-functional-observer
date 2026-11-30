/-
Q1Paper/PaperII/FindLift.lean

The rational generalized inverse and the exact chart lift used in FIND.
-/

import Q1Paper.PaperI.S02_Subspace.RankFactorization
import Q1Paper.MonotoneBlocks

namespace Q1Paper.PaperII

open Matrix

/-- A rank factorization gives a generalized inverse, including at rank zero. -/
theorem exists_generalizedInverse {K : Type*} [Field K] {n p : ℕ}
    (M : Matrix (Fin n) (Fin p) K) :
    ∃ P : Matrix (Fin p) (Fin n) K, M * P * M = M := by
  obtain ⟨U, V, UL, VR, hM, hU, hV⟩ :=
    Q1Paper.PaperI.RankFactorization.exists_rank_factorization_of_rank M rfl
  refine ⟨VR * UL, ?_⟩
  calc
    M * (VR * UL) * M = (U * V) * (VR * UL) * (U * V) :=
      congrArg (fun X : Matrix (Fin n) (Fin p) K => X * (VR * UL) * X) hM.symm
    _ = U * (V * VR) * (UL * U) * V := by simp only [Matrix.mul_assoc]
    _ = M := by simpa [hV, hU] using hM

/-- The lifted chart rows give the same compressed matrix, with the prescribed rows pinned. -/
theorem lift_chart_coordinates {K : Type*} [Semiring K] {r t m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    (L₀ : Matrix r n K) (M : Matrix n p K) (P : Matrix p n K)
    (C : Matrix t m K) (E : Matrix m p K) (D : Matrix m n K)
    (hP : M * P * M = M) (hE : D * M = E) :
    Matrix.fromRows L₀ (C * E * P) * M = Matrix.fromRows (L₀ * M) (C * E) := by
  have h : E * P * M = E := by
    rw [← hE]
    calc
      D * M * P * M = D * (M * P * M) := by simp only [Matrix.mul_assoc]
      _ = D * M := by rw [hP]
  rw [Matrix.fromRows_mul]
  congr 1
  calc
    C * E * P * M = C * (E * P * M) := by simp only [Matrix.mul_assoc]
    _ = C * E := by rw [h]

/-- Clearing a shared denominator commutes with the rational affine lift. -/
theorem affine_lift_sharedDenominator {K : Type*} [CommSemiring K] {t m n : Type*}
    [Fintype m] (d : K) (C₀ C₁ : Matrix t m K) (P : Matrix m n K) :
    (d • C₀ + C₁) * P = d • (C₀ * P) + C₁ * P := by
  rw [Matrix.add_mul, Matrix.smul_mul]

end Q1Paper.PaperII
