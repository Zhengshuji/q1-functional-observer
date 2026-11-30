import Q1Paper.PaperI.Algorithms.FixedOrder.PivotChart.PivotFactorization
import Q1Paper.PaperI.Reduction.Compression.CompressionMatrix

/-!
Q1Paper/PaperI/Algorithms/FixedOrder/PivotChart/PivotChartData.lean

**The chart data with its pivot normalisation.**

`ChartComplete.exists_chart_factorization` produces `X, B, G, XL` with `X * B = H`, `G * B = H_A`,
`XL * X = 1` and `X.rank = ω` — but, like the rank factorisation it builds on, it does not record
which columns are the pivots, so the normalisation `B.submatrix id pivot = 1` that the chart system
of the paper assumes is invisible to a consumer.

This file packages the two together: `PivotChart H HA` carries the pivot map, the normalisation, and
the factorisation of both blocks.  It is the second layer of

    PhiPoint  →  PivotChart  →  ETRSystem

and it is still pure packaging: the factorisation of `H_A` is
`exists_factor_of_rowSpace_le` applied to the row-space inclusion `row H_A ≤ row H`, exactly as in
`exists_chart_factorization`.
-/

namespace Q1Paper.PaperI.PivotChart

open Matrix

variable {K : Type*} [Field K]

/-- Chart data for the compressed pair `(H, H_A)`: a rank factorisation with pivots, together with a
left factor for `H_A` in the same coordinates. -/
structure PivotChart {m k ω : ℕ} (H HA : Matrix (Fin m) (Fin k) K) where
  /-- the pivot columns of `H` -/
  pivot : Fin ω → Fin k
  /-- the left factor, equal to the pivot columns of `H` -/
  X : Matrix (Fin m) (Fin ω) K
  /-- the right factor of both blocks -/
  B : Matrix (Fin ω) (Fin k) K
  /-- the factor of `H_A` -/
  G : Matrix (Fin m) (Fin ω) K
  /-- `X` is the pivot-column block of `H` -/
  X_eq : X = H.submatrix id pivot
  /-- the pivot-column block has full column rank -/
  rankX : X.rank = ω
  /-- the factorisation of `H` -/
  XB : X * B = H
  /-- the factorisation of `H_A` -/
  GB : G * B = HA
  /-- the normalisation the chart system assumes -/
  pivot_identity : B.submatrix id pivot = 1

/-- **Every compressed pair with `rank H = ω` and `row H_A ≤ row H` has chart data.** -/
theorem exists_pivot_chart {m k ω : ℕ} (H HA : Matrix (Fin m) (Fin k) K)
    (hrank : H.rank = ω) (hle : Q1Subspace.rowSpace HA ≤ Q1Subspace.rowSpace H) :
    Nonempty (PivotChart (K := K) H HA) := by
  classical
  obtain ⟨P⟩ := exists_pivot_factorization H hrank
  obtain ⟨F, hF⟩ := _root_.Q1Paper.PaperI.exists_factor_of_rowSpace_le (K := K) H HA hle
  refine ⟨⟨P.pivot, P.X, P.B, F * P.X, P.X_eq, P.rankX, P.factor, ?_, P.pivot_identity⟩⟩
  rw [Matrix.mul_assoc, P.factor]
  exact hF.symm

end Q1Paper.PaperI.PivotChart
