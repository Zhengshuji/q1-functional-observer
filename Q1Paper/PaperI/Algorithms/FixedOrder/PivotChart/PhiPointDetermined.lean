import Q1Paper.PaperI.Bridges.ChartEquivalence.ChartComplete

/-!
Q1Paper/PaperI/Algorithms/FixedOrder/PivotChart/PhiPointDetermined.lean

**The right factor `B` of a chart point is not free.**

`ChartComplete.PhiPoint` carries `B : Matrix (Fin ω) (Fin k) ℝ` and `XL` as fields, which makes the
witness look as if it had more freedom than the chart system of the paper has.  The paper's
`eq:phi` says instead that `B` is *determined* by `(X, J)` through `B_{:,J} = I_ω`; the Lean form of
that statement is the theorem below: two chart points with the same `X` have the same `B`, because
`X` carries a left inverse (`hXL`).

Consequence for the bridge `PhiPoint → PivotChart → ETRSystem`: the genuine unknowns of the chart
system are `X`, `G` and the certificate vector `x`; `B` is bookkeeping, which is what allows the
system to be written over `2qω + 2ω` real variables (see `docs/architecture/FORMALIZATION_SCOPE.md`).
-/

namespace Q1Paper.PaperI

open Matrix

variable {q k ω : ℕ} {H HA : Matrix (Fin q) (Fin k) ℝ}

/-- **Two chart points with the same left factor have the same right factor.** -/
theorem PhiPoint.B_eq_of_X_eq (P Q : PhiPoint H HA ω) (hX : P.X = Q.X) : P.B = Q.B := by
  have h1 : P.X * P.B = P.X * Q.B := by rw [P.hH, ← hX, Q.hH]
  calc P.B = (1 : Matrix (Fin ω) (Fin ω) ℝ) * P.B := (Matrix.one_mul P.B).symm
    _ = (P.XL * P.X) * P.B := by rw [P.hXL]
    _ = P.XL * (P.X * P.B) := Matrix.mul_assoc _ _ _
    _ = P.XL * (P.X * Q.B) := by rw [h1]
    _ = (P.XL * P.X) * Q.B := (Matrix.mul_assoc _ _ _).symm
    _ = (1 : Matrix (Fin ω) (Fin ω) ℝ) * Q.B := by rw [P.hXL]
    _ = Q.B := Matrix.one_mul Q.B

/-- **A chart point determines its right factor from `H` and its own left inverse.**  This is the
form used when `B` is eliminated: `B = XL * H`. -/
theorem PhiPoint.B_eq_XL_mul (P : PhiPoint H HA ω) : P.B = P.XL * H := by
  calc P.B = (1 : Matrix (Fin ω) (Fin ω) ℝ) * P.B := (Matrix.one_mul P.B).symm
    _ = (P.XL * P.X) * P.B := by rw [P.hXL]
    _ = P.XL * (P.X * P.B) := Matrix.mul_assoc _ _ _
    _ = P.XL * H := by rw [P.hH]

end Q1Paper.PaperI
