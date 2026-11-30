import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartFlatten.lean

Flattening a `q × a` matrix of chart coordinates into `Fin (q*a)`, so that the algebraic-dependence
kernel (`exists_dependence_of_chart`) can be applied to the chart parameterisation.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- Flatten a `q × a` matrix into a vector of length `q*a`. -/
noncomputable def flattenY {K : Type*} {q a : ℕ} (Y : Fin q → Fin a → K) : Fin (q * a) → K :=
  fun t => Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- Inverse of `flattenY`. -/
noncomputable def unflattenY {K : Type*} {q a : ℕ} (Y : Fin (q * a) → K) : Fin q → Fin a → K :=
  fun i j => Y (finProdFinEquiv (i, j))

@[simp] theorem flattenY_unflattenY {K : Type*} {q a : ℕ} (Y : Fin (q * a) → K) :
    flattenY (unflattenY (q := q) (a := a) Y) = Y := by
  funext t
  exact congrArg Y (Equiv.apply_symm_apply finProdFinEquiv t)

@[simp] theorem unflattenY_flattenY {K : Type*} {q a : ℕ} (Y : Fin q → Fin a → K) :
    unflattenY (q := q) (a := a) (flattenY Y) = Y := by
  funext i j
  simp [flattenY, unflattenY]

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.flattenY_unflattenY
#print axioms Q1Paper.PaperV.unflattenY_flattenY
