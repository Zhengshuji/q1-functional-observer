import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/EliminationProduct.lean

The product step of the dimension-free Theorem 13 route: finitely many nonzero chart-elimination
polynomials have a nonzero product, and the product vanishes wherever one factor vanishes.

This is the algebraic assembly between `exists_dependence_of_chart` (one chart) and
`incidence_image_proper` (the finite union of charts).

No `sorry`, no custom axiom.
-/

open MvPolynomial

namespace Q1Paper.PaperV

/-- A finite product of nonzero polynomials over a field is nonzero. -/
theorem prod_ne_zero_of_ne_zero {ι σ : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ ℂ) (h : ∀ i, F i ≠ 0) :
    (∏ i, F i) ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

/-- The product vanishes at a point where one factor vanishes. -/
theorem eval_prod_eq_zero_of_eval_eq_zero {ι σ : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ ℂ) (c : σ → ℂ) (i : ι)
    (hi : MvPolynomial.eval c (F i) = 0) :
    MvPolynomial.eval c (∏ j, F j) = 0 := by
  classical
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.prod_ne_zero_of_ne_zero
#print axioms Q1Paper.PaperV.eval_prod_eq_zero_of_eval_eq_zero
