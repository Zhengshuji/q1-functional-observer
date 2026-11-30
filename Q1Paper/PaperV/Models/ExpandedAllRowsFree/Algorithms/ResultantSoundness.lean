import Mathlib
import Q1Paper.PaperV.Models.ExpandedAllRowsFree.Algorithms.ResultantBound
import Q1Paper.PaperV.Models.ExpandedAllRowsFree.BadSet.UnionZeros

/-!
Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/ResultantSoundness.lean

The soundness half of the one-sided test in Paper V (Theorem 8/19): if at every fibre point
`y` the specialised pair `f(y,·), g(y,·)` has a common root, and not both specialise to zero,
then `Res_λ(f,g) = 0` in `ℂ[y]`.  This is the algebraic form of "a bad fibre is never reported
feasible".

The non-degeneracy hypothesis `hne` excludes the points where both specialisations vanish
(there the resultant convention `Res(0,0)=1` would break the statement); Paper V deletes these
degenerate points in the appendix, and the hypothesis records that deletion.

No `sorry`, no custom axiom.
-/

open Polynomial MvPolynomial

namespace Q1Paper.PaperV

/-- **Soundness kernel.**  If at every point `y` the specialisations of `f` and `g` have a
common root and are not both zero, then `Res_λ(f,g) = 0` in `ℂ[y]`. -/
theorem resultant_eq_zero_of_forall_common_root {σ : Type*}
    (f g : Polynomial (MvPolynomial σ ℂ))
    (hne : ∀ y : σ → ℂ,
      f.map (MvPolynomial.eval y) ≠ 0 ∨ g.map (MvPolynomial.eval y) ≠ 0)
    (hdeg : ∀ y : σ → ℂ,
      (f.map (MvPolynomial.eval y)).natDegree = f.natDegree ∧
      (g.map (MvPolynomial.eval y)).natDegree = g.natDegree)
    (h : ∀ y : σ → ℂ, ∃ lam : ℂ,
      (f.map (MvPolynomial.eval y)).eval lam = 0 ∧
      (g.map (MvPolynomial.eval y)).eval lam = 0) :
    Polynomial.resultant f g = 0 := by
  classical
  have hzero : ∀ y : σ → ℂ, MvPolynomial.eval y (Polynomial.resultant f g) = 0 := by
    intro y
    have hres : Polynomial.resultant (f.map (MvPolynomial.eval y))
        (g.map (MvPolynomial.eval y)) = 0 := by
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨hne y, ?_⟩
      intro hcop
      obtain ⟨a, b, hab⟩ := hcop
      obtain ⟨lam, hf, hg⟩ := h y
      have h1 : (a * f.map (MvPolynomial.eval y)
          + b * g.map (MvPolynomial.eval y)).eval lam = 1 := by
        rw [hab]
        simp
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hf, hg] at h1
      simp at h1
    have hres' : Polynomial.resultant (f.map (MvPolynomial.eval y))
        (g.map (MvPolynomial.eval y)) f.natDegree g.natDegree = 0 := by
      simpa [hdeg y] using hres
    have hmap := Polynomial.resultant_map_map (f := f) (g := g)
      (m := f.natDegree) (n := g.natDegree) (MvPolynomial.eval y)
    rw [hres'] at hmap
    exact hmap.symm
  exact eq_zero_of_forall_eval_eq_zero (Polynomial.resultant f g) hzero

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.resultant_eq_zero_of_forall_common_root
