import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/AlgebraicDependence.lean

The algebraic-dependence kernel for a dimension-free formalisation of Theorem 13:
if a field extension `L/K` has transcendence degree `< n`, then any `n` elements of `L` satisfy a
nonzero polynomial relation over `K`.

In the Theorem 13 route this is applied to the `qa` fibre coordinates `Y` as elements of the
function field of the incidence variety: the variety is parameterised by `qa - q + d'` parameters,
so its transcendence degree is `< qa`, hence the coordinates are algebraically dependent and there
is a nonzero polynomial `F(Y)` vanishing on the incidence projection.

No `sorry`, no custom axiom.
-/

open MvPolynomial

namespace Q1Paper.PaperV

universe u v

/-- **Algebraic dependence from a transcendence-degree bound.**  If `#ι > trdeg K L`, the family
`x : ι → L` is algebraically dependent: some nonzero `p : MvPolynomial ι K` satisfies
`aeval x p = 0`. -/
theorem exists_aeval_eq_zero_of_card_gt_trdeg
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {ι : Type v} [Fintype ι] (x : ι → L)
    (h : (Fintype.card ι : Cardinal) > Algebra.trdeg K L) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ MvPolynomial.aeval x p = 0 := by
  classical
  by_contra hrel
  have hzero_eq : ∀ p : MvPolynomial ι K, MvPolynomial.aeval x p = 0 → p = 0 := by
    intro p hp
    by_contra hp0
    exact hrel ⟨p, hp0, hp⟩
  have hAI : AlgebraicIndependent K x := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q hpq
    have hzero : MvPolynomial.aeval x (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    have hpq0 : p - q = 0 := hzero_eq (p - q) hzero
    exact sub_eq_zero.mp hpq0
  have hle : Cardinal.mk ι ≤ Algebra.trdeg K L :=
    hAI.cardinalMk_le_trdeg (R := K) (A := L) (x := x)
  have hle' : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg K L := by
    simpa using hle
  exact (not_lt_of_ge hle') h

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.exists_aeval_eq_zero_of_card_gt_trdeg
