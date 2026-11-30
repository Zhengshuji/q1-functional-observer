import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ParamField.lean

The parameter field for the dimension-free Theorem 13 route:
`Param K N = K[t_1,...,t_N]`, `ParamFrac K N = Frac(Param K N)`, and
`trdeg_K ParamFrac K N = N`.

This is the first compiled test of the route proposed for Theorem 13: parameterise the incidence
variety by `N = qa - q + d'` parameters, then use algebraic dependence of the `qa` image
coordinates to obtain a nonzero vanishing polynomial.

No `sorry`, no custom axiom.
-/

open MvPolynomial

namespace Q1Paper.PaperV

/-- Polynomial ring in `N` parameters. -/
abbrev Param (K : Type*) [CommRing K] (N : ℕ) := MvPolynomial (Fin N) K

/-- Fraction field of the parameter ring. -/
abbrev ParamFrac (K : Type*) [Field K] (N : ℕ) := FractionRing (Param K N)

/-- The `N` parameters form a transcendence basis; hence the fraction field has trdeg `N`.
Stated over `ℂ` to avoid universe lifts; this is the case needed for Theorem 13. -/
theorem paramFrac_trdeg (N : ℕ) :
    Algebra.trdeg ℂ (ParamFrac ℂ N) = N := by
  have hx : IsTranscendenceBasis ℂ (fun i : Fin N => (MvPolynomial.X i : Param ℂ N)) :=
    IsTranscendenceBasis.mvPolynomial (Fin N) ℂ
  haveI : Algebra.IsAlgebraic (Param ℂ N) (ParamFrac ℂ N) := by
    have hself : Algebra.IsAlgebraic (Param ℂ N) (Param ℂ N) :=
      ⟨fun x => isAlgebraic_algebraMap (R := Param ℂ N) (A := Param ℂ N) x⟩
    exact (IsFractionRing.isAlgebraic_iff' (Param ℂ N) (Param ℂ N) (ParamFrac ℂ N)).mp hself
  have h : IsTranscendenceBasis ℂ
      (fun i : Fin N => algebraMap (Param ℂ N) (ParamFrac ℂ N) (MvPolynomial.X i)) :=
    hx.algebraMap_comp
  have hcard : Cardinal.mk (Fin N) = Algebra.trdeg ℂ (ParamFrac ℂ N) :=
    h.cardinalMk_eq_trdeg
  simpa [Cardinal.mk_fin] using hcard.symm

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.paramFrac_trdeg
