import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/Specialization.lean

The generic specialization step: a polynomial identity `aeval y F = 0` over a coefficient algebra
`S` remains true after applying any `R`-algebra homomorphism `φ : S →ₐ[R] T`.

In Theorem 13 this is used to pass from the generic chart parameterisation (`ParamFrac`) to an
actual chart point (`ChartPoint`), once the evaluation homomorphism is constructed.

No `sorry`, no custom axiom.
-/

open MvPolynomial

namespace Q1Paper.PaperV

/-- Apply an algebra homomorphism to a polynomial identity. -/
theorem aeval_comp_of_algHom {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] {σ : Type*} (φ : S →ₐ[R] T) (y : σ → S)
    (F : MvPolynomial σ R) (h : MvPolynomial.aeval y F = 0) :
    MvPolynomial.aeval (fun i => φ (y i)) F = 0 := by
  simpa [MvPolynomial.comp_aeval_apply] using congrArg φ h

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.aeval_comp_of_algHom
