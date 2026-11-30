import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartMap
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartFlatten
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Elimination.Dependence

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/ChartElimination.lean

Existence of a nonzero elimination polynomial for one incidence chart:
flatten the rational chart matrix `chartY` to `Fin (q*a)` and apply the algebraic-dependence
kernel `exists_dependence_of_chart`.  The resulting `F_c` vanishes on the chart parameterisation
(in the fraction field).

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- A nonzero elimination polynomial for one chart, vanishing on its parameterisation. -/
theorem exists_chart_elimination {q a d' : ℕ} (hq : d' < q) (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a) (hw : chartWv ha1 ha M j0 l ≠ 0) :
    ∃ F : MvPolynomial (Fin (q * a)) ℂ, F ≠ 0 ∧
      MvPolynomial.aeval (flattenY (chartY ha1 ha X B0 M j0 l hw)) F = 0 := by
  exact exists_dependence_of_chart (q := q) (a := a) (d' := d') hq ha ha1
    (flattenY (chartY ha1 ha X B0 M j0 l hw))

/-- A chosen elimination polynomial for each chart; `1` on an empty chart. -/
noncomputable def chartElimination {q a d' : ℕ} (hq : d' < q) (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (p : Fin d' × Fin a) : MvPolynomial (Fin (q * a)) ℂ :=
  if hw : chartWv ha1 ha M p.1 p.2 ≠ 0 then
    Classical.choose (exists_chart_elimination hq ha1 ha X B0 M p.1 p.2 hw)
  else 1

/-- Every chart elimination polynomial is nonzero. -/
theorem chartElimination_ne_zero {q a d' : ℕ} (hq : d' < q) (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (p : Fin d' × Fin a) : chartElimination hq ha1 ha X B0 M p ≠ 0 := by
  classical
  unfold chartElimination
  split_ifs with hw
  · exact (Classical.choose_spec (exists_chart_elimination hq ha1 ha X B0 M p.1 p.2 hw)).1
  · exact one_ne_zero

/-- The product of all chart elimination polynomials. -/
noncomputable def totalElimination {q a d' : ℕ} (hq : d' < q) (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ) : MvPolynomial (Fin (q * a)) ℂ :=
  ∏ p : Fin d' × Fin a, chartElimination hq ha1 ha X B0 M p

/-- The total elimination polynomial is nonzero. -/
theorem totalElimination_ne_zero {q a d' : ℕ} (hq : d' < q) (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ) :
    totalElimination hq ha1 ha X B0 M ≠ 0 := by
  classical
  unfold totalElimination
  exact Finset.prod_ne_zero_iff.mpr
    (fun p _ => chartElimination_ne_zero hq ha1 ha X B0 M p)

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.exists_chart_elimination
#print axioms Q1Paper.PaperV.chartElimination_ne_zero
#print axioms Q1Paper.PaperV.totalElimination_ne_zero
