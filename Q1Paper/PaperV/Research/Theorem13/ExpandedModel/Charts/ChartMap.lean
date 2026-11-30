import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartParam
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartIndex
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartRational

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartMap.lean

The rational incidence chart map, assembled from the parameter index:
`α`, the normalised `v` (with `v_{j0}=1`), and the free `Y` entries are parameter variables in
`ParamFrac ℂ (paramCount q a d')`; the pivot column of `Y` is solved by `chartParam`.

The map is conditional on `(M v)_l ≠ 0`; the open chart is where this holds.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

open scoped BigOperators

/-- The `α` parameter. -/
noncomputable def chartAlpha {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d') :
    ParamFrac ℂ (paramCount q a d') :=
  algebraMap (Param ℂ (paramCount q a d')) (ParamFrac ℂ (paramCount q a d'))
    (chartVar ha1 ha (Sum.inl ()))

/-- The normalised `v` parameter, with `v_{j0}=1`. -/
noncomputable def chartV {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (j0 : Fin d') (j : Fin d') : ParamFrac ℂ (paramCount q a d') :=
  if hj : j = j0 then 1
  else algebraMap (Param ℂ (paramCount q a d')) (ParamFrac ℂ (paramCount q a d'))
    (chartVar ha1 ha (Sum.inr (Sum.inl (vIndexOf j0 (le_trans ha1 ha) j hj))))

/-- The free `Y` parameter at `(i,r)`, `r ≠ l`. -/
noncomputable def chartYFree {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (l : Fin a) (i : Fin q) (r : Fin a) (hr : r ≠ l) :
    ParamFrac ℂ (paramCount q a d') :=
  algebraMap (Param ℂ (paramCount q a d')) (ParamFrac ℂ (paramCount q a d'))
    (chartVar ha1 ha (Sum.inr (Sum.inr (i, vIndexOf l ha1 r hr))))

noncomputable def chartWv {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (M : Fin a → Fin d' → ℂ) (j0 : Fin d') :
    Fin a → ParamFrac ℂ (paramCount q a d') :=
  chartW (fun r j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (M r j))
    (chartV ha1 ha j0)

noncomputable def chartCv {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (j0 : Fin d') :
    Fin q → ParamFrac ℂ (paramCount q a d') :=
  chartC
    (fun i j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (X i j))
    (fun i j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (B0 i j))
    (chartAlpha ha1 ha) (chartV ha1 ha j0)

noncomputable def chartY {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a)
    (hw : chartWv (q := q) ha1 ha M j0 l ≠ 0) :
    Fin q → Fin a → ParamFrac ℂ (paramCount q a d') :=
  chartParam l (chartWv (q := q) ha1 ha M j0) (chartCv (q := q) ha1 ha X B0 j0) hw
    (fun i r => if hr : r = l then 0 else chartYFree ha1 ha l i r hr)

theorem chartY_incidence {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a) (hw : chartWv (q := q) ha1 ha M j0 l ≠ 0) :
    ∀ i, chartCv (q := q) ha1 ha X B0 j0 i -
      ∑ r, chartY (q := q) ha1 ha X B0 M j0 l hw i r * chartWv (q := q) ha1 ha M j0 r = 0 :=
  chartParam_incidence
    (fun i j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (X i j))
    (fun i j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (B0 i j))
    (fun r j => algebraMap ℂ (ParamFrac ℂ (paramCount q a d')) (M r j))
    l (chartAlpha ha1 ha) (chartV ha1 ha j0) hw
    (fun i r => if hr : r = l then 0 else chartYFree ha1 ha l i r hr)

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.chartY_incidence
