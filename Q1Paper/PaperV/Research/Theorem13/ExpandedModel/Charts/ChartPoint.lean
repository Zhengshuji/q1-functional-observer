import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartMap
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartEmbed

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartPoint.lean

The domain/codomain objects for the incidence chart:
`ChartInput` is an assignment of the free parameters; `ChartDomain` imposes the open-chart
condition `(Mv)_l ≠ 0`; `ChartPoint` is a point satisfying `v_{j0}=1`, the open condition and the
row incidence equations.  `chartMap` sends a domain point to a chart point.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- The coefficient field of the rational chart. -/
abbrev ChartField (q a d' : ℕ) : Type :=
  ParamFrac ℂ (paramCount q a d')

/-- Free parameter assignment for one chart. -/
structure ChartInput (q a d' : ℕ) where
  alpha : ChartField q a d'
  vFree : Fin (d' - 1) → ChartField q a d'
  YFree : Fin q → Fin (a - 1) → ChartField q a d'

/-- `M` lifted to the chart field. -/
noncomputable def liftM {q a d' : ℕ} (M : Fin a → Fin d' → ℂ) :
    Fin a → Fin d' → ChartField q a d' :=
  fun r j => algebraMap ℂ (ChartField q a d') (M r j)

/-- `X` lifted to the chart field. -/
noncomputable def liftX {q a d' : ℕ} (X : Fin q → Fin d' → ℂ) :
    Fin q → Fin d' → ChartField q a d' :=
  fun i j => algebraMap ℂ (ChartField q a d') (X i j)

/-- `B₀` lifted to the chart field. -/
noncomputable def liftB0 {q a d' : ℕ} (B0 : Fin q → Fin d' → ℂ) :
    Fin q → Fin d' → ChartField q a d' :=
  fun i j => algebraMap ℂ (ChartField q a d') (B0 i j)

/-- The open chart domain `(M v)_l ≠ 0`. -/
noncomputable def ChartDomain {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (M : Fin a → Fin d' → ℂ) (j0 : Fin d') (l : Fin a) : Type :=
  { x : ChartInput q a d' //
    chartW (liftM M) (vOfFree' (le_trans ha1 ha) j0 x.vFree) l ≠ 0 }

/-- A point of the chart: `v_{j0}=1`, the open condition, and incidence. -/
structure ChartPoint {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a) where
  alpha : ChartField q a d'
  v : Fin d' → ChartField q a d'
  Y : Fin q → Fin a → ChartField q a d'
  hv : v j0 = 1
  hw : chartW (liftM M) v l ≠ 0
  hY : ∀ i, (∑ r, Y i r * chartW (liftM M) v r) =
    chartC (liftX X) (liftB0 B0) alpha v i

/-- Map a free parameter assignment to a chart point. -/
noncomputable def chartPointOfInput {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a) (x : ChartInput q a d')
    (hw : chartW (liftM M) (vOfFree' (le_trans ha1 ha) j0 x.vFree) l ≠ 0) :
    ChartPoint ha1 ha X B0 M j0 l :=
  let v := vOfFree' (le_trans ha1 ha) j0 x.vFree
  let w := chartW (liftM M) v
  let c := chartC (liftX X) (liftB0 B0) x.alpha v
  let Y := chartParam l w c hw (embedYFree ha1 l x.YFree)
  { alpha := x.alpha
    v := v
    Y := Y
    hv := vOfFree'_self (K := ChartField q a d') (le_trans ha1 ha) j0 x.vFree
    hw := hw
    hY := fun i => chartParam_spec l w c hw (embedYFree ha1 l x.YFree) i }

/-- The chart map on the open domain. -/
noncomputable def chartMap {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a) :
    ChartDomain (q := q) ha1 ha M j0 l → ChartPoint ha1 ha X B0 M j0 l :=
  fun x => chartPointOfInput (q := q) ha1 ha X B0 M j0 l x.1 x.2

/-- Extensionality on the three data fields; the three proof fields are proof-irrelevant. -/
theorem ChartPoint.extData {q a d' : ℕ} {ha1 : 1 ≤ a} {ha : a ≤ d'}
    {X B0 : Fin q → Fin d' → ℂ} {M : Fin a → Fin d' → ℂ}
    {j0 : Fin d'} {l : Fin a}
    {p q : ChartPoint ha1 ha X B0 M j0 l}
    (hα : p.alpha = q.alpha) (hv : p.v = q.v) (hY : p.Y = q.Y) : p = q := by
  cases p with
  | mk α v Y hv0 hw0 hY0 =>
    cases q with
    | mk α' v' Y' hv1 hw1 hY1 =>
      simp only at hα hv hY
      subst α'
      subst v'
      subst Y'
      have e1 : hv0 = hv1 := Subsingleton.elim _ _
      have e2 : hw0 = hw1 := Subsingleton.elim _ _
      have e3 : hY0 = hY1 := Subsingleton.elim _ _
      cases e1
      cases e2
      cases e3
      rfl

/-- The chart map is surjective onto `ChartPoint`. -/
theorem chartMap_surjective {q a d' : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d')
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ)
    (j0 : Fin d') (l : Fin a) :
    Function.Surjective (chartMap (q := q) ha1 ha X B0 M j0 l) := by
  intro p
  let x : ChartInput q a d' :=
    { alpha := p.alpha
      vFree := extractVFree' (le_trans ha1 ha) j0 p.v
      YFree := extractYFree ha1 l p.Y }
  let v' : Fin d' → ChartField q a d' :=
    vOfFree' (le_trans ha1 ha) j0 x.vFree
  have hvData : v' = p.v :=
    vOfFree'_extract (le_trans ha1 ha) j0 p.v p.hv
  have hw' : chartW (liftM M) v' l ≠ 0 := by
    rw [hvData]
    exact p.hw
  let p' : ChartPoint ha1 ha X B0 M j0 l :=
    { alpha := p.alpha
      v := v'
      Y := chartParam l (chartW (liftM M) v')
        (chartC (liftX X) (liftB0 B0) p.alpha v') hw'
        (embedYFree ha1 l x.YFree)
      hv := vOfFree'_self (K := ChartField q a d') (le_trans ha1 ha) j0 x.vFree
      hw := hw'
      hY := fun i => chartParam_spec l (chartW (liftM M) v')
        (chartC (liftX X) (liftB0 B0) p.alpha v') hw'
        (embedYFree ha1 l x.YFree) i }
  have hYp : ∀ i, (∑ r, p.Y i r * chartW (liftM M) v' r) =
      chartC (liftX X) (liftB0 B0) p.alpha v' i := by
    simpa [hvData] using p.hY
  have hYData : p'.Y = p.Y := by
    dsimp [p']
    rw [embedYFree_extract]
    exact chartParam_surjective l (chartW (liftM M) v')
      (chartC (liftX X) (liftB0 B0) p.alpha v') hw' p.Y hYp
  have hp' : p' = p := ChartPoint.extData rfl hvData hYData
  refine ⟨⟨x, hw'⟩, ?_⟩
  change chartPointOfInput (q := q) ha1 ha X B0 M j0 l x hw' = p
  trans p'
  · apply ChartPoint.extData <;> rfl
  · exact hp'

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.chartPointOfInput
#print axioms Q1Paper.PaperV.chartMap
#print axioms Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartPoint.extData
#print axioms Q1Paper.PaperV.chartMap_surjective
