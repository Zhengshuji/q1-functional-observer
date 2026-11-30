import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartPoint
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartScale

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartCover.lean

The normalization step of the finite chart cover:
a raw incidence point (with `v ≠ 0` and `Mv ≠ 0`) is scaled to a `ChartPoint` in the chart
`v_{j0}=1`, `(Mv)_l ≠ 0`.  The finite choice of `j0,l` is a separate coordinate-existence step.

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- A raw incidence point, before projective normalization. -/
structure RawChartPoint {q a d' : ℕ}
    (X B0 : Fin q → Fin d' → ℂ) (M : Fin a → Fin d' → ℂ) where
  alpha : ChartField q a d'
  v : Fin d' → ChartField q a d'
  Y : Fin q → Fin a → ChartField q a d'
  hv : v ≠ 0
  hw : chartW (liftM M) v ≠ 0
  hY : ∀ i, (∑ r, Y i r * chartW (liftM M) v r) =
    chartC (liftX X) (liftB0 B0) alpha v i

/-- A nonzero coordinate exists. -/
theorem exists_apply_ne_zero {K : Type*} [Zero K] {n : ℕ} {v : Fin n → K}
    (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra h
  push_neg at h
  exact hv (funext h)

/-- Normalize a raw point into the chart `v_{j0}=1`, `(Mv)_l ≠ 0`. -/
noncomputable def normalizePoint {q a d' : ℕ} {ha1 : 1 ≤ a} {ha : a ≤ d'}
    {X B0 : Fin q → Fin d' → ℂ} {M : Fin a → Fin d' → ℂ}
    (p : RawChartPoint X B0 M) (j0 : Fin d') (l : Fin a)
    (hvj : p.v j0 ≠ 0) (hwl : chartW (liftM M) p.v l ≠ 0) :
    ChartPoint ha1 ha X B0 M j0 l :=
  let c : ChartField q a d' := (p.v j0)⁻¹
  { alpha := p.alpha
    v := scaleV c p.v
    Y := p.Y
    hv := scaleV_self p.v j0 hvj
    hw := by
      have hc : c ≠ 0 := inv_ne_zero hvj
      rw [show chartW (liftM M) (scaleV c p.v) l = c * chartW (liftM M) p.v l from
        congrFun (chartW_scale (liftM M) c p.v) l]
      exact mul_ne_zero hc hwl
    hY := fun i =>
      (incidence_scale_iff (liftX X) (liftB0 B0) (liftM M) p.alpha c p.v p.Y
        (inv_ne_zero hvj) i).mpr (p.hY i) }

/-- Every raw incidence point lies in the image of some normalized chart. -/
theorem cover_raw {q a d' : ℕ} {ha1 : 1 ≤ a} {ha : a ≤ d'}
    {X B0 : Fin q → Fin d' → ℂ} {M : Fin a → Fin d' → ℂ}
    (p : RawChartPoint X B0 M) :
    ∃ (j0 : Fin d') (l : Fin a)
      (hvj : p.v j0 ≠ 0) (hwl : chartW (liftM M) p.v l ≠ 0)
      (x : ChartDomain (q := q) ha1 ha M j0 l),
      chartMap (q := q) ha1 ha X B0 M j0 l x =
        normalizePoint (ha1 := ha1) (ha := ha) p j0 l hvj hwl := by
  obtain ⟨j0, hvj⟩ := exists_apply_ne_zero p.hv
  obtain ⟨l, hwl⟩ := exists_apply_ne_zero p.hw
  obtain ⟨x, hx⟩ := chartMap_surjective ha1 ha X B0 M j0 l
    (normalizePoint (ha1 := ha1) (ha := ha) p j0 l hvj hwl)
  exact ⟨j0, l, hvj, hwl, x, hx⟩

/-- The finite chart index. -/
abbrev ChartIndex (d' a : ℕ) : Type := Fin d' × Fin a

/-- A chosen nonzero coordinate of `v`. -/
noncomputable def chosenJ0 {q a d' : ℕ} {X B0 : Fin q → Fin d' → ℂ}
    {M : Fin a → Fin d' → ℂ} (p : RawChartPoint X B0 M) : Fin d' :=
  Classical.choose (exists_apply_ne_zero p.hv)

theorem chosenJ0_spec {q a d' : ℕ} {X B0 : Fin q → Fin d' → ℂ}
    {M : Fin a → Fin d' → ℂ} (p : RawChartPoint X B0 M) :
    p.v (chosenJ0 p) ≠ 0 :=
  Classical.choose_spec (exists_apply_ne_zero p.hv)

/-- A chosen nonzero coordinate of `Mv`. -/
noncomputable def chosenL {q a d' : ℕ} {X B0 : Fin q → Fin d' → ℂ}
    {M : Fin a → Fin d' → ℂ} (p : RawChartPoint X B0 M) : Fin a :=
  Classical.choose (exists_apply_ne_zero p.hw)

theorem chosenL_spec {q a d' : ℕ} {X B0 : Fin q → Fin d' → ℂ}
    {M : Fin a → Fin d' → ℂ} (p : RawChartPoint X B0 M) :
    chartW (liftM M) p.v (chosenL p) ≠ 0 :=
  Classical.choose_spec (exists_apply_ne_zero p.hw)

/-- Every raw point lies in the image of its chosen chart. -/
theorem cover_indexed {q a d' : ℕ} {ha1 : 1 ≤ a} {ha : a ≤ d'}
    {X B0 : Fin q → Fin d' → ℂ} {M : Fin a → Fin d' → ℂ}
    (p : RawChartPoint X B0 M) :
    ∃ x : ChartDomain (q := q) ha1 ha M (chosenJ0 p) (chosenL p),
      chartMap (q := q) ha1 ha X B0 M (chosenJ0 p) (chosenL p) x =
        normalizePoint (ha1 := ha1) (ha := ha) p (chosenJ0 p) (chosenL p)
          (chosenJ0_spec p) (chosenL_spec p) := by
  obtain ⟨x, hx⟩ := chartMap_surjective (q := q) ha1 ha X B0 M (chosenJ0 p) (chosenL p)
    (normalizePoint (ha1 := ha1) (ha := ha) p (chosenJ0 p) (chosenL p)
      (chosenJ0_spec p) (chosenL_spec p))
  exact ⟨x, hx⟩

/-- The chosen chart index of a raw point. -/
noncomputable def chartIndex {q a d' : ℕ} {X B0 : Fin q → Fin d' → ℂ}
    {M : Fin a → Fin d' → ℂ} (p : RawChartPoint X B0 M) : ChartIndex d' a :=
  (chosenJ0 p, chosenL p)

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.exists_apply_ne_zero
#print axioms Q1Paper.PaperV.normalizePoint
#print axioms Q1Paper.PaperV.cover_raw
#print axioms Q1Paper.PaperV.cover_indexed
