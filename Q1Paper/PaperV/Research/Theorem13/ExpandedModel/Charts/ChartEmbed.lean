import Mathlib
import Q1Paper.PaperV.Research.Theorem13.ExpandedModel.Charts.ChartRational

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartEmbed.lean

The `Y` free-coordinate embedding and extraction for the incidence chart:
`embedYFree` inserts free `Y` values away from the pivot `l`, with `0` at the pivot;
`extractYFree` reads them back via `l.succAbove`.

These are the indexing layers needed for `ChartSet` surjectivity (after ChatGPT's architecture).

No `sorry`, no custom axiom.
-/

namespace Q1Paper.PaperV

/-- Insert free `Y` values away from the pivot `l`, with `0` at the pivot. -/
noncomputable def embedYFree {K : Type*} [Zero K] {q a : ℕ} (ha1 : 1 ≤ a) (l : Fin a)
    (F : Fin q → Fin (a - 1) → K) : Fin q → Fin a → K :=
  fun i r => if hr : r = l then 0 else F i (vIndexOf l ha1 r hr)

/-- Read the free `Y` values via `l.succAbove`. -/
noncomputable def extractYFree {K : Type*} {q a : ℕ} (ha1 : 1 ≤ a) (l : Fin a)
    (Y : Fin q → Fin a → K) : Fin q → Fin (a - 1) → K :=
  let hn : (a - 1) + 1 = a := Nat.sub_add_cancel ha1
  fun i s => Y i (Fin.cast hn ((l.cast hn.symm).succAbove s))

/-- `embedYFree` is a left inverse of `extractYFree` away from the pivot. -/
theorem embedYFree_extract {K : Type*} [Zero K] {q a : ℕ} (ha1 : 1 ≤ a) (l : Fin a)
    (Y : Fin q → Fin a → K) :
    embedYFree ha1 l (extractYFree ha1 l Y) =
      fun i r => if r = l then 0 else Y i r := by
  funext i r
  by_cases hr : r = l
  · simp [embedYFree, hr]
  · simp only [embedYFree, extractYFree, dite_eq_right hr]
    have hn : (a - 1) + 1 = a := Nat.sub_add_cancel ha1
    have hspec := vIndexOf_spec l ha1 r hr
    have hcast : Fin.cast hn ((l.cast hn.symm).succAbove (vIndexOf l ha1 r hr)) = r := by
      rw [hspec]
      simp
    rw [hcast]
    simp [hr]

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.embedYFree_extract
