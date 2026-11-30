import Mathlib

/-!
Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/MvDetDegree.lean

A small degree lemma toward the `c`-degree bound of Theorem 8/19 in Paper V:
if every entry of an `N × N` matrix over `ℂ[c]` has total degree at most `D`, then its
determinant has total degree at most `#N * D`.

This is the multivariate analogue of `ResultantBound.natDegree_det_le`; it is the piece needed
when the Sylvester matrix entries are affine in the coefficient vector `c` and one wants
`deg_c Res_λ(f, g_c) ≤ 2 d'` (the paper's sharper `≤ d'` uses homogeneity and is not proved here).

No `sorry`, no custom axiom.
-/

open MvPolynomial

namespace Q1Paper.PaperV

/-- **Determinant total-degree bound.**  Every entry of an `N × N` matrix over `MvPolynomial σ ℂ`
of total degree `≤ D` gives a determinant of total degree `≤ #N * D`. -/
theorem totalDegree_det_le {σ : Type*} {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N (MvPolynomial σ ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card N * D := by
  classical
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro e _
  have hsign : (algebraMap ℤ (MvPolynomial σ ℂ) (Equiv.Perm.sign e)).totalDegree ≤ 0 := by
    change (MvPolynomial.C ((Equiv.Perm.sign e : ℤ) : ℂ)).totalDegree ≤ 0
    rw [MvPolynomial.totalDegree_C]
  have hprod : (∏ i, M (e i) i).totalDegree ≤ Fintype.card N * D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : N, (M (e i) i).totalDegree ≤ ∑ _i : N, D :=
          Finset.sum_le_sum (fun i _ => h (e i) i)
      _ = Fintype.card N * D := by simp
  calc ((algebraMap ℤ (MvPolynomial σ ℂ) (Equiv.Perm.sign e)) * ∏ i, M (e i) i).totalDegree
      ≤ (algebraMap ℤ (MvPolynomial σ ℂ) (Equiv.Perm.sign e)).totalDegree
          + (∏ i, M (e i) i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + Fintype.card N * D := Nat.add_le_add hsign hprod
    _ = Fintype.card N * D := by simp

end Q1Paper.PaperV

#print axioms Q1Paper.PaperV.totalDegree_det_le
