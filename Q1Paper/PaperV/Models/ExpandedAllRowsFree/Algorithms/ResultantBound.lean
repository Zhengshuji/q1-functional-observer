import Mathlib

/-!
# `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/ResultantBound.lean`

**The resultant-degree kernel of Paper V, Theorem 8 / Theorem 19.**

## What is (and is not) proved here

Theorem 8/19 of Paper V works with two `λ`-polynomials `F₁, F₂` whose coefficients are
`t`-polynomials of `t`-degree at most `d'`, and with the `λ`-resultant
`D = Res_λ(F₁, F₂) ∈ ℂ[t]`. Two numerical/algebraic facts about `D` are used there:

* if both `F₁` and `F₂` have `λ`-degree at most `d'` and all their `λ`-coefficients have
  `t`-degree at most `d'`, then `deg_t D ≤ 2 d'²`;
* if `gcd(F₁, F₂) = 1` (in the unit-normalized sense, i.e. `IsCoprime F₁ F₂`), then `D ≠ 0`,
  and there are `U, V` with `U F₁ + V F₂ = C D` (Bézout, in the adjugate/Sylvester form).

This file isolates exactly that **kernel**:

* `natDegree_det_le` — a determinant over `ℂ[t]` whose entries have `t`-degree `≤ d` has
  `t`-degree `≤ N * d`, where `N` is the matrix size (Leibniz formula);
* `sylvester_entry_natDegree_le` — every entry of the Sylvester matrix is a coefficient of
  `F₁` or `F₂`, hence has `t`-degree `≤ d'`;
* `resultant_natDegree_le` — **the degree bound** `deg_t (Res_λ(F₁,F₂)) ≤ 2 d' * d'`
  (equivalently `≤ 2 d'^2`, see `resultant_natDegree_le_sq`);
* `resultant_ne_zero_of_isCoprime` — coprimality forces `D ≠ 0`;
* `exists_bezout_C_resultant` — the Bézout identity `U F₁ + V F₂ = C D`.

It does **not** formalize Theorem 8/19 itself: the specialization/generic-fibre and
geometric-irreducibility steps that turn this kernel into the paper's statement are outside
this file.  In the terminology of `CLAUDE.md` §4 this is a `[Lean 内核]`, not the full theorem.

## Choice of the `t`-ring

The base ring is `R = ℂ[t] = Polynomial ℂ`, the fibre coordinate ring; the ring of
`λ`-polynomials is then `Polynomial R = Polynomial (Polynomial ℂ)`, and Mathlib's
`Polynomial.resultant` (the determinant of the Sylvester matrix) lands in `R`.  Concretely:

* `f.natDegree` is the `λ`-degree of `f`;
* `(f.coeff k).natDegree` is the `t`-degree of the `k`-th `λ`-coefficient;
* `(Polynomial.resultant f g).natDegree` is `deg_t D`.

This is the exact ring in which the paper states the bound.  No fraction field or
localization is needed for the degree estimate: the Sylvester determinant is a polynomial
identity over `ℂ[t]`, so `natDegree` over `ℂ[t]` is the right notion and the bound is
obtained without any genericity argument.

## Formalization notes

Mathlib already supplies the hard algebraic inputs:

* `Polynomial.resultant_ne_zero` (`IsCoprime f g → resultant f g ≠ 0`);
* `Polynomial.resultant_eq_zero_iff` (over a field);
* `Polynomial.exists_mul_add_mul_eq_C_resultant` (the adjugate/Bézout identity).

The only new content is the determinant degree estimate, proved from the Leibniz formula
`Matrix.det_apply'` together with `Polynomial.natDegree_sum_le_of_forall_le`,
`Polynomial.natDegree_prod_le` and `Polynomial.natDegree_mul_le`.

No `sorry`, no custom axioms; the axiom audit at the bottom of the file shows only
`propext`, `Classical.choice` and `Quot.sound`.
-/

open Polynomial

namespace Q1Paper.PaperV

/-! ### 1. A determinant whose entries have bounded `t`-degree -/

/-- **Determinant degree bound.**  If every entry of an `N × N` matrix over `ℂ[t]` has
`t`-degree at most `d`, then its determinant has `t`-degree at most `N * d`.

This is the Leibniz formula: the determinant is a signed sum of `N!` products of `N` entries,
each product has `t`-degree at most `N * d`, and a sum of polynomials of degree `≤ N * d`
again has degree `≤ N * d`. -/
theorem natDegree_det_le {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N (Polynomial ℂ)) (d : ℕ) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card N * d := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le (n := Fintype.card N * d)
  intro σ _
  have hprod : (∏ i, M (σ i) i).natDegree ≤ Fintype.card N * d := by
    refine (Polynomial.natDegree_prod_le (s := Finset.univ)
      (f := fun i => M (σ i) i)).trans ?_
    calc ∑ i : N, (M (σ i) i).natDegree ≤ ∑ _i : N, d :=
          Finset.sum_le_sum (fun i _ => h (σ i) i)
      _ = Fintype.card N * d := by simp
  have hsign : ((((Equiv.Perm.sign σ : ℤ)) : Polynomial ℂ)).natDegree ≤ 0 := by simp
  calc ((((Equiv.Perm.sign σ : ℤ)) : Polynomial ℂ) * ∏ i, M (σ i) i).natDegree
      ≤ ((((Equiv.Perm.sign σ : ℤ)) : Polynomial ℂ)).natDegree
          + (∏ i, M (σ i) i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + Fintype.card N * d := Nat.add_le_add hsign hprod
    _ = Fintype.card N * d := by simp

/-! ### 2. The entries of the Sylvester matrix -/

/-- **Entries of the Sylvester matrix have bounded `t`-degree.**  Every entry of
`sylvester f g m n` is either `0` or one of the coefficients `f.coeff k`, `g.coeff k`, so the
coefficient-wise hypothesis gives the bound `d'`. -/
theorem sylvester_entry_natDegree_le (d' : ℕ) (f g : Polynomial (Polynomial ℂ))
    (hf : ∀ k, (f.coeff k).natDegree ≤ d')
    (hg : ∀ k, (g.coeff k).natDegree ≤ d')
    (i j : Fin (f.natDegree + g.natDegree)) :
    (Polynomial.sylvester f g f.natDegree g.natDegree i j).natDegree ≤ d' := by
  classical
  rw [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j =>
      simp only [Fin.addCases_left]
      split_ifs with h
      · exact hg _
      · exact Nat.zero_le _
  | right j =>
      simp only [Fin.addCases_right]
      split_ifs with h
      · exact hf _
      · exact Nat.zero_le _

/-! ### 3. The resultant degree bound (Theorem 8/19, numerical kernel) -/

/-- **Theorem 8/19, resultant-degree kernel.**  Let `f, g ∈ ℂ[t][λ]`.  If every `λ`-coefficient
of `f` and of `g` has `t`-degree at most `d'`, and `f`, `g` themselves have `λ`-degree at most
`d'`, then the `λ`-resultant `D = Res_λ(f, g) ∈ ℂ[t]` has `t`-degree at most `2 d' * d'`.

This is the paper's assertion `deg_t D ≤ 2 d'^2`: the Sylvester matrix has order
`f.natDegree + g.natDegree ≤ 2 d'`, each of its entries has `t`-degree `≤ d'`, and the
determinant is a signed sum of products of `f.natDegree + g.natDegree` entries. -/
theorem resultant_natDegree_le (d' : ℕ) (f g : Polynomial (Polynomial ℂ))
    (hf : ∀ k, (f.coeff k).natDegree ≤ d')
    (hg : ∀ k, (g.coeff k).natDegree ≤ d')
    (hfd : f.natDegree ≤ d') (hgd : g.natDegree ≤ d') :
    (Polynomial.resultant f g).natDegree ≤ 2 * d' * d' := by
  rw [Polynomial.resultant]
  have hdet : (Polynomial.sylvester f g f.natDegree g.natDegree).det.natDegree
      ≤ Fintype.card (Fin (f.natDegree + g.natDegree)) * d' :=
    natDegree_det_le _ d' (sylvester_entry_natDegree_le d' f g hf hg)
  have hcard : f.natDegree + g.natDegree ≤ 2 * d' := by omega
  calc (Polynomial.sylvester f g f.natDegree g.natDegree).det.natDegree
      ≤ (f.natDegree + g.natDegree) * d' := by simpa using hdet
    _ ≤ 2 * d' * d' := Nat.mul_le_mul_right d' hcard

/-- The same bound in the literal `2 d'^2` form used in the paper. -/
theorem resultant_natDegree_le_sq (d' : ℕ) (f g : Polynomial (Polynomial ℂ))
    (hf : ∀ k, (f.coeff k).natDegree ≤ d')
    (hg : ∀ k, (g.coeff k).natDegree ≤ d')
    (hfd : f.natDegree ≤ d') (hgd : g.natDegree ≤ d') :
    (Polynomial.resultant f g).natDegree ≤ 2 * d' ^ 2 := by
  simpa [pow_two, mul_assoc] using resultant_natDegree_le d' f g hf hg hfd hgd

/-! ### 4. Nonvanishing under coprimality -/

/-- **Nonvanishing of the resultant under coprimality.**  If `f, g ∈ ℂ[t][λ]` are coprime
(unit-normalized, i.e. `IsCoprime f g`), then `D = Res_λ(f, g) ≠ 0`.

This is exactly Mathlib's `Polynomial.resultant_ne_zero` specialized to the base ring
`R = ℂ[t]`; the paper's hypothesis `gcd(F₁, F₂) = 1` is the monic-normalized form of
`IsCoprime`. -/
theorem resultant_ne_zero_of_isCoprime (f g : Polynomial (Polynomial ℂ))
    (h : IsCoprime f g) : Polynomial.resultant f g ≠ 0 :=
  Polynomial.resultant_ne_zero f g h

/-- Contrapositive form: a vanishing resultant forces a common factor.  This is the direction
used when the paper argues that a bad fibre produces a non-unit gcd. -/
theorem not_isCoprime_of_resultant_eq_zero (f g : Polynomial (Polynomial ℂ))
    (h : Polynomial.resultant f g = 0) : ¬ IsCoprime f g := by
  intro hcop
  exact resultant_ne_zero_of_isCoprime f g hcop h

/-! ### 5. The Bézout / adjugate form `U F₁ + V F₂ = C D` -/

/-- **Bézout form of the resultant.**  For `f, g ∈ ℂ[t][λ]` with `f.natDegree ≠ 0` or
`g.natDegree ≠ 0`, there exist `u, v ∈ ℂ[t][λ]` with

`u.degree < g.natDegree`, `v.degree < f.natDegree`, and `f * u + g * v = C (Res_λ(f, g))`.

This is a direct specialization of Mathlib's
`Polynomial.exists_mul_add_mul_eq_C_resultant`, whose proof goes through the adjugate of the
Sylvester matrix (`adjSylvester`): it exhibits the resultant as a `ℂ[t][λ]`-linear combination
of `f` and `g` with the constant `C D` on the right.  In the paper's notation this is
`U F₁ + V F₂ = C D`, i.e. it is precisely the Bézout identity used in Theorem 8/19. -/
theorem exists_bezout_C_resultant (f g : Polynomial (Polynomial ℂ))
    (h : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) :
    ∃ u v : Polynomial (Polynomial ℂ),
      u.degree < (g.natDegree : WithBot ℕ) ∧ v.degree < (f.natDegree : WithBot ℕ) ∧
        f * u + g * v = Polynomial.C (Polynomial.resultant f g) :=
  Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl h

end Q1Paper.PaperV

/-! ### Axiom audit

The only axioms allowed by the project are `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms Q1Paper.PaperV.natDegree_det_le
#print axioms Q1Paper.PaperV.sylvester_entry_natDegree_le
#print axioms Q1Paper.PaperV.resultant_natDegree_le
#print axioms Q1Paper.PaperV.resultant_natDegree_le_sq
#print axioms Q1Paper.PaperV.resultant_ne_zero_of_isCoprime
#print axioms Q1Paper.PaperV.not_isCoprime_of_resultant_eq_zero
#print axioms Q1Paper.PaperV.exists_bezout_C_resultant
