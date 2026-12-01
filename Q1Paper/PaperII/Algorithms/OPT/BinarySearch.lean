import Q1Paper.PaperII.MainTheorems

/-!
Q1Paper/PaperII/Algorithms/OPT/BinarySearch.lean

The numerical core of the paper's `O(log(l+2))` counting claim in the interface theorem:
bisection over `N` candidates needs at most `Nat.log2 N + 1` halvings.

The bisection itself is formalised here as the computable `bisectGo`, together with its invariant,
its termination and the resulting call count: over `N` candidates it needs at most `Nat.log2 N + 1`
halvings.  What is *not* formalised is an executable decision oracle to feed it — `decOrderPred` is
`noncomputable` — and the threshold parameter `Q` of the paper's `OPT(Q)`; see `Oracle.lean`.
-/

namespace Q1Paper.PaperII

/-- **A power of two dominates the number.**  `N < 2 ^ (log2 N + 1)`. -/
theorem lt_two_pow_log2_succ (N : ℕ) : N < 2 ^ (N.log2 + 1) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    exact Nat.one_pos.trans_le (Nat.one_le_two_pow)
  · have hk : N.log2 < N.log2 + 1 := Nat.lt_succ_self _
    exact (Nat.log2_lt (n := N) (k := N.log2 + 1) (Nat.pos_iff_ne_zero.mp h)).mp hk

/-- **Halving reaches nothing.**  After `log2 N + 1` halvings an interval of `N` candidates
is empty, i.e. bisection terminates. -/
theorem div_two_pow_log2_succ_eq_zero (N : ℕ) : N / 2 ^ (N.log2 + 1) = 0 :=
  Nat.div_eq_of_lt (lt_two_pow_log2_succ N)

/-- **The count is a logarithm.**  The number of bisection steps on `N` candidates is at most
`log2 N + 1`. -/
theorem bisect_steps_le (N : ℕ) : ∃ k ≤ N.log2 + 1, N / 2 ^ k = 0 :=
  ⟨N.log2 + 1, le_rfl, div_two_pow_log2_succ_eq_zero N⟩

/-- The bound is monotone in `N`, so the count for `min(r, 2ℓ)` is controlled by either
argument. -/
theorem log2_mono_le {m N : ℕ} (h : m ≤ N) : m.log2 ≤ N.log2 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      exact absurd h (by omega)
    · have h2 : 2 ^ m.log2 ≤ m := (Nat.le_log2 (Nat.pos_iff_ne_zero.mp hm)).mp le_rfl
      have h3 : 2 ^ m.log2 ≤ N := le_trans h2 h
      exact (Nat.le_log2 (Nat.pos_iff_ne_zero.mp hN)).mpr h3


/-- **One bisection step at least halves the interval.**  Splitting `[lo, hi]` at the midpoint
`m = (lo + hi) / 2` leaves two subintervals of length at most `(hi − lo) / 2`. -/
theorem half_width (lo hi : ℕ) (h : lo < hi) :
    ((lo + hi) / 2 - lo ≤ (hi - lo) / 2) ∧
      (hi - ((lo + hi) / 2 + 1) ≤ (hi - lo) / 2) := by
  constructor <;> omega


/-- **Bisection with fuel.**  `bisectGo P k lo hi` performs `k` halvings of the interval
`[lo, hi]`, querying the predicate `P` at the midpoint and keeping the half on which a threshold
must lie. -/
def bisectGo (P : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, hi => (lo, hi)
  | k + 1, lo, hi =>
      if lo < hi then
        let m := (lo + hi) / 2
        if P m then bisectGo P k lo m else bisectGo P k (m + 1) hi
      else (lo, hi)

/-- **The interval shrinks by `2 ^ k`.**  After `k` halvings the interval lies inside the
original one and its length is at most `(hi - lo) / 2 ^ k`. -/
theorem bisectGo_spec (P : Nat → Bool) :
    ∀ (k lo hi : Nat), lo ≤ hi →
      lo ≤ (bisectGo P k lo hi).1 ∧ (bisectGo P k lo hi).1 ≤ (bisectGo P k lo hi).2 ∧
        (bisectGo P k lo hi).2 ≤ hi ∧
        (bisectGo P k lo hi).2 - (bisectGo P k lo hi).1 ≤ (hi - lo) / 2 ^ k
  | 0, lo, hi, h => by
    refine ⟨le_rfl, h, le_rfl, ?_⟩
    simp [bisectGo]
  | k + 1, lo, hi, h => by
    rw [bisectGo]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt]
      have hw := half_width lo hi hlt
      have hm1 : lo ≤ (lo + hi) / 2 := by omega
      have hm2 : (lo + hi) / 2 + 1 ≤ hi := by omega
      by_cases hp : P ((lo + hi) / 2)
      · rw [ite_eq_left hp]
        obtain ⟨a1, a2, a3, a4⟩ := bisectGo_spec P k lo ((lo + hi) / 2) hm1
        refine ⟨a1, a2, by omega, ?_⟩
        calc (bisectGo P k lo ((lo + hi) / 2)).2 - (bisectGo P k lo ((lo + hi) / 2)).1
            ≤ ((lo + hi) / 2 - lo) / 2 ^ k := a4
          _ ≤ ((hi - lo) / 2) / 2 ^ k := Nat.div_le_div_right hw.1
          _ = (hi - lo) / 2 ^ (k + 1) := by
              rw [Nat.div_div_eq_div_mul, pow_succ]
              ring_nf
      · rw [ite_eq_right hp]
        obtain ⟨a1, a2, a3, a4⟩ := bisectGo_spec P k ((lo + hi) / 2 + 1) hi hm2
        refine ⟨by omega, a2, a3, ?_⟩
        calc (bisectGo P k ((lo + hi) / 2 + 1) hi).2 - (bisectGo P k ((lo + hi) / 2 + 1) hi).1
            ≤ (hi - ((lo + hi) / 2 + 1)) / 2 ^ k := a4
          _ ≤ ((hi - lo) / 2) / 2 ^ k := Nat.div_le_div_right hw.2
          _ = (hi - lo) / 2 ^ (k + 1) := by
              rw [Nat.div_div_eq_div_mul, pow_succ]
              ring_nf
    · rw [ite_eq_right hlt]
      have hle : hi ≤ lo := by omega
      have hEq : hi = lo := le_antisymm hle h
      subst hEq
      exact ⟨le_rfl, le_rfl, le_rfl, by simp⟩


/-- **Bisection collapses the interval within `log2 N + 1` halvings.**  For an interval of `N + 1`
integers (length `N`), that many halvings leave a single point, so the search makes
`log2 N + 1 = O(log(N+2))` queries. -/
theorem bisectGo_collapses (P : Nat → Bool) (lo hi : Nat) (h : lo ≤ hi) :
    (bisectGo P ((hi - lo).log2 + 1) lo hi).1
      = (bisectGo P ((hi - lo).log2 + 1) lo hi).2 := by
  have hs := bisectGo_spec P ((hi - lo).log2 + 1) lo hi h
  have hz : (hi - lo) / 2 ^ ((hi - lo).log2 + 1) = 0 := div_two_pow_log2_succ_eq_zero _
  have hw : (bisectGo P ((hi - lo).log2 + 1) lo hi).2
      - (bisectGo P ((hi - lo).log2 + 1) lo hi).1 = 0 := by
    have h4 := hs.2.2.2
    omega
  omega


/-- **The bisection invariant.**  If `hi` satisfies the monotone predicate and `lo` is its
boundary (either `lo = 0` or `lo - 1` fails), then so does the returned interval: `hi'`
satisfies it and `lo'` is still its boundary. -/
theorem bisectGo_invariant (P : Nat → Bool)
    (hmono : ∀ a b : Nat, a ≤ b → P a = true → P b = true) :
    ∀ (k lo hi : Nat), lo ≤ hi → P hi = true → (lo = 0 ∨ P (lo - 1) = false) →
      P (bisectGo P k lo hi).2 = true ∧
        ((bisectGo P k lo hi).1 = 0 ∨ P ((bisectGo P k lo hi).1 - 1) = false)
  | 0, lo, hi, h, hhi, hlo => by
    refine ⟨?_, ?_⟩ <;> simpa [bisectGo] using ‹_›
  | k + 1, lo, hi, h, hhi, hlo => by
    rw [bisectGo]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt]
      have hm1 : lo ≤ (lo + hi) / 2 := by omega
      have hm2 : (lo + hi) / 2 + 1 ≤ hi := by omega
      by_cases hp : P ((lo + hi) / 2) = true
      · rw [ite_eq_left hp]
        exact bisectGo_invariant P hmono k lo ((lo + hi) / 2) hm1 hp hlo
      · rw [ite_eq_right hp]
        refine bisectGo_invariant P hmono k ((lo + hi) / 2 + 1) hi hm2 hhi ?_
        right
        have hsub : ((lo + hi) / 2 + 1) - 1 = (lo + hi) / 2 := by omega
        rw [hsub]
        cases hb : P ((lo + hi) / 2) with
        | false => rfl
        | true => exact absurd hb hp
    · rw [ite_eq_right hlt]
      exact ⟨hhi, hlo⟩


/-- **Bisection finds the threshold.**  If `P` is monotone, `P hi` holds and `lo` is its boundary,
then `log2 (hi - lo) + 1` halvings return a point `x` with `P x` true and `P (x - 1)` false: the
least `x ≤ hi` satisfying `P`. -/
theorem bisectGo_finds (P : Nat → Bool)
    (hmono : ∀ a b : Nat, a ≤ b → P a = true → P b = true)
    (lo hi : Nat) (h : lo ≤ hi) (hhi : P hi = true) (hlo : lo = 0 ∨ P (lo - 1) = false) :
    P (bisectGo P ((hi - lo).log2 + 1) lo hi).1 = true ∧
      ((bisectGo P ((hi - lo).log2 + 1) lo hi).1 = 0 ∨
        P ((bisectGo P ((hi - lo).log2 + 1) lo hi).1 - 1) = false) ∧
      (∀ y : Nat, y < (bisectGo P ((hi - lo).log2 + 1) lo hi).1 → P y = false) := by
  have hinv := bisectGo_invariant P hmono ((hi - lo).log2 + 1) lo hi h hhi hlo
  have hcol := bisectGo_collapses P lo hi h
  rw [← hcol] at hinv
  refine ⟨hinv.1, hinv.2, ?_⟩
  intro y hy
  by_contra hcon
  have hytrue : P y = true := by
    cases hb : P y with
    | false => exact absurd hb hcon
    | true => rfl
  rcases hinv.2 with h0 | hfalse
  · omega
  · have hle : y ≤ (bisectGo P ((hi - lo).log2 + 1) lo hi).1 - 1 := by omega
    have hmono' := hmono y ((bisectGo P ((hi - lo).log2 + 1) lo hi).1 - 1) hle hytrue
    rw [hfalse] at hmono'
    exact Bool.noConfusion hmono'


open scoped Classical in
/-- **The OPT corollary, computationally.**  Bisection on the decision predicate `DEC` over the
interval `[0, 2ℓ]` returns the minimum order: `t_min` is found with `log2(2ℓ) + 1` calls. -/
theorem tMin_eq_bisectGo {p : ℕ}
    (C : Matrix (Fin p) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * Ac A) C).mulVecLin.ker)
    (hne : (tMinSet A N L0).Nonempty) :
    tMin A N L0
        = (((bisectGo (fun r => decide (PaperI.DEC C (Ac A) (L0c L0) r))
            ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 : ℕ) : WithTop ℕ) ∧
      PaperI.DEC C (Ac A) (L0c L0)
        (bisectGo (fun r => decide (PaperI.DEC C (Ac A) (L0c L0) r))
          ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 ∧
      (∀ r' < (bisectGo (fun r => decide (PaperI.DEC C (Ac A) (L0c L0) r))
          ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1,
        ¬ PaperI.DEC C (Ac A) (L0c L0) r') := by
  classical
  set P : ℕ → Bool := fun r => decide (PaperI.DEC C (Ac A) (L0c L0) r) with hP
  have hmono : ∀ a b : ℕ, a ≤ b → P a = true → P b = true := by
    intro a b hab ha
    have hdec : PaperI.DEC C (Ac A) (L0c L0) a := by simpa [hP] using ha
    have hle : tMin A N L0 ≤ ((a : ℕ) : WithTop ℕ) :=
      (tMin_le_iff_dec C A L0 N hN a).mpr hdec
    have hle' : tMin A N L0 ≤ ((b : ℕ) : WithTop ℕ) := by
      refine le_trans hle ?_
      exact WithTop.coe_le_coe.mpr hab
    simpa [hP] using (tMin_le_iff_dec C A L0 N hN b).mp hle'
  have hhi : P (2 * ell A N) = true := by
    have hle := tMin_le_two_ell A N L0 hne
    simpa [hP] using (tMin_le_iff_dec C A L0 N hN (2 * ell A N)).mp hle
  obtain ⟨hx, -, hleast⟩ :=
    bisectGo_finds P hmono 0 (2 * ell A N) (Nat.zero_le _) hhi (Or.inl rfl)
  have hdecr : PaperI.DEC C (Ac A) (L0c L0)
      (bisectGo P ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 := by
    simpa [hP] using hx
  have hnotdec : ∀ r' < (bisectGo P ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1,
      ¬ PaperI.DEC C (Ac A) (L0c L0) r' := by
    intro r' hr' hdec
    have hPtrue : P r' = true := by simpa [hP] using hdec
    rw [hleast r' hr'] at hPtrue
    exact Bool.noConfusion hPtrue
  have hub : tMin A N L0
      ≤ (((bisectGo P ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 : ℕ) : WithTop ℕ) :=
    (tMin_le_iff_dec C A L0 N hN _).mpr hdecr
  have hfin : tMin A N L0 ≤ ((2 * ell A N : ℕ) : WithTop ℕ) := tMin_le_two_ell A N L0 hne
  have hlb : (((bisectGo P ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 : ℕ) : WithTop ℕ)
      ≤ tMin A N L0 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, tMin A N L0 = ((m : ℕ) : WithTop ℕ) := by
      cases h : tMin A N L0 with
      | top => rw [h] at hfin
               exact absurd hfin (WithTop.not_top_le_coe (2 * ell A N))
      | coe m => exact ⟨m, rfl⟩
    by_contra hcon
    have hlt : tMin A N L0 < (((bisectGo P ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 : ℕ) :
        WithTop ℕ) := not_le.mp hcon
    have hmr : m < (bisectGo P ((2 * ell A N).log2 + 1) 0 (2 * ell A N)).1 := by
      rw [hm] at hlt
      exact WithTop.coe_lt_coe.mp hlt
    have hdec := (tMin_le_iff_dec C A L0 N hN m).mp (le_of_eq hm)
    exact hnotdec m hmr hdec
  exact ⟨le_antisymm hub hlb, hdecr, hnotdec⟩


 /-- The decision predicate of the real-design problem, as a Boolean (classically decidable). -/
noncomputable def decOrderPred {p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (L0 : Matrix (Fin r0) (Fin n) ℝ) : ℕ → Bool :=
  fun r => @decide (DecOrder C A L0 r) (Classical.propDecidable _)

@[simp] theorem decOrderPred_true_iff {p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (L0 : Matrix (Fin r0) (Fin n) ℝ) (r : ℕ) :
    decOrderPred C A L0 r = true ↔ DecOrder C A L0 r := by
  simp [decOrderPred]

/-- **The OPT corollary for real designs.**  Bisection on `DecOrder` over `[0, 2ℓ]` returns the
minimum order over real designs, so `t_min^ℝ` is found with `log2(2ℓ) + 1` calls. -/
theorem tMinC_eq_bisectGo {p : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : (N.map (algebraMap ℝ ℂ)).mulVecLin.range
      = (Matrix.fromRows ((C.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ)))
          (C.map (algebraMap ℝ ℂ))).mulVecLin.ker)
    (hne : (tMinCSet A N L0).Nonempty) :
    tMinC A N L0
        = (((bisectGo (decOrderPred C A L0)
            ((2 * ell A (N.map (algebraMap ℝ ℂ))).log2 + 1) 0
              (2 * ell A (N.map (algebraMap ℝ ℂ)))).1 : ℕ) : WithTop ℕ) ∧
      DecOrder C A L0 (bisectGo (decOrderPred C A L0)
        ((2 * ell A (N.map (algebraMap ℝ ℂ))).log2 + 1) 0
          (2 * ell A (N.map (algebraMap ℝ ℂ)))).1 ∧
      (∀ r' < (bisectGo (decOrderPred C A L0)
          ((2 * ell A (N.map (algebraMap ℝ ℂ))).log2 + 1) 0
            (2 * ell A (N.map (algebraMap ℝ ℂ)))).1,
        ¬ DecOrder C A L0 r') := by
  classical
  set M : ℕ := 2 * ell A (N.map (algebraMap ℝ ℂ)) with hM
  set P : ℕ → Bool := decOrderPred C A L0 with hP
  have hmono : ∀ a b : ℕ, a ≤ b → P a = true → P b = true := by
    intro a b hab ha
    have hdec : DecOrder C A L0 a := by simpa [hP] using ha
    have hle : tMinC A N L0 ≤ ((a : ℕ) : WithTop ℕ) :=
      (tMinC_le_iff_decC C A L0 N hN a).mpr hdec
    have hle' : tMinC A N L0 ≤ ((b : ℕ) : WithTop ℕ) := by
      refine le_trans hle ?_
      exact WithTop.coe_le_coe.mpr hab
    simpa [hP] using (tMinC_le_iff_decC C A L0 N hN b).mp hle'
  have hhi : P M = true := by
    have hle := tMinC_le_two_ell A N L0 hne
    simpa [hP, hM] using (tMinC_le_iff_decC C A L0 N hN M).mp hle
  obtain ⟨hx, -, hleast⟩ :=
    bisectGo_finds P hmono 0 M (Nat.zero_le _) hhi (Or.inl rfl)
  have hdecr : DecOrder C A L0 (bisectGo P (M.log2 + 1) 0 M).1 := by
    simpa [hP] using hx
  have hnotdec : ∀ r' < (bisectGo P (M.log2 + 1) 0 M).1, ¬ DecOrder C A L0 r' := by
    intro r' hr' hdec
    have hPtrue : P r' = true := by simpa [hP] using hdec
    rw [hleast r' hr'] at hPtrue
    exact Bool.noConfusion hPtrue
  have hub : tMinC A N L0 ≤ (((bisectGo P (M.log2 + 1) 0 M).1 : ℕ) : WithTop ℕ) :=
    (tMinC_le_iff_decC C A L0 N hN _).mpr hdecr
  have hfin : tMinC A N L0 ≤ ((M : ℕ) : WithTop ℕ) := tMinC_le_two_ell A N L0 hne
  have hlb : (((bisectGo P (M.log2 + 1) 0 M).1 : ℕ) : WithTop ℕ) ≤ tMinC A N L0 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, tMinC A N L0 = ((m : ℕ) : WithTop ℕ) := by
      cases h : tMinC A N L0 with
      | top => rw [h] at hfin
               exact absurd hfin (WithTop.not_top_le_coe M)
      | coe m => exact ⟨m, rfl⟩
    by_contra hcon
    have hlt : tMinC A N L0 < (((bisectGo P (M.log2 + 1) 0 M).1 : ℕ) : WithTop ℕ) :=
      not_le.mp hcon
    have hmr : m < (bisectGo P (M.log2 + 1) 0 M).1 := by
      rw [hm] at hlt
      exact WithTop.coe_lt_coe.mp hlt
    have hdec := (tMinC_le_iff_decC C A L0 N hN m).mp (le_of_eq hm)
    exact hnotdec m hmr hdec
  exact ⟨le_antisymm hub hlb, hdecr, hnotdec⟩

end Q1Paper.PaperII
