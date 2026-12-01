import Q1Paper.PaperII.Algorithms.OPT.BinarySearch

/-!
Q1Paper/PaperII/Algorithms/OPT/Oracle.lean

The interface the optimisation procedure needs, and the `OPT(Q)` search built on it.

`bisectGo` is computable, but it needs a Boolean predicate.  `DEC` in this paper is a `Prop`
(`DecOrder`), and the `Bool`-valued `decOrderPred` is `noncomputable`: it decides a proposition
classically, so it is not an algorithm.  The computational content of `OPT` is therefore exactly
one oracle — a Boolean function together with a proof that it decides the feasibility predicate.
That is `DecisionOracle` below.

**Which parameter the oracle is queried at.**  `OPT` searches over the *free-row count* `t`, and the
order it returns is `r0 + t`.  So the predicate `optUpTo` consumes is the feasibility of the order
`r0 + t`, not the feasibility of the order `t`.  When the instance is `DecOrder`, the oracle is
therefore built at `fun t => DecOrder C A L0 (r0 + t)`; `shiftOracle` below does exactly that
conversion, so `DecisionOracle (DecOrder C A L0)` can be reused without silently reading `t` as an
order.

Scope of what is proved here.  The theorems below establish the branch behaviour of `optUpTo`,
the least-feasible-point specification, and the abstract `+∞` contract:
`optUpTo_eq_top_iff` says that the result is `⊤` exactly when the window is empty or contains no
feasible index.  What is *not* here: a concrete executable DEC oracle (the oracle is a hypothesis),
the bridge identifying this generic `OPT(Q)` result with the paper's `tMin`/`tMinC` statements
in the full design setting, and a costed end-to-end implementation.
-/

namespace Q1Paper.PaperII

/-- A decision oracle for `Dec`: a Boolean function that is correct at every order.  This is the
only computational input `OPT` needs; it is *not* an instance of a solver. -/
structure DecisionOracle (Dec : ℕ → Prop) where
  /-- The Boolean answer at order `r`. -/
  run : ℕ → Bool
  /-- The oracle is correct at every order. -/
  correct : ∀ r, run r = true ↔ Dec r

/-- **Re-index an oracle along `t ↦ r0 + t`.**  `OPT` queries its oracle at the free-row count `t`,
so an oracle for `Dec` at orders has to be shifted before it can be used: the result decides
`fun t => Dec (r0 + t)`. -/
def shiftOracle {Dec : ℕ → Prop} {r0 : ℕ} (O : DecisionOracle Dec) :
    DecisionOracle (fun t => Dec (r0 + t)) where
  run t := O.run (r0 + t)
  correct t := O.correct (r0 + t)

/-- **The paper's `OPT(Q)`.**  Searching over the free-row count `t` in `[0, min (Q - r0) M]`, it
returns `r0 + t_min` when the upper end is feasible and `⊤` otherwise.  `M` is the structural bound
(`2ℓ` in the paper); the published lower bound `q₀` is deliberately not built in — it would only
shrink the window.  The predicate `run` is queried at `t`, i.e. it must decide the order `r0 + t`. -/
def optUpTo (run : ℕ → Bool) (r0 Q M : ℕ) : WithTop ℕ :=
  if Q < r0 then ⊤
  else
    let hi := min (Q - r0) M
    if run hi then
      (((r0 + (bisectGo run (hi.log2 + 1) 0 hi).1 : ℕ)) : WithTop ℕ)
    else ⊤

/-- **Empty threshold.**  When `Q < r0` there is no order to search, and `OPT(Q)` answers `⊤`. -/
@[simp] theorem optUpTo_empty {run : ℕ → Bool} {r0 Q M : ℕ} (h : Q < r0) :
    optUpTo run r0 Q M = ⊤ := by
  simp [optUpTo, h]

/-- **Rejected upper end.**  When the order bound is not empty but the oracle rejects the window's
upper end, `OPT(Q)` answers `⊤`: no order up to `Q` is feasible. -/
theorem optUpTo_eq_top_of_upper_false {run : ℕ → Bool} {r0 Q M : ℕ}
    (hQ : ¬ Q < r0) (h : run (min (Q - r0) M) = false) :
    optUpTo run r0 Q M = ⊤ := by
  simp [optUpTo, hQ, h]

/-- **Accepted upper end.**  When the window's upper end is accepted, `OPT(Q)` returns a finite
order — the bisection's answer — and not `⊤`. -/
theorem optUpTo_ne_top_of_upper_true {run : ℕ → Bool} {r0 Q M : ℕ}
    (hQ : ¬ Q < r0) (h : run (min (Q - r0) M) = true) :
    optUpTo run r0 Q M ≠ ⊤ := by
  simp [optUpTo, hQ, h]

/-- **`OPT(Q)` is `⊤` or returns the least feasible `t` in the window.**  On a monotone oracle the
answer is either `⊤` (no admissible order) or `r0 + t` where `t` lies in `[0, min (Q - r0) M]`, is
accepted by the oracle, and nothing below it is: the bisection's answer, exhibited by the invariant
`bisectGo_finds`. -/
theorem optUpTo_spec {run : ℕ → Bool}
    (hmono : ∀ a b : ℕ, a ≤ b → run a = true → run b = true) (r0 Q M : ℕ) :
    optUpTo run r0 Q M = ⊤ ∨
      ∃ t ≤ min (Q - r0) M,
        optUpTo run r0 Q M = ((r0 + t : ℕ) : WithTop ℕ) ∧ run t = true ∧
          ∀ t' < t, run t' = false := by
  by_cases hQ : Q < r0
  · exact Or.inl (optUpTo_empty hQ)
  · dsimp only [optUpTo]
    rw [ite_eq_right hQ]
    by_cases hr : run (min (Q - r0) M) = true
    · have hfind := bisectGo_finds run hmono 0 (min (Q - r0) M) (Nat.zero_le _) hr (Or.inl rfl)
      refine Or.inr ⟨(bisectGo run ((min (Q - r0) M).log2 + 1) 0 (min (Q - r0) M)).1, ?_, ?_,
        hfind.1, hfind.2.2⟩
      · have hspec := bisectGo_spec run ((min (Q - r0) M).log2 + 1) 0 (min (Q - r0) M)
          (Nat.zero_le _)
        exact le_trans hspec.2.1 hspec.2.2.1
      · rw [ite_eq_left hr]
    · exact Or.inl (by rw [ite_eq_right hr])

/-- **The `+∞` contract.**  For a correct oracle on a monotone predicate, `OPT(Q)` answers `⊤`
exactly when the threshold is empty or no `t` in the window satisfies the predicate.  In the paper's
terms the predicate is `fun t => DEC (r0 + t)`, obtained from an oracle on orders by `shiftOracle`;
this theorem is where "`⊤` means no admissible order up to `Q`" is proved. -/
theorem optUpTo_eq_top_iff {P : ℕ → Prop} (O : DecisionOracle P)
    (hmono : ∀ a b : ℕ, a ≤ b → O.run a = true → O.run b = true) {r0 Q M : ℕ} :
    optUpTo O.run r0 Q M = ⊤ ↔ Q < r0 ∨ ∀ t ≤ min (Q - r0) M, ¬ P t := by
  by_cases hQ : Q < r0
  · simp [hQ]
  · constructor
    · intro htop
      refine Or.inr ?_
      intro t ht hPt
      exact optUpTo_ne_top_of_upper_true hQ (hmono t _ ht ((O.correct t).mpr hPt)) htop
    · intro h
      rcases h with hlt | hnone
      · exact absurd hlt hQ
      · have hfalse : O.run (min (Q - r0) M) = false := by
          cases hb : O.run (min (Q - r0) M) with
          | false => rfl
          | true =>
            exact absurd ((O.correct (min (Q - r0) M)).mp hb) (hnone _ le_rfl)
        exact optUpTo_eq_top_of_upper_false hQ hfalse

end Q1Paper.PaperII
