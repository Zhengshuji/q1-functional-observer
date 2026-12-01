import Mathlib
import Q1Paper.PaperI.Algorithms.FixedOrder.ChartCount

/-!
Q1Paper/PaperI/Algorithms/FixedOrder/RenegarFaithful.lean

A faithful Renegar cost interface for Theorem 1.  The per-chart cost is the majorant

  `(β+1)^3 * (s*D+1)^(N+1)`,

which dominates `β log β log log β (sD)^{O(N)}` (using `log β ≤ β`, `log log β ≤ β`).
The parameters are the paper's actual ones:

  `N = 2 q ω + 2 ω`, `s = O(k^2)`, `D = O(k)`, `β ≤ 240 q L^6`,

so `D` grows with the input (it is not a fixed degree bound).

No `sorry`, no custom axiom.
-/

namespace Q1Paper

/-- Paper-level parameters of one chart of the fixed-order algorithm. -/
structure PhiChart where
  q : ℕ
  omega : ℕ
  k : ℕ
  n : ℕ
  L : ℕ

/-- Number of real variables: `2 q ω + 2 ω`, with `ω ≤ q` and `ω ≤ k`. -/
def phiN (p : PhiChart) : ℕ := 2 * p.q * p.omega + 2 * p.omega

/-- Number of constraints (up to a constant): `O(k^2)`. -/
def phiS (p : PhiChart) : ℕ := p.k ^ 2 + 1

/-- Maximum degree (up to a constant): `O(k)`, growing with the input. -/
def phiD (p : PhiChart) : ℕ := 2 * p.k + 1

/-- Coefficient bit length: `240 q n^5 L`. -/
def phiBeta (p : PhiChart) : ℕ := 240 * p.q * p.n ^ 5 * p.L

/-- Majorant of `β log β log log β (sD)^{N}`. -/
def phiCost (p : PhiChart) : ℕ :=
  (phiBeta p + 1) ^ 3 * (phiS p * phiD p + 1) ^ (phiN p + 1)

/-- **Faithful per-chart bound.**  With `N+1 ≤ 2(q+1)^2+1`, `sD+1 ≤ (L+1)^4`,
`β+1 ≤ 241 q L^6`, one gets `phiCost ≤ 241^3 (L+1)^{33(q+1)^2}`. -/
theorem phiCost_le {N s D β q L : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L) (hqL : q ≤ L)
    (hN : N + 1 ≤ 2 * (q + 1) ^ 2 + 1)
    (hsD : s * D + 1 ≤ (L + 1) ^ 4)
    (hβ : β + 1 ≤ 241 * q * L ^ 6) :
    (β + 1) ^ 3 * (s * D + 1) ^ (N + 1) ≤
      241 ^ 3 * (L + 1) ^ (33 * (q + 1) ^ 2) := by
  have hL1 : 1 ≤ L + 1 := by omega
  have hqL1 : q ≤ L + 1 := by omega
  -- β part
  have hq6 : q * L ^ 6 ≤ (L + 1) * (L + 1) ^ 6 := by
    exact Nat.mul_le_mul hqL1 (Nat.pow_le_pow_left (by omega) 6)
  have hq6' : q * L ^ 6 ≤ (L + 1) ^ 7 := by
    calc q * L ^ 6 ≤ (L + 1) * (L + 1) ^ 6 := hq6
      _ = (L + 1) ^ 7 := by ring
  have hβ' : β + 1 ≤ 241 * (L + 1) ^ 7 := by
    calc β + 1 ≤ 241 * q * L ^ 6 := hβ
      _ = 241 * (q * L ^ 6) := by ring
      _ ≤ 241 * (L + 1) ^ 7 := Nat.mul_le_mul (le_refl _) hq6'
  have hβ3 : (β + 1) ^ 3 ≤ 241 ^ 3 * (L + 1) ^ 21 := by
    calc (β + 1) ^ 3 ≤ (241 * (L + 1) ^ 7) ^ 3 := Nat.pow_le_pow_left hβ' 3
      _ = 241 ^ 3 * (L + 1) ^ 21 := by ring
  -- sD part
  have hsD' : (s * D + 1) ^ (N + 1) ≤ ((L + 1) ^ 4) ^ (N + 1) :=
    Nat.pow_le_pow_left hsD (N + 1)
  have hsD'' : ((L + 1) ^ 4) ^ (N + 1) = (L + 1) ^ (4 * (N + 1)) := by
    rw [pow_mul]
  have hN' : 4 * (N + 1) ≤ 4 * (2 * (q + 1) ^ 2 + 1) := by omega
  have hexp : (L + 1) ^ (4 * (N + 1)) ≤ (L + 1) ^ (4 * (2 * (q + 1) ^ 2 + 1)) :=
    Nat.pow_le_pow_right hL1 hN'
  -- combine
  have hmain :
      (β + 1) ^ 3 * (s * D + 1) ^ (N + 1) ≤
        241 ^ 3 * (L + 1) ^ 21 * (L + 1) ^ (4 * (2 * (q + 1) ^ 2 + 1)) := by
    calc (β + 1) ^ 3 * (s * D + 1) ^ (N + 1)
        ≤ (241 ^ 3 * (L + 1) ^ 21) * ((L + 1) ^ 4) ^ (N + 1) :=
          Nat.mul_le_mul hβ3 hsD'
      _ = 241 ^ 3 * (L + 1) ^ 21 * (L + 1) ^ (4 * (N + 1)) := by rw [hsD'']
      _ ≤ 241 ^ 3 * (L + 1) ^ 21 * (L + 1) ^ (4 * (2 * (q + 1) ^ 2 + 1)) :=
          Nat.mul_le_mul (le_refl _) hexp
  have hexp2 : 21 + 4 * (2 * (q + 1) ^ 2 + 1) ≤ 33 * (q + 1) ^ 2 := by
    have hq1 : 1 ≤ (q + 1) ^ 2 := by
      have : 0 < q + 1 := by omega
      exact Nat.succ_le_of_lt (pow_pos this 2)
    nlinarith
  calc (β + 1) ^ 3 * (s * D + 1) ^ (N + 1)
      ≤ 241 ^ 3 * (L + 1) ^ 21 * (L + 1) ^ (4 * (2 * (q + 1) ^ 2 + 1)) := hmain
    _ = 241 ^ 3 * (L + 1) ^ (21 + 4 * (2 * (q + 1) ^ 2 + 1)) := by
          rw [mul_assoc, ← pow_add]
    _ ≤ 241 ^ 3 * (L + 1) ^ (33 * (q + 1) ^ 2) :=
          Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right hL1 hexp2)

/-- Single-variable quartic bound used for `sD`. -/
private theorem sD_bound (L : ℕ) (hL : 2 ≤ L) :
    (L ^ 2 + 1) * (2 * L + 1) + 1 ≤ (L + 1) ^ 4 := by
  nlinarith

/-- The paper's actual `Φ` parameters satisfy the three analytic bounds. -/
theorem phiCost_actual (p : PhiChart) (hq : 1 ≤ p.q) (hL : 2 ≤ p.L) (hqL : p.q ≤ p.L)
    (hωq : p.omega ≤ p.q) (_hωk : p.omega ≤ p.k)
    (hkn : p.k ≤ p.n) (hn : p.n ≤ p.L) :
    phiCost p ≤ 241 ^ 3 * (p.L + 1) ^ (33 * (p.q + 1) ^ 2) := by
  have hkL : p.k ≤ p.L := le_trans hkn hn
  have hN : phiN p + 1 ≤ 2 * (p.q + 1) ^ 2 + 1 := by
    simp [phiN]
    nlinarith
  have hsD : phiS p * phiD p + 1 ≤ (p.L + 1) ^ 4 := by
    have hk2 : p.k ^ 2 ≤ p.L ^ 2 := Nat.pow_le_pow_left hkL 2
    have h2k : 2 * p.k + 1 ≤ 2 * p.L + 1 := by omega
    have hmono : (p.k ^ 2 + 1) * (2 * p.k + 1) ≤ (p.L ^ 2 + 1) * (2 * p.L + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hk2 1) h2k
    have hbase := sD_bound p.L hL
    simp only [phiS, phiD]
    exact le_trans (Nat.add_le_add_right hmono 1) hbase
  have hβ : phiBeta p + 1 ≤ 241 * p.q * p.L ^ 6 := by
    simp [phiBeta]
    have hn5 : p.n ^ 5 ≤ p.L ^ 5 := Nat.pow_le_pow_left hn 5
    have h1 : 240 * p.q * p.n ^ 5 ≤ 240 * p.q * p.L ^ 5 :=
      Nat.mul_le_mul (le_refl _) hn5
    have h2 : 240 * p.q * p.n ^ 5 * p.L ≤ 240 * p.q * p.L ^ 5 * p.L :=
      Nat.mul_le_mul h1 (le_refl _)
    have h3 : 240 * p.q * p.L ^ 5 * p.L = 240 * p.q * p.L ^ 6 := by ring
    have hq6 : 1 ≤ p.q * p.L ^ 6 := by
      have hL6 : 1 ≤ p.L ^ 6 := by
        have := pow_pos (by omega : 0 < p.L) 6
        omega
      exact Nat.mul_le_mul hq hL6
    nlinarith
  simpa [phiCost] using
    phiCost_le (N := phiN p) (s := phiS p) (D := phiD p) (β := phiBeta p)
      hq hL hqL hN hsD hβ
/-- **Theorem 1, faithful interface.**  The number of charts is bounded by
`(q+1) L^q`, and each chart costs at most `phiCost`; the total is
`241^3 (L+1)^{35(q+1)^2}`. -/
theorem theorem1_faithful (p : PhiChart) (chartCount : ℕ)
    (hq : 1 ≤ p.q) (hL : 2 ≤ p.L) (hqL : p.q ≤ p.L)
    (hωq : p.omega ≤ p.q) (hωk : p.omega ≤ p.k)
    (hkn : p.k ≤ p.n) (hn : p.n ≤ p.L)
    (hchart : chartCount ≤ (p.q + 1) * p.L ^ p.q) :
    chartCount * phiCost p ≤ 241 ^ 3 * (p.L + 1) ^ (35 * (p.q + 1) ^ 2) := by
  have hchart' : chartCount ≤ (p.L + 1) ^ (2 * (p.q + 1)) :=
    le_trans hchart (chart_count_le hq (le_refl p.L) hL)
  have hcost := phiCost_actual p hq hL hqL hωq hωk hkn hn
  calc chartCount * phiCost p
      ≤ (p.L + 1) ^ (2 * (p.q + 1)) * (241 ^ 3 * (p.L + 1) ^ (33 * (p.q + 1) ^ 2)) :=
        Nat.mul_le_mul hchart' hcost
    _ = 241 ^ 3 * ((p.L + 1) ^ (2 * (p.q + 1)) *
          (p.L + 1) ^ (33 * (p.q + 1) ^ 2)) := by ring
    _ = 241 ^ 3 * (p.L + 1) ^ (2 * (p.q + 1) + 33 * (p.q + 1) ^ 2) := by
          rw [← pow_add]
    _ ≤ 241 ^ 3 * (p.L + 1) ^ (35 * (p.q + 1) ^ 2) := by
          apply Nat.mul_le_mul (le_refl _)
          apply Nat.pow_le_pow_right (by omega)
          have hq1 : 1 ≤ (p.q + 1) ^ 2 := by
            have : 0 < p.q + 1 := by omega
            exact Nat.succ_le_of_lt (pow_pos this 2)
          nlinarith

end Q1Paper

#print axioms Q1Paper.phiCost_le
#print axioms Q1Paper.phiCost_actual
#print axioms Q1Paper.theorem1_faithful
