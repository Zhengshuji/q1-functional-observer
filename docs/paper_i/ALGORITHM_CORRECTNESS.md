# Algorithm correctness: what is proved, what is missing

Answers the question "are Algorithms 1 and 2 verified?" — **no**, but the gap is specific and can be
stated exactly.  Four things are routinely confused, and this document keeps them apart:

| state | meaning |
|---|---|
| **kernel-proved** | the statement is in Lean and in `Audit.lean` |
| **conditional** | kernel-proved relative to an explicitly declared external backend or cost model |
| **paper-only** | a proof exists in the paper, no Lean statement |
| **program** | an executable program exists; this says nothing about algorithmic correctness |

The three-step chain `semantic equivalence ≠ algorithm correctness ≠ bit-complexity bound` is the
point of the table below: the first is largely kernel-proved, the second is not, the third is
conditional.

## The six propositions, current state

| id | proposition | state | evidence / gap |
|---|---|---|---|
| **A** | *Parameterization completeness*: every feasible free block is covered by the enumeration over `t` | **kernel-proved** (at the level of `W`) | `claim4_converse`: for every `W` with `row(L₀M) ≤ W ≤ row M` and `dim(W/W₀) ≤ r` there is `R` with exactly `r` rows and `row([L₀;R]M) = W` |
| **B** | *Chart coverage*: every relevant subspace lies in some Grassmann chart | **kernel-proved** | `exists_chart_bases` (the `E₀`,`E_Q` data), chart completion for every `t`-dimensional subspace of `V/W₀`, and the chart count `fpt_chart_count_le` |
| **C** | *Certificate correctness*: the algebraic constraints are equivalent to the original conditions | **kernel-proved in both directions**, at the compressed level and against the paper's complex-λ specification | `phiPoint_of_conditions` (forward), `feasible_of_phiPoint` (backward); `ComplexSoundness.decComplex_of_phiPoint` and `ComplexCompleteness.phiPoint_of_complexDEC` (the latter carries `1 ≤ ω`) |
| **D** | *Backend correctness*: the real-algebraic decision procedure is correct | **not proved, not attempted** | `RenegarBackend` carries a cost bound and no correctness field; Renegar's algorithm is cited |
| **E** | *Edge cases*: `q < r₀`, `ω = 0`, `r = 0` | **partly kernel-proved** | `q < r₀` is one line; `r = 0` is `prop4_r0_iff_spectral`; `ω = 0` is *not* covered by the completeness theorem (its Gram certificate needs `1 ≤ ω`) and is a separate case in the paper |
| **F** | *Complexity* | **conditional** + **kernel-proved core** | the Claim 19/21 bit-cost chain (`ExactDiv`, `ComplexityCounts`) is kernel-checked; Theorems 1 and 2 are conditional on `ChartSpecFixedDeg` / `FptChartSpec` (inhabited, exponents explicit) |

## What is actually missing

Three separate gaps, often reported as one:

1. **Assembly of the algorithm.**  C gives an equivalence between the conditions and the existence
   of a chart point; it does *not* give the procedure that enumerates the charts, calls the backend on
   each, and returns a verdict.  That assembly — including termination and the `ω = 0` branch — is
   paper-level.  `Q1Paper/PaperI/Algorithms/{FixedOrder,FixedParameter}` formalise the counting and the
   chart data, not an executable decision procedure.
2. **The witness structure is not the algorithm's variable envelope.**  `PhiPoint` carries `B`
   (`ω×k`) and `X_L` (`ω×q`) as fields, so its two-way equivalence does not establish the paper's
   `O(q²)` variable count: eliminating `B` through the rank-consistency system (Claim 8) and keeping
   only `X, G, x` as real variables is **not** formalised.  This is the gap that separates "the
   compressed-level equivalence is proved" from "Algorithm 1's ETR system is proved".
3. **Backend correctness (D).**  Theorems 1 and 2 consume a cost model, so "Algorithm 1 is verified"
   would require proving Renegar's procedure correct, which the artifact does not do.

Conversely, the *core* is stronger than "not verified" suggests: the certificate equivalence is
kernel-checked in both directions, against the paper's complex-λ specification, and the `r = 0`
branch has an exact decision procedure with certificates in both directions
(`verification/algorithms/paper_i/decide_r0.py`).

## Lean statements that exist and their limits

* `ComplexCompleteness.phiPoint_of_complexDEC` carries `1 ≤ ω`; the zero-rank branch is paper-level.
* `theorem1_conditional_params_fixedDeg` is the audited form of Theorem 1; the later, more faithful
  Renegar interface (`Algorithms/FixedOrder/RenegarFaithful.lean`) is **not** imported by
  `MainTheorems.lean` and **not** audited — see `docs/paper_i/RENEGAR_FAITHFUL.md`.
* No declaration anywhere states "the algorithm terminates and returns the correct verdict"; that is
  exactly the assembly above.

## Programs

`decide.py` is three-valued: it decides feasibility with exact rules and can refute with explicit
certificates, but when neither succeeds it answers `unknown`; it is not a decision procedure for
infeasibility.  `fpt.py` is the same shape.  `decide_r0.py` is the only program whose two directions
are both certified.  The full table is in
`docs/architecture/ALGORITHM_IMPLEMENTATION_STATUS.md`; the evidence grading is in
`docs/architecture/VERIFICATION_POLICY.md`.

## Historical note

Earlier versions of this file described C as "the single missing theorem" and recorded a failed
attempt at the `DECℂ` lift (a `fromRows`-commutation lemma).  Both are superseded: C is proved at the
compressed level and against `complexDEC`, and the lift through `fromRows` was closed by
`ComplexCompleteness`.  The deleted attempt was deleted because it contained a `sorry`; the tree has
none, and CI checks that.
