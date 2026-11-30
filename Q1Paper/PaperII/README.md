# Paper II in Lean

The Lean 4 formalisation of *Minimum-order functional observers: an interface between decision,
optimisation and construction* (Paper II).  The paper's structural and algebraic results — the
minimum-order characterisation, monotonicity and saturation, the spectral lower bound and its
equality case, tightness, the real-design bridge, and the correctness and call count of the binary
search — have machine-checked declarations here.  The exact semi-algebraic sampling algorithm, its
bit-complexity analysis and the executable decision procedure are **paper-level**: they rest on
cited results.  `docs/paper_ii/PROOF_MAP.md` records that boundary item by item; this directory is
the whole of the formalisation.

## Verification

From the project root (`~/WorkSpace/lean4/Q1Paper`, toolchain `leanprover/lean4:v4.35.0`):

| command | what it checks |
|---|---|
| `lake build Q1Paper.PaperII.MainTheorems` | the whole development compiles |
| `lake build Q1Paper.PaperII.Read.All` | every declaration named in the reading entries resolves |
| `lake env lean Q1Paper/PaperII/ClaimsCheck.lean` | every name in the claim table resolves |
| `lake env lean Q1Paper/PaperII/Audit.lean` | one `#print axioms` per declaration |
| `python scripts/checks/lean/check_axiom_audit.py <log> Q1Paper/PaperII/Audit.lean` | the axiom audit |
| `python scripts/generate/lean/generate_audit.py --check` | `Audit.lean` is up to date |
| `python scripts/generate/lean/generate_paperII_modules.py --check` | `MODULES.md` is up to date |
| `python scripts/generate/lean/generate_paperII_claims.py --check` | `CLAIMS.md` is up to date and every name in it is checked |
| `python scripts/checks/docs/check_consistency.py` | docstring paths, module mentions and declaration references resolve |

## Axiom policy

Only `propext`, `Classical.choice` and `Quot.sound` are allowed.  Of the 188 audited declarations
one (`bisectGo`, a computable definition) depends on nothing at all, and every other one depends
only on that three-axiom set; any declaration outside the policy fails `checks/lean/check_axiom_audit.py`.
(The exact split is whatever the audit log prints — do not hard-code it here, it drifts.)

## Reading order

`Read/S01`–`Read/S07` follow the paper's order, one `#check` per step and no proofs:

| entry | paper section | carries |
|---|---|---|
| `S01_Standing` | §I–II | the standing results of Paper I, the pair encoding, `t`, `IsFeasible` |
| `S02_Sandwich` | §III | the sandwich (`DEC` and `DECℂ`), monotonicity, saturation |
| `S03_MinOrder` | §III | the minimum order `q_min = r₀ + t_min`, attainment, `t_min ≤ 2ℓ` |
| `S04_LowerBound` | §III | the spectral lower bound `a + 1 − s₀ ≤ t_min` |
| `S05_Tightness` | §III | Proposition 3 for complex designs, packaged as a single `↔` |
| `S06_RealDesigns` | §III | the real-design specification `DECℂ` and Proposition 3 for it |
| `S07_Algorithms` | §V | the `O(log(ℓ+2))` count, the bisection, `OPT` |

Two generated indexes sit next to the Lean files: `CLAIMS.md` (paper item → declarations, for
readers who do not know Lean) and `MODULES.md` (module → declarations).

## Modules

| module | role |
|---|---|
| `Bridges/PaperI/Encoding.lean` | the interface: `IsFeasible`, the pair encoding, `t` |
| `Reduction/Sandwich/Forward.lean` | `W₀`, `T`, `W`, the sandwich, the real-compression lemma |
| `MinimumOrder/Monotonicity/Complex.lean`, `MinimumOrder/Saturation/Complex.lean` | monotonicity and saturation of the decision predicate |
| `MinimumOrder/Characterization/Complex.lean` | `tMin`, `tMinSet`, `t_min ≤ r ↔ DEC (r₀+r)`, `t_min ≤ 2ℓ` |
| `SpectralLowerBound/Main.lean` | the spectral lower bound |
| `Tightness/Characterization.lean` | Proposition 3 for complex designs, both directions and the packaging |
| `Tightness/GraphConstruction/Main.lean`, `Tightness/GraphExtraction/Main.lean` | `W(G,b)`, its pencil and its feasibility; the converse |
| `Reduction/Sandwich/Converse.lean` | the converse sandwich for complex designs |
| `RealDesigns/Realification.lean` | `DECℂ`, `UC`, `tMinC`, the real-compression step |
| `RealDesigns/Graph.lean` | the real↔complex bridges, the real sandwich converse, Proposition 3 for real designs |
| `Algorithms/OPT/BinarySearch.lean` | the call count, the bisection algorithm and its correctness, `OPT` |
| `Appendix/Main.lean` | the appendix instance at `λ = 0` |
| `Claims.lean`, `ClaimsCheck.lean` | the narrative claim table and its `#check`s |
| `Audit.lean` | the generated axiom audit |

## Coverage

Formalised, with declarations named in `docs/paper_ii/PROOF_MAP.md`: the standing results,
Claims 1–5, Propositions 1–3 (complex designs *and* the paper's real designs, both packaged as a
single `↔`), the interface theorem (ordering half, call count, and the bisection algorithm with
its termination, correctness and the `OPT` corollary, in both the complex and the real form), and
the mathematical kernel of `FIND` (the sandwich and pencil conditions equivalent to feasibility).

Not formalised, with reasons:

* the chart parametrisation of `Ψ_{t,ω}` (`W = row[XB GB]`, the matrix `B` read off `X` on the
  pivot set), the sampling-point algorithm and its bit cost — the paper states all three as
  citations to the companion paper (`Remark rem:find-bit`), not as results of this paper;
* the appendix instance's full certificate — exact rational arithmetic over 64 minors, done by
  `verification/tests/paper_ii/published_example.py`; `Appendix/Main.lean` re-checks in Lean the `λ = 0` slice.

The paper-level map, including which item is proved where, is `docs/paper_ii/PROOF_MAP.md`.
