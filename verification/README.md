# Exact verification scripts

Finite, exact checks (rational arithmetic through `fractions`, `sympy` where noted) of the
identities and instances used in the papers. **They are not proofs** and they do not replace the
paper arguments or the Lean kernel. Each program prints the instance it checks and asserts its
basic invariants before drawing a conclusion.

## Evidence grading

| what the artefact is | what it can show | what it cannot show |
|---|---|---|
| exact identity check | the identity holds, exactly, on the printed instance family | that the general statement holds |
| independent checker | this input instance was decided correctly, with certificates in both directions | that every input is handled |
| algorithm implementation | the program runs within its declared scope | that the algorithm is correct in general |
| regression test | a previously fixed defect has not come back | that any theorem is proved |
| Lean kernel proof (`Q1Paper/`) | the formalised statement is checked, given its hypotheses | that the un-formalised parts of the paper hold |

A random sample is an `[initial check]`, never an `[exact verification]` of the general claim.

## Layout

```
common/     exact-arithmetic infrastructure shared by everything else
              exact_linear_algebra.py   Fraction linear algebra, polynomial gcd, the
                                        independent re-implementation of (5a)/(5b)
              polynomial_gcd.py         reference gcd of a polynomial family
algorithms/ the programs that implement a paper algorithm
              paper_i/decide.py         Algorithm 1's chart search (may answer `unknown`)
              paper_i/decide_r0.py      the r = 0 branch (R0), with certificates
              paper_i/fpt.py            the fixed-parameter branch
checkers/   exact decision of a given instance
              observer/verify_candidate.py   is a candidate L = [L0; R] an observer?
              paper_i/cb_gram.py             Cauchy–Binet / Gram certificate
              paper_v/fibre.py               Paper V's fibre membership and gcd
tests/      identity and instance regression tests, one directory per paper
              paper_i/{test_decide,test_fpt,cauchy_binet,r0_linear_system,encoding_rowspace}.py
              paper_ii/published_example.py
              paper_v/{fibre_examples,nonclosedness}.py
```

The directory is a **Python package**. There is no `sys.path` manipulation and no `PYTHONPATH`:
run a module from the repository root and the imports resolve.

```bash
python -m verification.tests.paper_i.test_decide
python -m verification.tests.paper_i.cauchy_binet
python -m verification.checkers.observer.verify_candidate          # built-in examples
python -m verification.algorithms.paper_i.decide_r0 --demo
```

The attempt numbers (`c317`, `c318`, …) that these files used to carry are recorded in each
file's header; the file names now say what the file checks, not when it was written.

## Paper V: the fibre

`checkers/paper_v/fibre.py` is the reusable checker: given the compressed data `(H, Z'', T)` it
solves the fibre's membership system **completely** (`x + H_i Z'' ∈ row H` with `x ∈ row T`, all
`k` equations), asserts the rank and the nonemptiness, and only then reports the degree of the gcd
of the `d'`-minors of `λ H - H Z'' - G'`, which is what Paper V's Theorem 4 decides.

`tests/paper_v/fibre_examples.py` runs the three examples of §V — the feasible fibre, a bad point
with `gcd = λ + 3`, and the thin region — and `tests/paper_v/nonclosedness.py` certifies the
non-closedness example. Both are regression tests on published instances; neither proves the
theorem.

## Entry point: checking a candidate observer

`checkers/observer/verify_candidate.py` decides, in exact rational arithmetic, given `A`, `C` and
a candidate `L = [L0; R]`,

* (5a) `rank[LA; L; CA; C] = rank[L; CA; C]`,
* (5b) the gcd of the `r0`-order minors of `[λL - LA; CA; C]` is a nonzero constant,

printing the shapes and the rank of `[L; CA; C]` first (asserted, so a malformed input trips an
assertion instead of yielding a confidently wrong answer). It calls `cond_5a_orig` / `cond_5b_orig`
from `common/exact_linear_algebra.py`, so the thin CLI and the independent implementation cannot
silently disagree.

## The r = 0 decision procedure

`algorithms/paper_i/decide_r0.py` is the one script here that is an **algorithm implementation**
rather than a check: it takes an instance, runs the paper's reduction (`N = ker[C; CA]`,
`H = L0 N`, `H_A = L0 A N`, `ω = rank H`), and decides (5b) through the finite rational system
(R0) rather than through the gcd of minors.

**Certificates in both directions** — this is what makes it different from a search:
* YES returns the actual solution, substituted back into every equation;
* NO returns a **Farkas certificate** `y` with `yᵀ M = 0` and `yᵀ b ≠ 0`, verified directly.
  Absence of a solution is never reported because a solver failed to find one.

The (R0) verdict is cross-checked against the gcd-of-maximal-minors test, a separate code path. A
disagreement is an assertion failure, not a warning. Everything is `fractions.Fraction`; no float
takes part in a decision, and `unknown` is never turned into `False`.

**Boundary.** This is the `r = 0` branch only. The full DEC algorithm also needs the `r > 0`
branch: chart enumeration, the per-chart polynomial system, and a real-algebraic feasibility
oracle. None of that is implemented here, and the module does not pretend otherwise. `decide.py`
covers Algorithm 1's search but may return `unknown`; it is not a decision procedure for
infeasibility.

## Known limitation

`tests/paper_i/encoding_rowspace.py`'s fourth check (a negative control on an external example)
needs data that is not bundled in this repository; it prints a skip line and continues. CI must
never depend on a file that cannot be obtained from the repository.

## CI gates

| module | what it checks |
|---|---|
| `tests.paper_i.cauchy_binet` | `K(λ,μ) = Σ_{I,J} f_{IJ}(λ) f_{IJ}(μ)` and the shifted-index identity, on random pencils |
| `tests.paper_i.r0_linear_system` | the linear system (R0) ⇔ the gcd test, with counts and the degree bound |
| `tests.paper_i.encoding_rowspace` | the coefficient-vector row space, the encoding witness, necessity of the data constraints |
| `tests.paper_v.fibre_examples` | Paper V §V's three examples, decided exactly |
| `tests.paper_v.nonclosedness` | the bad set is not closed (Example 20) |
| `tests.paper_ii.published_example` | the appendix instance of Paper II: (5a), the vanishing pencil determinant, gcd of the 7×7 minors |
| `tests.paper_i.test_decide`, `tests.paper_i.test_fpt` | the algorithm test suites |

## Terminology: paper, Python, Lean

The three layers name the same objects differently. This is the one place where the Python and the
Lean are compared side by side; it covers Paper I only (Paper II and Paper V are checked by their
own `ClaimsCheck.lean` / `Audit.lean` and, for Paper V, by `checkers/paper_v/fibre.py`).

| paper | Python | Lean |
|---|---|---|
| $\mathrm{DEC}(q)$, conditions (5a) and (5b) over the reals | `decide(A, C, L0, q)` in `algorithms/paper_i/decide.py` | `Q1Paper.PaperI.DEC` (`Q1Paper/PaperI/Model/Interface.lean`) |
| (5b) over $\mathbb{C}$ — the paper's own condition | the same `decide`, which tests the complex pencil | `Q1Paper.PaperI.DecComplex.complexDEC` |
| the raw algebraic condition $\operatorname{rank}[LA;L;CA;C]=\operatorname{rank}[L;CA;C]$ | `A`, `C`, `L` used directly | `Q1Paper.PaperI.rawAlgebraic` |
| a chart system $\Phi_{\omega,J}$ | the per-chart system in `decide.py` | `Q1Paper.PaperI.ChartComplete.PhiPoint` |
| the Gram certificate $Z^{\mathsf T} Z x = e_0$ | `cb_gram.py`, `gram` in `decide.py` | `Q1Paper.PaperI.GramSystem.gram_certificate` |
| the $r = 0$ system (R0) | `decide_r0.py` | `Q1Paper.prop4_r0_iff_spectral` (`Q1Paper/PaperI/Algorithms/ZeroFreeRows/Prop4.lean`) |

Two cautions this table makes visible:

* `DEC` and `complexDEC` are **not** the same proposition. The Python decides the complex
  condition, which is the paper's; the Lean `DEC` quantifies over the reals and is retained only as
  an auxiliary definition (`complexDEC → DEC`, and the converse fails). "The Python agrees with
  `DEC`" is therefore a stronger-looking statement than it is.
* `unknown` in the Python is an abstention, never `False`; there is no Lean counterpart, because
  the formalisation does not include an executable solver.
