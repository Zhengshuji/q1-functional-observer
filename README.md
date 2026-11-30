# Functional observer feasibility — artifact

The artifact for three papers on minimum-order functional observer design:

| paper | question | source |
|---|---|---|
| **I — decision complexity** | given `(A, C, L₀)` and a prescribed order `q`, is there an observer `L = [L₀; R]` of order `q`? | `paper/paper_I_dec.tex` |
| **II — minimum order** | what is the least feasible order, and how is an attaining `R` constructed? | `paper/paper_II_minorder.tex` |
| **V — the free-row fibre** | fix the compressed row space; when does *every* point of the fibre fail the spectral condition? | `paper/paper_V_fibre.tex` |

Papers III and IV exist but are **not** part of this repository.  Paper I proves two parameterized
upper bounds (fixed `q`; fixed effective dimension `κ_obs = r·rank[N AN]`), closes the zero-free-row
case with a finite rational linear system, and records membership in `∃ℝ`.

## Layout

```
paper/            the papers: .tex and .pdf only, plus paper/zh/ Chinese reports
docs/
  START_HERE.md            start here: what this repository is, how to check it
  CONVENTIONS.md           the rules: what is published, how to name, how to verify
  architecture/            six long-term documents: the research map, the dependency maps,
                           the notation table, the formalisation scope, the Lean architecture,
                           the verification policy
  paper_i/  paper_ii/  paper_v/    one directory per paper (guide, proof map, module map, …)
  development/                    live development plans (not results)
Q1Paper/          the Lean 4 sources
  Core/                    shared basis (7 modules: linear algebra, row spaces, subspaces)
  PaperI/                  123 modules: Model, Reduction, Certificate, Algorithms, Bridges, Read
  PaperII/                 29 modules: Bridges/PaperI, Reduction, MinimumOrder, SpectralLowerBound,
                           Tightness, RealDesigns, Algorithms, Appendix
  PaperV/                  60 modules: Models/{ExpandedAllRowsFree,PrescribedRows}, Research/, Read
verification/     exact-arithmetic programs, as a Python package (see verification/README.md)
scripts/          check.sh plus ci/ (entry points), checks/ (read-only), generate/ (generators)
.github/          CI: a Lean job, a paper job, a verification job
```

## Build and check

Lean needs `elan`; Mathlib is pinned by `lake-manifest.json`.  Python needs
`pip install -r verification/requirements.txt`.

```text
lake exe cache get
lake build Q1Paper                                   # the three papers' entry points
bash scripts/check.sh                                # everything CI runs
```

`scripts/check.sh` calls the same three scripts as CI — `scripts/ci/lean.sh`,
`scripts/ci/verification.sh`, `scripts/ci/papers.sh` — so a local pass and a green CI run mean the
same thing.  Papers: `cd paper && pdflatex paper_I_dec.tex` (twice) or `latexmk -pdf`.

## What is kernel-checked

The three axiom audits print **443** (Paper I), **188** (Paper II) and **79** (Paper V)
declarations; the accepted set is exactly `propext`, `Classical.choice`, `Quot.sound`
(`scripts/checks/lean/check_axiom_audit.py` fails on anything else, including `sorryAx`).  There is
no `sorry`, no `admit` and no custom axiom in the tree.

Covered by kernel-checked theorems, per paper: the compression and rank identities, the row-pair /
sandwich / W-condition / structural / monotonicity / rank-consistency statements (including the
*converse* of the sandwich), the Bézout–window–Gram certificate chain and the full-column-rank
pencil, rational bases with the paper's explicit constant, the `V = T ∩ (S×S)` intersection and the
chart bases, the bounded rational Bézout certificate of Claim 16, the rank factorization with
explicit inverses, the `∃ℝ` encoding of Theorem 5 in both directions with no abstract hypothesis,
and the bit-complexity layer (Bareiss tableau, exact division, `O(n¹⁵L²)` total cost, chart count,
a biting conditional Theorem 1).  Paper II adds the sandwich both ways, monotonicity, saturation,
the spectral lower bound, the minimum-order characterisation (complex and real designs) and the
graph-extension half of tightness.  Paper V adds the fibre as a coset, its dimension, the
specialisation lemma behind the criterion, and the criterion's matrix form.

**Not formalized**, and marked paper-level: the algorithmic and complexity assertions *as
unconditional statements* (Claims 13–15, Theorems 1–2, Proposition 4, Corollaries 3 and 6); Renegar's
real-algebraic procedure (Theorem 1 is conditional on an explicitly declared backend); and an
executable rank/feasibility solver.  `docs/paper_i/ALGORITHM_CORRECTNESS.md` records what is and is
not proved *about the algorithms*.

Per-item status, with the defining file and line of every declaration, is in the generated maps:
`docs/paper_i/PROOF_MAP.md`, `docs/paper_ii/PROOF_MAP.md`, `docs/paper_v/GUIDE.md`; the claim
tables are `Q1Paper/Paper*/CLAIMS.md`.

## Status labels

`[Lean]` = kernel-checked; `[Lean-conditional]` = kernel-checked under explicitly listed
hypotheses; `[Paper proof]` = a mathematical argument not formalized; `[Research]` = Lean code that
compiles and is real mathematics, but is **not** in the paper's theorem chain or its audit.

## Scope and limitations

**The specification is the complex-λ one.**  Paper I's condition (5b) quantifies over the complex
numbers; `Q1Paper/PaperI/Bridges/ChartEquivalence/DecComplex.lean`'s `complexDEC` is that
specification, and both directions of the chart equivalence are proved against it
(`decComplex_of_phiPoint`; `phiPoint_of_complexDEC`, which carries `ω ≥ 1` because the Gram
certificate needs it).  The older `DEC` quantifies over the real numbers and is **auxiliary only**:
only `dec_of_complexDEC : complexDEC → DEC` holds.

**What it does not establish.**  It does not formalise (i) the equivalence between the `r > 0` chart
systems and the original feasibility problem — the correctness of Algorithm 1 / Algorithm 2, proved
on paper; (ii) Renegar's real-algebraic procedure, cited with an explicit cost; (iii) an executable
solver.  The programs under `verification/` implement Algorithm 1, Algorithm 2's control flow and the
`r = 0` branch; they are exact-arithmetic evidence, **not** a proof of algorithmic correctness.

So the honest claim is: *the Lean artifact machine-checks the core mathematical statements of the
three papers plus a conditional complexity analysis* — not *every theorem and the full algorithms*.

## Where the mathematics is explained

`docs/architecture/RESEARCH_MAP.md` (what each paper solves and how they relate),
`docs/architecture/PAPER_DEPENDENCIES.md` (mathematical versus Lean dependencies),
`docs/architecture/FORMALIZATION_SCOPE.md` (which result is in which state),
`docs/paper_i/GUIDE.md`, `docs/paper_ii/`, `docs/paper_v/GUIDE.md` (per-paper reading), and the papers
themselves.
