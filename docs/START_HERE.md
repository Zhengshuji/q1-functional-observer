# Start here

This repository holds three papers on functional observer design, their Lean 4 formalisation, and
the exact-arithmetic programs used to check instances.  It serves two readers who should not have to
learn each other's notation:

* **a reader of the papers**, who wants to know which claims are machine-checked, and where;
* **a reader of the Lean**, who wants to know which paper item a declaration belongs to.

## The three papers

| paper | what it settles | sources |
|---|---|---|
| **I — decision complexity** | given `(A, C, L₀)` and an order `q`, decide whether `L = [L₀; R]` of order `q` exists; two parameterized upper bounds, the zero-free-row system, `∃ℝ` membership | `paper/paper_I_dec.tex`, `docs/paper_i/` |
| **II — minimum order** | the least feasible order `t_min`, its characterisation, the spectral lower bound, tightness, and the real-design (`DECℂ`) specification | `paper/paper_II_minorder.tex`, `docs/paper_ii/` |
| **V — the free-row fibre** | fix the compressed row space and let the free rows vary: the fibre is an affine space, failure of the whole fibre is a fixed spectral factor, and the bad set is closed per stratum | `paper/paper_V_fibre.tex`, `docs/paper_v/` |

Paper V distinguishes **two models**: the *all-free* model (all `q` rows vary) and the *prescribed-row*
model (only `R` varies).  The paper's introduction states both and gives the counterexample showing
that the naive passage between them is false; `docs/paper_v/MODEL_CORRECTION.md` records the
correction in full.  The Lean formal chain covers the all-free model; `Models/PrescribedRows/`
holds the fixed-row development, which is partial.

Papers III and IV are not in this repository.

## Reading order

1. This file.
2. `docs/architecture/RESEARCH_MAP.md` — what each paper solves, and the relation between them.
3. `docs/architecture/FORMALIZATION_SCOPE.md` — which result is `Formal`, `Partial`, `Conditional`,
   `Paper-only`, `Research` or `Computational`.
4. `docs/architecture/ALGORITHM_IMPLEMENTATION_STATUS.md` — which algorithm has a runnable program,
   and which only has a paper proof or a Lean skeleton.
5. The paper you care about (`paper/*.tex`, or the PDF beside it).
5. `docs/paper_i/GUIDE.md` — the mathematics of Paper I for a reader who does not know Lean.
6. `Q1Paper/PaperI/CLAIMS.md` — one row per paper item, with the declaration that proves it and its
   status.  It is generated, and CI checks it (`ClaimsCheck.lean` is one `#check` per row).
7. `docs/paper_i/PROOF_MAP.md` — the same items with the **module and line** of each declaration.
8. `docs/paper_i/MODULE_MAP.md` — every module, its declaration count, and the items it hosts.
9. `docs/paper_ii/PROOF_MAP.md`, `docs/paper_v/GUIDE.md` for the other two papers.
10. `docs/CONVENTIONS.md` — the rules this repository follows.

## Checking it yourself

```bash
bash scripts/check.sh          # the same three scripts CI runs
```

Individually:

```bash
bash scripts/ci/lean.sh            # build, axiom audits, generated-index checks, policy checks
bash scripts/ci/verification.sh    # the exact-arithmetic programs
bash scripts/ci/papers.sh          # PDF freshness and the Chinese reports
```

The Lean targets worth knowing:

```text
lake build Q1Paper.PaperI.MainTheorems  Q1Paper.PaperII.MainTheorems  Q1Paper.PaperV.MainTheorems
lake build Q1Paper.PaperV.Research.All            # research code, outside the audit
lake env lean Q1Paper/PaperI/Audit.lean           # 443 declarations, axioms printed
```

Three numbers are worth remembering, because they are frequently misquoted: the axiom audits cover
**443** (Paper I), **195** (Paper II) and **93** (Paper V) declarations.  These count audited
declarations, not paper items, and not "formalised theorems".

## What is *not* established

The formalisation is not a machine-checked copy of the papers, and the difference matters:

* **Specification.**  Paper I's condition (5b) is complex-λ; `complexDEC` is that specification and
  the chart equivalence is proved in both directions against it.  The older `DEC` quantifies over the
  reals and is auxiliary only.
* **The real-algebraic backend.**  `RenegarBackend` carries a cost bound and no correctness field;
  Renegar's algorithm is cited, not formalised, so Theorems 1 and 2 are **conditional**.
* **The executable layer.**  `verification/` holds a Python model of the algorithms and a
  differential test on small instances.  That is experimental evidence, not verification, and
  `verification/README.md` labels it as such.
* **Paper V's fixed-row model.**  Theorem 28's fixed-row fibre (nonemptiness, coset form and
  dimension) is formalised in `FixedRowFibre.lean` / `FixedRowFibreDim.lean`.  Theorem 29's
  `A₀^ker` kernel/non-injectivity characterisation and the linear-map rank-drop form
  (`finrank range < d'`) are formalised in `FixedRowA0ker.lean`.
  The incidence-dimension bound and the fixed spectral-factor conclusion of Theorem 29 remain
  paper-level; the fixed-row result is therefore partial, not complete.
* **Research code.**  `Q1Paper/PaperV/Research/` compiles and contains real lemmas, but it is not in
  the paper's theorem chain and not in the audit.  `Research/All.lean` is its only build entry.

## Development documents

`docs/development/` holds live plans, not results.  Development logs, agent hand-off notes,
one-off migration tooling and scratch output are **not published** (`.gitignore` lists them); they
stay in the working copy, and git history keeps what was removed.
