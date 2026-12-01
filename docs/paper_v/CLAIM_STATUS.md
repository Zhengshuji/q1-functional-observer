# Paper V — status of the statements

Project document, not part of the paper.  The paper states assumptions and conclusions; this file
keeps the bookkeeping that a reader of the artifact needs: which statements are proved in full,
which are unconditional only under a hypothesis stated but not established, and which part of each
is kernel-checked.  `paper/paper_V_fibre.tex` points here from §V ("Status of the results").

Sources of truth: the paper `paper/paper_V_fibre.tex` (and its PDF) for the mathematics;
`Q1Paper/PaperV/Audit.lean` for the axiom audit; `Q1Paper/PaperV/Claims.lean` for the Lean
coverage of each paper item.

## 1. Status in the paper

"Proved" means a complete proof in the paper; "conditional" means proved under a hypothesis that
the paper states but does not establish; "open" means not settled here.

| Result | Status | Remark |
|---|---|---|
| Thm. 2 (fibre) | proved | affine, all-free model; dimension $q\,a$; fixed-row: Thm. 28 |
| Thm. 4 (criterion) | proved | $d'\ge1$; $\mathcal F_U\ne\varnothing$ |
| Lemma 5, Cor. 10 | proved | specialisation |
| Thm. 6 (intrinsic form) | proved | |
| Thm. 7 (witness) | conditional | $U$ rational; bit size poly in the resultant height $H_D$, not in $\mathcal L_{\mathrm{in}}$ alone (open (B)) |
| Thm. 8 (one-sided test) | proved | soundness; probability given grids |
| Thm. 13 (fixed factor) | proved | all-free model; $q>d'$, common direction; fixed-row: Thm. 29 under $\dim\mathcal B_0<r$ |
| Prop. 11 (coefficient test) | proved | uniform badness |
| Cor. 12 (closedness) | conditional | on each stratum $a=\mathrm{const}$; global closedness is false, Ex. 27, (E) |
| Thm. 14 (closed; not thin) | conditional | same stratum restriction; global statement false |
| Thm. 15 (infeasibility) | conditional | $q>d'$ + common direction |
| Prop. 16, 17 | proved | sufficient conditions |
| Thm. 19 (regime) | conditional | $d'\ge\dim U_0$, $q>d'$, common direction; sampling within a stratum; no outer probability bound |
| Thm. 22 ($\tau=1$) | conditional | $a\ge1$; invariant subspaces finite |
| Thm. 28 (fixed-row fibre) | proved | prescribed $L_0$; dimension $r\,a=(q-r_0)a$; needs $G_0\in T^{r_0}$ and $H_0Z''+G_0\in U^{r_0}$ |
| Thm. 29 (fixed-row factor) | proved | $d'\ge1$, $r\ge1$, $\dim\mathcal B_0<r$; the counterexample of §VI violates the last hypothesis |

## 2. Relation to the Lean artifact

The theorems that are not machine-checked in the artifact are of three kinds, and the reasons
differ.

- Theorem 13 uses the geometry of the Grassmannian and the incidence correspondence; Corollary 12
  and Theorems 14, 15 build on it.
- Theorem 28 needs no Grassmannian — it is affine linear algebra.  Its fibre, nonemptiness, coset
  and dimension statements are formalised and audited (`FixedRowFibre.lean`,
  `FixedRowFibreDim.lean`); the matrix-level presentation is not.
- Theorem 29 needs the incidence-dimension estimate, which is not formalised.  Its `A₀^ker` layer
  (kernel, injectivity and rank forms) is formalised and audited (`FixedRowA0ker.lean`).

Theorem 4 is the boundary case: its sufficiency direction, its specialisation lemma, its root step,
the Gauss step from the gcd over $\mathbb C(\mathbf y)[\lambda]$ to a primitive divisor over the
coordinate ring, and the matrix instance that feeds the minors in are kernel-checked (the necessity
direction is the single declaration `rank_lt_of_gcd_pos`).

The global closedness question of §VII (E) is not merely unproved: it is false (Example 27), so no
strengthening of Corollary 12 along the strata is available.

## 3. Counts

The audited declaration count is kept in `Q1Paper/PaperV/Audit.lean` and quoted (identically) in
`README.md`, `docs/START_HERE.md`, `docs/paper_v/GUIDE.md` and `Q1Paper/PaperV/Claims.lean`;
`scripts/checks/lean/check_paperV_counts.py` makes any drift a build failure.
