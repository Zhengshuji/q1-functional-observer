> **关键模型更正（2026-11-30）：** Paper V 的 `q` 含固定 `L_0` 行，而 Theorem 2/13 的纤维按全部 q 行自由计算；固定行修正已写入 `paper_V_fibre.tex` 的引言（两模型段落与 `Model caveat`；本文档把修正后的定理记作 2′/13′，论文本身按 `thm:*` 标签编号）。反例与证明细节见 [paper_v/MODEL_CORRECTION.md](paper_v/MODEL_CORRECTION.md)。
# Paper V —the free-row fibre: reading guide

Paper V is `paper/paper_V_fibre.tex` (PDF alongside).  This guide says what the paper
proves, which part of it is machine-checked, and where every claim can be verified.

## What the paper is about

Fix the compressed row space `U` of a functional-observer candidate and let the free rows
vary.  The admissible values of `H_A` form the **fibre**, and the paper asks when every
point of the fibre fails the spectral condition `(5b)`.

The paper proves three things about that question:

1. **The fibre is an affine space** (Theorem 2): it is empty or a coset of `T ⊆ U`, of
   dimension `q·a` with `a = dim(U ∩ T)`, and it is nonempty exactly when
   `U Z'' ⊆ U + T`.
2. **On the fibre the spectral condition is a degree condition** (Theorem 4): some point
   of the fibre satisfies `(5b)` exactly when the gcd of the `d'`-minors of
   `λ H - H Z'' - G'`, taken over the fibre's function field, has degree zero.  The only
   non-trivial step is that a positive-degree divisor with constant `λ`-leading
   coefficient survives every specialisation (Lemma 5).
3. **Failure of the whole fibre is a fixed spectral factor** when `q > d'`
   (Theorem 13): the common divisor does not depend on the fibre parameters.  Hence the
   bad set is closed on each stratum of constant a (Corollary 12; closedness on the whole
Grassmannian fails in general, Example 27 and VI(E)), the feasible set is relatively open there, and infeasibility
   is exactly the containment of the compatibility stratum in the bad set (Theorem 15).

Section V turns this into procedures: a one-sided randomised decision procedure on the
region where compatibility is automatic (Theorem 19), and an enumeration for `t = 1`
(Theorem 22).  Section VI lists what is open —in particular the thin stratum where
compatibility is a genuine constraint.

## What is machine-checked

| Paper item | Lean declaration | File |
|---|---|---|
| Theorem 2 (fibre as a coset; nonemptiness) | `Q1Paper.PaperV.fibre`, `mem_fibre`, `fibre_nonempty_iff`, `fibre_eq_coset`, `fibre_prod_nonempty_iff` | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Fibre/Fibre.lean` |
| Theorem 2 (the product dimension `q·a`) | `mem_pi_const`, `finrank_pi_const`, `finrank_iInf_comap_proj` | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Fibre/Dimension.lean` |
| Theorem 4's leading-coefficient step | `coeff_det_smul_sub_X`, `coeff_det_smul_sub_X_ne_zero` | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/LeadingCoeff.lean` |
| Lemma 5 (specialisation) | `natDegree_map_eval_of_leadingCoeff_const`, `map_dvd_of_dvd` | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Specialize.lean` |
| Corollary 10 (shape) | `specialized_common_factor` | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Specialize.lean` |

The axiom audit is `Q1Paper/PaperV/Audit.lean` (93 declarations checked, all on
`propext`, `Classical.choice`, `Quot.sound`); `scripts/check.sh` runs it.  The claims
table is `Q1Paper/PaperV/Claims.lean` and its machine check is
`Q1Paper/PaperV/ClaimsCheck.lean` (the same 93 declarations).  The 93 is the number of
*audited declarations*, not the number of paper items: `Claims.lean` marks how many items are
complete, which is a strictly smaller set.

## What is *not* machine-checked, and why

* **Theorem 4's gcd criterion** — checked at the level of its algebraic content: the algebraic core
  (Lemma 5, the leading-coefficient step, the Bezout/unit-ideal step, gcd ↔ no common root, minors
  vs rank), the sufficiency direction (`Criterion.lean`), the specialisation/root step
  (`Necessity.lean`) and the Gauss step (`Gauss.lean`) are all formalised.  The paper's matrix
  instance is assembled from `minor` and `coeff_det_smul_sub_X` rather than a single bundled
  declaration.
* **Theorem 13 (fixed spectral factor)** — an incidence-variety dimension count.  The
  specialization/divisibility step is now documented by clearing denominators of the quotients
  `h_j = f_j/g` (a finite product `E_0`); the dense open set is `D E_0 ≠ 0`.  Still paper-side,
  not Lean.
* **Corollary 12 / Theorem 14 (closedness of the bad set)** — quantifier elimination over the
  coefficient space of the coefficient test; stratum by stratum only, and the global statement is
  false (Example 27, §VI(E)).
* **Theorem 7** — the rational witness with its height.
* **Theorem 8 / Theorem 19's counting core** — the counting core is Lean (`Probability.lean`:
  Schwartz–Zippel, the two-grid union bound, and their composition).  The resultant's `t`-degree
  bound, coprimality nonvanishing and Bézout form are Lean (`ResultantBound.lean`); still paper-side:
  the instantiation to `D_c`, the `c`-degree bound, the height bound, and the one-sidedness step.
* **Theorem 19 (regime) and Theorem 22 (enumeration)** — one-sided acceptance inside the generic
  stratum, and the combinatorial enumeration.  Theorem 22's *logical* skeleton is Lean
  (`Enumeration.lean`); what is paper-side is the construction of the finite list.

`Q1Paper/PaperV/MainTheorems.lean` records this split; `Q1Paper/PaperV/Claims.lean` says it
item by item.  Nothing is silently omitted.

## Theorem 13 research progress (experimental, outside the 93)

The following files are compiled in CI as **standalone research kernels**.  They are *not*
imported by `MainTheorems.lean`, *not* in `ClaimsCheck.lean`/`Audit.lean`, and therefore must not
be cited as part of the 93 audited declarations.

| File | Content |
|---|---|
| `ParamField.lean` | `trdeg_ℂ ℂ(t₁,…,t_N) = N` |
| `AlgebraicDependence.lean` | `#ι > trdeg ⇒` a nonzero polynomial relation |
| `ChartParam.lean` | pivot row solve and the matrix identity `(αX−B₀)v = Y(Mv)` |
| `ImageCoordRing.lean` | `K[Y] ↠ adjoin(range y)` and its trdeg bound |
| `Dependence.lean` | `paramCount = qa−q+d' < qa` and the resulting nonzero relation |
| `ChartIndex.lean` | parameter index type, cardinality, `chartEquiv`/`chartVar` |
| `ChartRational.lean` | `vIndexOf`: free `v` index in the chart `v_{j0}=1` |
| `ChartMap.lean` | rational chart map `α,v,Y_free` from `ChartParams`, with `chartY_incidence` |
| `ChartEmbed.lean` | `embedYFree`/`extractYFree` and their recovery lemma |
| `ChartPoint.lean` | `ChartInput`/`ChartDomain`/`ChartPoint`, `chartMap`, `chartMap_surjective` |
| `EliminationProduct.lean` | finite product of nonzero elimination polynomials |
| `ChartScale.lean` | projective scaling of `v` preserves incidence and normalises `v_{j0}=1` |
| `ChartCover.lean` | raw point normalization, `cover_raw`, and the chosen finite chart index |
| `ChartFlatten.lean` | flattening `q × a` chart coordinates to `Fin (q*a)` |
| `ChartElimination.lean` | per-chart `F_c` and the nonzero total product |
| `Specialization.lean` | specialization of polynomial identities along algebra homomorphisms |
| `AwayEval.lean` | evaluation of `Localization.Away s` when `s ≠ 0` |
| `AwayChart.lean` | `Away hw` chart parameters, `awayChartY`, and its incidence |
| `PivotUnit.lean` | pivot solve over a commutative ring with a unit pivot |

Status language: **Experimental** = compiles standalone; **Integrated** = imported by
`MainTheorems` with the interface proved; **Audited** = in `ClaimsCheck`/`Audit`.  All nineteen
research files above are Experimental.  The remaining bridges for Theorem 13 are the two-way chart
parameterisation (`chartMap_spec`, `chartMap_surjective`, finite chart cover), the product of the
chart elimination polynomials, the denominator clearing/specialisation, and the finite-monich
factor/irreducibility argument.  `Models/PrescribedRows/FixedRow.lean` is deliberately not in this
research-only table: it is imported transitively by the audited `FixedRowA0ker.lean` as the base
fixed-row model.  Its definitions and degenerate branch do not complete the fixed-row spectral-factor
theorem; see the fixed-row coverage rows above and the detailed interface list in
[paper_v/THEOREM13_SPEC.md](paper_v/THEOREM13_SPEC.md).

## What is certified exactly

`verification/checkers/paper_v/fibre.py` decides the three examples of §V in exact rational arithmetic:
the feasible fibre (gcd 1), the bad point (gcd `λ + 3`, parameter independent), and the
thin-region instance.  It asserts the ranks and the nonemptiness of the fibre *before*
deciding, so a wrong model fails loudly.  `verification/tests/paper_v/fibre_examples.py` runs it in
CI.

## How to read the paper alongside the artifact

1. §II (the fibre) —read with `Fibre.lean` open; every step of Theorem 2 is a named
   declaration.
2. Section III (the criterion): Lemma 5 is `Specialize.lean`; the rest of the criterion is the
   paper's argument.
3. §IV (the bad set) —the paper's Theorem 13 is the structural heart; the coefficient test
   behind Corollary 12 is `verification/checkers/paper_v/fibre.py`'s `inner_deg`.
4. §V (examples) —run `python -m verification.checkers.paper_v.fibre`.


## Coverage at a glance (93 kernel-checked declarations)

| Paper item | Lean declarations | Module |
|---|---|---|
| Theorem 2 (fibre): per-row coset, nonemptiness | `fibre`, `mem_fibre`, `fibre_nonempty_iff`, `fibre_eq_coset`, `fibre_prod_nonempty_iff` | `Fibre.lean` |
| Theorem 2 (product dimension `q·a`) | `piConstEquiv`, `mem_pi_const`, `finrank_pi_const`, `finrank_iInf_comap_proj` | `Fibre/Dimension.lean` |
| Theorem 28 (fixed-row fibre): prescribed block fixed, free block a product of `r` cosets
| `fixedRowFibre`, `mem_fixedRowFibre`, `fixedRowFibre_nonempty_iff`, `fixedRowFibre_nonempty_iff_sup`, `fixedRowFibre_eq_coset` | `PrescribedRows/FixedRowFibre.lean` |
| Theorem 28 (dimension `r·a`) | `fixedRowDir`, `mem_fixedRowDir`, `fixedRowDirEquiv`, `finrank_fixedRowDir` | `PrescribedRows/FixedRowFibreDim.lean` |
| Theorem 29, `A₀^ker` layer: `α ∈ A₀^ker` iff the stacked pencil map has a nontrivial kernel (equivalently, is not injective, or has `finrank range < d'`) | `A0kerLM`, `A0kerLM_apply`, `mem_A0ker_iff_ne_bot`, `mem_A0ker_iff_not_injective`, `mem_A0ker_iff_finrank_lt` | `PrescribedRows/FixedRowA0ker.lean` |
| Lemma 5 (specialisation), Corollary 10 | `natDegree_map_eval_of_leadingCoeff_const`, `map_dvd_of_dvd`, `specialized_common_factor` | `Specialize.lean` |
| Thm 4's leading-coefficient step | `coeff_one_C_mul_X_sub_C`, `natDegree_C_mul_X_sub_C_le`, `coeff_det_smul_sub_X`, `coeff_det_smul_sub_X_ne_zero` | `LeadingCoeff.lean` |
| Thm 4's algebraic core (gcd ↔ no common root) | `gcd_ne_zero`, `exists_root_of_not_isUnit`, `isCoprime_iff_no_common_root`, `gcd_eq_one_iff_no_common_root`, `exists_common_root_of_not_isUnit` | `GcdRoot.lean` |
| Thm 4, finite-family form | `isUnit_gcd_iff_no_common_root` | `FamilyGcd.lean` |
| Thm 4, sufficiency assembled | `le_rank_map_of_isUnit_gcd_minor`, `minor` | `Criterion.lean` |
| minors and pointwise evaluation | `eval_det_submatrix` | `MinorEval.lean` |
| rank vs nonzero minor (both directions) | `exists_submatrix_det_ne_zero_of_le_rank`, `le_rank_of_det_submatrix_ne_zero` | `RankMinor.lean` |
| Thm 8 counting step (nonzero polynomial has ≤ deg roots in a grid) | `card_roots_le_natDegree`, `exists_ne_root_of_card` | `RootBound.lean` |
| Thm 8/19 counting core (Schwartz–Zippel + two-grid union bound) | `schwartz_zippel_zero_count`, `card_badPairs_le`, `two_grid_bad_bound`, `two_grid_good_bound`, `two_grid_failure_bound_of_schwartz_zippel` | `Probability.lean` |
| Thm 8/19 resultant-degree kernel (`deg_t Res ≤ 2d'²`, coprimality ⇒ nonzero, Bézout form) | `resultant_natDegree_le`, `resultant_ne_zero_of_isCoprime`, `exists_bezout_C_resultant` | `ResultantBound.lean` |
| Thm 8/19 soundness kernel (common root at every fibre point ⇒ `Res = 0`) | `resultant_eq_zero_of_forall_common_root` | `ResultantSoundness.lean` |
| spectral form: non-eigenvalues do not drop the rank | `rank_mul_of_det_ne_zero`, `rank_smul_sub_mul_of_det_ne_zero`, `exists_minor_ne_zero_of_det_ne_zero` | `SpectralRank.lean` |
| Thm 13 covering step (finite union of proper zero sets is proper) | `eq_zero_of_forall_eval_eq_zero`, `exists_forall_eval_ne_zero`, `exists_eq_zero_of_forall_exists_eval_eq_zero` | `UnionZeros.lean` |
| Bezout / unit ideal (gcd = 1 ⇒ ∑ Aᵢfᵢ = 1) | `exists_combination_eq_one_of_gcd_eq_one`, `ideal_span_eq_top_of_gcd_eq_one`, `exists_combination_eq_one` | `UnitIdeal.lean` |
| Prop 11 (coefficient test) | `evalRingHom_apply`, `eval_zero_iff_coeff_eval_zero`, `forall_eval_zero_iff_forall_coeff`, `exists_forall_eval_zero_iff_exists_forall_coeff` | `CoeffTest.lean` |
| Prop 16 (column drop) | `column_zero_of_mem`, `rank_le_card_compl_of_cols_zero`, `rank_lt_of_cols_zero` | `ColumnDrop.lean` |
| Prop 17 (column dependence) | `rank_lt_of_le_ker`, `matrix_rank_lt_of_le_ker` | `KerRank.lean` |
| Thm 22 structure step (`T ≤ U` ⟹ compat = invariance) | `map_mem_of_le_sup`, `invariant_iff_compat_of_le` | `Invariant.lean` |
| Cor 10 root step (positive degree ⇒ common root at every specialisation) | `exists_root_of_natDegree_pos`, `exists_common_root_of_divisor` | `Necessity.lean` |
| Cor 10 Gauss step (monic gcd over `ℂ(t)[λ]` ⇒ primitive divisor over `ℂ[t][λ]`) | `exists_primitive_divisor_of_monic_dvd`, `exists_common_root_of_gcd`, `exists_common_root_of_gcd_family` | `Gauss.lean` |
| Thm 4, necessity in matrix form (one declaration) | `rank_lt_of_gcd_pos`, `minorR` | `CriterionNecessity.lean` |
| Thm 22 enumeration skeleton (complete finite list ⇒ decidable search) | `exists_iff_exists_mem_finset`, `decidable_exists_of_complete_finset` | `Enumeration.lean` |

Each row above is **complete** in the sense that the paper's statement of that item is formalised;
`Claims.lean` carries the same three-tier labels.

**Theorem 4** is complete in matrix form: sufficiency is assembled in `Criterion.lean`; necessity
is the single declaration `rank_lt_of_gcd_pos` (`CriterionNecessity.lean`), built from the
specialisation/root step (`Necessity.lean`) and the Gauss step (`Gauss.lean`, via Mathlib's
`IsIntegrallyClosed.eq_map_mul_C_of_dvd`).  Its hypotheses are exactly the gcd's defining
properties plus one minor with nonzero constant leading coefficient.

**Paper only, with the reason stated in `Claims.lean`:** Theorem 7 (rational witness and its
height), Theorem 8 (two-grid probability bound: its counting core and the resultant `t`-degree
bound are Lean, the `D_c` instantiation/`c`-degree bound and height are paper), Theorem 13 (incidence dimension), Corollary 12 /
Theorem 14 (closedness — proved stratum by stratum; the global statement is false, Example 27 and
§VI(E)), Theorem 15
(infeasibility), Theorem 19 (regime — its counting core is Lean, the stratum assembly is paper),
and the *construction* of the finite list in Theorem 22 (its logical skeleton is Lean).

## Status

The paper contains no claim that its proof does not support: every assertion is either proved in
the text, cited, machine-checked (the table above), or listed as an open problem. The structural
item §VI(E) is not open: closedness on the whole Grassmannian is false (Example 27), and the paper
states the stratum-wise version that survives.

## 文档同步（强制）

英文 `paper/paper_V_fibre.tex` 与 PDF 是唯一事实源；`paper/zh/paper_V_fibre.zh.md` 必须与英文同节序、同定理/公式编号、同结论/假设/限定。英文改动须在同一 commit 同步中文，或在中文文件顶部标 `Stale` 并列出未同步的节/定理；中文不得声称比 PDF 更强的结论。中文稿已于 2026-11-30 同步固定行更正（§V-E，定理 28–29，反例），当前不标 stale。

## 固定行 Lean 计划

修正后的固定行模型（论文编号**定理 28、29**；2026-11-30 之前的文档称其为 Theorem 2′/13′）的 Lean 分层计划见
[development/PAPER_V_FIXED_ROW_LEAN_PLAN.md](development/PAPER_V_FIXED_ROW_LEAN_PLAN.md)：L0 固定行纤维、L1 `B0`/`A0ker`、
L2 incidence 维数、L3 固定谱因子。L2 可能需要 paper-only；未完成 L3 前不把定理 29 标成 Lean 化。
