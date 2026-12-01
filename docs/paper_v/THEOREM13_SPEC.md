> **关键模型更正（2026-11-30）：** Paper V 的 `q` 是总行数，包含固定 `L_0` 的 `r0` 行；原 Theorem 2/13 的 `q a` 维纤维是“全部 q 行自由”的扩大模型。固定行修正已写入论文 `paper_V_fibre.tex` 的引言（两模型段落与 `Model caveat`；本文档把修正后的定理记作 Theorem 2′/13′，论文本身按 `thm:*` 标签编号），并见 [paper_v/MODEL_CORRECTION.md](paper_v/MODEL_CORRECTION.md)。**截至 2026-12-01：** 固定行 Theorem 28 的纤维非空、陪集形式与维数已形式化并进入审计；Theorem 29 的 `A0ker` 非平凡核、非单射及线性映射秩亏（`finrank range < d'`）也已形式化并进入审计。仍缺显式堆叠块矩阵 `Matrix.rank` 桥接、`B0/A0ker` 闭性、固定行 incidence 维数界及固定谱因子主结论。详见 [PAPER_V_FIXED_ROW_LEAN_PLAN.md](../development/PAPER_V_FIXED_ROW_LEAN_PLAN.md)。
# Theorem 13 proof specification (paper-level; Lean bridge status)

> This file records the exact mathematical interfaces needed to finish the **all-rows-free** Theorem 13 in Lean.
> It is a specification, not a proof and not an audited theorem.  The Paper V audit currently contains 93 declarations; the fixed-row Theorem 28 / Theorem 29 L0-L1 declarations are audited separately, while the all-rows-free incidence-to-fixed-factor chain below remains research-level.

## Statement

Let `U` satisfy `F_U ≠ ∅`, `q > d'`, and let `H = X V` be a full-row-rank factorisation with
right inverse `V⁺`.  Suppose the fibre direction is common to all rows:
`H_A V⁺ = B₀ + Y M`, with `Y ∈ ℂ^{q×a}`, `M ∈ ℂ^{a×d'}`.  If every fibre point fails (5b), then
`U` is uniformly bad: there is a fixed `α₀` with `rank P(Y,α₀) < d'` for every `Y`.

## Side conditions and edge cases

- `q > d'` is used only for the parameter count `qa - q + d' < qa`.
- `a = 0`: there are no fibre parameters; the incidence argument degenerates.  Handled
  separately (the fibre is a single point), not by `ChartParams`.
- `a ≥ 1`, `a ≤ d'` are needed for `card_chartParams` and `paramCount_lt`.
- `d' = 0`: then `a = 0`; the theorem's conclusion is vacuous.
- The chart needs `(Mv)_ℓ ≠ 0`; if this linear form is identically zero on the chart, the chart
  is empty and is discarded.

## Charts and parameters

For `j : Fin d'` (the projective chart `v_j = 1`) and `ℓ : Fin a` (the pivot with `(Mv)_ℓ ≠ 0`),
the free parameters are

- `α` (1),
- `v` with `v_j = 1` and the other `d'-1` coordinates free,
- `Y_{i,r}` for `i : Fin q`, `r ≠ ℓ` (`q(a-1)` entries).

Total `N = 1 + (d'-1) + q(a-1) = qa - q + d'`.  The pivot column is solved by

```
Y_{i,ℓ} = ((αX - B₀)_i v - ∑_{r≠ℓ} Y_{i,r} (Mv)_r) / (Mv)_ℓ .
```

## Interface decomposition

| Interface | Content | Lean status |
|---|---|---|
| `paramCount_lt` | `qa - q + d' < qa` | done (`Dependence.lean`) |
| `chartParam_row_identity` | `(αX−B₀)v = Y(Mv)` | done (`ChartParam.lean`) |
| `chartParam_incidence` | `(αX−B₀−YM)v = 0` | done (`ChartParam.lean`) |
| `pivotSolve_surjective` | a row satisfying `Σ Y_r w_r = c` is recovered from its free entries | done (`ChartParam.lean`) |
| `chartParam_surjective` | any matrix satisfying all row equations is recovered by the chart | done (`ChartParam.lean`) |
| `vIndexOf` | free index of `v_j` in the chart `v_{j0}=1` | done (`ChartRational.lean`) |
| `vOfFree` | normalization `v_{j0}=1` and recovery from free coordinates | done (`ChartRational.lean`) |
| rational chart map | `α, v, Y_free` as functions of `ChartParams` in `ParamFrac` | done (`ChartMap.lean`, conditional `(Mv)_l≠0`) |
| `chartMap_spec` | the rational chart map satisfies incidence | done (`chartY_incidence`) |
| `embedYFree`/`extractYFree` | free `Y` embedding and recovery away from the pivot | done (`ChartEmbed.lean`) |
| `ChartInput`/`ChartDomain`/`ChartPoint` | parameter assignment, open domain, chart point; `chartMap` on the domain | done (`ChartPoint.lean`) |
| `prod_ne_zero_of_ne_zero` | finite product of nonzero elimination polynomials | done (`EliminationProduct.lean`) |
| `scaleV`/`incidence_scale_iff` | projective scaling normalises `v_{j0}=1` and preserves incidence | done (`ChartScale.lean`) |
| `flattenY`/`unflattenY` | flatten a `q × a` chart matrix to `Fin (q*a)` | done (`ChartFlatten.lean`) |
| `aeval_comp_of_algHom` | specialize a polynomial identity along an algebra homomorphism | done (`Specialization.lean`) |
| `awayLift` | evaluate `Localization.Away s` at a point with `s ≠ 0` | done (`AwayEval.lean`) |
| `awayToFrac` | canonical map `Away s → ParamFrac` for transferring identities | done (`AwayEval.lean`) |
| `awayAlpha`/`awayV`/`awayChartY` | first `Away hw` chart parameters, solved `Y`, and incidence | done (`AwayChart.lean`) |
| `pivotSolveUnit` | pivot solve over a commutative ring when the pivot is a unit | done (`PivotUnit.lean`) |
| `fixedP0red`/`A0ker` | fixed-row reduced pencil and degenerate incidence space | done (`FixedRow.lean`) |
| `uniformBad_of_A0ker_univ` | `A0ker = A^1` degenerate branch | done (`FixedRow.lean`) |
| fixed-row Theorem 28 fibre | nonemptiness, coset description and dimension `r·a` | done and audited (`FixedRowFibre.lean`, `FixedRowFibreDim.lean`) |
| fixed-row Theorem 29 L1 | `A0ker` iff nontrivial kernel / non-injective / linear-map rank drop | done and audited (`FixedRowA0ker.lean`; explicit block-matrix `Matrix.rank` bridge still missing) |
| `chartMap_surjective` | every incidence point with `Mv≠0` is in a chart | done (`ChartPoint.chartMap_surjective`) |
| `chartCover_incidence` | finitely many charts cover `Mv≠0` | done in existential form (`ChartCover.cover_raw`, `cover_indexed`) |
| `imageCoordEval_surjective` | `ℂ[Y] ↠ R_im` | done (`ImageCoordRing.lean`) |
| `exists_dependence_of_chart` | nonzero `F` from the trdeg count | done (`Dependence.lean`) |
| `chart_image_polynomial_relation` | nonzero `F_c` vanishes on chart image | done in parameter-field form (`exists_chart_elimination`) |
| `incidence_image_proper` | `Z ⊊ 𝔸^{qa}` via `∏ F_c ≠ 0` | **partial**: `totalElimination_ne_zero` done; vanishing on `Z` missing |
| specialization/denominator clearing | rational identity at actual points | **missing** |
| finite monic factors / irreducibility | fixed spectral factor | **missing** (paper proof only) |

## Intended Lean route

> **Architectural correction (2026-11-29, via ChatGPT).**  For `N > 0` there is no nonzero
> `ℂ`-algebra homomorphism `ParamFrac ℂ N →ₐ[ℂ] ℂ`: a field homomorphism is injective, but the
> chart variables can be specialised to algebraically dependent complex numbers.  The full
> fraction field is therefore only the *generic* layer; pointwise specialisation must use
> `Localization.Away hw` (see `AwayEval.lean`).  A `Localization.Away` refactor of the chart
> field is required before the "vanishing on `Z`" step can be completed.

1. Define the chart map `y : Fin (qa) → ParamFrac ℂ N` using `chartVar` and `chartParam`.
2. Prove `chartMap_spec` (incidence) and `chartMap_surjective` (two-way).
3. Apply `exists_dependence_of_chart` to obtain `F_c ≠ 0` for each chart.
4. Multiply over the finite chart set: `F = ∏ F_c ≠ 0`, and `F` vanishes on
   `π(I°)`; hence `Z ⊆ {F = 0} ⊊ 𝔸^{qa}`.
5. Specialise the rational identities (clear denominators; `D E₀ ≠ 0`), then run the finite
   monic-factor and irreducibility arguments.

## Status discipline

- *Experimental*: standalone compiled kernel, not imported by `MainTheorems`.
- *Integrated*: imported and used by the paper theorem entry.
- *Audited*: in `ClaimsCheck` / `Audit` and in the 93-declaration count.

All Theorem 13 research files below are **Experimental**:
`ParamField`, `AlgebraicDependence`, `ChartParam`, `ImageCoordRing`, `Dependence`, `ChartIndex`.
