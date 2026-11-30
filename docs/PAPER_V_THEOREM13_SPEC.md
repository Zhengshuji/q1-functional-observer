> **关键模型更正（2026-11-30）：** Paper V 的 `q` 是总行数，包含固定 `L_0` 的 `r0` 行；Theorem 2/13 的 `q a` 维纤维是“全部 q 行自由”的扩大模型。固定行修正已写入论文 `paper_V_fibre.tex` 的引言（两模型段落与 `Model caveat`；本文档把修正后的定理记作 Theorem 2′/13′，论文本身按 `thm:*` 标签编号，反例与 $A_0^{\ker}$ 亦在其中），并见 [PAPER_V_MODEL_CORRECTION.md](PAPER_V_MODEL_CORRECTION.md)。现有 Theorem 13 Lean 文件只覆盖扩大模型；固定行 Theorem 13′ 目前仅在 `FixedRow.lean` 中 Lean 化了 `A0ker` 退化分支（`uniformBad_of_A0ker_univ`），主定理尚未 Lean 化。
# Theorem 13 proof specification (paper-level; Lean bridge status)

> This file records the exact mathematical interfaces needed to finish Theorem 13 in Lean.
> It is a specification, not a proof and not an audited theorem.  The audited count remains 79.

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
- *Audited*: in `ClaimsCheck` / `Audit` and in the 79 count.

All Theorem 13 research files below are **Experimental**:
`ParamField`, `AlgebraicDependence`, `ChartParam`, `ImageCoordRing`, `Dependence`, `ChartIndex`.
