# Paper V 固定行 Lean 计划（2026-11-30）

**目标：** 把修正后的 Paper V 固定行模型（论文编号**定理 28 / 定理 29**；本文档沿用旧称 Theorem 2′ / 13′）形式化到可审查的 Lean 内核；
不把“全自由模型”的旧文件冒充为原问题证明。

**当前基线：** `paper/paper_V_fibre.tex` 引言中的两模型更正（论文编号定理 28/29）已通过 ChatGPT 数学终审；
`Q1Paper/PaperV/Models/PrescribedRows/FixedRow.lean` 已编译，含 `fixedP0red`、`A0ker`、`UniformBad` 与退化分支
`uniformBad_of_A0ker_univ`。

## 1. 现有 Lean 资产与适用范围

| 模块 | 内容 | 固定行模型可复用性 |
|---|---|---|
| `ParamField`, `AlgebraicDependence`, `Dependence` | 参数域 trdeg、代数相关性、`paramCount` | 可复用（自由行参数） |
| `ChartParam` | pivot 解算/唯一性/双向性 | 可复用（自由行） |
| `ChartRational`, `ChartMap`, `ChartEmbed`, `ChartPoint` | rational chart map、`chartMap_surjective` | 可复用（自由行块） |
| `ChartScale`, `ChartCover` | 射影缩放、cover | 可复用（自由行） |
| `ChartElimination`, `EliminationProduct` | `F_c`、总乘积非零 | 部分可复用；固定行需新的 base |
| `AwayEval`, `AwayChart`, `PivotUnit` | Away 层、单位 pivot | 可复用（固定行开集） |
| `FixedRow` | `P0^red`、`A0ker`、退化分支 | 已落地，需扩展 |

旧 `ChartMap/ChartPoint/ChartCover` 的语义是**全部 q 行自由**；文档已标明，不再改写它们的结论。

## 2. 缺口分层

### L0：固定行线性代数（先做）

- 定义固定块 `H0=L0N`、`HA0=L0AN`、`G0=HA0-H0Z''`；
- 定义固定行纤维
  $$\mathcal F_{U,L0}=\{G_0\}\times\prod_{i=r_0+1}^{q}(T\cap(U-H_iZ'')),$$
  并证明非空条件与自由方向维数 `r a`；
- 验收：`fixedFibre_mem_iff`、`fixedFibre_dim`（`Module.finrank`/仿射空间维数）、
  `fixedFibre_empty_iff`。

### L1：固定行谱集 `B0` 与 `A0ker`

- `B0={((α,[v])):P0^red(α)v=0}`；
- 证明 `A0ker = {α : rank[P0^red(α); αX-B0; M] < d'}`（秩–零空间等价）；
- 证明 `B0`/`A0ker` 是代数闭集（用子式零点描述）；
- 验收：`A0ker_iff_rank_lt`、`B0_isClosed`、`A0ker_isClosed`。

### L2：固定行 incidence 维数（关键瓶颈）

- 定义
  $$\mathcal I^\circ=\{(Y,\alpha,[v]):(\alpha,[v])\in B0,\ M_{\mathrm{dir}}v\ne0,\ (\alpha X-B0-YM_{\mathrm{dir}})v=0\};$$
- 证明 `dim I° ≤ dim B0 + r(a-1) < r a`（在 `dim B0<r` 下）；
- 这是当前 Mathlib 最缺的 AG 维数层；可复用 all-free 的“图表覆盖 + trdeg”策略，
  但 base 从 `A^1×P^{d'-1}` 换成 `B0`；
- 验收：`fixedIncidence_dim_lt`，或明确标为 paper-only 并把其余 Lean 定理写成条件化形式。

### L3：固定谱因子（有限 monic 因子）

- 从 `g=1` 的 Bézout 矛盾、全零子式分支、清分母 monic 因子，到
  `g∈C[λ]` 与公共 `λ0`；
- 可复用 `EliminationProduct` 与 all-free 的 `ChartElimination` 结构；
- 验收：`fixed_factor_of_pointwise_bad`（在 L2 的维数输入下）。

### L4：集成与审计

- 新模块只在 `FixedRow` 命名空间，不导入旧 `MainTheorems`；
- 待 L1–L3 完成后再决定是否加入 `ClaimsCheck/Audit`；
- 未完成前保持 Experimental，不增加 79 条审计计数。

## 3. 顺序与依赖

```
L0 固定行纤维
   ↓
L1 B0 / A0ker 秩等价与闭性
   ↓
L2 incidence 维数（或 paper-only 条件）
   ↓
L3 固定谱因子
   ↓
L4 集成/审计
```

**不要**先做 L3：它依赖 L2 的维数输入；**不要**把 L0 做成旧 `ChartPoint` 的改名，
固定行块必须是独立对象。

## 4. 现实边界

- L0/L1 是纯线性代数与多项式零点，Lean 可行；
- L2 需要代数几何维数；当前仓库的 all-free 版本也只做到“图表覆盖 + 消去多项式非零”，
  尚未做“在 Z 上消失”；固定行 L2 不会更简单；
- 因此计划允许两种交付：
  1. **强交付**：L2 用图表/trdeg 完成，L3 完成；
  2. **条件交付**：L1 完成，L3 以 `dim B0<r` 为显式 Lean 假设，L2 留 paper-only。
- 无论哪种，都不把定理 29（旧称 Theorem 13′）标成已 Lean 化，直到 L3 的声明进入审计。

## 5. 验收标准

- 每个阶段：`lake env lean` 0 error、axioms 仅 `propext/Classical.choice/Quot.sound`；
- L0：固定行纤维的 mem/dim 引理；
- L1：`A0ker_iff_rank_lt` 与闭性；
- L2：明确的维数定理或明确的 paper-only 标记；
- L3：固定谱因子声明；
- 文档：`PAPER_V_GUIDE`/`PAPER_V_THEOREM13_SPEC` 同步状态，不夸大。
