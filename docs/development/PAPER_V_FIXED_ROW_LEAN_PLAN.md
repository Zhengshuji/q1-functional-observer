# Paper V 固定行 Lean 计划（2026-11-30）

**目标：** 把修正后的 Paper V 固定行模型（论文编号**定理 28 / 定理 29**；本文档沿用旧称 Theorem 2′ / 13′）形式化到可审查的 Lean 内核；
不把“全自由模型”的旧文件冒充为原问题证明。

**当前基线（2026-12-01）：** 两模型更正（论文编号定理 28/29）已进入英文与中文论文。
L0（定理 28 固定行纤维及维数）已在 `FixedRowFibre.lean` / `FixedRowFibreDim.lean` 完成；
L1 的核心（`A0ker` 的核非平凡／映射非单射刻画）已在 `FixedRowA0ker.lean` 完成。
这三组声明已进入 `MainTheorems`、`ClaimsCheck` 与 `Audit`；Paper V 当前审计为 93 条声明。
**定理 29 的固定谱因子结论仍未形式化**，不能因 L1 核心完成而标成完整。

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

### L0：固定行线性代数（已完成并进入审计）

- `FixedRowFibre.lean` 定义固定行纤维，证明 `fixedRowFibre_nonempty_iff`、
  `fixedRowFibre_nonempty_iff_sup` 与 `fixedRowFibre_eq_coset`；
- `FixedRowFibreDim.lean` 定义方向空间并证明 `finrank_fixedRowDir`，维数为
  \(r\cdot\dim(T\cap U)\)；
- 以上声明已进入 Paper V 的 `MainTheorems`、`ClaimsCheck`、`Audit`。
  不再把 L0 作为待办事项。

### L1：固定行谱集 `B0` 与 `A0ker`（核心已完成，仍有缺口）

- `FixedRow.lean` 定义 `fixedP0red`、`A0ker`、`UniformBad` 与退化分支；
- `FixedRowA0ker.lean` 定义堆叠线性映射 `A0kerLM`，并证明
  `mem_A0ker_iff_ne_bot`、`mem_A0ker_iff_not_injective` 与
  `mem_A0ker_iff_finrank_lt`（线性映射的像维数小于列数）；
- 仍缺：把该线性映射秩亏显式桥接到论文堆叠块矩阵的 `Matrix.rank` 记号、
  `B0`/`A0ker` 的代数闭性，以及 `A0ker=\mathbb A^1` 或有限集的二分；
- 验收：补齐秩形式桥接与闭性声明；二分可作为后续独立目标。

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

### L4：集成与审计（L0/L1 核心已完成）

- `FixedRowFibre`、`FixedRowFibreDim`、`FixedRowA0ker` 已导入 Paper V 的
  `MainTheorems`，并进入 `ClaimsCheck/Audit`；
- Paper V 的审计数为 93，不再使用旧的 88 条计数；
- 定理 29 的 incidence 维数与固定谱因子声明仍不得加入 complete 标签，除非相应证明真正进入审计。

## 3. 顺序与依赖

```
L0 固定行纤维与维数（已完成）
   ↓
L1 A0ker 核／线性映射秩亏刻画（已完成）→ 矩阵秩桥接与闭性（待做）
   ↓
L2 incidence 维数（关键瓶颈）
   ↓
L3 固定谱因子
   ↓
L4 集成/审计（L0/L1 核心已完成）
```

**不要**先做 L3：它依赖 L2 的维数输入；**不要**把 L0 做成旧 `ChartPoint` 的改名，
固定行块必须是独立对象。

## 4. 现实边界

- L0 已完成；L1 的核与线性映射秩亏刻画已完成；矩阵秩桥接与闭性仍属可行的线性代数／代数几何前置工作；
- L2 需要代数几何维数；当前仓库的 all-free 版本也只做到“图表覆盖 + 消去多项式非零”，
  尚未做“在 Z 上消失”；固定行 L2 不会更简单；
- 因此计划允许两种交付：
  1. **强交付**：L2 用图表/trdeg 完成，L3 完成；
  2. **条件交付**：L1 的核刻画已完成；尚缺的秩形式／闭性须作为显式假设或 paper-only 前置，L3 以 `dim B0<r` 为显式 Lean 假设，L2 留 paper-only。
- 无论哪种，都不把定理 29（旧称 Theorem 13′）标成已 Lean 化，直到 L3 的声明进入审计。

## 5. 验收标准

- 每个阶段：`lake env lean` 0 error、axioms 仅 `propext/Classical.choice/Quot.sound`；
- L0：已完成；固定行纤维的 mem/coset/dim 声明已审计；
- L1：核非平凡／非单射及线性映射秩亏形式已完成；矩阵秩桥接与闭性仍待补；
- L2：明确的维数定理或明确的 paper-only 标记；
- L3：固定谱因子声明；
- 文档：`PAPER_V_GUIDE`/`PAPER_V_THEOREM13_SPEC` 同步状态，不夸大。
