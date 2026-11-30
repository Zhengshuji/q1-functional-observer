# Paper I：Theorem 1 的忠实 Renegar 接口

状态：**部分修复**（2026-11-30）。Lean 文件：
`Q1Paper/PaperI/S06_Algorithms/RenegarFaithful.lean`。

## 原问题

`S06_Algorithms/RenegarParams.lean` 的 `ChartSpecFixedDeg` 把 chart 次数固定为常数
`degBound`，其唯一居民取 `degBound = 0`、`polys = 0`。这只是抽象算术的满足性实例，
并不是论文中 `Φ_{ω,J}` 的 Renegar 成本模型：论文的 `D = O(k)` 随输入增长。

## 新接口

`RenegarFaithful.lean` 用论文的实际参数定义 chart：

| 量 | 定义 | 论文界 |
|---|---|---|
| `phiN p` | `2 q k + 2 k` | `N = 2qω+2ω`，`ω≤k` |
| `phiS p` | `k^2 + 1` | `s = O(k^2)` |
| `phiD p` | `2k + 1` | `D = O(k)` |
| `phiBeta p` | `240 q n^5 L` | `β ≤ 240 q n^5 L` |

每 chart 成本取 majorant

```
phiCost p = (phiBeta p + 1)^3 * (phiS p * phiD p + 1)^(phiN p + 1)
```

它支配 `β log β log log β (sD)^{O(N)}`（用 `log β ≤ β`、`log log β ≤ β`）。

## 已证明

- `phiCost_le`：若
  `N+1 ≤ 2(q+1)^2+1`、`sD+1 ≤ (L+1)^4`、`β+1 ≤ 241 q L^6`、`1≤q`、`2≤L`、`q≤L`，
  则
  `cost ≤ 241^3 * (L+1)^(33(q+1)^2)`。
- `phiCost_actual`：把上述三个解析界作为显式前提接入实际 `Φ` 参数。
- `theorem1_faithful`：图表数 `chartCount ≤ (q+1)L^q` 时，
  `chartCount * phiCost ≤ 241^3 * (L+1)^(35(q+1)^2)`。

这三个声明只依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 还未完成

`phiCost_actual` / `theorem1_faithful` 的三个解析界仍是**前提**，不是从
`phiN/phiS/phiD/phiBeta` 的定义自动推出的：

1. `phiN p + 1 ≤ 2(q+1)^2+1`（需要 `k≤q`）；
2. `phiS p * phiD p + 1 ≤ (L+1)^4`（需要 `k≤q≤L`）；
3. `phiBeta p + 1 ≤ 241 q L^6`（需要 `n≤L`、`1≤q`）。

其中第 2 条是纯四次不等式，`nlinarith` 在 `Nat` 上会展开困难；需要一个显式的
单调/展开引理。完成这三条后，才能说 Theorem 1 的**算术接口**已无条件闭合。

## 与旧接口的关系

`RenegarParams.lean` 保留为历史；新的 `RenegarFaithful.lean` 不假设固定次数，
`D` 随 `k` 增长，因此不再有 `degBound = 0` 的玩具实例问题。后续应把 Theorem 1 的
入口改为调用 `theorem1_faithful`，而不是 `theorem1_conditional_params_fixedDeg`。
