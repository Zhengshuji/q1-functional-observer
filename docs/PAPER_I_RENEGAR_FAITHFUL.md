# Paper I：Theorem 1 的忠实 Renegar 接口

状态：**部分修复**（2026-11-30）。Lean 文件：
`Q1Paper/PaperI/Algorithms/FixedOrder/RenegarFaithful.lean`。

## 原问题

`S06_Algorithms/RenegarParams.lean` 的 `ChartSpecFixedDeg` 把 chart 次数固定为常数
`degBound`，其唯一居民取 `degBound = 0`、`polys = 0`。这只是抽象算术的满足性实例，
并不是论文中 `Φ_{ω,J}` 的 Renegar 成本模型：论文的 `D = O(k)` 随输入增长。

## 新接口

`RenegarFaithful.lean` 用论文的实际参数定义 chart：

| 量 | 定义 | 论文界 |
|---|---|---|
| `phiN p` | `2 q ω + 2 ω` | `N = 2qω+2ω`，`ω≤q`、`ω≤k` |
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
- `phiCost_actual`：从实际 `Φ` 参数证明三个解析界，接入 `phiCost_le`。
- `theorem1_faithful`：图表数 `chartCount ≤ (q+1)L^q` 时，
  `chartCount * phiCost ≤ 241^3 * (L+1)^(35(q+1)^2)`。

这三个声明只依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 解析界（已证）

`phiCost_actual` 从 `Φ` 参数直接证明三个界：

1. `phiN p + 1 ≤ 2(q+1)^2+1`（用 `ω≤q`）；
2. `phiS p * phiD p + 1 ≤ (L+1)^4`（用 `k≤n≤L` 与单变量四次引理
   `sD_bound`）；
3. `phiBeta p + 1 ≤ 241 q L^6`（用 `n≤L`、`1≤q`）。

因此 `phiCost_actual` 与 `theorem1_faithful` 在
`1≤q`、`2≤L`、`q≤L`、`ω≤q`、`ω≤k`、`k≤n≤L` 下**无条件**成立。

## 还未完成

1. 把 Theorem 1 的入口从旧 `ChartSpecFixedDeg`/`degBound=0` 切到
   `theorem1_faithful`；
2. `phiCost` 对 `β log β log log β (sD)^N` 的支配目前是文档论证
   （`log β ≤ β`、`log log β ≤ β`），尚未在 Lean 中用实对数形式化；
3. 进入 439 条审计/`ClaimsCheck`（当前新接口是独立文件，尚未计入审计数）。

`RenegarParams.lean` 保留为历史；新的 `RenegarFaithful.lean` 不假设固定次数，
`D` 随 `k` 增长，因此不再有 `degBound = 0` 的玩具实例问题。后续应把 Theorem 1 的
入口改为调用 `theorem1_faithful`，而不是 `theorem1_conditional_params_fixedDeg`。
