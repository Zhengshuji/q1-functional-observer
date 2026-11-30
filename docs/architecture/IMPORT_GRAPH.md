# Lean 依赖图：重构可以依赖的事实

数据来源：`git ls-files Q1Paper` 的 215 个 `.lean`（`scripts/local/refactor_inventory.py` 解析），
2026-11-30 @ 83143d7。所有数字都是可重放的，不是估计。

> **快照说明。** 本文描述重构**前**（83143d7）的依赖。Phase 2a（commit 8445145）已经把
> §2 的三条边全部改走 `Q1Paper/PaperI/API.lean`：Paper II 的闭包从 128 降到 65，
> 见 `MIGRATION_PLAN.md` §9。§3–§8 的结论不受影响。

## 1. 三篇的闭包

| 入口 | 闭包 | 其中属于本篇 | 说明 |
|---|---|---|---|
| `PaperI.S00_Interface.MainTheorems` | 114 | 84 | 其余 30 个是 root 层 `Q1Paper.*` |
| `PaperII.MainTheorems` | 128 | 14 | 其余 114 个 = Paper I 的全部闭包 |
| `PaperV.MainTheorems` | 27 | 27 | **不含任何** root / Paper I / Paper II 模块 |
| `PaperI.Read.All` | 125 | — | 多出的 11 个是 `Read/S01…S10` 阅读条目 |
| `PaperII.Read.All` | 137 | — | 多出的 9 个是 `Read/S01…S07` + `Complexity` |
| `PaperV.Read.All` | 30 | — | 多出的 3 个是 `Read/S01_Fibre`、`S02_Criterion` |

Paper II 的 128 = 114（Paper I 全部）+ 14（Paper II 自己的 14 个），这个等式就是"粗边"的完整证据：
**Paper II 的主定理入口把 Paper I 的整条证明链都拉了进来。**

## 2. Paper II → Paper I 只有 3 条 import 边

```text
Q1Paper.PaperII.Interface      → Q1Paper.PaperI.S00_Interface.MainTheorems      （粗边，要拆）
Q1Paper.PaperII.Realification  → Q1Paper.PaperI.S08_ChartEquivalence.DecComplex （细边，保留）
Q1Paper.PaperII.FindLift       → Q1Paper.PaperI.S02_Subspace.RankFactorization  （细边，保留）
Q1Paper.PaperII.FindLift       → Q1Paper.MonotoneBlocks                          （root 层）
```

只有第一条需要动。`Realification` 与 `FindLift` 已经在用"正好需要的那一个模块"，
说明细粒度依赖在本项目是可行的写法，不是理论上的理想。

## 3. Paper V 是隔离的

`PaperV` 的 59 个模块里，`MainTheorems` 闭包 27 个，全部以 `Q1Paper.PaperV.` 开头；
**root 层模块被 Paper V 引用 0 次**。

这条事实直接否掉了一个诱惑：为了让三篇"看起来统一"而给 Paper V 造 `Core` 依赖。
Paper V 与另两篇的联系是数学的（压缩行空间、纤维、坏集），不是 import 的；这种联系
写进 `docs/architecture/PAPER_DEPENDENCIES.md`，不写进代码。

## 4. Paper II 实际用到的 Paper I 声明（名字级证据）

把 Paper II 全部源码里出现的标识符与 Paper I/root 的声明表对齐，命中的模块如下。
注意：短名（如 `of`、`ext`、`pencil`）会造成少量噪音，下表已剔除明显误报。

| 模块 | 被引用的声明（节选） | 用途 |
|---|---|---|
| `PaperI.S00_Interface.Interface` | `DEC`、`compressedAlgebraic`、`compressedSpectral` | Paper II 的判定谓词读 Paper I 的定义 |
| `PaperI.S01_Compression.CompressionMatrix` | `DEC_iff_compressed`、`DEC_complex_iff_compressed`、`rawAlgebraic_iff_compressed`、`rawSpectral_iff_compressed` | 压缩等价（Claim 2） |
| `PaperI.S02_Subspace.Claims38` | `claim3_attainable`、`claim4_sandwich`、`claim5_conditions_depend_on_W`、`claim6_struct`、`claim7_DEC_succ`、`pairRowSpace` | Claim 3–7：Paper II 的理论入口 |
| `PaperI.S02_Subspace.Claim4Converse` | `claim4_converse` | sandwich 的逆 |
| `PaperI.S02_Subspace.RankFactorization` | `exists_rank_factorization_of_rank` | FIND 的因式分解 |
| `PaperI.S08_ChartEquivalence.DecComplex` | `rank_map_ofReal_any` | 复/实秩转换 |
| `PaperI.S08_ChartEquivalence.Complexify` | `rank_map_ofReal` | 同上 |
| `Q1Paper.RowSpaceAlgebraic` | `rowSpace`、`rank_eq_finrank_rowSpace` | 行空间编码 |
| `Q1Paper.SubspaceProjection` | `pi1`、`pi2`、`mem_pi1`、`mem_pi2`、`finrank_le_pi1_add_pi2`、`eq_of_le_of_finrank_eq` | 积空间投影 |
| `Q1Paper.BoundLower` | `piLam`、`mem_piLam`、`pi1_eq_pi2_of_spectral`、`finrank_add_one_le_of_spectral` | 结构下界 |
| `Q1Paper.MonotoneBlocks` | Claim 7 的记账（直接 import 整模块） | 单调性 |

**这 10 个模块（约 30–40 条声明）就是 `PaperI/API.lean` 的初始面**，其中 3 个在 root 层
（`RowSpaceAlgebraic`、`SubspaceProjection`、`BoundLower`）——前两个正好是 Core 候选，
`BoundLower` 是 Claim 6 的结构界，按论文归 `Reduction/Subspace`。
Phase 2 必须用"编译反查"确认，不能照抄本表。

## 5. root 层 30 个模块的反查数

`fan_in`（被多少个模块 import）：`RowSpaceAlgebraic` 11、`SubspaceQuotient` 9、`BezoutReal` 5、
`SubspaceProjection` 4、`Window` 4，其余 25 个在 1–3 之间。
所以"root 层 30 个文件"里真正公共的只有前 5 个量级的少数几个；把 30 个整体搬进 `Core/`
会把私有工具（`HyperplaneAvoid` 反查 1、`RowEqualityStep` 反查 1、`FPT` 反查 1）伪装成公共 API。

## 6. 没有任何模块 import 的 26 个模块

```text
管理/入口（正常）：PaperI.Read.All、PaperI.S00_Interface.{Audit,Claims,ClaimsCheck}、PaperII.{Audit,Claims,ClaimsCheck}、PaperII.Read.All、PaperV.{Audit,Claims,ClaimsCheck}、PaperV.Read.All
独立编译（正常）：PaperI.S06_Algorithms.RenegarFaithful、PaperV.FixedRow（固定行模型，尚未进正式链）
研究/反例（必须收敛）：PaperV.{AwayChart, ChartCover, ChartElimination, DiagonalComponents, EliminationProduct, ImageCoordRing, IncidenceFiberDim, MvDetDegree, QuotientRank, RhoCounterexample, Specialization, ThinCounterexample}
```

最后一组 12 个**今天只能靠 CI 里 20 多条逐文件 `lake env lean` 存活**。这是仓库里最容易腐烂的部分：
改了 import 或改了被依赖模块的名字，只有 CI 逐行看才知道哪一条断了。

规模上：`PaperV` 共 59 个模块，正式链 27 个，**不在正式链里的 32 个** =
6 个管理/阅读入口（`Claims`、`ClaimsCheck`、`Audit`、`Read/All`、`Read/S01_Fibre`、`Read/S02_Criterion`）
+ `FixedRow`（固定行模型目前唯一模块）
+ 25 个研究/反例模块（其中上面这 12 个没有任何模块 import 它们）。
`Research/All.lean` 是为后两组建的（见 `MIGRATION_PLAN.md` §2.3）；`FixedRow` 不进 `Research/`，
它属于 `Models/PrescribedRows/`。

## 7. 审计文件与论文的对应

| 审计文件 | import 方式 | 行数 | 覆盖 |
|---|---|---|---|
| `PaperI/S00_Interface/Audit.lean` | `import PaperI.MainTheorems` | 443 | 整个 Paper I 闭包 |
| `PaperII/Audit.lean` | 显式 import 15 个 Paper II 模块（含 `Complexity`、`Appendix`） | 188 | Paper II 全部 |
| `PaperV/Audit.lean` | `import PaperV.MainTheorems` | 79 | 正式链（不含 Research） |

Paper II 是唯一"显式列举"的写法：它的审计不依赖 `MainTheorems`，因此 `Complexity` 和 `Appendix`
这两个**不在 `MainTheorems` 里**的模块仍被审计。重构时这条不能丢：Phase 4 改 `MainTheorems`
的 import 列表后，`Audit.lean` 的 15 行 import 要同步，否则 188 会掉。

## 8. 对重构的三条硬约束

1. **`PaperV/MainTheorems` 的 27 个模块是"正式链"，其余 32 个是"研究"**。搬迁时这两组不能混，
   `MainTheorems` 的 import 列表是判定标准，不是目录名。
2. **`PaperII/Interface.lean` 是唯一需要拆的文件**。拆错会同时影响 `Audit.lean`（188）和
   `ClaimsCheck`（87），必须单独提交、单独看 CI。
3. **`check_consistency.py` 要求每个模块 docstring 第一行等于模块路径**。215 个文件里凡是要
   `move`/`move+rename` 的，文件头都得改；漏一个 CI 就红。批量改时注意编码：仓库里混有非 UTF-8
   文件的历史（见 `CONVENTIONS.md` 与旧迁移记录），逐文件 `try/except` 跳过并打印，不要整批强转。
