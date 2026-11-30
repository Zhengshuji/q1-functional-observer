<!-- Phase-1 snapshot, generated 2026-11-30 @ 83143d7 by scripts/local/refactor_inventory.py (local, unpublished) -->
<!-- 215 files under Q1Paper/ + 2 root entry files (PaperI.lean, Q1Paper.lean) = 217 rows -->

# Lean 文件迁移表（Phase 1 快照）

**怎么读。** 每行一个文件。`入口可达` 列是"哪个 `MainTheorems` 闭包包含它"，它是判断归属的主证据；
但要知道一个陷阱：Paper II 的 `Interface.lean` 直接 import 了 `PaperI.MainTheorems`，所以
**30 个 root 模块全部显示 `I+II`**，这并不表示 Paper II 真的用到它们（真实的跨篇依赖见
`IMPORT_GRAPH.md` §2/§4）。`反查` 列是模块级 fan-in（被多少文件 import），`import 方` 列出前两个
import 者。`把握` 列：高 = 证据充分；中 = 两个合理位置，按论文条目取其一；低 = 需作者裁定
（`MIGRATION_PLAN.md` §7）。

**动作口径。** `move` = 只换路径（模块名随之改变，import 与 docstring 自路径要同步）；
`move+rename` = 换路径且文件名也改；`split` = 拆成两个模块（唯一一个：Paper II `Interface.lean`）；
`keep` = 原地不动、只改 import；`delete` = 从公开树移除（git 历史保留）；`rewrite` = 内容重写。

| 当前路径 | 声明 | 反查 | import 方 | 入口可达 | 目标路径 | 动作 | 把握 | 备注 |
|---|---|---|---|---|---|---|---|---|
| `PaperI.lean` | 0 | 0 | 0 | — | `-` | delete | high | 兼容入口；Phase 8 由 Q1Paper/PaperI.lean 取代 |
| `Q1Paper.lean` | 0 | 0 | 0 | — | `Q1Paper.lean` | rewrite | high | 改为导入三篇论文的正式入口 |
| `Q1Paper/Basic.lean` | 6 | 3 | 3（Q1Paper, Q1Paper.FreeRows…） | I+II | `Q1Paper/Core/LinearAlgebra/Basic.lean` | move | high | 抽象线代核心 |
| `Q1Paper/BezoutDeg.lean` | 4 | 3 | 3（Q1Paper, Q1Paper.BezoutFamily…） | I+II | `Q1Paper/PaperI/Certificate/Bezout/BezoutDeg.lean` | move | high | Claim 9 之前 |
| `Q1Paper/BezoutFamily.lean` | 4 | 3 | 3（Q1Paper, Q1Paper.BezoutReal…） | I+II | `Q1Paper/PaperI/Certificate/Bezout/BezoutFamily.lean` | move | high | Lemma 4 |
| `Q1Paper/BezoutReal.lean` | 19 | 6 | 6（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/PaperI/Certificate/Bezout/BezoutReal.lean` | move | high | Claim 9 |
| `Q1Paper/BoundLower.lean` | 5 | 3 | 3（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/BoundLower.lean` | move | high | ω+1 ≤ dim W |
| `Q1Paper/Compression.lean` | 4 | 2 | 2（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Reduction/Compression/Compression.lean` | move | high | Lemma A |
| `Q1Paper/CompressionIdentity.lean` | 4 | 2 | 2（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Reduction/Compression/CompressionIdentity.lean` | move | high |  |
| `Q1Paper/ConstantRankPencil.lean` | 8 | 4 | 4（Q1Paper, Q1Paper.MonotoneBlocks…） | I+II | `Q1Paper/PaperI/Model/ConstantRankPencil.lean` | move | medium | 谱条件的接口定义；也可进 Certificate/Minors |
| `Q1Paper/DegreeBounds.lean` | 6 | 3 | 3（Q1Paper, Q1Paper.LeftInverse…） | I+II | `Q1Paper/PaperI/Certificate/Minors/DegreeBounds.lean` | move | medium | 行列式/伴随的度估计 |
| `Q1Paper/FPT.lean` | 4 | 2 | 2（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/FixedParameter/FPT.lean` | move | high | Lemma F |
| `Q1Paper/FixedOrder.lean` | 1 | 2 | 2（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/FixedOrder.lean` | move | high | Lemma C |
| `Q1Paper/FreeRows.lean` | 5 | 4 | 4（Q1Paper, Q1Paper.FPT…） | I+II | `Q1Paper/PaperI/Reduction/Attainability/FreeRows.lean` | move | high | Lemma B |
| `Q1Paper/GramRankAugmented.lean` | 9 | 4 | 4（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramRankAugmented.lean` | move | medium | [M c] 的增广 Gram 秩 |
| `Q1Paper/HyperplaneAvoid.lean` | 2 | 2 | 2（Q1Paper, Q1Paper.BezoutFamily） | I+II | `Q1Paper/PaperI/Certificate/Bezout/HyperplaneAvoid.lean` | move | medium | 度约束 Bezout 的线性代数原语 |
| `Q1Paper/KappaObs.lean` | 11 | 3 | 3（Q1Paper, Q1Paper.FreeRows…） | I+II | `Q1Paper/PaperI/Algorithms/FixedParameter/KappaObs.lean` | move | high | κ_obs 公式 |
| `Q1Paper/LeftInverse.lean` | 5 | 4 | 4（Q1Paper, Q1Paper.LeftInverseCoefficient…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/LeftInverse.lean` | move | high | Lemma 6 多项式左逆 |
| `Q1Paper/LeftInverseAdjugate.lean` | 4 | 4 | 4（Q1Paper, Q1Paper.LeftInverse…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/LeftInverseAdjugate.lean` | move | high |  |
| `Q1Paper/LeftInverseCoefficient.lean` | 8 | 4 | 4（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/LeftInverseCoefficient.lean` | move | high |  |
| `Q1Paper/Monotone.lean` | 2 | 4 | 4（Q1Paper, Q1Paper.MonotoneBlocks…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/Monotone.lean` | move | high | Claim 7 的秩论步骤 |
| `Q1Paper/MonotoneBlocks.lean` | 16 | 4 | 4（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/MonotoneBlocks.lean` | move | high | Claim 7 记账；Paper II 也直接 import 它 |
| `Q1Paper/PaperI/Read/All.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperI/Read/All.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S01_Compression.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S01_Compression.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S02_Attainable.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S02_Attainable.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S03_Subspace.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S03_Subspace.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S04_Certificate.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S04_Certificate.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S05_FixedOrder.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S05_FixedOrder.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S06_FixedParameter.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S06_FixedParameter.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S07_ZeroFreeRow.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S07_ZeroFreeRow.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S08_ExistsReal.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S08_ExistsReal.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S09_BitCost.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S09_BitCost.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/Read/S10_ChartEquivalence.lean` | 0 | 1 | 1（Q1Paper.PaperI.Read.All） | — | `Q1Paper/PaperI/Read/S10_ChartEquivalence.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperI/S00_Interface/Audit.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperI/Audit.lean` | move+rename | high | 审计文件上移；CI/check.sh 的路径要同步 |
| `Q1Paper/PaperI/S00_Interface/Claims.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperI/Claims.lean` | move+rename | high |  |
| `Q1Paper/PaperI/S00_Interface/ClaimsCheck.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperI/ClaimsCheck.lean` | move+rename | high |  |
| `Q1Paper/PaperI/S00_Interface/Interface.lean` | 10 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S01_Compression.CompressionMatrix…） | I+II | `Q1Paper/PaperI/Model/Interface.lean` | move | high | 论文 §II 的模型层：DEC/C/DECℂ 与观测器条件 |
| `Q1Paper/PaperI/S00_Interface/MainTheorems.lean` | 0 | 15 | 15（PaperI, Q1Paper…） | I+II | `Q1Paper/PaperI/MainTheorems.lean` | move+rename | high | 入口上移一级；模块名 Q1Paper.PaperI.MainTheorems |
| `Q1Paper/PaperI/S01_Compression/CompressionMatrix.lean` | 17 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.SolveCriterion…） | I+II | `Q1Paper/PaperI/Reduction/Compression/CompressionMatrix.lean` | move | high | Claim 2 |
| `Q1Paper/PaperI/S01_Compression/KernelBasis.lean` | 3 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim14_Bases…） | I+II | `Q1Paper/PaperI/Reduction/Compression/KernelBasis.lean` | move | high | T5 的核基构造 |
| `Q1Paper/PaperI/S02_Subspace/Claim14.lean` | 21 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim14_Bases） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/Claim14.lean` | move | low | 按论文是 §IV.1（Claim 14），但历史上放在 §III.3；需裁定 |
| `Q1Paper/PaperI/S02_Subspace/Claim14_Bases.lean` | 25 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.Claim15） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/Claim14Bases.lean` | move | low | 同 Claim14；是否留在 Reduction/Subspace 需裁定 |
| `Q1Paper/PaperI/S02_Subspace/Claim4Converse.lean` | 2 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Reduction/Attainability/Claim4Converse.lean` | move | high | Claim 4 逆命题 |
| `Q1Paper/PaperI/S02_Subspace/Claim8_Disjunction.lean` | 9 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim8_ElemSymm） | I+II | `Q1Paper/PaperI/Reduction/Subspace/Claim8_Disjunction.lean` | move | high | Claim 8 |
| `Q1Paper/PaperI/S02_Subspace/Claim8_ElemSymm.lean` | 13 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Reduction/Subspace/Claim8_ElemSymm.lean` | move | high | Claim 8 |
| `Q1Paper/PaperI/S02_Subspace/Claim8_SumSquares.lean` | 23 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim8_Disjunction） | I+II | `Q1Paper/PaperI/Reduction/Subspace/Claim8_SumSquares.lean` | move | high | Claim 8 |
| `Q1Paper/PaperI/S02_Subspace/Claims38.lean` | 26 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim4Converse…） | I+II | `Q1Paper/PaperI/Reduction/Attainability/Claims38.lean` | move | high | Claims 3–8 的桥（文件太宽，Phase 3 可再拆） |
| `Q1Paper/PaperI/S02_Subspace/RankFactorization.lean` | 7 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S06_Algorithms.FinReindex…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/RankFactorization.lean` | move | high | Paper II 的 FindLift 也用它 → 进 API |
| `Q1Paper/PaperI/S02_Subspace/SolveCriterion.lean` | 6 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.RatDescent） | I+II | `Q1Paper/PaperI/Reduction/Subspace/SolveCriterion.lean` | move | medium | rank[A;b]=rank A；也可能是 Core 候选 |
| `Q1Paper/PaperI/S03_Certificate/BasisExtraction.lean` | 2 | 2 | 2（Q1Paper.PaperI.S02_Subspace.Claim8_SumSquares, Q1Paper.PaperI.S03_Certificate.MinorRank） | I+II | `Q1Paper/PaperI/Certificate/Minors/BasisExtraction.lean` | move | high | span 维数/基提取 |
| `Q1Paper/PaperI/S03_Certificate/BezoutBounded.lean` | 14 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S06_Algorithms.Prop4） | I+II | `Q1Paper/PaperI/Certificate/Bezout/BezoutBounded.lean` | move | high | Claim 9 |
| `Q1Paper/PaperI/S03_Certificate/CauchyBinet.lean` | 13 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.GramKernel…） | I+II | `Q1Paper/PaperI/Certificate/Minors/CauchyBinet.lean` | move | high | 方阵 Cauchy–Binet（外部移植） |
| `Q1Paper/PaperI/S03_Certificate/Claim11_MinorsGram.lean` | 8 | 6 | 6（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.BezoutBounded…） | I+II | `Q1Paper/PaperI/Certificate/Minors/Claim11_MinorsGram.lean` | move | high | Claim 11 收尾 |
| `Q1Paper/PaperI/S03_Certificate/Claim11_Window.lean` | 6 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.Claim11_MinorsGram） | I+II | `Q1Paper/PaperI/Certificate/Window/Claim11_Window.lean` | move | high | Claim 11 window 半 |
| `Q1Paper/PaperI/S03_Certificate/Claim12.lean` | 2 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.GramIndexBridge…） | I+II | `Q1Paper/PaperI/Certificate/Gram/Claim12.lean` | move | high | Claim 12 |
| `Q1Paper/PaperI/S03_Certificate/Claim16_Gcd.lean` | 19 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.BezoutBounded…） | I+II | `Q1Paper/PaperI/Certificate/Minors/Claim16Gcd.lean` | move | medium | Claim 16 的 gcd 形式；论文 §III.4 的证书，但服务于 §IV.3 |
| `Q1Paper/PaperI/S03_Certificate/CompressedGram.lean` | 12 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.DenOne） | I+II | `Q1Paper/PaperI/Certificate/Gram/CompressedGram.lean` | move | high |  |
| `Q1Paper/PaperI/S03_Certificate/FibreCard.lean` | 11 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.WindowSign） | I+II | `Q1Paper/PaperI/Certificate/Window/FibreCard.lean` | move | medium | 同上 |
| `Q1Paper/PaperI/S03_Certificate/FibreSum.lean` | 2 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.FibreCard） | I+II | `Q1Paper/PaperI/Certificate/Window/FibreSum.lean` | move | medium | 组合事实；进 Core/LinearAlgebra 也说得通 |
| `Q1Paper/PaperI/S03_Certificate/GramBitLength.lean` | 4 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramBitLength.lean` | move | medium | 位长内容，也可进 Algorithms/Rationality |
| `Q1Paper/PaperI/S03_Certificate/GramCoefficients.lean` | 5 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.GramCompression） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramCoefficients.lean` | move | high | 层 3 系数恒等式 |
| `Q1Paper/PaperI/S03_Certificate/GramCompression.lean` | 4 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.CompressedGram…） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramCompression.lean` | move | high | 压缩 Gram |
| `Q1Paper/PaperI/S03_Certificate/GramFamilyBridge.lean` | 6 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.GramIndexBridge…） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramFamilyBridge.lean` | move | high | D1 step 4 |
| `Q1Paper/PaperI/S03_Certificate/GramIndexBridge.lean` | 4 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramIndexBridge.lean` | move | high | D1 step 7 |
| `Q1Paper/PaperI/S03_Certificate/GramKernel.lean` | 7 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.GramCoefficients） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramKernel.lean` | move | high | 层 1–2 |
| `Q1Paper/PaperI/S03_Certificate/GramSubspace.lean` | 2 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramSubspace.lean` | move | high | D1 step 5 |
| `Q1Paper/PaperI/S03_Certificate/GramSystem.lean` | 4 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.Claim11_Window） | I+II | `Q1Paper/PaperI/Certificate/Gram/GramSystem.lean` | move | high | Claim 11 Gram 步 |
| `Q1Paper/PaperI/S03_Certificate/MinorFamilyBridge.lean` | 18 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim8_SumSquares…） | I+II | `Q1Paper/PaperI/Certificate/Minors/MinorFamilyBridge.lean` | move | high | D1 索引族桥 |
| `Q1Paper/PaperI/S03_Certificate/MinorRank.lean` | 6 | 10 | 10（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim8_SumSquares…） | I+II | `Q1Paper/PaperI/Certificate/Minors/MinorRank.lean` | move | high | rank = 最大非零子式 |
| `Q1Paper/PaperI/S03_Certificate/RowSpanBridge.lean` | 4 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Certificate/Window/RowSpanBridge.lean` | move | high | D1 step 6 |
| `Q1Paper/PaperI/S03_Certificate/SpectralMinor.lean` | 3 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.Claim11_MinorsGram） | I+II | `Q1Paper/PaperI/Certificate/Minors/SpectralMinor.lean` | move | high | Claim 11 的谱 ⇔ 子式 |
| `Q1Paper/PaperI/S03_Certificate/WindowSign.lean` | 3 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.GramFamilyBridge） | I+II | `Q1Paper/PaperI/Certificate/Window/WindowSign.lean` | move | high | D1 桥 |
| `Q1Paper/PaperI/S04_Rationality/BitLen.lean` | 43 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.BitLenAdd…） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/BitLen.lean` | move | high | 位长基础 |
| `Q1Paper/PaperI/S04_Rationality/BitLenAdd.lean` | 8 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.InputLen…） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/BitLenAdd.lean` | move | high | 位长加法 |
| `Q1Paper/PaperI/S04_Rationality/BitLenMatMul.lean` | 32 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.Claim15…） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/BitLenMatMul.lean` | move | high | 位长矩阵乘 |
| `Q1Paper/PaperI/S04_Rationality/Claim15.lean` | 14 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/Claim15.lean` | move | high | Claim 15 第一里程碑 |
| `Q1Paper/PaperI/S04_Rationality/Claim15_Arithmetic.lean` | 27 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.CompressedGram…） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/Claim15Arithmetic.lean` | move | high | Claim 15(iv) 算术骨架 |
| `Q1Paper/PaperI/S04_Rationality/Claim16.lean` | 24 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.Claim16_Gcd…） | I+II | `Q1Paper/PaperI/Algorithms/ZeroFreeRows/Claim16.lean` | move | high | Claim 16 主命题（零自由行） |
| `Q1Paper/PaperI/S04_Rationality/ColsConcat.lean` | 10 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/ColsConcat.lean` | move | high | fromColumns 工具 |
| `Q1Paper/PaperI/S04_Rationality/DenOne.lean` | 20 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/DenOne.lean` | move | high | 分母界 |
| `Q1Paper/PaperI/S04_Rationality/InputLen.lean` | 6 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.Claim15…） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/InputLen.lean` | move | high | 输入位长 |
| `Q1Paper/PaperI/S04_Rationality/MinorCoeff.lean` | 19 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/MinorCoeff.lean` | move | high | 子式系数 |
| `Q1Paper/PaperI/S04_Rationality/RatDescent.lean` | 9 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.BezoutBounded） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/RatDescent.lean` | move | high | Claim 16 所需的下降 |
| `Q1Paper/PaperI/S04_Rationality/RationalBasis.lean` | 20 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S02_Subspace.Claim14_Bases…） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/RationalBasis.lean` | move | high | Claim 13 |
| `Q1Paper/PaperI/S04_Rationality/TauMConst.lean` | 2 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S05_Complexity.TotalCost） | I+II | `Q1Paper/PaperI/Algorithms/Rationality/TauMConst.lean` | move | high | Claim 13 常数 |
| `Q1Paper/PaperI/S05_Complexity/BareissAssemble.lean` | 25 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S05_Complexity.ComplexityCounts） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/BareissAssemble.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/BareissBase.lean` | 20 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.Claim15_Arithmetic…） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/BareissBase.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/BareissTableau.lean` | 21 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S05_Complexity.BareissAssemble） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/BareissTableau.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/ComplexityCounts.lean` | 26 | 4 | 4（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S04_Rationality.Claim15…） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/ComplexityCounts.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/CostBareiss.lean` | 40 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/CostBareiss.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/CostCore.lean` | 85 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S05_Complexity.ComplexityCounts…） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/CostCore.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/DesnanotJacobi.lean` | 19 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S05_Complexity.BareissTableau） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/DesnanotJacobi.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/ExactDiv.lean` | 11 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/ExactDiv.lean` | move | high |  |
| `Q1Paper/PaperI/S05_Complexity/Hadamard.lean` | 7 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/Hadamard.lean` | move | medium | 外部移植的通用不等式，也可能是 Core |
| `Q1Paper/PaperI/S05_Complexity/TotalCost.lean` | 9 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/BitComplexity/TotalCost.lean` | move | high | Claim 19/21 |
| `Q1Paper/PaperI/S06_Algorithms/ChartCount.lean` | 5 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S06_Algorithms.RenegarFaithful…） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/ChartCount.lean` | move | high | chart 计数 2^m' |
| `Q1Paper/PaperI/S06_Algorithms/DecR0Iface.lean` | 3 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/ZeroFreeRows/DecR0Iface.lean` | move | high | r=0 接口 |
| `Q1Paper/PaperI/S06_Algorithms/FinReindex.lean` | 6 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/ZeroFreeRows/FinReindex.lean` | move | high | r=0 末段工具 |
| `Q1Paper/PaperI/S06_Algorithms/FptCore.lean` | 10 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S06_Algorithms.FptSpec） | I+II | `Q1Paper/PaperI/Algorithms/FixedParameter/FptCore.lean` | move | high | Theorem 2 的 Renegar-free 核心 |
| `Q1Paper/PaperI/S06_Algorithms/FptSpec.lean` | 27 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/FixedParameter/FptSpec.lean` | move | high | FPT 规格层 |
| `Q1Paper/PaperI/S06_Algorithms/Prop4.lean` | 9 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S06_Algorithms.DecR0Iface） | I+II | `Q1Paper/PaperI/Algorithms/ZeroFreeRows/Prop4.lean` | move | high | Proposition 4, r=0 |
| `Q1Paper/PaperI/S06_Algorithms/RenegarFaithful.lean` | 10 | 0 | 0 | — | `Q1Paper/PaperI/Algorithms/FixedOrder/RenegarFaithful.lean` | move | high | 忠实 Renegar 成本接口（独立编译） |
| `Q1Paper/PaperI/S06_Algorithms/RenegarParams.lean` | 20 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S06_Algorithms.FptSpec） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/RenegarParams.lean` | move | high |  |
| `Q1Paper/PaperI/S06_Algorithms/Thm1Bite.lean` | 10 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/Thm1Bite.lean` | move | high | bit-cost 形式 |
| `Q1Paper/PaperI/S06_Algorithms/Thm1Cond.lean` | 4 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/FixedOrder/Thm1Cond.lean` | move | high | Theorem 1（条件形式） |
| `Q1Paper/PaperI/S07_ExistsReal/T5Auto.lean` | 2 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Algorithms/ExistsReal/T5Auto.lean` | move | high | 核基自动构造 |
| `Q1Paper/PaperI/S07_ExistsReal/T5Complete.lean` | 9 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S07_ExistsReal.T5DecC） | I+II | `Q1Paper/PaperI/Algorithms/ExistsReal/T5Complete.lean` | move | high |  |
| `Q1Paper/PaperI/S07_ExistsReal/T5DecC.lean` | 16 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S07_ExistsReal.T5Auto） | I+II | `Q1Paper/PaperI/Algorithms/ExistsReal/T5DecC.lean` | move | high |  |
| `Q1Paper/PaperI/S07_ExistsReal/Theorem5.lean` | 31 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S07_ExistsReal.T5Complete） | I+II | `Q1Paper/PaperI/Algorithms/ExistsReal/Theorem5.lean` | move | high | Theorem 5 |
| `Q1Paper/PaperI/S08_ChartEquivalence/ChartComplete.lean` | 12 | 5 | 5（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ChartComplex…） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ChartComplete.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/ChartComplex.lean` | 4 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.DecComplex…） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ChartComplex.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/ComplexCompleteness.lean` | 1 | 1 | 1（Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ComplexCompleteness.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/ComplexCompression.lean` | 1 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ComplexCompleteness） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ComplexCompression.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/ComplexSoundness.lean` | 2 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ComplexCompression） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ComplexSoundness.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/Complexify.lean` | 5 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S03_Certificate.Claim11_MinorsGram…） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/Complexify.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/DecComplex.lean` | 5 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.KernelLift…） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/DecComplex.lean` | move | high | 论文的技术证明层，不属于任何章节 |
| `Q1Paper/PaperI/S08_ChartEquivalence/FromRowsMap.lean` | 1 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ChartComplex） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/FromRowsMap.lean` | move | high |  |
| `Q1Paper/PaperI/S08_ChartEquivalence/KernelLift.lean` | 2 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ComplexSoundness） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/KernelLift.lean` | move | high |  |
| `Q1Paper/PaperI/S08_ChartEquivalence/ReindexAlgebraic.lean` | 2 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ReindexSpectral） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ReindexAlgebraic.lean` | move | high |  |
| `Q1Paper/PaperI/S08_ChartEquivalence/ReindexSpectral.lean` | 1 | 2 | 2（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.Soundness） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/ReindexSpectral.lean` | move | high |  |
| `Q1Paper/PaperI/S08_ChartEquivalence/Soundness.lean` | 2 | 3 | 3（Q1Paper.PaperI.S00_Interface.MainTheorems, Q1Paper.PaperI.S08_ChartEquivalence.ComplexSoundness…） | I+II | `Q1Paper/PaperI/Bridges/ChartEquivalence/Soundness.lean` | move | high |  |
| `Q1Paper/PaperII/Appendix.lean` | 3 | 2 | 2（Q1Paper.PaperII.Audit, Q1Paper.PaperII.ClaimsCheck） | — | `Q1Paper/PaperII/Appendix/Main.lean` | move+rename | high | 附录实例 |
| `Q1Paper/PaperII/Audit.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperII/Audit.lean` | keep | high |  |
| `Q1Paper/PaperII/Claims.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperII/Claims.lean` | keep | high |  |
| `Q1Paper/PaperII/ClaimsCheck.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperII/ClaimsCheck.lean` | keep | high |  |
| `Q1Paper/PaperII/Complexity.lean` | 14 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.ClaimsCheck…） | — | `Q1Paper/PaperII/Algorithms/OPT/BinarySearch.lean` | move+rename | high | O(log(l+2)) 计数 |
| `Q1Paper/PaperII/Converse.lean` | 4 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/Reduction/Sandwich/Converse.lean` | move | high |  |
| `Q1Paper/PaperII/FindLift.lean` | 3 | 2 | 2（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems） | II | `Q1Paper/PaperII/Algorithms/FIND/Lift.lean` | move+rename | high |  |
| `Q1Paper/PaperII/GraphExtension.lean` | 11 | 5 | 5（Q1Paper.PaperII.Audit, Q1Paper.PaperII.GraphExtract…） | II | `Q1Paper/PaperII/Tightness/GraphConstruction/Main.lean` | move+rename | high |  |
| `Q1Paper/PaperII/GraphExtract.lean` | 8 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/Tightness/GraphExtraction/Main.lean` | move+rename | high |  |
| `Q1Paper/PaperII/Interface.lean` | 10 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/Bridges/PaperI/Encoding.lean` | split | medium | 拆两半：Encoding ← Paper I 编码/Φ；Paper II 自己的 W、t 留 Reduction/Definitions.lean |
| `Q1Paper/PaperII/LowerBound.lean` | 5 | 4 | 4（Q1Paper.PaperII.Audit, Q1Paper.PaperII.GraphExtension…） | II | `Q1Paper/PaperII/SpectralLowerBound/Main.lean` | move+rename | high | Prop 3 的数值半 |
| `Q1Paper/PaperII/MainTheorems.lean` | 0 | 10 | 10（Q1Paper.PaperII.Appendix, Q1Paper.PaperII.ClaimsCheck…） | II | `Q1Paper/PaperII/MainTheorems.lean` | keep | high | 保持在根；改 import 列表 |
| `Q1Paper/PaperII/MinOrder.lean` | 11 | 4 | 4（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/MinimumOrder/Characterization/Complex.lean` | move+rename | high |  |
| `Q1Paper/PaperII/Monotone.lean` | 4 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/MinimumOrder/Monotonicity/Complex.lean` | move+rename | medium | 论文的实数版 Monotonicity/Real.lean 目前不存在，现有 Monotone 是复数自由块 |
| `Q1Paper/PaperII/Read/All.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperII/Read/All.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S01_Standing.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S01_Standing.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S02_Sandwich.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S02_Sandwich.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S03_MinOrder.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S03_MinOrder.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S04_LowerBound.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S04_LowerBound.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S05_Tightness.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S05_Tightness.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S06_RealDesigns.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S06_RealDesigns.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/Read/S07_Algorithms.lean` | 0 | 1 | 1（Q1Paper.PaperII.Read.All） | — | `Q1Paper/PaperII/Read/S07_Algorithms.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperII/RealGraph.lean` | 61 | 2 | 2（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems） | II | `Q1Paper/PaperII/RealDesigns/Graph.lean` | move+rename | high |  |
| `Q1Paper/PaperII/Realification.lean` | 24 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/RealDesigns/Realification.lean` | move | high | 直接 import Paper I 的 DecComplex → 走 API |
| `Q1Paper/PaperII/Sandwich.lean` | 12 | 5 | 5（Q1Paper.PaperII.Audit, Q1Paper.PaperII.Converse…） | II | `Q1Paper/PaperII/Reduction/Sandwich/Forward.lean` | move+rename | high |  |
| `Q1Paper/PaperII/Saturate.lean` | 4 | 4 | 4（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/MinimumOrder/Saturation/Complex.lean` | move+rename | high |  |
| `Q1Paper/PaperII/Tightness.lean` | 10 | 3 | 3（Q1Paper.PaperII.Audit, Q1Paper.PaperII.MainTheorems…） | II | `Q1Paper/PaperII/Tightness/Characterization.lean` | move+rename | high |  |
| `Q1Paper/PaperV/AlgebraicDependence.lean` | 1 | 1 | 1（Q1Paper.PaperV.Dependence） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/AlgebraicDependence.lean` | move | high |  |
| `Q1Paper/PaperV/Audit.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperV/Audit.lean` | keep | high |  |
| `Q1Paper/PaperV/AwayChart.lean` | 14 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/AwayChart.lean` | move | high |  |
| `Q1Paper/PaperV/AwayEval.lean` | 5 | 1 | 1（Q1Paper.PaperV.AwayChart） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/AwayEval.lean` | move | high |  |
| `Q1Paper/PaperV/ChartCover.lean` | 11 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartCover.lean` | move | high |  |
| `Q1Paper/PaperV/ChartElimination.lean` | 5 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/ChartElimination.lean` | move | high |  |
| `Q1Paper/PaperV/ChartEmbed.lean` | 3 | 2 | 2（Q1Paper.PaperV.AwayChart, Q1Paper.PaperV.ChartPoint） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartEmbed.lean` | move | high |  |
| `Q1Paper/PaperV/ChartFlatten.lean` | 4 | 1 | 1（Q1Paper.PaperV.ChartElimination） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartFlatten.lean` | move | high |  |
| `Q1Paper/PaperV/ChartIndex.lean` | 4 | 3 | 3（Q1Paper.PaperV.AwayChart, Q1Paper.PaperV.ChartMap…） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartIndex.lean` | move | high |  |
| `Q1Paper/PaperV/ChartMap.lean` | 7 | 4 | 4（Q1Paper.PaperV.AwayChart, Q1Paper.PaperV.ChartElimination…） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartMap.lean` | move | high |  |
| `Q1Paper/PaperV/ChartParam.lean` | 11 | 2 | 2（Q1Paper.PaperV.ChartMap, Q1Paper.PaperV.ChartRational） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartParam.lean` | move | high |  |
| `Q1Paper/PaperV/ChartPoint.lean` | 11 | 1 | 1（Q1Paper.PaperV.ChartCover） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartPoint.lean` | move | high |  |
| `Q1Paper/PaperV/ChartRational.lean` | 10 | 3 | 3（Q1Paper.PaperV.AwayChart, Q1Paper.PaperV.ChartEmbed…） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartRational.lean` | move | high |  |
| `Q1Paper/PaperV/ChartScale.lean` | 6 | 1 | 1（Q1Paper.PaperV.ChartCover） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ChartScale.lean` | move | high |  |
| `Q1Paper/PaperV/Claims.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperV/Claims.lean` | keep | high | 每个条目要标模型（Expanded / PrescribedRows） |
| `Q1Paper/PaperV/ClaimsCheck.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperV/ClaimsCheck.lean` | keep | high |  |
| `Q1Paper/PaperV/CoeffTest.lean` | 4 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/CoeffTest.lean` | move | high | Prop 15 |
| `Q1Paper/PaperV/ColumnDrop.lean` | 3 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/ColumnDrop.lean` | move | high | Prop 16 |
| `Q1Paper/PaperV/Criterion.lean` | 2 | 2 | 2（Q1Paper.PaperV.CriterionNecessity, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Criterion.lean` | move | high | Theorem 4 充分性 |
| `Q1Paper/PaperV/CriterionNecessity.lean` | 2 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/CriterionNecessity.lean` | move | high | Theorem 4 必要性 |
| `Q1Paper/PaperV/CriticalSet.lean` | 2 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/CriticalSet.lean` | move | high | Theorem 13 的有限临界集 |
| `Q1Paper/PaperV/Dependence.lean` | 3 | 2 | 2（Q1Paper.PaperV.ChartElimination, Q1Paper.PaperV.ChartIndex） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/Dependence.lean` | move | high |  |
| `Q1Paper/PaperV/DiagonalComponents.lean` | 28 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/DiagonalComponents.lean` | move | high | 证书 805 |
| `Q1Paper/PaperV/EliminationProduct.lean` | 2 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/EliminationProduct.lean` | move | high |  |
| `Q1Paper/PaperV/Enumeration.lean` | 2 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/Enumeration.lean` | move | high | Theorem 22 |
| `Q1Paper/PaperV/FamilyGcd.lean` | 3 | 2 | 2（Q1Paper.PaperV.Criterion, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Algebra/Polynomial/FamilyGcd.lean` | move | high |  |
| `Q1Paper/PaperV/Fibre.lean` | 6 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Fibre/Fibre.lean` | move | high | Theorem 2 |
| `Q1Paper/PaperV/FibreDim.lean` | 5 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Fibre/Dimension.lean` | move+rename | high | Theorem 2 维数步 |
| `Q1Paper/PaperV/FixedRow.lean` | 4 | 0 | 0 | — | `Q1Paper/PaperV/Models/PrescribedRows/FixedRow.lean` | move | high | Theorem 13′ 的固定行层；目前只有 A0^ker 退化分支 |
| `Q1Paper/PaperV/Gauss.lean` | 4 | 2 | 2（Q1Paper.PaperV.CriterionNecessity, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Gauss.lean` | move | high | necessity 的 Gauss 步 |
| `Q1Paper/PaperV/GcdRoot.lean` | 5 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Algebra/Polynomial/GcdRoot.lean` | move | high | Paper V 本地代数 |
| `Q1Paper/PaperV/ImageCoordRing.lean` | 4 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Elimination/ImageCoordRing.lean` | move | high |  |
| `Q1Paper/PaperV/IncidenceFiberDim.lean` | 3 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/IncidenceFiberDim.lean` | move | high |  |
| `Q1Paper/PaperV/Invariant.lean` | 3 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/Invariant.lean` | move | high | Theorem 17 |
| `Q1Paper/PaperV/KerRank.lean` | 2 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/KerRank.lean` | move | high | Prop 17 |
| `Q1Paper/PaperV/LeadingCoeff.lean` | 4 | 2 | 2（Q1Paper.PaperV.CriticalSet, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/LeadingCoeff.lean` | move | high |  |
| `Q1Paper/PaperV/MainTheorems.lean` | 0 | 4 | 4（Q1Paper.PaperV.Audit, Q1Paper.PaperV.ClaimsCheck…） | V | `Q1Paper/PaperV/MainTheorems.lean` | keep | high | 只导入正式证明链 |
| `Q1Paper/PaperV/MinorEval.lean` | 1 | 2 | 2（Q1Paper.PaperV.Criterion, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/MinorEval.lean` | move | high |  |
| `Q1Paper/PaperV/MvDetDegree.lean` | 1 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/MvDetDegree.lean` | move | high |  |
| `Q1Paper/PaperV/Necessity.lean` | 2 | 2 | 2（Q1Paper.PaperV.Gauss, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Necessity.lean` | move | high | Corollary 10 的特化步 |
| `Q1Paper/PaperV/ParamField.lean` | 3 | 2 | 2（Q1Paper.PaperV.AwayEval, Q1Paper.PaperV.Dependence） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/ParamField.lean` | move | high |  |
| `Q1Paper/PaperV/PivotUnit.lean` | 2 | 1 | 1（Q1Paper.PaperV.AwayChart） | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Charts/PivotUnit.lean` | move | high |  |
| `Q1Paper/PaperV/Probability.lean` | 9 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/Probability.lean` | move | high | Theorem 8 计数 |
| `Q1Paper/PaperV/QuotientRank.lean` | 12 | 0 | 0 | — | `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/QuotientRank.lean` | move | high | 证书 806 |
| `Q1Paper/PaperV/RankMinor.lean` | 2 | 4 | 4（Q1Paper.PaperV.Criterion, Q1Paper.PaperV.MainTheorems…） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/RankMinor.lean` | move | high |  |
| `Q1Paper/PaperV/Read/All.lean` | 0 | 0 | 0 | — | `Q1Paper/PaperV/Read/All.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperV/Read/S01_Fibre.lean` | 0 | 1 | 1（Q1Paper.PaperV.Read.All） | — | `Q1Paper/PaperV/Read/S01_Fibre.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperV/Read/S02_Criterion.lean` | 0 | 1 | 1（Q1Paper.PaperV.Read.All） | — | `Q1Paper/PaperV/Read/S02_Criterion.lean` | keep | high | 阅读顺序入口；Phase 8 只改 #check 引用的模块名 |
| `Q1Paper/PaperV/ResultantBound.lean` | 7 | 2 | 2（Q1Paper.PaperV.MainTheorems, Q1Paper.PaperV.ResultantSoundness） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/ResultantBound.lean` | move | high |  |
| `Q1Paper/PaperV/ResultantSoundness.lean` | 1 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/ResultantSoundness.lean` | move | high | 单侧检验的可靠性 |
| `Q1Paper/PaperV/RhoCounterexample.lean` | 46 | 0 | 0 | — | `Q1Paper/PaperV/Research/Counterexamples/Rho.lean` | move+rename | high | 不是正式定理，不能删 |
| `Q1Paper/PaperV/RootBound.lean` | 2 | 2 | 2（Q1Paper.PaperV.CriticalSet, Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Algorithms/RootBound.lean` | move | medium | Theorem 8 的计数步 |
| `Q1Paper/PaperV/Specialization.lean` | 1 | 0 | 0 | — | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Specialization.lean` | move | high | 通用特化步 |
| `Q1Paper/PaperV/Specialize.lean` | 3 | 2 | 2（Q1Paper.PaperV.MainTheorems, Q1Paper.PaperV.Necessity） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/Criterion/Specialize.lean` | move | high | Lemma 5 |
| `Q1Paper/PaperV/SpectralRank.lean` | 3 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/SpectralRank.lean` | move | medium | thin-stratum 的谱形式 |
| `Q1Paper/PaperV/ThinCounterexample.lean` | 10 | 0 | 0 | — | `Q1Paper/PaperV/Research/Counterexamples/Thin.lean` | move+rename | high | 同上 |
| `Q1Paper/PaperV/UniformBadness.lean` | 2 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/UniformBadness.lean` | move | high |  |
| `Q1Paper/PaperV/UnionZeros.lean` | 3 | 2 | 2（Q1Paper.PaperV.MainTheorems, Q1Paper.PaperV.ResultantSoundness） | V | `Q1Paper/PaperV/Models/ExpandedAllRowsFree/BadSet/UnionZeros.lean` | move | high | Theorem 13 最后一步 |
| `Q1Paper/PaperV/UnitIdeal.lean` | 3 | 1 | 1（Q1Paper.PaperV.MainTheorems） | V | `Q1Paper/PaperV/Algebra/Polynomial/UnitIdeal.lean` | move | high | Bezout 步 |
| `Q1Paper/RankAdditivity.lean` | 2 | 3 | 3（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/Core/LinearAlgebra/RankAdditivity.lean` | move | high |  |
| `Q1Paper/RankConsistency.lean` | 3 | 3 | 3（Q1Paper, Q1Paper.GramRankAugmented…） | I+II | `Q1Paper/PaperI/Reduction/Subspace/RankConsistency.lean` | move | high | Claim 8 / Lemma C |
| `Q1Paper/RankIdentity.lean` | 4 | 3 | 3（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/Core/LinearAlgebra/RankIdentity.lean` | move | high |  |
| `Q1Paper/RankIdentityMatrix.lean` | 4 | 3 | 3（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/Core/LinearAlgebra/RankIdentityMatrix.lean` | move | high |  |
| `Q1Paper/RowEqualityStep.lean` | 4 | 2 | 2（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Reduction/Subspace/RowEqualityStep.lean` | move | high | row H_A = row H |
| `Q1Paper/RowSpaceAlgebraic.lean` | 5 | 12 | 12（Q1Paper, Q1Paper.MonotoneBlocks…） | I+II | `Q1Paper/Core/RowSpaces/RowSpaceAlgebraic.lean` | move | high | fan-in 11，最公共 |
| `Q1Paper/SpectralCertificate.lean` | 2 | 2 | 2（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems） | I+II | `Q1Paper/PaperI/Certificate/Bezout/SpectralCertificate.lean` | move | medium | Lemma D 的 Bezout 恒等式 |
| `Q1Paper/SubspaceProjection.lean` | 8 | 5 | 5（Q1Paper, Q1Paper.BoundLower…） | I+II | `Q1Paper/Core/Subspaces/SubspaceProjection.lean` | move | high |  |
| `Q1Paper/SubspaceQuotient.lean` | 6 | 10 | 10（Q1Paper, Q1Paper.Monotone…） | I+II | `Q1Paper/Core/Subspaces/SubspaceQuotient.lean` | move | high | OPT/FIND 的 FPT 性依赖它 |
| `Q1Paper/Window.lean` | 15 | 5 | 5（Q1Paper, Q1Paper.PaperI.S00_Interface.MainTheorems…） | I+II | `Q1Paper/PaperI/Certificate/Window/Window.lean` | move | high | Claim 10 |
