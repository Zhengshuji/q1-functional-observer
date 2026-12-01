# 形式化范围：每条结论属于哪一档

依据是仓库里的状态标记：`Q1Paper/PaperI/CLAIMS.md`、`Q1Paper/PaperII/CLAIMS.md`、
`Q1Paper/PaperV/Claims.lean`、`docs/paper_i/PROOF_MAP.md`、`docs/paper_ii/PROOF_MAP.md`、
`docs/paper_v/GUIDE.md`。**没有把握的条目不猜**，写"见 Claims 表"。

## 六档的定义

| 档 | 判据 |
|---|---|
| **Formal** | 该条目的陈述在 Lean 中形式化并通过内核检查，且出现在 `Audit.lean` 里；没有超出论文的假设（`[Lean]`）。表述可能是字面、推广或抽象形式，见"依据"列 |
| **Partial** | 数学核心（若干组件）已形式化，但条目的完整陈述——构造、参数、或到算法的精化——没有（`[Lean]` 的片段 + 论文侧剩余） |
| **Conditional** | 形式化结果相对于一个显式声明的外部后端／代价模型（`[Lean-conditional]`） |
| **Paper-only** | 只有论文证明，Lean 中没有对应声明（`[Paper]`／`[Paper proof]`），或只有与该条目相邻的步骤 |
| **Research** | Lean 能编译、是真实数学，但不在论文的定理链与审计中（`Q1Paper/PaperV/Research/`） |
| **Computational** | 证据来自 `verification/` 的精确算术程序：实例级，不是证明 |

## Paper I

| 条目 | 档 | 依据 |
|---|---|---|
| Claim 1 秩恒等式 $\operatorname{rank}[P;M]=\operatorname{rank}P+\operatorname{rank}(MN_P)$ | Formal（推广形式） | `CLAIMS.md` `[Lean]`，formulation=generalization |
| Claim 2 压缩等价 | Formal（推广形式） | `CLAIMS.md` `[Lean]`，formulation=generalization |
| Claim 3–6 可达行对、sandwich 正/逆、W-条件、结构界 | Formal（抽象表述） | `CLAIMS.md` `[Lean]`，formulation=abstract |
| Claim 7 单调性 $\mathrm{DEC}(q)\Rightarrow\mathrm{DEC}(q+1)$ | Formal（推广形式） | `CLAIMS.md` `[Lean]` |
| Claim 8 秩一致判据（秩形式与析取形式） | Formal | `CLAIMS.md` `[Lean]` |
| Claim 9–12 Bézout 族、窗口矩阵、Gram 证书、全列秩 pencil | Formal（9 字面、10 推广、11–12 抽象） | `CLAIMS.md` `[Lean]` |
| Claim 13、14 有理基与 chart 数据（含 $\tau_M$ 界） | Formal（抽象表述） | `CLAIMS.md` 两条各自 `[Lean]`、literal、complete |
| Claim 15 铅笔子式系数与 Gram 条目的位长 | Formal（**只**覆盖这两条引理） | `CLAIMS.md` 拆成 (coefficients) 与 (Gram entries) 两行；从输入到 ETR 系统的完整规模核算不在其中，见附录 A（论文层面） |
| Claim 16 零自由行 | Formal | `CLAIMS.md` `[Lean]` |
| Proposition 4（$r=0$ 归约为 $(R0)$，即两条件 $\leftrightarrow$ 该系统） | Formal（语义等价） | `prop4_r0_iff_spectral`，literal、complete；**不含**该系统的多项式位复杂度，那部分论文层面、且由 `decide_r0.py` 作实例证据 |
| Theorem 1（固定阶上界）、Theorem 2（FPT 上界） | Conditional | `CLAIMS.md` `[Lean-conditional]`，相对实代数后端；更忠实的 `RenegarFaithful` 接口尚未进 `MainTheorems`/`Audit` |
| Theorem 5 的语义编码（`DECℂ` $\leftrightarrow$ 存在编码见证，自动构造核基） | Formal | `DECℂ_iff_exists_encodes_auto`，`[Lean]` |
| Theorem 5 的编码规模与多项式时间构造 | Paper-only | 与上一条分开：`CLAIMS.md` 无对应声明 |
| Claim 19／21 位代价记账 | Partial | `[Lean]`，但 bridge 列为 `model only`：代价模型的算术已证，到实际运行的精细化未做 |
| 两个 Corollary（算术代价、位模型时间） | Paper-only | `CLAIMS.md` 中标 `[Paper]`，无对应声明 |
| 压缩层 chart 等价 `PhiPoint` $\leftrightarrow$ `complexDEC` | Formal（完备方向带 $\omega\ge1$） | `ComplexSoundness.decComplex_of_phiPoint`、`ComplexCompleteness.phiPoint_of_complexDEC`。**边界**：`PhiPoint` 把 $B$（$\omega\times k$）与 $X_L$（$\omega\times q$）也作为见证字段，因此这条等价**不**证明论文声称的 $O(q^2)$ 变量压缩；$B$ 的自由变量消去与 $\mathcal M b=c$ 接入 Claim 8 尚未形式化，是算法端到端验证的首要缺口 |
| 算法 1／2 的正确性（$r>0$ 的 chart 系统 $\leftrightarrow$ 原可行性） | Paper-only | 仓库根 `README.md` "What it does not establish" (i) |
| Renegar 后端本身的正确性 | Paper-only | `docs/paper_i/ALGORITHM_CORRECTNESS.md` 命题 D：只有代价字段，没有正确性字段 |
| $\omega=0$ 分支、Claim 11 子集索引族的求和聚合 | Paper-only | 仓库根 `README.md`、`docs/paper_i/GUIDE.md` 明确记为未覆盖／只论证未编译 |
| $r=0$ 分支的精确判定程序（两向证书） | Computational | `verification/algorithms/paper_i/decide_r0.py` |

## Paper II

| 条目 | 档 | 依据 |
|---|---|---|
| 复用 I 的 Claim 3–6（可达行对、sandwich、W-条件、结构界） | Formal（在 Paper I 树中） | `CLAIMS.md` 标 `reused`；`docs/paper_ii/PROOF_MAP.md` §II |
| Claim 4 sandwich 正/逆，复设计与实设计两套 | Formal | `CLAIMS.md` grade=literal |
| Claim 5 单调与饱和（复、实） | Formal | `CLAIMS.md` literal |
| Proposition 1：$q_{\min}=r_0+t_{\min}$、$t_{\min}\le2\ell$、最小值可达 | Formal | `CLAIMS.md` literal |
| Proposition 2 谱下界 $a+1\le s_0+t$ | Formal | `CLAIMS.md` literal |
| Proposition 3 紧性（含实设计的图与桥） | Formal | `CLAIMS.md` literal |
| Theorem 4 的序半与调用次数算术 | Formal | `CLAIMS.md` literal |
| Corollary 5（`OPT(Q)`） | Partial | `BinarySearch.lean` 形式化二分及 $\log_2 N+1$ 次折半界；`Oracle.lean` 对给定 `DecisionOracle` 形式化通用阈值与 $+\infty$ 分支。仍缺该通用契约到论文 `tMin/tMinC` 规格的完整桥接、可执行 DEC oracle（`decOrderPred` 为 `noncomputable`）及端到端位成本 |
| `FIND` 的提升引理（广义逆、chart 行提升、公共分母） | Partial | `CLAIMS.md` grade=ingredient |
| 精确采样及其位复杂度分析 | Paper-only | `CLAIMS.md` "Not formalised"：引用文献，未形式化 |
| 搜索算法本身（`thm:interface` 的构造部分） | Paper-only | 同上 |
| 附录实例 $q_{\min}=4$ | Computational（Lean 只复核 $\lambda=0$ 切片） | `docs/paper_ii/PROOF_MAP.md`、`verification/tests/paper_ii/published_example.py` |
| chart 参数化 $\Psi_{t,\omega}$ | Paper-only | `Q1Paper/PaperII/README.md`：论文本身按引用处理 |

## Paper V

| 条目 | 档 | 依据 |
|---|---|---|
| Theorem 2 纤维（陪集、维数 $q\cdot a$、非空判据） | Formal | `Claims.lean` §II 标 complete |
| Lemma 5 与 Corollary 10（特化） | Formal | `Claims.lean` §III |
| Theorem 4 判据（矩阵形式：充分 + 必要） | Formal | `Claims.lean` §III；必要方向的单条声明是 `rank_lt_of_gcd_pos` |
| Theorem 6 内蕴形式 | Paper-only | `MainTheorems.lean` 与 `Claims.lean` 均记为 paper only |
| Proposition 11／16／17 | Formal | `Claims.lean` §IV 标 complete |
| Theorem 13 的 covering step（有限多个真零集之并是真子集） | Formal（作为一步） | `Claims.lean` §IV：`UnionZeros.lean` |
| Theorem 13 本身（固定谱因子） | Paper-only | `Claims.lean` §IV 与 `docs/paper_v/GUIDE.md`：incidence 维数论证 |
| Corollary 12／Theorem 14（坏集闭性） | Paper-only（逐层；整体命题为假） | `Claims.lean`、`docs/paper_v/GUIDE.md` |
| Theorem 15（不可行性的等价刻画） | Paper-only | `Claims.lean` §IV |
| Theorem 7（有理见证与高度） | Paper-only | `Claims.lean` §V |
| Theorem 8／19 的计数核与 resultant 核 | Partial | `Claims.lean` §V：核是 Lean，$D_c$ 的实例化、$c$-次数界、高度与单边性在论文 |
| Theorem 22 的逻辑骨架 | Partial | `Claims.lean` §V：有限列表的构造在论文 |
| §V 的三个例子 | Computational | `verification/tests/paper_v/fibre_examples.py`、`verification/checkers/paper_v/fibre.py` |
| 固定行模型（`FixedRow.lean`、`FixedRowFibre.lean`、`FixedRowFibreDim.lean`、`FixedRowA0ker.lean`） | Partial | 定理 28 的固定行纤维、陪集与维数已形式化；定理 29 的 $A_0^{\ker}$ 非平凡核、映射非单射及线性映射秩亏（$\operatorname{finrank}(\operatorname{range})<d'$）形式已完成。仍缺到论文堆叠块矩阵的显式 $\operatorname{rank}$ 桥接、$\mathcal B_0/A_0^{\ker}$ 闭性、incidence 维数界与固定谱因子结论。 |

| `Q1Paper/PaperV/Research/` 的 26 个模块（含 Theorem 13 的 chart/消元/incidence 研究） | Research | `Q1Paper/PaperV/Claims.lean`、`docs/paper_v/GUIDE.md`：不在正式链、不在审计 |
| Theorem 8／19 的概率与 resultant 细节（各项常数与界） | 见 Claims 表 | `Claims.lean` §V 的分项说明；不在此处复述 |

## 读这张表时的两点提醒

1. **档不等于"重要性"**。Paper-only 的 Theorem 13 是 Paper V 的结构核心；它落在 Paper-only
   是因为 incidence 维数论证没有被形式化，而不是因为它次要。
2. **"93／195／443" 不是条目数**。它们是三份 `Audit.lean` 审计的**声明数**，一个条目通常由多条
   声明承载；见 `LEAN_ARCHITECTURE.md` 的分工表。
