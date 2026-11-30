# 研究地图：三篇论文各解决什么

面向不了解本项目的同行：这里只讲问题、贡献、彼此的数学关系与尚未解决的问题。符号的统一定义见 `MATHEMATICAL_NOTATION.md`，每条结论的形式化状态见 `FORMALIZATION_SCOPE.md`。

## 共同对象

给定线性系统 $(A,C)$（$A\in\mathbb R^{n\times n}$，$C\in\mathbb R^{p\times n}$）和一个**规定的行块** $L_0\in\mathbb R^{r_0\times n}$。函数观测器是一个行块 $\mathcal L=[L_0;R]$：它不重构整个状态，只要求 $\mathcal L$ 的行连同 $C$、$CA$ 在可达动态上复现 $L_0$ 的行为。等价地要求两条秩条件：

- $(5a)$ $\operatorname{rank}[LA;\,\mathcal L;\,CA;\,C]=\operatorname{rank}[\mathcal L;\,CA;\,C]$；
- $(5b)$ 对每个 $\lambda$，$\operatorname{rank}[\lambda\mathcal L-LA;\,CA;\,C]=\operatorname{rank}[\mathcal L;\,CA;\,C]$。

$q=r_0+r$ 是 $\mathcal L$ 的行数（阶）。$(5b)$ 是全部困难所在：它是"对每个 $\lambda$"的量化，且论文把它量化在**复数**上。三篇论文都围绕这一对条件，但问的问题不同。

## Paper I — 判定复杂度

**问题**：给定 $(A,C,L_0)$ 与阶 $q$，是否存在 $R$（即是否存在阶为 $q$ 的观测器）？论文研究的是这个判定问题的复杂度，而不是某个具体观测器的构造。

**主要贡献**

1. **压缩到不可见子空间**：把一切推到 $K_0=\ker[C;CA]$ 上。取基 $N$，令 $H=\mathcal L N$、$H_A=LA\,N$，则 $(5a)$、$(5b)$ 与其压缩形式等价（Claim 1–2）；自由的 $R$ 由此换成一个小的矩阵对 $(H,H_A)$。
2. **把"存在 $R$"换成"存在子空间 $W$"**：可达的 $W$ 恰是 $\operatorname{row}(L_0M)\subseteq W\subseteq\operatorname{row}M$ 的那些，自由度 $\kappa_{\text{obs}}=r\,d_0$；$(5a)$、$(5b)$ 只依赖 $W$，不依赖产生它的 $R$（Claim 3–5）。可行 $W$ 满足 $\omega+1\le\dim W\le 2\omega$（Claim 6），且问题对 $q$ 单调（Claim 7）。
3. **把 $(5b)$ 有限化**：极大子式无公共根 $\iff$ 窗口矩阵 $Z$ 的行空间含 $e_0$ $\iff$ Gram 系统 $Z^{\mathsf T}Zx=e_0$ 可解（Claim 8–12，Bézout 与 Cauchy–Binet）。中间矩阵 $B$ 因此被消去，而不是当作自由变量。
4. **有理性与规模**：有理基（Claim 13）、chart 数据（Claim 14）、每个极大子式系数与 Gram 项的位长界（Claim 15）、零自由行情形（Claim 16）。目的是让一个实代数可行性问题用精确有理算术、以事先知道的代价判定，全程不需要数值容差。
5. **复杂度上界**：固定阶 $q$ 时的时间上界 $L^{O(q^2)}$（Theorem 1），以及以 $\ell=\operatorname{rank}(AN)$ 为参数的 FPT 上界（Theorem 2）。$r=0$ 分支退化为有限有理线性系统 $(R0)$（Proposition 4）；精确算术层的位代价另有记账（Claim 19 / 21）。
6. **判定论地位**：判定问题与"存在 $\exists\mathbb R$ 编码见证"等价，且不再带抽象假设（Theorem 5），即该问题属于 $\exists\mathbb R$。

**边界**：Theorem 1 与 Theorem 2 相对于一个显式声明的实代数后端（cost model）成立；后端本身（Renegar 型过程）是引用而非形式化；仓库里没有可执行求解器；chart 系统与原可行性问题的等价（算法 1/2 的正确性）只在论文中论证。

## Paper II — 最小阶

**问题**：如果可行，最小的阶是多少，以及如何构造一个达到它的 $R$？这把 Paper I 的"给定 $q$ 是否可行"变成对 $q$ 的优化问题。

**主要贡献**

1. **把阶翻译成商维数**：$t=\dim(W/W_0)$，可行性由 $W$ 上的谓词 `IsFeasible` 判定；最小阶 $q_{\min}=r_0+t_{\min}$，其中 $t_{\min}$ 是可行 $W$ 的商维数的最小值，不可行时取 $+\infty$（Proposition 1）。并且 $t_{\min}\le 2\ell$，$\ell=\operatorname{rank}(AN)$；最小值本身可达。
2. **谱下界**：$a+1\le s_0+t$，即 $a-s_0+1\le t_{\min}$，其中 $a=\operatorname{rank}[U_0;V_0]$、$s_0=\dim W_0$（Proposition 2）。
3. **紧性**：$\dim W=\dim\pi_1W+1$ 时必有 $t=a-s_0+1$，而这样的 $W$ 恰是图扩张 $W(G,b)$——$\pi_\lambda W(G,b)=(\lambda I-G)U+\operatorname{span}\{b\}$（Proposition 3）。
4. **接口定理**：判定谓词单调，故最小阶是阈值；在 $[0,2\ell]$ 上二分只需 $O(\log(\ell+2))$ 次判定调用（Theorem 4），`OPT` 由此返回 $t_{\min}$（Corollary 5）。
5. **实设计**：观测器行取实、秩在 $\mathbb C$ 上算的规格 $\mathrm{DEC}_{\mathbb C}$ 有平行的一整套结论（$t_{\min}^{\mathbb R}$、实压缩、实图 $W(G,b)$）。
6. **构造侧**：`FIND` 的提升引理——广义逆、chart 行的精确提升、公共分母恒等式。

**边界**：精确采样及其位复杂度是引用，不是本文结果；`OPT` 只证了可行分支（没有 $+\infty$ 分支，也没有可执行的判定过程）；附录实例 $q_{\min}=4$ 的完整证书在 Python 层，Lean 只复核 $\lambda=0$ 切片。

## Paper V — 自由行纤维

**问题**：固定压缩行空间 $U=\operatorname{row}H$（$d'=\operatorname{rank}H$），让自由行（即 $H_A$）变动。$H_A$ 的可行取值构成**纤维**；问的是：什么时候纤维中**每一点**都违反谱条件 $(5b)$？

**主要贡献**

1. **纤维是仿射空间**（Theorem 2）：纤维或为空，或是 $T\sqcap U$ 的陪集，维数 $q\cdot a$（$a=\dim(U\cap T)$）；非空当且仅当 $UZ''\subseteq U+T$，此时它同构于 $\prod_i(U\cap T)$。
2. **纤维上的谱条件是一个次数条件**（Theorem 4）：纤维中某点满足 $(5b)$，当且仅当 $\lambda H-HZ''-G'$ 的 $d'$-子式在纤维函数域上的 gcd 次数为 $0$。唯一非平凡的一步是 Lemma 5：首项系数为非零常数的因子在特化后不掉次，因此正次数的公共因子会在每一点产生公共根。
3. **整条纤维失败 = 固定谱因子**（Theorem 13，$q>d'$）：公共因子不依赖纤维参数。由此坏集在每个常 $a$ 的层上闭（Corollary 12、Theorem 14），可行集在该层上相对开，不可行性等价于相容层被坏集包含（Theorem 15）。
4. **算法**：在相容性自动成立的区域上给出单边随机判定（Theorem 19），以及 $t=1$ 时的枚举（Theorem 22）。
5. **模型说明**：论文区分 all-free（全部 $q$ 行变动，纤维维数 $q\cdot a$）与 prescribed-row（只变动 $R$，维数 $r\cdot a$）两个模型，并给出反例说明两者不能朴素互换；固定行模型的修正结果是**定理 28、29**（2026-11-30 之前的文档称 Theorem 2′/13′），后者需要 $\dim\mathcal B_0<r$ 之类的附加条件。

**边界**：Theorem 13 的 incidence 维数论证、Thm 14 的整体闭性（整体命题为假，Example 27）、Theorem 15 与 Theorem 7 都只在论文中；定理 28、29 同样只在论文中（Lean 侧只有定义与一个退化分支）；thin stratum（相容性是真实约束的区域）是论文列出的公开问题。

## 三篇的数学关系

```text
Paper I ──压缩语言 (H,H_A)、W、sandwich、ω、DEC/DECℂ──▶ Paper II
   │
   └──谱条件 (5b)、极大子式 gcd、U/T/ω──▶ Paper V
```

- **I → II**：II 的判定谓词就是 I 的 `DECℂ`／`DEC`；II 直接复用 I 的 Claim 2–7（压缩、可达行对、sandwich 两个方向、W-条件、结构界、单调性），把"是否存在"变成"最小的可行阶"，再用单调性做阈值搜索。II 新增的是 $t$、$t_{\min}$、谱下界、紧性与接口定理。
- **I → V**：V 取 I 的压缩行空间 $U=\operatorname{row}H$ 固定，把 I 的"存在一个可行的 $W$／$H_A$"改成"纤维中每个 $H_A$ 都失败"。它复用 $(5b)$ 以及"极大子式 gcd 为常数"这条等价，但不需要 I 的 chart 与复杂度机器。
- **II 与 V**：没有直接依赖。II 对可行 $W$ 取最小（优化），V 对固定 $U$ 取全称（纤维上的普遍性质）。
- **反向都不成立**：I 不引用 II/V；V 不给出判定算法；$t_{\min}$ 不是 I 的推论——它需要单调性（I 的 Claim 7）加上紧性（II 的 Proposition 3）才能算出具体值。

**系列原则**（三篇论文的写作约定）：后一篇可以引用前一篇的结论，前一篇的定理不得依赖后一篇的假设或证明；每篇都有完整的问题、论证与结论，而不是"一篇不断追加章节的大论文"。II 与 V 之间没有定理依赖，共同基础是 I。

## 尚未解决的问题

**三篇共享**

- 实代数后端（Renegar 型过程）没有形式化，也没有正确性字段；因此"固定阶／FPT 上界"这一层是条件性的。
- 没有可执行的判定过程进 Lean；算法只以 Python 精确算术程序的形式存在。
- Paper V 的固定行模型更正（论文编号**定理 28、29**）尚未 Lean 化：目前只有定义与一个退化分支。

**Paper I**：算法 1/2 的正确性（$r>0$ 的 chart 系统与原可行性问题的等价）只在论文中；$\omega=0$ 分支不在完备性定理的覆盖范围内；Claim 11 的两种索引族（单射元组 vs 子集）之间的求和聚合只有其组件，不是一条定理。

**Paper II**：精确采样算法及其位复杂度是引用；`OPT` 的 $+\infty$ 分支与可执行判定谓词未形式化；附录实例的完整证书在 `verification/`，不在 Lean 中。

**Paper V**：Theorem 13（固定谱因子）与 Theorem 14 的整体形式（整体为假，只能逐层）；thin stratum——相容性成为真实约束的区域——仍是公开问题。
