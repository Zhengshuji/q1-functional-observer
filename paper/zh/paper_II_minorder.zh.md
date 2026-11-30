# 函数观测器的最小阶与最小阶构造

*Minimum order and minimum-order construction for functional observers*

> 本文是 Paper II 的汇报版中文整理，**以本 md 为准**（tex 已停止维护，仅作存档）：结论与编号沿用原稿，证明只保留思路，Lean 声明见各条。第 6 章是论文以外的讨论稿，结论按 *[已核对]*／*[待核实]*／*[待完成]* 标注。

## 一、概述

给定线性时不变系统 $\dot{x}=Ax+Bu$、$y=Cx$、$z=L_0x$ 与待估计的函数行 $L_0$，阶为 $q$ 的函数观测器是矩阵 $L=[L_0;R]$：$L_0$ 的 $r_0$ 行指定，$R$ 的 $r=q-r_0$ 行自由，并要求式 (1)（代数）与式 (2)（谱）两个秩条件成立。给定阶是否可行已有完整刻画：设计条件取自 [3,5]，逐阶可达性与最小阶处的构造见 [1,2]；判定本身及其复杂度在配套论文 [8] 中解决，本文把它当作接口使用。本文问的是优化问题：可行阶的最小值是多少，最小阶观测器又如何构造？

难处在于 $R$ 是连续参数，可行阶的集合与最小阶都不是显式的。本文的支点是一个观察：自由行只通过压缩行对的行空间 $W$ 进入这两条条件，于是可行设计恰是满足 $W_0\subseteq W\subseteq\mathcal T$ 与 $\dim(W/W_0)\le r$ 的子空间 $W$，最小阶问题变成带约束的维数最小化；配套论文的结构界 $\omega+1\le\dim W\le2\omega$ 又把可行 $W$ 的商维数压到 $2\ell$ 以内，$\ell=\operatorname{rank}(AN)$，搜索因而有限。第二章 2.2 说明本篇与 Paper I 的分工，2.3–2.4 集中列出复用的全局符号与结论；读完 Paper I 的读者扫一眼 2.4 的编号对照说明，即可从第三章读起。主要结论如下。

1. **最小阶刻画**（第 3.1 节）。可行阶关于 $q$ 单调，并在 $r_0+m$ 处饱和，$m=\dim(\mathcal T/W_0)$，故阈值问题式 (3) 只是单个判定实例；且 $q_{\min}=r_0+t_{\min}$，其中 $t_{\min}=\min\{\dim(W/W_0):W\ \text{可行}\}$，只要可行 $W$ 存在就有 $t_{\min}\le2\ell$（否则 $t_{\min}=q_{\min}=+\infty$）。

2. **谱下界**（第 3.2 节）。取 $U_0=\operatorname{row}(L_0N)$、$V_0=\operatorname{row}(L_0AN)$、$s_0=\dim W_0$，当 $W_0\neq0$ 时 $q_{\min}\ge r_0+\max\bigl(0,\operatorname{rank}[U_0;V_0]-s_0+1\bigr)$。文献 [1,2] 的界 $q_0$ 只用到式 (1)，此界只用到式 (2) 在 $\lambda=0$ 处的条件与结构界，两者依赖不同的必要条件、互不支配，取较大者；在附录 A 的实例上前者给 $q_0=3$，后者给出 $4$，故严格更强。

3. **计算与构造**（第 4 节）。最小阶由 $O(\log(\ell+2))$ 次 DEC 调用求出；FIND 随后在 Grassmann 图册上调用 BPR 第二版的精确采样算法，并用有理广义逆恢复自由行。FIND 的算术运算数与精确代数输出表示大小具有与 DEC 相同的 FPT 参数指数；完整位复杂度仍需单独核验。

4. **一个被更正的在先数值**（附录 A）。在文献 [2] 第 VII 节的实例上，所报告的最小阶为 $5$；上述下界给出 $q_{\min}\ge4$，而一个显式的四行观测器矩阵满足两条条件，故 $q_{\min}=4$。

边界：本文不重证 DEC 的有限证书与复杂度界；不声称式 (9) 的下界一般地紧；FIND 的完整位复杂度尚未证明，BPR 采样后端也未在 Lean 中形式化；除命题 1 的刻画与命题 2、命题 3 的界之外，不给出 $q_{\min}$ 的闭式表达。

## 二、问题、记号与 Paper I 的前置结论

### 2.1 问题

设定与 Paper I 相同（Paper I 的系统方程里还有输入项 $Bu$，本篇写系统时保留它，判定与构造都不使用）：$\dot{x}=Ax+Bu$、$y=Cx$、$z=L_0x$，其中 $A\in\mathbb Q^{n\times n}$、$C\in\mathbb Q^{p\times n}$ 取行满秩（$p=\operatorname{rank}C$）、$L_0\in\mathbb Q^{r_0\times n}$。设 $q\ge r_0$ 且 $q\le n$，$r=q-r_0$；观测器行是分块 $L=[L_0;R]$（$R\in\mathbb R^{r\times n}$）的行：$L_0$ 的 $r_0$ 行称为*指定行*，$R$ 的 $r$ 行称为*自由行*，$L$ 的 $q$ 行称为*观测器行*；只考虑实观测器。输入数据以二进制编码，$\mathcal L$ 为总位长；自由参数 $R$ 不属于输入数据，故不计入 $\mathcal L$。

**观测器条件**（与 Paper I 的式 (1)、式 (2) 相同）。阶为 $q$ 的函数观测器是矩阵 $L=\begin{bmatrix}L_0 \\ R\end{bmatrix}\in\mathbb R^{q\times n}$，使得

$$
\operatorname{rank}\begin{bmatrix}LA\\ L\\ CA\\ C\end{bmatrix}
=\operatorname{rank}\begin{bmatrix}L\\ CA\\ C\end{bmatrix},\tag{1}
$$

$$
\operatorname{rank}\begin{bmatrix}\lambda L-LA\\ CA\\ C\end{bmatrix}
=\operatorname{rank}\begin{bmatrix}L\\ CA\\ C\end{bmatrix},
\quad \forall\lambda\in\mathbb C.\tag{2}
$$

这是 Fernando–Trinh–Jennings 条件（[3] 的 (5a) 与 (5b)）：式 (1) 是代数的，式 (2) 是谱的，要求对每个 $\lambda\in\mathbb C$ 成立，特别对 $A$ 的所有有限特征值成立。

**三个问题。** $\mathrm{DEC}(A,C,L_0,q)$ 问是否存在某个 $R$ 满足式 (1) 与式 (2)，不要求给出见证；$\mathrm{OPT}$ 要求最小可行阶 $q_{\min}=\min\{q:\mathrm{DEC}(q)\}$，其中 $\mathrm{DEC}(q)$ 是 $\mathrm{DEC}(A,C,L_0,q)$ 的简写；$\mathrm{FIND}$ 要求在 $q=q_{\min}$ 处给出一个见证 $R$。阈值问题是

$$
\mathrm{MINDEC}(Q)=\bigvee_{q=r_0}^{\min(Q,n)}\mathrm{DEC}(q),\tag{3}
$$

即判定实例的有限析取。本篇研究 $\mathrm{OPT}$ 与 $\mathrm{FIND}$，$\mathrm{DEC}$ 取 [8] 的判定过程为接口。新增的内容是可行阶的结构：它们关于 $q$ 单调并在 $r_0+m$ 处饱和，这把式 (3) 归约为单个实例，并把 $\mathrm{OPT}$ 限制在 $t=q-r_0$ 的至多 $2\ell+1$ 个取值上。

**已发表的两个界。** 设 $q_0$ 为 [1,2] 的代数下界，即使式 (1) 成立的最小阶；它由函数可观测性指数 $\eta_j$ 经贪心秩递推算出（$q_0=\sum_j\eta_j$），可在多项式时间内得到。每个可行阶满足

$$
q_0\le q\le n_0-p,\qquad n_0=\operatorname{rank}\bigl[C;CA;\dots;CA^{n-1}\bigr],\tag{4}
$$

对可观测对 $n_0=n$。上端不只是行槽模型中的一个界：由断言 5，该谓词关于 $q$ 单调，故只要这一端可行，其上每个阶都可行。用商维数说，式 (4) 写成 $q_0-r_0\le t\le n_0-p-r_0$，2.4 节的归约再添独立界 $t\le2\ell$。

### 2.2 与 Paper I 的分工

**Paper I 做什么。** 判定 $\mathrm{DEC}(q)$：把两个条件压缩到公共核，把自由行化为子空间 $W$，把谱条件化为有限证书，并在固定阶（$\mathcal L^{O(q^2)}$ 位运算）与参数 $\ell=\operatorname{rank}(AN)$（$\exp(O(\ell^2\log(\ell+2)))\operatorname{poly}(\mathcal L)$ 位运算）两个意义上给出复杂度上界。

**本篇做什么。** 给定判定过程之后的三件事：可行阶集合的形状（单调、饱和）、最小阶 $q_{\min}=r_0+t_{\min}$ 及其谱下界、以及最小阶观测器的构造。因此本篇对 $\mathrm{DEC}$ 只当作接口使用，不重证它的证书与复杂度界；凡用到判定、精度估计或复杂度核算的结论，一律引用 Paper I 的对应条目。

**为便于单独阅读。** 2.3 节列出全局符号，分两张表：Paper I 已有、本篇用到的，以及本篇新增的；2.4 节收录本篇用到的 Paper I 结论（断言 1–4、注记 1），只给陈述。读完 Paper I 的读者只需看 2.4 开头那句编号对照，即可从第三章读起；第三章以后只使用本篇的新结论。

### 2.3 全局符号

**表 I**：Paper I 已有的全局符号（本篇用到的部分）。

| 符号 | 含义 | 取值 / 备注 |
|---|---|---|
| $n$ | 状态维数 | |
| $p=\operatorname{rank}C$ | 输出行数 | $C$ 取行满秩，$p\le n$ |
| $r_0$ | 指定观测器行数 | $L_0$ 的行数 |
| $q$ | 观测器阶 | $r_0\le q\le n$ |
| $r=q-r_0$ | 自由行数 | |
| $A,C,L_0$ | 系统、输出矩阵与指定行 | $A\in\mathbb Q^{n\times n}$，$C\in\mathbb Q^{p\times n}$ 行满秩，$L_0\in\mathbb Q^{r_0\times n}$ |
| $R,L$ | 自由分块与观测器分块 | $R\in\mathbb R^{r\times n}$，$L=[L_0;R]\in\mathbb R^{q\times n}$ |
| $K_0,k$ | 公共核 $\ker[C;CA]$ 及其维数 | |
| $N$ | $K_0$ 的基矩阵 | $n\times k$，列满秩 |
| $H,H_A$ | 压缩块 $LN$ 与 $LAN$ | $q\times k$ |
| $\omega$ | 压缩阶 $\operatorname{rank}H$ | $\omega\le k$ |
| $P(\lambda)$ | 压缩束 $\lambda H-H_A$ | |
| $F$ | 使 $H_A=FH$ 的矩阵 | 式 (1) 成立时存在 |
| $M$ | 压缩行对矩阵 $[N\ AN]$ | $n\times 2k$ |
| $\mathcal T,d_0$ | 可达行对空间 $\operatorname{row}M$ 及其维数 | $d_0=\operatorname{rank}[N\ AN]$ |
| $S,\ell$ | $\operatorname{row}(AN)$ 及其维数 | $\ell=\operatorname{rank}(AN)\le k$，FPT 参数 |
| $W$ | 压缩对的行空间 $\operatorname{row}[H\ H_A]$ | 未知量，$\subseteq\mathbb R^{2k}$ |
| $W_0,s_0$ | 指定行的贡献 $\operatorname{row}(L_0M)$ 及其维数 | |
| $m$ | $\dim(\mathcal T/W_0)$ | $m=d_0-s_0$，饱和点 $r_0+m$ |
| $t$ | 商维数 $\dim(W/W_0)$ | 可行时 $t\le r$ |
| $\pi_1,\pi_2,\pi_\lambda$ | 投影 $\mathbb R^{2k}\to\mathbb R^k$ | $\pi_1(h,g)=h$，$\pi_2(h,g)=g$，$\pi_\lambda(h,g)=\lambda h-g$ |
| $\kappa_{\rm obs}$ | 自由行的坐标数 $r\,d_0$ | 随 $r$ 增长，不是参数 |
| $q_0,n_0$ | 代数下界、可观测性指标 | 式 (4) |
| $q_{\min},t_{\min}$ | 最小可行阶、最小商维数 | 本篇主对象，$q_{\min}=r_0+t_{\min}$ |
| $\mathcal L$ | 输入的总位长 | 位模型，$R$ 不计入 |
| $\mathrm{DEC},\mathrm{OPT},\mathrm{FIND},\mathrm{MINDEC}$ | 判定、优化、构造、阈值问题 | 2.1 |

**表 II**：本篇新增的全局符号。

| 符号 | 含义 | 取值 / 备注 |
|---|---|---|
| $B$ | 输入矩阵 | 只出现在系统方程 $\dot x=Ax+Bu$ 中 |
| $\eta_j$ | 函数可观测性指数 | $q_0=\sum_j\eta_j$ |
| $d$ | $\dim\mathcal T$ | 式 (6) 的记号，与 $d_0$ 是同一个量 |
| $Q$ | 阈值问题的阶上界 | 式 (3) |
| $T(q)$ | $\mathrm{DEC}(q)$ 的判定时间 | 定理 4 的假设 |
| $f(\ell)$ | 构造的代价因子 | 第 4.2 与 5.1 节 |
| $\mathrm{DEC}_{\mathbb C}$ | 实设计所对应的谓词 | 第 5.2 节 |

两张表都只收**全局符号**：输入数据、归约对象和问题名。命题或证明内部的局部符号（矩阵、中间向量、指标集等）在陈述处就地定义，不进入表；局部符号与表中符号同名时，以该陈述的局部定义为准。

### 2.4 从 Paper I 引用的结论（本篇不重证）

以下四条断言与一条注记是 Paper I 的结论，本篇只引用陈述，不重证、也不重复其证明与 Lean 覆盖。编号沿用本篇，括注给出 Paper I 的编号：断言 1↔Paper I 断言 2，断言 2↔断言 3，断言 3↔断言 4、5，断言 4↔断言 6，注记 1↔注记 1；单调性（断言 5 的前半）↔断言 7。

**断言 1**（压缩与束形式；Paper I 断言 2）

令 $K_0=\ker[C;CA]$、$k=\dim K_0$，并设 $N\in\mathbb R^{n\times k}$ 是 $K_0$ 的基矩阵。定义 $H=LN\in\mathbb R^{q\times k}$、$H_A=LAN\in\mathbb R^{q\times k}$、$\omega=\operatorname{rank}H$。则式 (1) 成立当且仅当 $\operatorname{row}H_A\subseteq\operatorname{row}H$。若式 (1) 成立且 $F$ 满足 $H_A=FH$，则式 (2) 成立当且仅当

$$
\operatorname{rank}(\lambda H-H_A)=\omega\qquad\forall\lambda\in\mathbb C,\tag{5}
$$

而 $(\lambda H-H_A)=(\lambda I-F)H$ 表明 $\operatorname{rank}P(\lambda)\le\omega$ 恒成立，因此式 (5) 要求的是等号，即 $P(\lambda)$ 的 $\omega\times\omega$ 极大子式没有公共复根（[7, 第 IV 章]）；两式同时成立时还有 $\operatorname{rank}H_A=\operatorname{rank}H$。

**注记 1**（基不变性；Paper I 注记 1）

若 $N\mapsto NQ$，其中 $Q\in\mathbb R^{k\times k}$ 非奇异，则 $[N\ \ AN]\mapsto[N\ \ AN]\operatorname{diag}(Q,Q)$，且 $\operatorname{diag}(Q,Q)$ 非奇异，故 $\mathcal T$、$d_0$ 与 $\kappa_{\rm obs}=rd_0$ 不变；自由行坐标经历非奇异变换 $r_i\mapsto r_i\operatorname{diag}(Q^{-1},Q^{-1})$。

**断言 2**（可达行对；Paper I 断言 3）

$R$ 的每个自由行 $r_i\in\mathbb R^{1\times n}$ 确定行对 $(H_i,(H_A)_i)=r_i\,[N\ \ AN]\in\mathbb R^{1\times 2k}$。这个可达对由它相对于可达行对子空间 $\mathcal T=\operatorname{row}[N\ \ AN]\subseteq\mathbb R^{1\times 2k}$ 的一组基的坐标唯一确定，其中 $d_0=\dim\mathcal T=\operatorname{rank}[N\ \ AN]$；因此 $\mathcal T$ 的一组有理基使每个由自由行生成的可达对恰好由 $d_0$ 个实坐标参数化，从而用 $\kappa_{\rm obs}=r\,d_0$ 个实坐标描述这 $r$ 个自由行，而 $N$ 列满秩给出 $k\le d_0$。

计数 $\kappa_{\rm obs}$ 不是算法的参数：它随 $r$ 增长，而进入定理 4 的参数是 $\ell\le k$。

**断言 3**（夹逼与子空间读法；Paper I 断言 4、5）

自由行只通过压缩对的行空间进入这两条条件。把自由行的行对写成 $M=[N\ AN]$ 的一行，令 $W=\operatorname{row}[H\ H_A]\subseteq\mathbb R^{2k}$，于是 $W_0=\operatorname{row}(L_0M)\subseteq W\subseteq\mathcal T=\operatorname{row}M$。令

$$
\begin{gathered}
d=\dim\mathcal T,\qquad s_0=\dim W_0,\qquad m=d-s_0,\\
\ell=\operatorname{rank}(AN)\le k,\qquad S=\operatorname{row}(AN)\subseteq\mathbb R^k ,
\end{gathered}\tag{6}
$$

并令 $\pi_1(h,g)=h$、$\pi_2(h,g)=g$、$\pi_\lambda(h,g)=\lambda h-g$ 为 $\mathbb R^{2k}=\mathbb R^k\times\mathbb R^k$ 的投影。由于式 (2) 对复 $\lambda$ 量化，投影 $\pi_\lambda$ 作用于复化 $W_{\mathbb C}=W\otimes_{\mathbb R}\mathbb C\subseteq\mathbb C^{2k}$，且维数在 $\mathbb C$ 上取；实矩阵在 $\mathbb R$ 上与在 $\mathbb C$ 上具有相同的秩。于是：

*(i)* 对 $L=[L_0;R]$ 有 $W_0\subseteq W\subseteq\mathcal T$ 与 $\dim(W/W_0)\le r$；反之，每个具有这三条性质的子空间 $W$ 都可由一个恰有 $t=\dim(W/W_0)$ 行的自由分块 $R$ 实现，故 $\mathrm{DEC}(q)$ 成立当且仅当某个这样的 $W$ 满足 (ii) 中的两条条件；

*(ii)* 条件式 (1) 成立当且仅当 $\pi_2(W)\subseteq\pi_1(W)$，条件式 (2) 成立当且仅当对每个 $\lambda\in\mathbb C$ 有 $\dim\pi_\lambda(W)=\dim\pi_1(W)$。

**断言 4**（结构界；Paper I 断言 6）

设 $W$ 可行，且 $\omega=\dim\pi_1(W)>0$。则

$$
\omega+1\le\dim W\le2\omega .\tag{7}
$$

因此可行的 $W$ 满足 $\pi_1(W)=\pi_2(W)=\operatorname{row}H_A$；又因 $\operatorname{row}(LAN)\subseteq\operatorname{row}(AN)=S$，其投影落在 $S$ 中。

本篇其余部分使用式 (5) 而不是式 (2)。第三章起只使用本篇的新结论。

## 三、最小阶及其谱界

这里证明两件事：可行阶的集合具有简单的形状；仅凭谱条件就能给出其最小值的下界。

### 3.1 单调性、饱和与最小阶

本节把可行阶的集合压成一个饱和区间，并给出最小阶的公式与先验界。

**断言 5**（单调性与饱和）

$\mathrm{DEC}(q)\Rightarrow\mathrm{DEC}(q+1)$，且当 $r\ge m$ 时 $\mathrm{DEC}(r_0+r)=\mathrm{DEC}(r_0+m)$。因此对 $Q\ge r_0$ 有 $\mathrm{MINDEC}(Q)=\mathrm{DEC}(\min(Q,n))$。

> **思路**：单调性即 Paper I 断言 7（`claim7_DEC_succ`）：向 $R$ 添加一个零行不改变 $H$、$H_A$ 与式 (1)、式 (2) 中的秩，故可行阶向上封闭。饱和是本文新增的：$\dim(W/W_0)\le\dim(\mathcal T/W_0)=m$，由断言 3，任何商维数 $\le r$ 的可行 $W$ 用至多 $m$ 个自由行即可实现，故 $r\ge m$ 时加法不再产生新阶。于是式 (3) 的析取归约为其最大项。
> **Lean**：`decC_mono`（实设计的单调性），`dec_saturates`（复设计的饱和），`decC_saturates`（实设计的饱和）

**命题 1**（最小阶）

设 $t_{\min}=\min\{\dim(W/W_0):W\ \text{可行}\}$，且当没有 $W$ 可行时 $t_{\min}=q_{\min}=+\infty$。则 $q_{\min}=r_0+t_{\min}$，并且只要存在可行 $W$ 就有 $t_{\min}\le2\ell$。

> **思路**：断言 3 把可行性与“存在商维数 $\le r$ 的可行 $W$”等同，断言 5 说明最小的这样的 $r$ 就是 $t_{\min}$，故 $q_{\min}=r_0+t_{\min}$。界来自断言 4：可行 $W$ 含于 $U\times U$，$U=\pi_1(W)=\pi_2(W)=\operatorname{row}H_A\subseteq S$，故 $\dim U=\omega\le\ell$、$\dim W\le2\omega\le2\ell$，即 $t_{\min}\le\dim W-s_0\le2\ell$。
> **Lean**：`tMin_le_iff_dec`（$q_{\min}=r_0+t_{\min}$），`tMin_le_two_ell`（$t_{\min}\le2\ell$），`dec_sInf_tMinSet`, `exists_least_of_monotone`（最小阶可达）

### 3.2 谱下界与等号成立条件

本节说明谱条件单独给出一个可计算的下界，并刻画这个界何时取等号。

**命题 2**（一个可计算的下界）

设 $U_0=\operatorname{row}(L_0N)$，$V_0=\operatorname{row}(L_0AN)$，并假定 $W_0\neq0$。则对每个可行 $W$，记 $t=\dim(W/W_0)$、$\omega=\dim\pi_1(W)$，都有 $\omega>0$，且

$$
\operatorname{rank}\,[\,U_0;\,V_0\,]\ \le\ \omega\ \le\ s_0+t-1,\tag{8}
$$

从而 $t\ge\operatorname{rank}[U_0;V_0]-s_0+1$，并且

$$
q_{\min}\ \ge\ r_0+\max\bigl(0,\ \operatorname{rank}[U_0;V_0]-s_0+1\bigr).\tag{9}
$$

> **思路**：$W\supseteq W_0$ 给出 $\pi_1(W)\supseteq U_0$ 与 $\pi_2(W)\supseteq V_0$，而断言 3 在 $\lambda=0$ 处给出 $\pi_1(W)=\pi_2(W)=U$，故 $U\supseteq U_0+V_0$，得式 (8) 的左半；右半即断言 4 的 $\omega+1\le\dim W=s_0+t$。假设 $W_0\neq0$ 使上界对每个可行 $W$ 适用并给出 $\omega>0$；与 $q_{\min}=r_0+t_{\min}$、$t_{\min}\ge0$ 合并即得式 (9)。
> **Lean**：`lowerBound_core`, `finrank_sup_pi_le`, `finrank_pi1_mono`（式 (8)），`le_tMin_of_lowerBound_max`, `omega_pos_of_nonzero`（式 (9)，形式为 $a+1-s_0\le t_{\min}$，无附加条件 $s_0\le a$）

命题 2 是 [1,2] 的代数界的谱对应物。$q_0=\sum_j\eta_j$ 限制的是式 (1) 能成立的阶；式 (8) 限制的是式 (2) 能成立的阶，因为它只用到 $\lambda=0$ 处的条件与结构界。两者相互独立、都可在多项式时间内算出，其中较大者适用；在附录 A 的实例上后者给出 $4$，而 $q_0=3$。当 $\operatorname{rank}[U_0;V_0]\le s_0$ 时式 (9) 是空的，而 $q_0$ 可能为正，故两个界互不支配。据我们所知，文献中并未给出由谱条件导出的下界：文献 [1,2,3,5] 的设计条件与阶界 $q_0$ 都只涉及式 (1)，谱条件在那里被当作逐阶施加的检验，而不是界的来源。

**命题 3**（界的等号何时成立）

设 $U_0=\pi_1(W_0)$，$V_0=\pi_2(W_0)$，$a=\operatorname{rank}[U_0;V_0]$，并假定 $a-s_0+1>0$ 且 $W_0\neq0$。则 $t_{\min}=a-s_0+1$ 当且仅当存在 $b\in U_0+V_0$，$b\neq0$，以及一个线性映射 $G:U_0+V_0\to U_0+V_0$，使得

$$
W_0\subseteq W(G,b):=\bigl\{(h,Gh+\alpha b):h\in U_0+V_0,\ \alpha\in\mathbb R\bigr\}\subseteq\mathcal T
$$

且对每个 $\lambda\in\mathbb C$ 有 $\operatorname{rank}\bigl[\lambda I-G\ \ b\bigr]=a$。

> **思路**：正向取一维扩张 $W(G,b)$：$\dim W(G,b)=a+1$，且 $\pi_\lambda(W(G,b))=(\lambda I-G)(U_0+V_0)+\operatorname{span}\{b\}$ 维数为 $a$，故它可行，商维数 $a+1-s_0$ 给出 $t_{\min}$ 的上界，式 (9) 给出下界。反向取达到 $t_{\min}$ 的 $W$，由维数论证得 $\dim W=a+1$、$U=\pi_1(W)=\pi_2(W)=U_0+V_0$、$\pi_1|_W$ 的核为一维 $\operatorname{span}\{(0,b)\}$，取 $\pi_1|_W$ 的截面即得 $G$。
> **Lean**：`tMin_eq_iff_graph`（复设计上打包的等号判据），`graphExt_piLam`, `graphExt_feasible`, `t_eq_of_graph`（$(G,b)$ 方向），`exists_graph_representation`, `pi1_eq_sup_of_finrank`（逆命题），`tMin_eq_of_graph`, `exists_graph_of_tMin_eq`, `t_eq_of_finrank`（数值那一半与复合）；实设计为 `tMinC_eq_iff_real_graph`

**注记 2**（关于等号成立）

命题 3 是精确判据：该界取等号，恰好当指定子空间在 $\mathcal T$ 内容许一个一维扩张 $W(G,b)$，且其额外方向使单输入对 $(G,b)$ 可控。这是真正附加的要求，它并未给出一个多项式时间的等号检验。界式 (9) 在附录 A 的实例上取等号，那里它给出 $4$，而 $q_{\min}=4$。我们并不声称它在一般情况下都是紧的：与 $q_0$ 一样，它是下界，而差 $q_{\min}-\bigl(r_0+\max(0,\operatorname{rank}[U_0;V_0]-s_0+1)\bigr)$ 可能为正。它确实提供的是对位于其下的那些阶的检验，而这些阶于是完全不必考察。

> **思路**：等号成立等价于一个额外的可实现性要求（单输入对的可控性），故它不是可以廉价判定的条件；界的作用是剪枝，而不是求值。
> **Lean**：论文层面，无对应声明。

这两个论断在第 4 节被转成过程：单调性使阈值问题成为单个判定实例，而式 (9) 把位于其下的阶从搜索中剔除。

## 四、计算与构造

两个问题都通过一个显式接口归约到判定问题，因此无需在此重复 [8] 的任何复杂度论证。接口只在节正文中陈述一次，两个小节都依赖它：4.1 搜索阶，4.2 在找到的阶上提升见证。

**定理 4**（接口）

假定对窗口式 (4) 中的每个阶 $q$，$\mathrm{DEC}(q)$ 都能在时间 $T(q)$ 内判定，并令 $\ell=\operatorname{rank}(AN)$。则：*(i)* $t_{\min}$、从而 $q_{\min}$，可由 $O(\log(\ell+2))$ 次对 $\mathrm{DEC}$ 的调用算出；*(ii)* 给定一个被接受的阶和实现它的子空间 $W$，通过求解 $t$ 个规模为 $n\times2k$ 的有理线性方程组，可得到恰有 $t=\dim(W/W_0)$ 行且满足 $R[N\ AN]=Z$ 的观测器矩阵 $R$，其中 $Z$ 是 $W/W_0$ 的一组基按行排成的矩阵。

> **思路**：由命题 1，可行阶关于 $q$ 单调且 $t_{\min}\le2\ell$，故在窗口式 (4) 上二分，$O(\log(\ell+2))$ 次调用即定位最小可行阶；构造则是断言 3 的提升：$W/W_0$ 的一组基 $w_1,\dots,w_t$ 解 $u_iM=w_i$ 得自由行，再补零行即用恰好 $t$ 行实现 $W$。整个接口不重证 [8] 的判定过程。
> **Lean**：`bisectGo`, `bisectGo_spec`, `bisectGo_collapses`, `lt_two_pow_log2_succ`（(i) 的调用计数）；(ii) 的提升那一半由断言 3 的 `rowSpan_fromRows_left` 覆盖

### 4.1 二分搜索求最小阶

本节把命题 1 与断言 5 变成过程：在预先限定的窗口上二分，把判定过程当作子程序。

**推论 5**（$\mathrm{OPT}$）

$\mathrm{OPT}$ 可在 $\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)$ 次位运算内判定。

> **思路**：由命题 1 有 $q_{\min}=r_0+t_{\min}$，且 $t_{\min}$ 落在 $[\max(0,q_0-r_0),\,\min(Q-r_0,\,n_0-p-r_0,\,2\ell)]$ 内，这正是算法 1 的初始区间，故搜索在开始之前就已被限定。谓词“$\mathrm{DEC}(r_0+t)$ 成立”关于 $t$ 单调（断言 5），故每步折半都保持“最小可行 $t$ 位于 $[\mathit{lo},\mathit{hi}]$”，$O(\log(\ell+2))$ 次调用后返回 $t_{\min}$，其中的对数因子被判定过程的代价吸收；开头那次调用用于区分“直到 $Q$ 都没有可行阶”与有限答案。
> **Lean**：`tMin_eq_bisectGo`（复设计），`tMinC_eq_bisectGo`（实设计）

**算法 1**（最小阶 $\mathrm{OPT}$，以 $\mathrm{DEC}$ 为子程序）

- **输入**：$A,C,L_0,Q$；$\ell=\operatorname{rank}(AN)$；$r_0=\operatorname{rows}(L_0)$；$q_0$ 如式 (4) 所述。
- **输出**：$q_{\min}$；若直到 $Q$ 都没有可行阶，则为 $+\infty$。

1. $\mathit{lo}\gets\max(0,\,q_0-r_0)$
2. $\mathit{hi}\gets\min\bigl(Q-r_0,\ n_0-p-r_0,\ 2\ell\bigr)$
3. 若 $\mathit{lo}>\mathit{hi}$ **或** $\mathrm{DEC}(r_0+\mathit{hi})$ 返回 INFEASIBLE，则返回 $+\infty$。
4. 当 $\mathit{lo}<\mathit{hi}$ 时，重复下列步骤：
    1. $\mathit{mid}\gets\lfloor(\mathit{lo}+\mathit{hi})/2\rfloor$
    2. 若 $\mathrm{DEC}(r_0+\mathit{mid})$ 返回 FEASIBLE，则 $\mathit{hi}\gets\mathit{mid}$；否则 $\mathit{lo}\gets\mathit{mid}+1$。
5. 返回 $r_0+\mathit{lo}$

> **思路**：两个端点分别来自式 (4) 与结构界 $2\ell$，故窗口无需搜索即可写下；二分的不变式正是断言 5 的单调性，终止时 $\mathit{lo}=\mathit{hi}=t_{\min}$，而第 3 步的检验保证返回值只可能是有限的 $t_{\min}$ 或 $+\infty$。
> **Lean**：`bisectGo`, `bisectGo_spec`, `bisectGo_collapses`

**注记 3**（改进空间）

复杂度界不依赖于窗口取多紧，因此算法 1 只用了已发表的下界 $q_0$ 与结构界 $2\ell$。还有两处廉价的改进可用，但被有意略去，以使算法不含针对特定实例的预处理。第一，式 (9) 给出的下界可由 $U_0$ 与 $V_0$ 在多项式时间内算出，且可能严格大于 $q_0$；在附录 A 的实例上它等于 $4$，而 $q_0=3$。把 $\mathit{lo}$ 的初值 $\max(0,q_0-r_0)$ 换成这两个界中的较大者，会缩小窗口而不影响正确性。第二，结构界式 (7) 还在每个坐标卡上限制 $\omega$，从而在配套论文的算法中剪去内层循环的分支。两处改进都不改变任何渐近论断，也都不是上述结果所必需的。

> **思路**：两个界都只影响窗口宽度与分支剪枝，不影响正确性；把它们留作可选的预处理，是为了让算法与具体实例无关。
> **Lean**：论文层面，无对应声明。

### 4.2 构造最小阶观测器

本节给出 FIND 的精确代数采样算法，并区分其算术复杂度、输出表示大小与完整位复杂度。算法使用 Paper I 的 Grassmann 图册系统，而不使用原始观测器矩阵的全部坐标。记
\[
M=[N\ AN]\in\mathbb Q^{n\times 2k},\quad
\mathcal T=\operatorname{row}M,\quad
W_0=\operatorname{row}(L_0M),\quad
\mathcal V=\mathcal T\cap(S\times S),
\]
并令 $s_0=\dim W_0$、$m'=\dim\mathcal V-s_0$。取 $E_0$ 为 $W_0$ 的有理基矩阵，$E_Q$ 为补充它成为 $\mathcal V$ 基的有理矩阵。Paper I 的有理图册数据引理给出这些矩阵的多项式位长。

固定 Paper I Remark YS 的有理换基矩阵 $T_S\in\mathbb Q^{k\times k}$，使每个 $v\in S$ 满足 $vT_S=(\bar v,0)$，其中 $\bar v\in\mathbb R^\ell$。构造采样系统时使用
\[
\widehat Z_{\mathrm{ch},J}(Y)
=Z_{\mathrm{ch},J}(Y)\operatorname{diag}(T_S,T_S),
\]
并把两个 $k$ 列块各自的前 $\ell$ 列记为 $H(Y),G(Y)$；其余 $k-\ell$ 列恒为零。恢复观测器时则回到未换基的 $2k$ 维图册矩阵。

**过程 FIND（精确代数采样）**

1. 调用 OPT 求 $q_{\min}$。若实例不可行，返回 $\bot$；否则置 $t_{\min}=q_{\min}-r_0$。
2. 若 $t_{\min}=0$，返回空的 $0\times n$ 矩阵 $R$。
3. 预计算有理矩阵 $M^\sharp\in\mathbb Q^{2k\times n}$，满足 $MM^\sharp M=M$。
4. 对所有 $J\subseteq[m']$、$|J|=t_{\min}$，以及 $\omega=1,\ldots,\ell$，构造
   \[
   Z_{\mathrm{ch},J}(Y)=[E_0;\ C_J(Y)E_Q],
   \]
   其中 $C_J(Y)$ 在列集 $J$ 上等于 $I_{t_{\min}}$，其余列由 $Y\in\mathbb R^{t_{\min}\times(m'-t_{\min})}$ 给出。
5. 令 $Z(Y)$ 为 Paper I 中对应于铅笔 $\lambda H(Y)-G(Y)$ 的系数窗口矩阵，构造半代数系统
   \[
   \Phi_{t_{\min},\omega,J}(Y,x):
   \begin{cases}
   e_\omega(H(Y)H(Y)^{\mathsf T})>0,\\
   e_{\omega+1}([H(Y);G(Y)][H(Y);G(Y)]^{\mathsf T})=0,\\
   Z(Y)^{\mathsf T}Z(Y)x=e_0.
   \end{cases}
   \tag{11}
   \]
   目标符号条件是第一条严格为正、其余坐标等式全为零。
6. 对系统 (11) 的多项式族调用 BPR 第二版 Algorithm 13.2（Sampling），并从输出实单变量表示中选取实现目标符号条件的点。若采样点为 $Y^*$，返回
   \[
   R^*=C_J(Y^*)E_QM^\sharp\in\mathbb R^{t_{\min}\times n}.
   \tag{12}
   \]
   若当前 $(J,\omega)$ 没有目标符号点，则继续下一个分支。图册覆盖与 Paper I 的图册等价性保证至少一个分支成功。

**正确性与提升。** 对固定 $(t,\omega,J)$，系统 (11) 的第一、二条分别表达 $\operatorname{rank}H=\omega$ 与 $\operatorname{rank}[H;G]=\omega$；第三条是 Paper I 的有限谱证书。因此目标符号条件非空，当且仅当该图册中存在相应秩的可行子空间。BPR Algorithm 13.2 对每个可实现符号条件的每个半代数连通分支产生原实数域中的精确实单变量表示采样点，所以即使解集奇异、低维或有孤立点，也不需要光滑性或满维假设。

取有理秩分解 $M=UV$，其中 $U\in\mathbb Q^{n\times d_0}$ 满列秩、$V\in\mathbb Q^{d_0\times2k}$ 满行秩。求有理左逆 $U_\ell U=I$ 与右逆 $VV_r=I$，令 $M^\sharp=V_rU_\ell$，则 $MM^\sharp M=M$。对任意 $w\in\operatorname{row}M$，有 $wM^\sharp M=w$。由于 $E_Q$ 的每一行属于 $\mathcal V\subseteq\operatorname{row}M$，
\[
R^*M=C_J(Y^*)E_QM^\sharp M=C_J(Y^*)E_Q.
\]
故
\[
\operatorname{row}[L_0M;R^*M]
=\operatorname{row}[E_0;C_J(Y^*)E_Q]
=\operatorname{row}Z_{\mathrm{ch},J}(Y^*).
\]
由 sandwich converse，$L=[L_0;R^*]$ 满足原观测器条件。$R^*$ 恰有 $t_{\min}$ 行，故所得阶为 $q_{\min}$。矩阵 $M^\sharp$ 的构造与系数位长为 $\operatorname{poly}(\mathcal L)$；提升是采样坐标的有理线性组合，不增加代数扩张次数。

**采样参数与复杂度。** 对固定图册--秩分支，Paper I 给出
\[
K:=N_{\rm var}=t(m'-t)+2\omega\le\ell^2+2\ell,\quad
s=2\omega+O(1)=O(\ell),\quad d=O(\ell),
\tag{13}
\]
而清除分母后的系数位长满足 $\beta\le8\times10^4n^9\mathcal L$。BPR Theorem 13.11 给出的采样点数量上界为
\[
\sum_{j=0}^{K}4^j\binom{s}{j}O(d)^K,
\]
算术运算复杂度为 $s^{K+1}d^{O(K)}$；输出实单变量表示的次数为 $d^{O(K)}$，表示系数的位长为 $\beta d^{O(K)}$。因此每个分支的算术运算数及显式输出表示大小均为
\[
\operatorname{poly}(\mathcal L)
\exp\bigl(O(\ell^2\log(\ell+2))\bigr).
\]
固定 $t_{\min}$ 时，图册数至多 $2^{m'}\le4^\ell$，秩分支数至多 $\ell$，OPT 另需 $O(\log(\ell+2))$ 次 DEC 调用，故这些有限分支不会改变上述算术运算数与输出长度的参数指数。

**推论 6（FIND，算术模型及输出表示）**

若实例可行，则 FIND 可在
\[
\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)
\]
次算术运算内输出一个最小阶观测器的精确实代数表示。表示中的代数数次数至多为 $\exp(O(\ell^2\log(\ell+2)))$，其表示系数位长及总输出长度至多为 $\operatorname{poly}(\mathcal L)\exp(O(\ell^2\log(\ell+2)))$。若实例不可行，OPT 在同一算术上界内返回 $\bot$。

> **证明。** OPT 给出 $t_{\min}$。任一最小阶可行子空间 $W$ 的商空间 $W/W_0$ 落在某个 Grassmann 图册中，并有某个秩 $\omega\le\ell$；Paper I 的图册等价性使相应系统 (11) 的目标符号条件非空。BPR Algorithm 13.2 返回该符号条件的一个实单变量采样点。式 (12) 的有理提升恢复 $t_{\min}$ 个自由行且不增加代数次数。图册数、秩分支数与 OPT 调用数均已计入上述界。最小性来自 OPT，正确性来自图册等价性与 sandwich converse。证毕。

> **位复杂度边界。** 以上给出算术运算界与输出表示大小界；它们本身不自动给出执行采样算法时所有中间整数的位长界。BPR §8.1 的警告正适用于此处。除非逐一证明 Algorithm 13.2 所调用子程序在本输入编码下的中间位长与位操作总数界，本文不把 FIND 的完整 bit complexity 宣称为已证。

## 五、讨论、局限与证据

可行设计构成一个受约束的子空间族，$W_0\subseteq W\subseteq\mathcal T$ 且 $\dim(W/W_0)\le r$，本文的一切都由这一读法导出。该族单调并饱和，故阈值问题是单个判定实例，且可行设计存在时 $q_{\min}=r_0+t_{\min}$、$t_{\min}\le2\ell$（命题 1）。谱条件给出式 (9)，它依赖的必要条件不同于 [1,2] 的代数界 $q_0$，并在附录 A 的实例上严格更强。给定针对指定阶的判定过程，最小阶与最小阶观测器由 $O(\log(\ell+2))$ 次调用与一次提升步骤得到（定理 4）；而在一则已发表的实例上，所得数值是 $4$，而非所报告的 $5$。可行性刻画本身取自 [1,2,3,5]。

### 5.1 局限与不声称的内容

| 任务 | 方法 | 已证明的复杂度结论 |
|---|---|---|
| DEC$(q)$ | Paper I 的固定参数判定 | $\exp(O(\ell^2\log(\ell+2)))\operatorname{poly}(\mathcal L)$ 位运算 |
| OPT | $O(\log(\ell+2))$ 次 DEC 调用 | $\exp(O(\ell^2\log(\ell+2)))\operatorname{poly}(\mathcal L)$ 位运算 |
| FIND | OPT、BPR 图册--秩采样及有理提升 | 同阶算术运算上界与显式输出表示大小界；完整位运算上界未宣称 |

FIND 的输出是精确实代数表示，而不是数值近似。采样点的单变量表示、Thom encoding、次数与输出系数位长纳入输出大小界；有理提升不增加代数次数。

有三点限定约束所声称的内容。

1. **不声称谱下界一般地紧。** 式 (9) 在附录 A 的实例上取等号，但一般情况下差值可以为正。
2. **不混淆输出大小与运行位复杂度。** BPR 的采样定理给出采样运算界与输出表示界；完整位复杂度还要求对采样过程所有中间整数的位长及位操作总数作控制。本文没有把这一步从算术运算数中推断出来。
3. **不声称黑盒归约等价。** OPT 的位复杂度继承自 Paper I 的 DEC；FIND 使用额外的 BPR 采样后端。本文证明的是 FIND 的算术运算数与输出表示大小具有相同的参数指数，不声称 DEC 黑盒单独就能提取见证，也不声称 FIND 与 DEC 已在黑盒归约意义下完全等价。

关于 $q_{\min}$ 的闭式表达，本文仍只给出命题 1 的刻画与命题 2、命题 3 的界。

**参数的规模。** 两个量描述自由数据：写出这 $r$ 个自由行所需的坐标数

$$
\kappa_{\rm obs}=r\,d_0\le2rn\tag{10}
$$

以及支配该界的参数 $\ell=\operatorname{rank}(AN)\le k\le n$。只有前者可以是 $n$ 的二次量，而只有后者界住搜索：由断言 3 与断言 4，可行 $W$ 满足 $0\le\dim(W/W_0)\le2\ell$，故式 (10) 记录的是自由行如何被写出，而 $\ell$ 才是最小阶搜索与 [8] 的判定过程都依赖的量。$\ell$ 是否最优是未决的：可以设想两类进一步的归约——对观测器行的商（保持 $L_0$ 的行运算组成分块下三角群，故两个不同的自由分块可呈现同一个 $W$，而 2.3 节的归约已对该对称性取商），以及沿既不改式 (1) 也不改有限谱的方向作商（这样的商必须保持 $H$ 与 $H_A$ 的相互作用，而不仅是 $\operatorname{rank}H$，我们不知道它是否存在）。

### 5.2 证据分层与验证

表 III 逐条给出本文每条陈述在哪里得到验证。*逐字（Literal）*：Lean 陈述就是论文的陈述；*抽象核心（Abstract core）*：Lean 陈述是线性映射或子模版本，到矩阵的翻译停留在论文层面；*要素（Ingredient）*：证明中的一步，而非陈述本身。表中未列出的陈述全程停留在论文层面。本文唯一的*要素*级内容是断言 5 证明中的一步，未单列成行。

**表 III**：本文每条陈述的证据。覆盖一栏指出该行覆盖陈述的哪一部分，桥接一栏指出实设计与复设计之间、或线性映射与矩阵之间的转换落在论文层面的部分。

| 陈述 | 覆盖 | 表述 | 桥接 | Lean 声明 |
|---|---|---|---|---|
| 夹逼与可实现性（断言 3(i)） | 全部 | 逐字 | — | `rowSpan_fromRows_left`, `mem_rowSpan_iff_exists_vecMul` |
| 由式 (1) 与式 (2) 在 $\lambda=0$ 处得 $\pi_1(W)=\pi_2(W)$（断言 1、断言 4） | 投影相等那一半 | 抽象核心 | 线性映射到矩阵的翻译 | `pi1_eq_pi2_of_le_of_finrank_eq` |
| 结构界，上半（断言 4），式 (7) | $\dim W\le2\omega$ | 逐字 | — | `finrank_le_two_mul_of_pi1_eq_pi2` |
| 结构界，下半（断言 4），式 (7) | $\omega+1\le\dim W$ | 逐字 | — | `finrank_add_one_le_of_spectral` |
| 单调性（断言 5），实设计 | $q\mapsto q+1$ | 逐字 | — | `decC_mono` |
| 饱和（断言 5），复设计 | $r\ge m$ | 逐字 | — | `dec_saturates` |
| 饱和（断言 5），实设计 | $r\ge m$ | 逐字 | — | `decC_saturates` |
| 实设计的最小阶：$t_{\min}^{\mathbb R}\le r\iff\mathrm{DEC}_{\mathbb C}(r)$，且最小的实阶可行 | 全条 | 逐字 | 实设计与复设计 | `tMinC_le_iff_decC`, `decC_sInf_tMinCSet` |
| 夹逼的逆（断言 3），复设计 | (i) 的逆 | 逐字 | — | `feasible_to_DEC` |
| 最小阶 $q_{\min}=r_0+t_{\min}$（命题 1），复设计 | 全条 | 逐字 | — | `tMin_le_iff_dec` |
| 在可行 $W$ 存在时的先验界 $t_{\min}\le2\ell$（命题 1） | 后半 | 逐字 | — | `tMin_le_two_ell` |
| 最小阶可达，以及抽象的最小阶（命题 1、接口） | 存在性 | 逐字 | — | `dec_sInf_tMinSet`, `exists_least_of_monotone` |
| 下界式 (8)，即 $\operatorname{rank}[U_0;V_0]\le\omega$（命题 2；命题 3 的维数那一半） | 左半 | 逐字 | — | `lowerBound_core`, `finrank_sup_pi_le`, `finrank_pi1_mono` |
| 等号成立，数值那一半：$\dim W=a+1\Rightarrow t=a-s_0+1$（命题 3） | 数值部分 | 逐字 | — | `t_eq_of_finrank` |
| 式 (9)：$W_0\neq0$ 时 $q_{\min}\ge r_0+\max(0,a-s_0+1)$，形式为 $a+1-s_0\le t_{\min}$（无附加条件 $s_0\le a$） | 全条 | 逐字 | — | `le_tMin_of_lowerBound_max`, `omega_pos_of_nonzero` |
| 等号成立，$(G,b)$ 方向：$\pi_\lambda W(G,b)=(\lambda I-G)U+\operatorname{span}\{b\}$，由 $\operatorname{rank}[\lambda I-G\ \ b]=a$ 得可行性，以及 $t=a-s_0+1$ | $(G,b)$ 方向 | 逐字 | — | `graphExt_piLam`, `graphExt_feasible`, `t_eq_of_graph` |
| 等号成立，逆命题：满足 $\dim W=\dim\pi_1W+1$ 的可行 $W$ 就是 $W(G,b)$ | 逆命题 | 逐字 | — | `exists_graph_representation` |
| 等号成立，在取等号的 $W$ 处认定 $\pi_1W=U_0+V_0$ | 认定 | 逐字 | — | `pi1_eq_sup_of_finrank` |
| 等号成立，两个方向的复合 | 复合 | 逐字 | — | `tMin_eq_of_graph`, `exists_graph_of_tMin_eq` |
| 等号成立，打包为单个等价（复设计） | 打包 | 逐字 | — | `tMin_eq_iff_graph` |
| 实压缩引理（断言 3，实设计） | 全条 | 逐字 | 实压缩 | `real_compress`, `feasible_to_decC` |
| 实设计的命题 1：$t_{\min}^{\mathbb R}\le2\ell$ | 全条 | 逐字 | 实设计 | `tMinC_le_two_ell` |
| 实设计的式 (9)：$a+1-s_0\le t_{\min}^{\mathbb R}$ | 全条 | 逐字 | 实设计 | `le_tMinC_of_lowerBound`, `tMin_le_tMinC` |
| 实子空间的复化保持维数 | 工具引理 | 逐字 | 复化 | `UC`, `finrank_UC` |
| 实夹逼的逆：位于 $\mathrm{row}(L_0M)$ 与 $\mathrm{row}M$ 之间的实子空间可由实设计实现 | 断言 3 的实版本 | 逐字 | 实设计 | `exists_design_of_pairRowSpace` |
| 实设计的命题 3，$(G,b)\Rightarrow t_{\min}^{\mathbb R}\le a+1-s_0$ | 一个方向 | 逐字 | 实设计 | `tMinC_le_of_graph_real` |
| 实设计的命题 3，由饱和性得到等号成立所需的数据 | 逆命题 | 逐字 | 实设计 | `exists_graph_of_tMinC_eq`, `exists_real_graph_of_tMinC_eq` |
| 实行对空间的复化保持维数；投影与束与之交换 | 工具引理 | 逐字 | 复化 | `finrank_span_phiPair`, `pi1_span_phiPair`, `pi2_span_phiPair`, `piLam_span_phiPair` |
| 复可行性下降到实行对空间（经由复生成空间的实点） | 桥接引理 | 逐字 | 实点下降 | `re_im_mem_of_mem_span`, `mem_of_phi_mem_span`, `isFeasible_real_of_span_phiPair` |
| 实设计的命题 3，打包为一个等价 | 打包 | 逐字 | 实设计 | `tMinC_eq_of_real_graph`, `tMinC_eq_iff_real_graph` |
| $O(\log(\ell+2))$ 的计数：二分每次保留一半区间，并在 $\log_2 N+1$ 次折半内收缩 | 调用计数 | 逐字 | — | `bisectGo`, `bisectGo_spec`, `bisectGo_collapses`, `lt_two_pow_log2_succ` |
| 推论 5（$\mathrm{OPT}$），复设计：在 $[0,2\ell]$ 上对 $\mathrm{DEC}$ 二分返回 $t_{\min}$ | 全条 | 逐字 | — | `tMin_eq_bisectGo` |
| 推论 5（$\mathrm{OPT}$），实设计 | 全条 | 逐字 | 实设计 | `tMinC_eq_bisectGo` |

有三类证据支持上述陈述，而工件记录了哪条陈述依赖哪一类。

1. *Lean 4 与 Mathlib。* 2.4 节的结构性陈述、命题 2 与命题 3 的维数部分、命题 3 的数值那一半连同它的两个方向（在 $\mathbb C$ 上与在本文的实设计上，各自打包为单个等价）、定理 4 中关于阶的那一半及其背后的计数论证（二分过程、终止性、正确性、调用次数）、以及推论 5 的复形式与实形式，都已形式化；表 III 逐条列出它们，并给出表述等级与声明名称。覆盖范围有两点。第一，断言 4 的下半 $\omega+1\le\dim W$ 是在代数闭域上形式化的，故“谱条件排除可行 $W$ 满足 $\dim W=\dim\pi_1(W)$”这一图论证已被覆盖。第二，留在形式化之外的是论文以引用形式陈述的算法后端：Grassmann 图册上的 BPR 采样、输出表示界及有理提升的复杂度核算；完整位运行时间仍未解决，这些内容不属于 Lean 内核证明。$\Psi_{t,\omega}$ 自身的数学内容（它对 $W$ 的条件等价于 $W$ 的可行性）已形式化，接口定理的调用次数亦然。每个声明都只在内核中针对（`propext`、`Classical.choice`、`Quot.sound`）进行检查，而可计算的二分是无公理的；把 $\dim W=\dim\pi_1(W)$ 转成核条件的 Popov–Belevitch–Hautus 判据仍停留在论文层面。
2. *精确有理算术。* 附录 A 的实例由 `scripts/verify_paperII_example.py` 在精确有理算术中验证：它重算 $k=4$、$d_0=6$、$s_0=2$、$\ell=4$、式 (1) 的两个秩，以及束的行列式消失连同其 $64$ 个 $7$ 阶子式的最大公因式 $1$，还有进入式 (9) 的 $[U_0;V_0]$ 的秩；同一脚本还固定一个整数向量，某个 Lean 声明会把它重新检查为束在 $\lambda=0$ 处的核向量，因此两层不会彼此漂移。这排除了算术失误，但并不替代证明。
3. *外部算法后端。* FIND 的精确采样与输出表示使用 BPR 第二版 Theorem 13.11、Algorithm 13.2；Paper I 提供图册变量数、次数与系数高度。完整位运行时间尚未由该算术界推出，该后端也未在 Lean 中形式化。

Lean 开发与精确算术脚本构成位于 <https://github.com/Zhengshuji/q1-functional-observer> 的工件。在以引用形式调用的经典事实中，断言 1 背后的秩恒等式也在工件中得到证明（那里它在线性映射的层面上使用）；其余被引用的事实仅作为参考，并未形式化。

## 六、FIND 的构造：接口审计与新线索（讨论稿，未进论文）

**说明。** 本章不是论文正文：它记录第 4.2 节 FIND 接口的审计、外部采样文献核验与后续推导，尚未进入归档的 `paper/paper_II_minorder.tex`，也没有 Lean 覆盖。每条结论标注状态：*[已核对]* 表示本章给出证明或与既有条目逐条对上；*[待核实]* 表示依赖外部文献的界，本仓库未核；*[待完成]* 表示只有推导思路。

### 6.1 采样变量与多项式计数 [已核对]

FIND 的复杂度证明固定采用 Paper I 的 Grassmann 图册参数化。令 $m'=\dim\mathcal V-s_0\le2\ell-s_0$。对固定的商维数 $t$ 与坐标卡 $J$，未知量只有
\[
Y\in\mathbb R^{t\times(m'-t)},\qquad x\in\mathbb R^{2\omega},
\]
故实变量数为
\[
K=t(m'-t)+2\omega\le\frac{(m')^2}{4}+2\ell\le\ell^2+2\ell.
\]
Paper I 的系数窗口证书给出 $s=2\omega+O(1)=O(\ell)$ 个多项式，最大次数 $d=O(\ell)$；清除分母后的系数位长满足 $\beta\le8\times10^4n^9\mathcal L$。构造证书时先对两个 $k$ 列块右乘 Paper I Remark YS 的有理换基矩阵 $T_S$，再只保留 $S$ 的前 $\ell$ 个坐标；恢复观测器时回到未换基的 $2k$ 维图册矩阵。

作为对照，主元块变量 $X,G$ 与证书 $x$ 在消去指定行后有 $2t\omega+2\omega\le4\ell^2+2\ell$ 个变量；该参数化的方程计数不能直接替换图册系统的 $s=O(\ell)$。它不是本节 FIND 复杂度证明所采用的系统。

| 参数化 | 未知量 | 实变量数 | FIND 中是否使用 |
|---|---|---:|---|
| Grassmann 图册 | $Y,x$ | $t(m'-t)+2\omega\le\ell^2+2\ell$ | 是 |
| 主元块替代表示 | $X,G,x$（指定行已消去） | $2t\omega+2\omega\le4\ell^2+2\ell$ | 否 |

图册总数为 $\sum_t\binom{m'}t=2^{m'}\le4^\ell$。

### 6.2 关系表示：谱条件就是可控性 [已核对]

**引理 C.** 设 $W$ 可行（$W_0\subseteq W\subseteq\mathcal T$ 且满足式 (1)、式 (2)），$U=\pi_1(W)$，$a=\dim U$。则：

(i) $\pi_1(W)=\pi_2(W)=U$；记 $\mathcal B=\{b:(0,b)\in W\}$（垂直核），$\delta=\dim\mathcal B$，则 $\delta\ge1$；

(ii) 存在线性映射 $\Gamma:U\to U$，使

$$
W=\bigl\{(u,\ \Gamma u+b):\ u\in U,\ b\in\mathcal B\bigr\};
$$

(iii) $\pi_\lambda(W)=(\lambda I-\Gamma)U+\mathcal B$，故式 (2) 等价于

$$
\operatorname{rank}\bigl[\lambda I-\Gamma\ \ B\bigr]=a\quad\forall\lambda\in\mathbb C
$$

（$B$ 为 $\mathcal B$ 的基矩阵），也等价于 $(\Gamma,\mathcal B)$ 可控，即

$$
\operatorname{rank}\bigl[B\ \ \Gamma B\ \ \cdots\ \ \Gamma^{a-1}B\bigr]=a
\iff \det\bigl(\mathcal C(\Gamma,B)\,\mathcal C(\Gamma,B)^{\mathsf T}\bigr)>0 .
$$

> **证明要点**：式 (1) 给 $\pi_2(W)\subseteq\pi_1(W)$；式 (2) 在 $\lambda=0$ 处给 $\dim\pi_2(W)=\dim\pi_1(W)$（$\pi_0$ 与 $\pi_2$ 只差符号），故相等。取 $\pi_1|_W$ 的线性截面得 $\Gamma$；两个向量第一坐标相同则差落在核里，即 $(0,b)$，$b\in\mathcal B$。若 $\delta=0$，则 $\operatorname{rank}[\lambda I-\Gamma]=a$ 对每个 $\lambda$ 成立，但实矩阵 $\Gamma$ 必有特征值，矛盾；这与结构界 $a+1\le\dim W$ 一致。谱条件即 $\dim\pi_\lambda(W)=a$，其等价链条是 $\dim((\lambda I-\Gamma)U+\mathcal B)=a$ $\iff$ $\operatorname{rank}[\lambda I-\Gamma\ B]=a$ $\iff$ PBH 判据 $\iff$ Kalman 矩阵满行秩 $\iff$ Gram 行列式为正。

**推论。**

1. 命题 3 是 $\delta=1$ 的单输入特例：此时 $W=W(\Gamma,b)$，$b$ 是 $\Gamma$ 的循环向量，$\operatorname{rank}[\lambda I-\Gamma\ \ b]=a$ 就是可控性。
2. $\Gamma$ 只在 $U/\mathcal B$ 上有意义：$\Gamma'=\Gamma+BK$（$K:U\to\mathbb R^\delta$）给出同一个 $W$，且不改变可控性；因此真正的自由参数是商映射 $U\to U/\mathcal B$，维数 $a(a-\delta)$。
3. 谱条件从"对每个 $\lambda\in\mathbb C$ 的秩条件"变成一个 $a\times a$ 矩阵的秩条件，或一个严格多项式不等式 $\det(\mathcal C\mathcal C^{\mathsf T})>0$。这是 6.3 与 6.4 的基础。

### 6.3 excess 分层 [已核对]

设 $U_0=\pi_1(W_0)$、$V_0=\pi_2(W_0)$、$U_*=U_0+V_0$、$a_0=\dim U_*$。可行 $W$ 满足 $U_*\subseteq U\subseteq S$，故 $a_0\le a\le\ell$；又 $\delta\ge1$，且 $\dim W=a+\delta$。定义 excess

$$
\varepsilon := t_{\min}+s_0-a_0-1 .
$$

由 $t_{\min}=\dim W-s_0=a+\delta-s_0$ 得分解恒等式

$$
\varepsilon=(a-a_0)+(\delta-1)\ \ge 0 ;
$$

即"最小阶超过谱下界"的量精确分成两项：第一投影空间相对 $U_*$ 的扩张维数，以及垂直核超过一维的部分。

**取等情形。** $\varepsilon=0$ 当且仅当 $a=a_0$ 且 $\delta=1$，这正是命题 3 的图扩张（那里 $a_0=\operatorname{rank}[U_0;V_0]$）。

**参数化。** 令 $\alpha=a-a_0\in[0,\varepsilon]$，则 $a=a_0+\alpha$、$\delta=1+\varepsilon-\alpha$；$U$ 是 $S/U_*$ 的 $\alpha$ 维子空间，$\mathcal B$ 是 $U$ 的 $\delta$ 维子空间，商映射 $U\to U/\mathcal B$。自由参数数为

$$
N_{\rm rel}=\alpha(\ell-a_0-\alpha)+a^2-\delta^2 ;
$$

$\varepsilon=0$ 时 $N_{\rm rel}=a_0^2-1$（对照：直接写 $\Gamma$ 与 $b$ 是 $a_0^2+a_0$ 个参数）。

**图册数。** 对固定 $\alpha$，坐标卡数为 $\binom{\ell-a_0}{\alpha}\binom{a_0+\alpha}{1+\varepsilon-\alpha}$，故

$$
N_{\rm charts}(\varepsilon)=\sum_{\alpha}\binom{\ell-a_0}{\alpha}\binom{a_0+\alpha}{1+\varepsilon-\alpha}
\ \le\ (\varepsilon+1)(2\ell)^{\varepsilon+1}.
$$

**状态。** 恒等式、参数化与图册数已核对；把这三层写成半代数系统并给系数位长估计是 *[待完成]*，由此得到的 $\varepsilon$-敏感复杂度界（形如 $\operatorname{poly}(\mathcal L)(\varepsilon+1)(2\ell)^{\varepsilon+1}\exp(O(N_\varepsilon\log(\ell+2)))$）同样只是 *[待完成]*。

### 6.4 BPR 采样结果与位复杂度边界 [已核对／位界未完成]

应引用 BPR 第二版第 13 章 §13.1 “Finding Realizable Sign Conditions”，Theorem 13.11 与 Algorithm 13.2（Sampling）。该节位于第 466 页起；pp. 514--515 不是这一结果的正确页码。Springer 的第二版目录确认第 13 章为 “Existential Theory of the Reals”，第 13.1 节为 “Finding Realizable Sign Conditions”。

对 $s$ 个次数至多 $d$、系数位长至多 $\tau$ 的 $K$ 元整数多项式，Theorem 13.11 给出每个可实现符号条件的半代数连通分支采样，并给出采样点数和算术运算界；Algorithm 13.2 将采样点从无穷小扩张域转为原实数域中的实单变量表示。输出表示的次数和系数位长可由定理的量化界控制。因此它适用于含等式与严格不等式、可能奇异和低维的目标符号条件。

但必须区分三件事：

1. **算术运算数**：Theorem 13.11 的 $s^{K+1}d^{O(K)}$ 是系数环中的算术复杂度。
2. **输出表示大小**：单变量表示的次数和系数位长是显式输出大小界。
3. **完整位运行时间**：还需要证明 Algorithm 13.2 的全部中间整数位长及其位操作总数界。BPR §8.1 明确警告，算术运算数本身不能控制中间位长。

Paper I 对 FIND 图册系统给出
\[
K\le\ell^2+2\ell,\quad s=O(\ell),\quad d=O(\ell),\quad
\tau=\beta=\operatorname{poly}(\mathcal L).
\]
因此可严格推出 BPR 采样的算术运算数与输出表示大小均为
\[
\operatorname{poly}(\mathcal L)\exp(O(\ell^2\log(\ell+2))).
\]
再乘图册数 $4^\ell$、秩分支数 $\ell$ 及 OPT 调用数 $O(\log(\ell+2))$，参数指数不变。

**尚未关闭的步骤**是从 BPR 采样子程序的中间系数增长界推导端到端 bit operation 上界。不能仅凭输出表示系数位长界或算术运算数补上这一推导。因此本文将 FIND 的完整位复杂度保留为开放的算法核验问题，而不是声称它已与 DEC 的 bit complexity 同阶。

### 6.5 边界与待办

- **已完成**：FIND 的 Grassmann 图册参数化、目标符号条件、BPR 精确采样接口、输出单变量表示与有理提升。
- **已证明**：FIND 的算术运算数与显式输出表示大小具有 $\operatorname{poly}(\mathcal L)\exp(O(\ell^2\log(\ell+2)))$ 上界。
- **未完成**：端到端 bit complexity。需要对 Algorithm 13.2 调用的各子程序逐一给出中间系数位长及位操作总数的统一上界，再乘入图册和秩分支。
- **Lean 状态**：BPR 采样后端与其复杂度分析是外部算法引用，未在 Lean 中形式化。
- **后续研究**：6.3 的 excess 分层若要给出敏感复杂度界，还需将关系参数化系统化为半代数系统并控制系数位长。

### 6.6 形式化落点（Lean）

仓库里已有 `Q1Subspace.pi1/pi2/piLam`、`graphMap/graphExt` 与 `graphExt_pi1`、`graphExt_pi2_le`、`graphExt_piLam`、`graphExt_feasible`（`Q1Paper/PaperII/GraphExtension.lean`），6.2 的引理 C 正好是这条链的推广：把一维 $\mathcal B=\operatorname{span}\{b\}$ 换成任意子空间。建议新增一个模块，接口按下列顺序：

| 顺序 | 接口 | 内容 | 依赖 |
|---|---|---|---|
| 1 | `relationMap` | $(u,b)\mapsto(u,\Gamma u+b)$ 的线性映射 | `graphMap` 的推广 |
| 2 | `relationExt` | 其像，即 $W$ | — |
| 3 | `mem_relationExt` | 成员判定 | — |
| 4 | `relationExt_pi1` | $\pi_1(W)=U$ | `Q1Subspace.pi1` |
| 5 | `relationExt_pi2_le` | $\pi_2(W)\le U$ | `Q1Subspace.pi2` |
| 6 | `finrank_relationExt` | $\dim W=\dim U+\dim\mathcal B$ | `LinearMap.finrank_range` |
| 7 | `relationExt_piLam` | $\pi_\lambda W=(\lambda I-\Gamma)U+\mathcal B$ | `Q1Subspace.piLam`、`Submodule.map_sup` |
| 8 | `excess_identity` | $\varepsilon=(a-a_0)+(\delta-1)$ | 纯算术 |

第 7 条接上 PBH 与 Kalman 判据需要可控性理论（`Module.End`、`LinearMap.range` 的迭代、`Matrix` 的秩），这是本仓库目前没有的部分，按"只形式化关键核心"的原则可以暂缓；第 8 条只是维数记账，最省力。

**状态。** 上述接口尚未编译（本地暂缺 Lean 工具链，待 CI 或具备环境时落地）。也不该把 6.2–6.3 全部 Lean 化：按"只形式化关键核心"的原则，只有"关系表示 + 维数记账"这一层值得先做。

**与正文的关系。** 6.4 的核验结果已落实到第 4.2 节的 FIND 精确采样过程与算术模型推论 6；它不改变命题 1–3、定理 4、推论 5，也不增加 Lean 声明。正文的采样变量与多项式数统一采用 Grassmann 图册参数化，主元块参数化只作为对照。

## 附录 A 一个被更正的在先数值

我们在 [2] 第 VII 节的实例上运行该过程，该实例有 $n=8$、$p=2$，且

$$
\begin{gathered}
C=\begin{bmatrix}-2&-2&2&-2&-1&0&1&-3\\ 0&0&1&2&2&3&-1&-2\end{bmatrix},\\
L_0=\begin{bmatrix}-2&-1&-2&-3&-1&3&2&0\\ 1&-1&-2&1&0&2&0&1\end{bmatrix},
\end{gathered}
$$

以及

$$
A=\begin{bmatrix}
0&1&0&1&0&0&0&0\\
0&-1&1&0&0&0&0&-1\\
1&0&-1&1&0&0&1&-1\\
-1&-1&0&-2&0&0&0&0\\
0&0&0&0&-2&0&0&1\\
0&0&0&0&0&-2&1&0\\
0&0&0&0&0&-1&-2&1\\
0&0&0&0&0&0&1&-2
\end{bmatrix}.
$$

2.4 节的压缩给出 $k=\dim\ker[C;CA]=4$、$d_0=\operatorname{rank}[N\ AN]=6$、$s_0=\dim\operatorname{row}(L_0M)=2$，并且按式 (6) 的记号 $S=\operatorname{row}(AN)=\mathbb R^4$、$\ell=4$。这里 $\ell=k$，所以子空间归约是空的，该例的内容仅是证书本身；在 $r=2$ 时坐标数已经是 $\kappa_{\rm obs}=rd_0=12$，而配套论文的参数是 $\ell=4$。

在 $t=2$ 处，即阶 $q=r_0+t=4$，[8] 的判定过程接受。一个显式见证是四行观测器矩阵 $L=[L_0;R]$，其中

$$
R=\begin{bmatrix}
-\tfrac{42919}{32067} & -\tfrac{55096}{10689} & 1 & 0 & 0 & 0 & 0 & 0\\
\tfrac{3283}{4581} & \tfrac{118}{1527} & 0 & 1 & 0 & 0 & 0 & 0
\end{bmatrix}.
$$

对该矩阵有

$$
\operatorname{rank}[L;CA;C]=7=\operatorname{rank}[LA;L;CA;C],
$$

这正是式 (1)。束 $[\lambda L-LA;\,CA;\,C]$ 是 $8\times8$ 的；它的全部 $64$ 个 $7\times7$ 子式都非零且最大公因式为 $1$，而它的行列式消失，故对每个 $\lambda\in\mathbb C$ 其秩为 $7$，这正是式 (2)。因此 $\mathrm{DEC}(4)$ 成立，且对该实例 $q_{\min}\le4$。

我们记录到，[2] 第 VII-B 节把该实例报告为在阶 $4$ 处不可行，因而把 $\{5,6\}$ 报告为其阶谱。上面的 $L$ 是满足两条条件的四行见证，故*该报告有误*。我们不指出这一差异的来源：要指出它就得重现那里所用的枚举并定位出故障的分支，而我们没有这样做。显式见证已足以驳倒所报告的阶四处不可行，这就是我们所使用的全部；本文其他内容都不依赖这一差异，因为 [2] 的刻画只用于零空间矩阵的存在性，而见证就提供了这样一个矩阵。

**两个过程在本实例上的运行。** 记 $M=[N\ AN]$，并对被接受的 $L$ 记 $H=LN$、$H_A=LAN$。

*OPT。* 取 $Q=6$ 的算法 1 计算 $\mathrm{DEC}(6)$，它可行，故答案是有限的；搜索区间为 $[0,\min(4,2\ell)]=[0,4]$。$t=2$ 处即阶 $4$ 的调用就是上面的证书，它接受。$t=0$ 处即 $L=L_0$ 的调用拒绝：对 $L_0$ 有 $\operatorname{rank}[L_0;CA;C]=6$，但 $\operatorname{rank}[L_0A;L_0;CA;C]=7$，故式 (1) 不成立。在 $t=1$ 处即阶 $3$，不存在可行 $W$，而命题 2 无需任何谱检验就判定了这一点：$W_0$ 的两个分块是 $U_0=L_0N$ 与 $V_0=L_0AN$，满足 $\operatorname{rank}U_0=2$ 且 $\operatorname{rank}[\,U_0;\,V_0\,]=3$，故式 (9) 给出 $t\ge3-2+1=2$，即每个可行 $W$ 的商维数至少为 $2$。（$t=1$ 的候选会有 $\dim W=3$，由断言 4 迫使 $\omega=2$，从而 $U=U_0\supseteq V_0$，而这不成立。）因此没有任何候选使 $\mathrm{DEC}(3)$ 成立，而 $\mathrm{DEC}(4)$ 由上面的证书成立，于是 $q_{\min}=4$ 对该实例成立：文献 [2] 第 VII 节所报告的数值 $5$ 不是 $q_{\min}$。

*FIND。* 对被接受的 $L$，子空间 $W=\operatorname{row}[H\ H_A]$ 是四维的，$W_0$ 是二维的，故 $t=\dim(W/W_0)=2$；此外 $W_0\subseteq W$，且两个自由行的行 $r_1M$ 与 $r_2M$ 连同 $W_0$ 的两行张成 $W$，即 $\dim W=4$、$\dim W_0=2$、$\operatorname{rank}[\,W_0;\,r_1M;\,r_2M\,]=4$。因此过程 FIND 的第 2 步由 $u_i=r_i$ 实现，第 3 步补上 $Q-r_0-t=6-2-2=2$ 个零行；只有第 1 步在此未被演练，因为见证 $W$ 是直接找到的，而不是通过求解代数系统得到的。

关于 $U_0$ 与 $[U_0;V_0]$ 的两次精确秩计算就是阶 $3$ 处论证的全部；它们由随工件归档的脚本重现，连同上面所用的秩与子式计算。

## 参考文献

1. J. A. Fernando. A minimum-order functional observer beyond the Darouach and Luenberger constructions. arXiv:2609.33615, 2026 (preprint).
2. J. A. Fernando. Complete characterization of minimum-order functional observers from Darouach to Luenberger. arXiv:2609.37992, 2026 (preprint).
3. J. A. Fernando, H. Trinh, L. Jennings. Functional observability and the design of minimum order linear functional observers. *IEEE Trans. Automat. Control* 55(5):1268–1273, 2010.
4. R. A. Horn, C. R. Johnson. *Matrix Analysis*. 2nd ed. Cambridge University Press, 2013.
5. M. Darouach, J. A. Fernando. On functional observability and functional observer design. *Automatica*, vol. 173, Art. no. 112115, 2025, doi: 10.1016/j.automatica.2025.112115.
6. S. Basu, R. Pollack, M.-F. Roy. *Algorithms in Real Algebraic Geometry*, 2nd ed. Berlin, Germany: Springer, 2006, Algorithms and Computation in Mathematics, vol. 10.
7. S. Lang. *Algebra*. Revised 3rd ed. Graduate Texts in Mathematics 211, Springer, 2002.
8. Deciding functional observer feasibility: compression, certificates, and parameterized algorithms. Companion manuscript, 2026. Cited for the decision procedure, its finite certificate and its complexity bounds.
9. S. Basu, R. Pollack, M.-F. Roy. *Algorithms in Real Algebraic Geometry*, 3rd ed. Berlin, Germany: Springer, 2016, Algorithms and Computation in Mathematics, vol. 10.
10. J. Elliott, M. Giesbrecht, É. Schost. Bit complexity for computing one point in each connected component of a smooth real algebraic set. *J. Symbolic Comput.*, vol. 120, pp. 72–97, 2023, doi: 10.1016/j.jsc.2022.08.010.
