# 判定函数观测器的可行性：压缩、证书与参数化算法

*Deciding functional observer feasibility: compression, certificates, and parameterized algorithms*

> 本文是 Paper I 的中文汇报版，**以英文 `paper/paper_I_dec.tex` 与对应 PDF 为准**：结论、编号、假设与限定均跟随英文稿，证明只保留思路，Lean 声明见各条；英文稿更新时本文在同一 commit 同步，或在本节标注 stale。新增或修正的内容会标在文中。

## 一、概述

**问题。** 给定线性系统 $\dot x=Ax$、$y=Cx$、指定的观测器行 $L_0$ 与阶 $q$，问是否存在自由分块 $R$，使 $L=[L_0;R]$ 同时满足两条秩条件：(1) 代数条件（行包含），(2) 谱条件（束 $\lambda L-LA$ 常秩）。这就是判定问题 $\mathrm{DEC}$；它的优化版（最小阶）与构造版在姊妹篇中处理。已有工作 [1–4] 给出了完整刻画，但没有给出任何运行时间界或位复杂度界：它们用 Grassmann 坐标卡逐个检验条件，每张卡有 $(n-p-q)(q-r)$ 个参数，而卡数随 $n$ 增长，所以既不能推出固定阶下的多项式时间，也给不出一个能控制代价的量。

**做法（一条链）。** 两条条件只通过 $L$ 与 $LA$ 在公共核 $K_0=\ker[C;CA]$ 上的限制起作用，得到压缩块 $H=LN$、$H_A=LAN$；两条条件于是变成"行包含 + 束 $\lambda H-H_A$ 常秩"。自由行进一步只通过子空间 $W=\operatorname{row}[H\ H_A]$ 起作用，未知量从 $r\times n$ 的 $R$ 变成一个满足 $W_0\subseteq W\subseteq\mathcal T$ 的 $W$。谱条件（逐点秩条件）再用极大子式的最大公因式表示，化归为一次线性系统相容性，最终化归为一个 $2\omega\times2\omega$ 的 Gram 矩阵条件；该 Gram 矩阵经 Cauchy–Binet 压缩后只由 $\ell=\operatorname{rank}(AN)$ 控制，与**原 $q\times k$ 铅笔的 $\omega\times\omega$ 子式**个数无关，因此那些子式不需要被枚举；固定阶的窗口构造可以使用约化 $q\times\omega$ 铅笔的 $\omega$ 阶极大子式，其个数 $\binom{q}{\omega}$ 在固定阶下无害。

**主要结论。**

1. **压缩与子空间归约**（第 3 章）。式 (1)(2) 等价于 $\operatorname{row}H_A\subseteq\operatorname{row}H$ 与 $\operatorname{rank}(\lambda H-H_A)=\omega$（断言 2）；后者又等价于 $\pi_2(W)\subseteq\pi_1(W)$ 与 $\dim\pi_\lambda(W)=\dim\pi_1(W)$（断言 5）。可行的 $W$ 满足 $\omega+1\le\dim W\le2\omega$（断言 6），因此商维数 $t=\dim(W/W_0)$ 至多 $2\ell$，搜索空间有限。
2. **有限证书**。式 (2) 等价于一个窗口矩阵的行包含条件，又等价于相应的 Gram 系统有实解（断言 11）；对归约后列满秩的束，判据形式相同，且因子矩阵已被消去（断言 12）。
3. **固定阶**。算法 1 在 $\mathcal L^{O(q^2)}$ 次位运算内判定 $\mathrm{DEC}(q)$（定理 1）。因此 $\mathrm{DEC}$ 关于 $q$ 是 XP 的，而非固定参数可解。
4. **固定参数**。算法 2 在 $\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)$ 次位运算内判定 $\mathrm{DEC}$（定理 2）。指数因子只依赖 $\ell=\operatorname{rank}(AN)$，不依赖自由行数 $r$；而坐标卡参数化给出的计数 $\kappa_{\rm obs}=r\,d_0$ 随 $r$ 增长，这是两条路线的本质差别。
5. **特殊情形与判定地位**。无自由行（$r=0$）时存在 $\operatorname{poly}(n,\mathcal L)$ 的精确判定（命题 4）；$\mathrm{DEC}$ 及其有限阈值版本 $\mathrm{MINDEC}$ 属于实数的存在理论 $\exists\mathbb R$（定理 5）。

**边界。** 本文不声称 $\mathrm{DEC}\in\mathrm P$、不声称 $\exists\mathbb R$ 完全，也不给任何硬度结论；两个参数在无限制问题中都不受界，故上述上界与三种可能结局（多项式时间、$\exists\mathbb R$ 完全、中间的参数化分类）都相容。复杂度核算、Cauchy–Binet 压缩的系数估计以及部分规模界是论文层面的，Lean 核验的是代数恒等式与坐标卡点的等价性（第 5 章逐条列出）。

**本系列中的位置。** 这是同一设计问题三篇论文中的第一篇，且是自足的：下文每个陈述都只由系统数据推出，
没有任何一节把后两篇的结论当作自己的假设或证明依据。第二篇以这里的判定过程为接口，研究最小阶；
第三篇固定压缩行空间，研究自由行的纤维。后两篇在本篇的框架上增加结果，不进入本篇的论证。


## 二、问题与记号

### 2.1 问题

考虑线性时不变系统

$$
\dot x=Ax,\qquad y=Cx,\qquad z=L_0x,
$$

其中 $A\in\mathbb Q^{n\times n}$，$C\in\mathbb Q^{p\times n}$ 取行满秩（$p=\operatorname{rank}C$），$L_0\in\mathbb Q^{r_0\times n}$。输入项与本文的判定问题无关，故略去。观测器阶 $q$ 满足 $r_0\le q\le n$，自由行数 $r=q-r_0$；观测器行为分块

$$
L=\begin{bmatrix}L_0\\R\end{bmatrix}\in\mathbb R^{q\times n},\qquad R\in\mathbb R^{r\times n},
$$

其中 $L_0$ 固定，$R$ 的 $r$ 行称为*自由行*，$L$ 的 $q$ 行称为*观测器行*。只考虑实观测器。

**定义（可行性）** 称 $L$ 可行，当且仅当

$$
\operatorname{rank}\begin{bmatrix}LA\\ L\\ CA\\ C\end{bmatrix}
=\operatorname{rank}\begin{bmatrix}L\\ CA\\ C\end{bmatrix},
\tag{1}
$$

$$
\operatorname{rank}\begin{bmatrix}\lambda L-LA\\ CA\\ C\end{bmatrix}
=\operatorname{rank}\begin{bmatrix}L\\ CA\\ C\end{bmatrix},
\quad \forall\lambda\in\mathbb C.
\tag{2}
$$

式 (1) 是代数条件，式 (2) 是谱条件（文献 [1] 记作 (5a)(5b)）；式 (2) 要求对每个复 $\lambda$ 成立，特别地要求在每个有限特征值处成立。

**三个问题。**

- **判定** $\mathrm{DEC}$：输入 $(A,C,L_0,q)$，问是否存在可行的 $R$。这是本文研究的问题。
- **优化** $\mathrm{OPT}$：求最小可行阶 $q_{\min}=\min\{q:\mathrm{DEC}(q)\}$。
- **构造** $\mathrm{FIND}$：在 $q=q_{\min}$ 处给出一个见证 $R$。

阈值问题是有限析取

$$
\mathrm{MINDEC}(Q)=\bigvee_{q=r_0}^{\min(Q,n)}\mathrm{DEC}(q).
\tag{3}
$$

本文只处理 $\mathrm{DEC}$。关于 $q$ 的单调性（断言 7）在本文证明：固定参数算法要用零行补齐自由块，正是靠它；$\mathrm{OPT}$、$\mathrm{FIND}$ 以及使它们可处理的饱和性质在姊妹篇中证明。

**已有界。** 设 $q_0$ 为文献 [3, 4] 的代数下界，即能使式 (1) 成立的最小阶，它由函数可观测性指数经贪心秩递推在多项式时间内算出。每个可行阶都满足 $q\ge q_0$，而最小可行阶满足

$$
q_0\le q_{\min}\le n_0-p,\qquad n_0=\operatorname{rank}\bigl[C;CA;\dots;CA^{n-1}\bigr],
\tag{4}
$$

其中可观测对满足 $n_0=n$。式 (4) 的**上界**需要独立假设 $\operatorname{rank}[C;L_0]=p+r_0$：去掉它上界会失效（姊妹篇给出 $p=1$、$r_0=2$、$n_0=2$、$q_{\min}=2>n_0-p=1$ 的例子）。在该假设下，(4) 只对 $q_{\min}$ 有效：谓词关于 $q$ 单调（断言 7），所以一旦某个不超过 $n_0-p$ 的阶可行，更大的阶都可行。

**复杂度模型。** 输入的有理数以二进制编码，$\mathcal L$ 为输入的总位长，且 $n,p,q\le\mathcal L$；自由分块 $R$ 不属于输入数据，不计入 $\mathcal L$。代价按位运算计，个别地方同时报告算术运算数。

**三种秩。** 矩阵束的一般秩 $\operatorname{rank}_{\mathbb C(\lambda)}P$ 是它在有理函数域上的秩；逐点秩指某个 $\lambda_0$ 处的 $\operatorname{rank}P(\lambda_0)$；当逐点秩在每个 $\lambda\in\mathbb C$ 处都等于一般秩时，称束*常秩*。极大子式指 $\omega\times\omega$ 子式，其中 $\omega$ 是一般秩。有理系数的最大公因式在 $\mathbb C[\lambda]$ 中为非零常数当且仅当在 $\mathbb Q[\lambda]$ 中为非零常数，这一等价性下文不再说明地使用。

### 2.2 符号表

下表只列**全局符号**及其唯一含义；命题和证明内部的局部符号在陈述处就地定义，不与全局符号混用。

| 符号 | 含义 | 取值 / 备注 |
|---|---|---|
| $n$ | 状态维数 | |
| $p=\operatorname{rank}C$ | 输出行数 | $C$ 取行满秩，$p\le n$ |
| $r_0$ | 指定观测器行数 | $L_0$ 的行数 |
| $q$ | 观测器阶 | $r_0\le q\le n$ |
| $r=q-r_0$ | 自由行数 | |
| $A,C,L_0$ | 系统、输出矩阵与指定行 | 有理数据，$C\in\mathbb Q^{p\times n}$，$L_0\in\mathbb Q^{r_0\times n}$ |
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
| $m$ | $\dim(\mathcal T/W_0)$ | $m=d_0-s_0$ |
| $t$ | 商维数 $\dim(W/W_0)$ | 可行时 $t\le r$ |
| $\pi_1,\pi_2,\pi_\lambda$ | 投影 $\mathbb R^{2k}\to\mathbb R^k$ | $\pi_1(h,g)=h$，$\pi_2(h,g)=g$，$\pi_\lambda(h,g)=\lambda h-g$ |
| $\mathcal V,m'$ | 容许环境空间 $\mathcal T\cap(S\times S)$ 及其商维数 | $m'=\dim\mathcal V-s_0$ |
| $\kappa_{\rm obs}$ | 自由行的坐标数 $r\,d_0$ | 随 $r$ 增长，不是参数 |
| $D$ | 满足 $\ker D=\mathcal T$ 的矩阵 | 第 3.4 节 |
| $q_0,n_0$ | 代数下界、可观测性指标 | 式 (4) |
| $q_{\min},t_{\min}$ | 最小可行阶、最小商维数 | 姊妹篇 |
| $\mathcal L$ | 输入的总位长 | 位模型，$R$ 不计入 |
| $\mathrm{DEC},\mathrm{OPT},\mathrm{FIND},\mathrm{MINDEC}$ | 判定、优化、构造、阈值问题 | 2.1 |

本表只收**全局符号**：输入数据、归约对象和问题名。命题或证明内部的局部符号（例如某条断言里任意的矩阵、中间向量、子式编号）在陈述处就地定义，不进入本表；局部符号与表中符号同名时，以该陈述的局部定义为准——例如断言 1 中任意的 $P$、$M$ 与全局的 $P(\lambda)$、$M=[N\ AN]$ 无关。

## 三、归约与证书

本章把判定问题逐步搬到一个有限维、可枚举的对象上：3.1 压缩到公共核，3.2 给自由行以坐标，3.3 把未知量换成子空间 $W$，3.4 把谱条件换成有限多个多项式方程。

### 3.1 压缩与束判据

**断言 1**（秩恒等式）

设 $P\in\mathbb C^{m\times n}$，$N_P\in\mathbb C^{n\times r}$ 的列构成 $\ker P$ 的一组基。则对任意 $M\in\mathbb C^{p\times n}$，

$$
\operatorname{rank}\begin{bmatrix}P\\ M\end{bmatrix}
=\operatorname{rank}P+\operatorname{rank}(MN_P).
\tag{5}
$$

> **思路**：令 $f(x)=xN_P$，则 $\ker f=\operatorname{row}P$，而 $\operatorname{row}(MN_P)$ 是 $f$ 在 $\operatorname{row}M$ 上的像，秩–零化度定理即得。
> **Lean**：`rank_vstack_add_rank_mul`

**断言 2**（压缩与束判据）

设 $H=LN$、$H_A=LAN$、$\omega=\operatorname{rank}H$。则：

(i) 式 (1) 成立当且仅当 $\operatorname{row}H_A\subseteq\operatorname{row}H$；

(ii) 若式 (1) 成立，则存在 $F\in\mathbb R^{q\times q}$ 使 $H_A=FH$；

(iii) 式 (2) 成立当且仅当

$$
\operatorname{rank}(\lambda H-H_A)=\omega,\qquad\forall\lambda\in\mathbb C ;
\tag{6}
$$

若式 (1) 也成立，则 $P(\lambda)=(\lambda I-F)H$，该条件等价于 $P$ 的 $\omega\times\omega$ 极大子式没有公共复根，也等价于它们在 $\mathbb C[\lambda]$ 中的最大公因式是非零常数；

(iv) 若式 (1)(2) 均成立，则 $\operatorname{rank}H_A=\operatorname{rank}H$。

> **思路**：取 $P_0=[C;CA]$ 与 $N$，对堆叠矩阵反复用式 (5)，把每个堆叠秩换成 $\operatorname{rank}P_0$ 加一个压缩块的秩，剩下的只是读出得到的行包含关系并传播到 $\lambda H-H_A$ 上。(iii) 的"极大子式无公共复根"用 $\operatorname{row}P(\lambda)\subseteq\operatorname{row}H$ 与 $\operatorname{rank}P(\lambda)\le\omega$：(iv) 则在 $\lambda=0$ 处取 $P(0)=-H_A$。
> **Lean**：`DEC_iff_compressed`

### 3.2 可达行对与有效维数

$R$ 的每个自由行 $r_i\in\mathbb R^{1\times n}$ 确定压缩对中的一行 $(H_i,(H_A)_i)=r_i\,[N\ \ AN]\in\mathbb R^{1\times 2k}$；所有可达行对构成子空间

$$
\mathcal T=\operatorname{row}[N\ \ AN]\subseteq\mathbb R^{1\times2k},\qquad d_0=\dim\mathcal T=\operatorname{rank}[N\ \ AN].
$$

取 $\mathcal T$ 的一组有理基，每个可达行对就由 $d_0$ 个实坐标唯一确定。

**断言 3**（可达行对与有效维数）

每个自由行对都落在 $\mathcal T$ 中；$r$ 个自由行由

$$
\kappa_{\rm obs}=r\,d_0
\tag{7}
$$

个坐标给出。此外，当 $r\ge1$ 时

$$
k\le d_0\le rd_0=\kappa_{\rm obs}.
\tag{8}
$$

> **思路**：$N$ 列满秩给出 $k=\operatorname{rank}N\le\operatorname{rank}[N\ AN]=d_0$，再由 $r\ge1$ 得 $d_0\le rd_0$。$\kappa_{\rm obs}$ 是坐标计数而非某个像的维数，许多 $R$ 给出相同的行对。
> **Lean**：`claim3_attainable`

**注记 1**（基不变性）

若 $N\mapsto NQ$（$Q$ 非奇异），则 $[N\ AN]\mapsto[N\ AN]\operatorname{diag}(Q,Q)$，故 $\mathcal T$、$d_0$、$\kappa_{\rm obs}$ 都不变，自由行坐标只经历非奇异变换 $r_i\mapsto r_i\operatorname{diag}(Q^{-1},Q^{-1})$。

> **思路**：右乘非奇异矩阵保持行空间与秩。
> **Lean**：论文层面，无对应声明。

### 3.3 子空间归约

自由行只通过压缩对的行空间进入两条条件。令

$$
W=\operatorname{row}[H\ H_A]\subseteq\mathbb R^{2k},\qquad W_0=\operatorname{row}(L_0M)\subseteq W\subseteq\mathcal T=\operatorname{row}M,
$$

$$
\begin{gathered}
d_0=\dim\mathcal T,\qquad s_0=\dim W_0,\qquad m=d_0-s_0,\\
\ell=\operatorname{rank}(AN)\le k,\qquad S=\operatorname{row}(AN)\subseteq\mathbb R^k ,
\end{gathered}
\tag{10}
$$

其中 $\ell$ 可在多项式时间内算出（$N$ 由精确有理消元得到，$\ell$ 是 $AN$ 的秩）。由于式 (2) 对复 $\lambda$ 量化，$\pi_\lambda$ 作用于复化 $W_{\mathbb C}\subseteq\mathbb C^{2k}$，维数在 $\mathbb C$ 上计算；实矩阵在 $\mathbb R$ 与 $\mathbb C$ 上秩相同。

**断言 4**（夹逼与可实现性）

对 $L=[L_0;R]$ 有 $W_0\subseteq W\subseteq\mathcal T$ 且 $\dim(W/W_0)\le r$。反之，每个具备这三条性质的子空间 $W$ 都可由某个自由分块实现：取 $t=\dim(W/W_0)$，前 $t$ 行为 $W/W_0$ 一组基的原像，其余 $q-r_0-t$ 行为零。

> **思路**：正向由 $W=W_0+\operatorname{row}(RM)$ 与 $\dim(W/W_0)\le\operatorname{rank}(RM)\le r$；反向用 $u\mapsto uM$ 满射到 $\mathcal T$，把基的原像排成行。
> **Lean**：`claim4_sandwich`（正向）、`claim4_converse`（反向）

**断言 5**（两个条件只依赖于 $W$）

式 (1) 成立当且仅当 $\pi_2(W)\subseteq\pi_1(W)$；式 (2) 成立当且仅当对每个 $\lambda\in\mathbb C$ 有 $\dim\pi_\lambda(W)=\dim\pi_1(W)$。

> **思路**：由断言 2(i)，$\operatorname{row}H_A\subseteq\operatorname{row}H$ 就是 $\pi_2(W)\subseteq\pi_1(W)$；由断言 2(iii) 与 $\operatorname{rank}H=\omega$，常秩条件就是 $\dim\pi_\lambda(W)=\dim\pi_1(W)$。
> **Lean**：`claim5_conditions_depend_on_W`

**断言 6**（结构界）

设 $W$ 可行且 $\omega=\dim\pi_1(W)>0$。则

$$
\omega+1\le\dim W\le2\omega .
\tag{11}
$$

> **思路**：上界：$\lambda=0$ 时 $\pi_1(W)=\pi_2(W)=U$，故 $W\subseteq U\times U$，$\dim W\le2\omega$。下界：若 $\dim W=\omega$，则 $W$ 是某线性映射 $F:U\to U$ 的图像；在 $\mathbb C$ 上 $F_{\mathbb C}$ 有特征值 $\lambda_0$，使 $\pi_{\lambda_0}(W)=(\lambda_0I-F)U$ 的维数小于 $\omega$，与断言 5 矛盾。$\omega>0$ 正是为了取到特征值。
> **Lean**：`claim6_struct`

**投影落在 $S$ 中。** 对可行的 $W$，断言 2(iv) 与 2(i) 给出 $\pi_1(W)=\pi_2(W)=\operatorname{row}H_A\subseteq\operatorname{row}(AN)=S$。正是这一包含使每个可行对象都能用 $S$ 的 $\ell$ 个坐标写出：它既是 3.4 节 Cauchy–Binet 压缩的前提，也是 4.2 节坐标卡坐标的前提。

**注记 2**（到 $S$ 的坐标变换）

取 $S$ 的一组有理基并扩充为 $\mathbb R^k$ 的基，令 $Y_S$ 为基变换矩阵，使 $X\mapsto XY_S$ 把 $S$ 的坐标排在最前。右乘 $Y_S$ 保持秩与行空间之间的包含、相等关系，故断言 5 与断言 6 在新坐标下逐字成立，且涉及的对象都落在 $\mathbb R^\ell$ 中；$Y_S$ 的元素位长为 $\operatorname{poly}(\mathcal L)$。

> **思路**：右乘非奇异矩阵是行空间之间的可逆线性变换，保持包含与维数；$Y_S$ 由对 $AN$ 作列消元得到。
> **Lean**：论文层面，无对应声明。

**断言 7**（单调性）

$q<n$ 时 $\mathrm{DEC}(q)\Rightarrow\mathrm{DEC}(q+1)$。

> **思路**：给 $R$ 添一个零行，$L$、$LA$、$\lambda L-LA$ 各添一个零行，$H$、$H_A$ 与两条条件中的秩都不变。
> **Lean**：`claim7_DEC_succ`

### 3.4 有限证书

谱条件式 (2) 是对所有复 $\lambda$ 的量词，3.4 节把它换成有限多个多项式方程，分三步：对秩为 $\omega$ 的分块作主元分解；把"存在行系数"写成一次线性系统的相容性；把该相容性压缩成 Gram 矩阵，使规模只由 $\ell$ 控制。

**主元分解。** 设 $\omega>0$。取主元指标集 $J_p\subseteq[k]$，$\lvert J_p\rvert=\omega$，使 $X=H_{:,J_p}\in\mathbb R^{q\times\omega}$ 列满秩，则

$$
H=XB,\qquad B_{:,J_p}=I_\omega,\qquad
H_A=GB,\qquad P(\lambda)=(\lambda X-G)B,
\tag{12}
$$

其中 $G=FX$。反过来，若 $H_A=GB$ 且 $X_LX=I_\omega$，则 $F=GX_L$ 满足 $FH=H_A$。$B$ 的已知元素可由 $B_{:,J_p}=I_\omega$ 消去，剩下的未知元素 $b$ 受两类约束：**目标约束**（指定行的 $X_iB=h_i^0$、$G_iB=g_i^0$）与**结构约束** $D[(X_iB)^{\mathsf T};(G_iB)^{\mathsf T}]=0$（$\ker D=\mathcal T$）；合起来是一个标准线性系统

$$
\mathcal M(X,G)\,b=c(X,G).
\tag{15}
$$

进入证书的对象规模如下；最后一行正是"证书由 $\omega$ 控制、而非由极大子式个数控制"的原因。

| 对象 | 规模 | 界 |
|---|---|---|
| 主元分块 $X$ | $q\times\omega$ | $\omega\le k$ |
| 第二分块 $G$ | $q\times\omega$ | $\omega\le k$ |
| 证书向量 $x$ | $2\omega$ | $\omega\le k$ |
| 子式的窗口系数 | $\lvert\text{monomials}\rvert$ | 关于 $\lambda$ 次数 $\le\omega$ |
| Gram 矩阵 $Z^{\mathsf T}Z$ | $2\omega\times2\omega$ | 与 $\binom{k}{\omega}$ 无关 |

**断言 8**（秩相容性）

对实矩阵 $M,c$，$\exists b:\ Mb=c$ 当且仅当

$$
\operatorname{rank}(MM^{\mathsf T})=\operatorname{rank}(MM^{\mathsf T}+cc^{\mathsf T}).
\tag{16}
$$

等价地，令 $\Gamma=MM^{\mathsf T}$、$\Gamma'=MM^{\mathsf T}+cc^{\mathsf T}$，

$$
\bigvee_{t=0}^{d_1}\bigl[e_t(\Gamma)>0\wedge e_{t+1}(\Gamma)=0\wedge e_{t+1}(\Gamma')=0\bigr],
\tag{17}
$$

其中 $d_1$ 是 $M$ 的行数与列数的较小者，$e_j$ 是特征值的第 $j$ 个初等对称多项式（超规模时取 $0$）。

> **思路**：$Mb=c$ 有解当且仅当 $\operatorname{rank}[M\ c]=\operatorname{rank}M$，而 $\operatorname{im}(MM^{\mathsf T})=\operatorname{im}M$、$\operatorname{im}(MM^{\mathsf T}+cc^{\mathsf T})=\operatorname{im}[M\ c]$；对半正定 $\Gamma$ 有 $e_j(\Gamma)>0\iff\operatorname{rank}\Gamma\ge j$，故析取式在 $t=\operatorname{rank}\Gamma$ 处成立。
> **Lean**：`claim8_rank_consistency`（秩形式）、`claim8_disjunction`（析取形式）

**谱归约。** 由于 $B$ 行满秩，$\operatorname{rank}P(\lambda)=\operatorname{rank}(\lambda X-G)$，故式 (2) 等价于 $\operatorname{rank}(\lambda X-G)=\omega$ 对每个 $\lambda$ 成立。之后的证书只针对束 $\lambda X-G$。

**断言 9**（Bézout 次数界）

设 $\omega\ge1$，$s\ge1$，$f_1,\dots,f_s\in\mathbb R[\lambda]$ 的次数至多 $\omega$ 且无公共复根。则存在**实**多项式 $g_i$，$\deg g_i<\omega$，使

$$
\sum_i g_i f_i=1 .
\tag{19}
$$

> **思路**：先处理某个 $f_j$ 为非零常数的情形。否则避开有限多个超平面选取组合 $b$，使 $h=\sum b_if_i$ 与任一 $g=\sum a_if_i$ 互素且在 $g$ 的根处不为零；对 $(g,h)$ 用带次数界的两多项式 Bézout 恒等式，再按 $f_i$ 展开。结论中 $g_i$ 必须是实的，因为后面要在 $\mathbb R$ 上解实系数方程组，复乘子给不出实代数证书。
> **Lean**：`exists_bezout_family_real`

**断言 10**（次数窗口关系）

设 $\omega\ge1$，$f_i\in\mathbb R[\lambda]$ 次数至多 $\omega$，$c_{i,a}$ 为 $\lambda^a$ 的系数（越界取 $0$），$Z$ 是以 $(i,j)$（$0\le j<\omega$）为行、以 $t=0,\dots,2\omega-1$ 为列、满足 $Z_{(i,j),t}=c_{i,t-j}$ 的矩阵。记 $\operatorname{coef}(p)$ 为次数至多 $2\omega-1$ 的多项式 $p$ 在基 $1,\lambda,\dots,\lambda^{2\omega-1}$ 下的系数向量，则

$$
\operatorname{row}Z=\Bigl\{\operatorname{coef}\Bigl(\textstyle\sum_i g_if_i\Bigr):\ \deg g_i<\omega\Bigr\}.
\tag{20}
$$

> **思路**：$Z$ 的第 $(i,j)$ 行就是 $\operatorname{coef}(\lambda^jf_i)$；对权重 $y_{i,j}$ 取线性组合即得任一 $\deg g_i<\omega$ 的组合，反之亦然；$\deg(\lambda^jf_i)\le2\omega-1$ 使截断自动成立。
> **Lean**：`rowSpace_windowMatrix_eq_windowSet`、`mem_rowSpace_iff_exists_window`

**断言 11**（Gram 证书）

设 $\omega=\operatorname{rank}H\ge1$，式 (1) 成立，$f_i$ 为 $P(\lambda)$ 的极大子式，$Z$ 为按断言 10 由它们构造的窗口矩阵，$e_0=(1,0,\dots,0)^{\mathsf T}\in\mathbb R^{2\omega}$。则

$$
\text{式 (2)}\iff e_0^{\mathsf T}\in\operatorname{row}Z
\iff\exists x\in\mathbb R^{2\omega}:\ Z^{\mathsf T}Zx=e_0 .
\tag{21}
$$

> **思路**：$e_0^{\mathsf T}=\operatorname{coef}(1)$，故 $e_0^{\mathsf T}\in\operatorname{row}Z$ 等价于存在 $\deg g_i<\omega$ 的 Bézout 表示 $\sum g_if_i=1$，即 $f_i$ 无公共复根。最后一步用实矩阵的 $\operatorname{row}Z=\operatorname{im}Z^{\mathsf T}=\operatorname{im}(Z^{\mathsf T}Z)$（$\ker Z=\ker Z^{\mathsf T}Z$）。
> **Lean**：`claim11_iff_gram`（按极大子式的子集编号）、`claim11_iff_gram_subset`

**断言 12**（列满秩束的 Gram 证书）

设 $X,G\in\mathbb R^{q\times\omega}$，$\operatorname{rank}X=\omega\ge1$，$Q(\lambda)=\lambda X-G$，$Z_Q$ 为 $Q$ 的极大子式按断言 10 构造的窗口矩阵（完全由 $X,G$ 决定）。则

$$
\operatorname{rank}Q(\lambda)=\omega\ \ \forall\lambda\in\mathbb C
\iff e_0^{\mathsf T}\in\operatorname{row}Z_Q ,
\tag{22}
$$

并且由于 $Z_Q$ 是实的，

$$
e_0^{\mathsf T}\in\operatorname{row}Z_Q
\iff\exists x\in\mathbb R^{2\omega}:\ Z_Q^{\mathsf T}Z_Qx=e_0 .
\tag{23}
$$

> **思路**：取左逆 $X_L$ 与 $F=GX_L$，则 $Q(\lambda)=(\lambda I-F)X$，把断言 11 用于 $(H,H_A)=(X,G)$ 即可；$B$ 与 $P$ 的极大子式都不出现，证书直接由 $X,G$ 读出。
> **Lean**：`claim12_iff_gram`（按子集编号）、`claim12_iff_gram_subset`

**Cauchy–Binet 压缩。** 在注记 2 的坐标下（前 $\ell$ 个向量是 $S$ 的基），可行 $W$ 的两个投影相等且落在 $S$ 中，故 $P(\lambda)$ 的后 $k-\ell$ 列为零，非零子式只用到 $S$ 的 $\ell$ 列。定义 Gram 核

$$
K(\lambda,\mu)=\sum_{\lvert J\rvert=\omega}\det\bigl(P(\lambda)_{:,J}^{\mathsf T}P(\mu)_{:,J}\bigr),
$$

其中 $J$ 取遍 $[\ell]$ 的 $\omega$ 元子集。Cauchy–Binet 展开后

$$
K(\lambda,\mu)=\sum_{I}\sum_{J}f_{I,J}(\lambda)f_{I,J}(\mu),
$$

即 $P$ 的**所有**极大子式的 Gram 核。由此得到三点。

1. **代价。** 计算 $K$ 只需 $\binom{\ell}{\omega}\le2^{\ell}$ 个 $\omega$ 阶行列式；$\binom q\omega\binom k\omega$ 个单个子式从不被枚举，也没有隐藏的枚举。
2. **系数恒等式。** 记 $S_{a,b}$ 为 $K$ 中 $\lambda^a\mu^b$ 的系数、$c_{i,a}$ 为 $f_i$ 中 $\lambda^a$ 的系数，则 $S_{a,b}=\sum_i c_{i,a}c_{i,b}$，从而 $(Z^{\mathsf T}Z)_{t,t'}=\sum_{j=0}^{\omega-1}S_{t-j,t'-j}$。
3. **公共根。** 在 $(\lambda,\mu)=(\alpha,\bar\alpha)$ 处特殊化得 $K(\alpha,\bar\alpha)=\sum_{I,J}\lvert f_{I,J}(\alpha)\rvert^2$，故 $K(\alpha,\bar\alpha)=0$ 当且仅当所有极大子式在 $\alpha$ 处为零。算法仍在系数层面判定这一条件，而不在复点处求值。

**注记 3**（算法解读）

压缩分四步：(i) 对每个 $J\subseteq[\ell]$（$\lvert J\rvert=\omega$）构造 $\omega\times\omega$ 束 $P(\lambda)_{:,J}^{\mathsf T}P(\mu)_{:,J}$；(ii) 计算其双变量系数（每个变量次数至多 $\omega$）；(iii) 对 $J$ 求和；(iv) 用第 (ii) 项的移位恒等式恢复 $Z^{\mathsf T}Z$。该恒等式是经典的外幂 Gram 恒等式（Bézout 式与消元背景见文献 [13]）；这里新增的是与参数规模证书的结合：由 (i) 的代价界，当 $q$ 大而 $k$ 有界时证书仍是参数规模。

> **Lean**：论文层面，无对应声明。

## 四、算法与复杂度

两个判定算法共用第 3.4 节的证书，但参数化的对象不同：算法 1 量化压缩块的主元分解，证书是约化束 $\lambda X-G$ 的 Gram 矩阵（断言 12）；算法 2 量化可达行对空间的 Grassmann 坐标卡，证书是坐标卡束 $\lambda H(Y)-G(Y)$ 的 Gram 矩阵，其规模由 $\ell$ 经 Cauchy–Binet 压缩控制。四个小节依次处理：固定阶的判定、以 $\ell$ 为参数的判定、无自由行的判定，以及问题在实数的存在理论中的归属。

### 4.1 固定阶

本小节在指定阶 $q$ 下判定 $\mathrm{DEC}(q)$：每个主元坐标卡只量化 $X$、$G$ 的条目与证书向量，即 $2q\omega+2\omega=O(q^2)$ 个实变量，变量数不随状态维数 $n$ 增长。

**分支系统 $\Phi_{\omega,J}$。** 算法 1 的内层检验只量化 $X$、$G$ 与证书向量。对一个分支 $(\omega,J)$，未知量是实矩阵三元组 $(X,G,x)$，该分支是系统

$$
\Phi_{\omega,J}:\quad
\begin{cases}
\text{(i)}\ \ e_\omega(X^{\mathsf T}X)>0,\\
\text{(ii)}\ \ \mathcal M(X,G)\,b=c(X,G)\ \text{相容},\\
\text{(iii)}\ \ X_iB=h_i^0,\quad G_iB=g_i^0\qquad(i\le r_0),\\
\text{(iv)}\ \ D\,[(X_iB)^{\mathsf T};(G_iB)^{\mathsf T}]=0\qquad(i>r_0),\\
\text{(v)}\ \ Z^{\mathsf T}Zx=e_0,
\end{cases}
\tag{24}
$$

其中 $B$ 是由 $(X,J)$ 经 $B_{:,J}=I_\omega$ 确定的因子，$Z=Z_Q$ 是约化束 $Q(\lambda)=\lambda X-G$ 的窗口矩阵；因此 (v) 只涉及 $X,G,x$，不含 $B$。前四项是实数的方程与一个严格不等式，第五项是谱条件的 Gram 形式，也是多项式的。于是"$\Phi_{\omega,J}$ 是否有实解"是实数的存在理论中的判定问题，由第 4.2 节的实代数过程判定；除了离散对 $(\omega,J)$ 之外不枚举任何东西。

**算法 1**（对固定阶 $q$ 判定 $\mathrm{DEC}(q)$）

- **输入**：$A,C,L_0,q$；$r_0\gets\operatorname{rows}(L_0)$；$r\gets q-r_0$。
- **输出**：可行，或不可行。

1. 若 $q<r_0$，则返回不可行（$L=[L_0;R]$ 至少有 $r_0$ 行）。
2. $N\gets$ $\ker[C;CA]$ 的一组基。
3. $h^0\gets L_0N$；$g^0\gets L_0AN$。
4. $D\gets\bigl(\operatorname{row}[N\ AN]\bigr)^{\perp}$ 的一组基。
5. 若 $r=0$，则返回第 4.3 节的精确检验。
6. 若 $h^0=0$ **且** $g^0=0$，则返回可行（$W_0=0$，故 $W=0$ 可行）。
7. 对 $\omega=1$ 到 $\min(q,k)$ 循环：
   - 对每个满足 $|J|=\omega$ 的 $J\subseteq[k]$ 循环：
     - 若式 (24) 的 $\Phi_{\omega,J}$ 有实解，则返回可行。
8. 返回不可行。

**定理 1**

对每个满足 $r_0\le q\le n$ 的固定阶 $q$，$\mathrm{DEC}_q$ 可在确定性多项式时间内判定：取 $r=q-r_0$，算法 1 在 $\mathcal L^{O(q^2)}$ 个位运算内运行。因此对每个固定 $q$ 都有 $\mathrm{DEC}_q\in\mathsf P$，其中多项式的次数依赖 $q$（特别地，运行时间只通过次数 $O(q^2)$ 而呈 $q$ 重指数，即 $\mathrm{DEC}$ 关于 $q$ 是 XP 的，而非固定参数可解（FPT）的）。

> **思路**：先证 $\bigvee_{\omega,J}\Phi_{\omega,J}$ 成立当且仅当存在可行 $L$：可行 $L$ 给出 $X,B,G$ 使式 (24) 各项成立，反之断言 8 由 $\Phi_{\omega,J}$ 的解给出 $B$，$H=XB$、$H_A=GB$ 重现指定行并把其余行放入 $\mathcal T$，$Z_Q^{\mathsf T}Z_Qx=e_0$ 经断言 12 即式 (2)。计数上 $N_{\rm var}=2q\omega+2\omega\le2q^2+2q$、$s_{\rm pol}=O(k^2)$、$D_{\max}=O(k)$、$\beta=\operatorname{poly}(n,\mathcal L)$；$B$ 不是变量（主元列由 $B_{:,J}=I_\omega$ 固定，其余由断言 8 的有限析取消去），故变量数是 $O(q^2)$ 而非 $O(qk)$。坐标卡数 $(q+1)k^{q}\le\mathcal L^{2q}$，代入式 (25) 即得 $\mathcal L^{O(q^2)}$。
> **Lean**：`theorem1_conditional_params_fixedDeg`

### 4.2 固定参数

采用标准位模型：输入的有理条目总位长为 $\mathcal L$，且 $n,p,q\le\mathcal L$。由于两个条件只通过 $C$ 的行空间进入，当 $C$ 的行数超过 $n$ 时先把它换为其行空间的一组有理基（$\operatorname{row}C$、$\operatorname{row}[C;CA]$、$K_0$ 与式 (1)–式 (2) 均不变，代价为 $\operatorname{poly}(\mathcal L)$ 个位运算），故下文设 $p\le n$。Renegar 的第 II 部位界 [17] 对整系数输入具有形式

$$
\beta(\log\beta)(\log\log\beta)(s_{\rm pol}D_{\max})^{O(N_{\rm var})},
\tag{25}
$$

其中 $N_{\rm var},s_{\rm pol},D_{\max},\beta$ 分别是实变量数、多项式数、最大次数与最大系数位长（原文记作 $s$、$D$）；只有 $(s_{\rm pol}D_{\max})^{O(N_{\rm var})}$ 一项是指数的，而因子 $\beta\log\beta\log\log\beta$ 是 $\widetilde O(\beta)$，即关于 $\beta$ 近线性；由断言 15 有 $\beta=\operatorname{poly}(\mathcal L)$，故系数规模对输入长度的贡献是多项式的。该界全文按下述方式规范化应用：先清除分母（解集与次数不变，$\beta$ 只被公分母放大）；方程与不等式在 $s_{\rm pol}$ 中各计一次；严格式 $g>0$ 统一规范为 $f>0\iff\exists u:\ fu^2=1$，每条严格不等式增加一个变量与一个方程——下文各系统至多有两条，故 $N_{\rm var}$ 至多增加 2 而 $s_{\rm pol}$ 与 $D_{\max}$ 不变；界只覆盖判定，构造由断言 13 与断言 15 计入。

由断言 4，可行的观测器对应一个子空间 $W$，满足 $W_0\subseteq W\subseteq\mathcal T$ 且 $\dim(W/W_0)\le r$；由断言 5，两个条件只依赖 $W$ 本身。断言 6 把可行的 $W$ 限制在 $\omega+1\le\dim W\le2\omega$ 内，第 3.3 节把 $\omega$ 界为 $\ell=\dim S=\operatorname{rank}(AN)$，注记 2 把所有对象放入 $\mathbb R^\ell$。算法 2 因此只对维数至多 $2\ell$ 的 Grassmann 流形的一个坐标卡与 $2\omega$ 个证书变量作量化，其中唯一的非多项式因子是 $\ell$，而由式 (10) 它不涉及 $r$。

**坐标卡。** 设 $s_0=\dim W_0$、$m'=\dim\mathcal V-s_0$，取以 $W_0$ 的一组基为行的 $E_0\in\mathbb R^{s_0\times2k}$，以及把该基补成 $\mathcal V$ 的一组基的 $E_Q\in\mathbb R^{m'\times2k}$；两者都有理条目，每个实例只算一次。对 $t\in\{0,\dots,m'\}$ 与满足 $\lvert J\rvert=t$ 的主元集 $J\subseteq[m']$，令 $C_J(Y)\in\mathbb R^{t\times m'}$ 在 $J$ 所指的列上取 $I_t$、其余列按 $[m']\setminus J$ 的顺序取 $Y\in\mathbb R^{t\times(m'-t)}$ 的条目，则 $\mathrm{Gr}(t,m')$ 的坐标卡 $(t,J)$ 对应点

$$
Z_{{\rm ch},J}(Y)=[E_0;\,C_J(Y)E_Q]\in\mathbb R^{(s_0+t)\times2k},
$$

其行空间包含 $W_0$；固定 $t$ 时满足 $\lvert J\rvert=t$ 的坐标卡共 $\binom{m'}{t}$ 个，覆盖 $\mathrm{Gr}(t,m')$。在注记 2 的坐标下，$Z_{{\rm ch},J}(Y)$ 的两个各含 $\ell$ 列的块记为 $H(Y)$、$G(Y)$：它们就是 $H=LN$ 与 $H_A=LAN$（含 $L_0$ 贡献的 $s_0$ 行），故式 (1) 在全部行上检验，而不只在 $t$ 个自由行上。

**见证系统 $\Psi_{t,\omega}$。** 固定 $t$ 与 $\omega\le\ell$，未知量是坐标 $Y$ 与证书向量 $x\in\mathbb R^{2\omega}$，条件是

$$
\Psi_{t,\omega}:\quad
\begin{cases}
\text{(i)}\ \ e_\omega(HH^{\mathsf T})>0,\\[2pt]
\text{(ii)}\ \ e_{\omega+1}\bigl([H;G][H;G]^{\mathsf T}\bigr)=0,\\[2pt]
\text{(iii)}\ \ Z(Y)^{\mathsf T}Z(Y)\,x=e_0,
\end{cases}
$$

其中 $Z(Y)$ 是断言 10 对 $\lambda H-G$ 给出的窗口矩阵，由 $K(\lambda,\mu)$ 在 $S$ 的 $\ell$ 列上经 Cauchy–Binet 算出。三项各管一件事：(i) 是 $\operatorname{rank}H\ge\omega$；(ii) 是 $\operatorname{rank}[H;G]\le\omega$，由于 $H$ 的行是 $[H;G]$ 的行的一部分，(i)(ii) 合起来给出 $\operatorname{rank}H=\omega$ 与 $\operatorname{rank}[H;G]=\operatorname{rank}H$，即式 (1)；(iii) 是断言 11 的证书，编码式 (2)。因子 $B$ 不在变量中。于是每个分支的实可行性问题都是实数的存在理论中的判定问题，其规模只依赖 $\ell$ 而不依赖 $r$（计数见式 (28)）。

**算法 2**（判定 $\mathrm{DEC}(q)$，参数 $\ell=\operatorname{rank}(AN)$）

- **输入**：$A,C,L_0,q$；$r_0\gets\operatorname{rows}(L_0)$；$r\gets q-r_0$；$q_0$ 如式 (4)。
- **输出**：可行，或不可行。

1. 若 $r=0$，则返回命题 4 在 $L=L_0$ 上的精确检验（第 4.3 节）。
2. 若 $q<q_0$，则返回不可行（每个可行的 $L$ 都满足 $q\ge q_0$）。
3. $N\gets$ $\ker[C;CA]$ 的一组基；$M\gets[N\ AN]$；$S\gets\operatorname{row}(AN)$；$\ell\gets\dim S$；$\mathcal T\gets\operatorname{row}M$。
4. $W_0\gets\operatorname{row}(L_0M)$；$\mathcal V\gets\mathcal T\cap(S\times S)$；若 $W_0\not\subseteq\mathcal V$，则返回不可行（每个可行的 $W$ 都满足 $W_0\subseteq W\subseteq S\times S$）。
5. 若 $W_0=0$，则返回可行（$\omega=0$ 分支，$W=0$ 由 $R=0$ 实现）。
6. $s_0\gets\dim W_0$；$m'\gets\dim\mathcal V-s_0$；取 $E_0$（$W_0$ 的基）与 $E_Q$（把 $E_0$ 补成 $\mathcal V$ 的基）。
7. 对 $t=0$ 到 $\min(r,2\ell)$ 循环：
   - 对每个满足 $\lvert J\rvert=t$ 的 $J\subseteq[m']$ 循环，取坐标 $Y\in\mathbb R^{t\times(m'-t)}$，由 $Z_{{\rm ch},J}(Y)$ 取出 $H(Y)$、$G(Y)$：
     - 对 $\omega=1$ 到 $\ell$ 循环：
       - 若 $\Psi_{t,\omega}(Y,x)$ 有实解，则返回可行。
8. 返回不可行。

算法只做判定。若要同时给出见证，在返回前由被接受的 $(t,J,Y)$ 取 $W=\operatorname{row}Z_{{\rm ch},J}(Y)$，解 $u_iM=w_i$（$i=1,\dots,t$，$w_1,\dots,w_t$ 为 $W/W_0$ 的一组基）得 $t$ 个自由行，再由断言 7 补 $q-r_0-t$ 个零行，即得 $L=[L_0;R]$；这一步是精确有理运算，推论 6 的算术界由此得到。

**断言 13**（有理基与零化子）

设 $M\in\mathbb Q^{m\times n}$ 的条目位长至多 $\tau$，令 $r=\operatorname{rank}M$，并置 $\tau_M=2r\bigl((n+1)\tau+\log_2(r+1)+1\bigr)+1$。则 $\ker M$ 的一组基 $N$、$\operatorname{row}M$ 的一组基 $R$，以及满足 $\ker D=\operatorname{row}M$ 的矩阵 $D\in\mathbb Q^{(n-r)\times n}$，都可在 $\operatorname{poly}(m,n,\tau)$ 个位运算内算出，且 $N$、$R$、$D$ 的条目位长至多 $\tau_M$。

> **思路**：Hadamard 不等式只适用于整矩阵，故先按行清除分母得到 $M'$，其条目位长至多 $(n+1)\tau$，而行缩放不改变 $\ker M$ 与 $\operatorname{row}M$。对 $M'$ 作无分数（Bareiss）消去：简化形的每个条目都是两个子式之比，Hadamard 给出 $\operatorname{bits}\det M'_{I,J}\le r(n+1)\tau+\tfrac{r}{2}\log_2 r+1\le\tau_M/2$，而消除过程中的单一公分母规模至多 $r\times r$，故所有条目的位长至多 $\tau_M$；主元列给出 $R$，自由列回代给出 $N$，取 $D=N^{\mathsf T}$ 即得 $\ker D=\operatorname{row}M$。消去需 $O(mnr)$ 次算术运算，总计 $\operatorname{poly}(m,n,\tau)$ 个位运算。
> **Lean**：`exists_rational_bases_bounded`

**断言 14**（有理坐标卡数据）

设输入的位长为 $\mathcal L\ge2$。则 $N$、$\mathcal T=\operatorname{row}M$、$S=\operatorname{row}(AN)$、$\mathcal V=\mathcal T\cap(S\times S)$ 与 $W_0=\operatorname{row}(L_0M)$ 的有理基，以及把 $W_0$ 的一组基 $E_0$ 补成 $\mathcal V$ 的一组基的有理矩阵 $E_Q$，都可在 $\operatorname{poly}(\mathcal L)$ 个位运算内算出，且这些矩阵的每个条目位长都是 $\operatorname{poly}(\mathcal L)$。

> **思路**：把断言 13 依次用于清除分母后的 $[C;CA]$（得 $N$）、$M=[N\ AN]$（得 $\mathcal T$ 的基与 $D$）与 $AN$（得 $S$ 的基），代价与位长都是 $\operatorname{poly}(\mathcal L)$，因为 $N$ 的条目是输入的子式之比而 $M$ 的条目是这些比与输入条目之积的和。关于 $\mathcal V$：$w\in\mathcal T\cap(S\times S)$ 当且仅当存在 $u,v$ 使 $w=uA_{\mathcal T}=vA_{\mathcal V}$，故取 $\mathcal K=\ker\bigl[A_{\mathcal T}^{\mathsf T}\ {-}A_{\mathcal V}^{\mathsf T}\bigr]$，其向量写成 $(u^{\mathsf T},v^{\mathsf T})^{\mathsf T}$ 后由 $(u,v)\mapsto uA_{\mathcal T}$ 满射到 $\mathcal V$，再对生成集作行归约即得有理基。$E_0$ 来自断言 13 用于 $L_0M$；$E_Q$ 由 $[E_0;F_{\mathcal V}]$ 的无分数行阶梯形补全，不在 $\operatorname{row}W_0$ 中的行补全 $E_0$。
> **Lean**：`exists_chart_bases`

**断言 15**（系数规模）

设输入条目的位长至多 $\mathcal L$，并设 $n\le\mathcal L$。则：

*(i)* 由第 3.4 节的消去所产生的秩分解中的核基 $N$、矩阵 $D$、主元块 $X$ 与块 $G$，这种分解的代表对 $H=XB$、$H_A=GB$，以及指定乘积 $h^0=L_0N$、$g^0=L_0AN$，其条目位长都是 $\operatorname{poly}(n,\mathcal L)$；

*(ii)* (i) 中代表对的 $P(\lambda)=\lambda H-H_A$ 的每个极大子式 $f_i$，以及 $f_i$ 的每个系数，位长都是 $\operatorname{poly}(n,\mathcal L)$；

*(iii)* $Z^{\mathsf T}Z$ 的条目位长是 $\operatorname{poly}(n,\mathcal L)$；

*(iv)* $Z_Q$ 的每个条目是 $X$、$G$ 的条目中次数至多 $\omega$ 的多项式，系数属于 $\{0,\pm1\}$；并且，在每个方程清除一个公分母之后，式 (24) 的系统 $\Phi_{\omega,J}$ 的整系数位长为 $\beta=\operatorname{poly}(n,\mathcal L)$，显式地 $\beta\le240q\,n^5\mathcal L$（附录 A）。

> **思路**：所界的每个对象或是从输入逐行清除分母所得整矩阵的子式之比，或是两个这种比的短乘积之和，故断言 13 的 Hadamard 估计界住其条目。对 (ii)，沿携带 $\lambda$ 的 $a$ 列作 Laplace 展开，$\lambda^a$ 的系数是 $\binom{\omega}{a}$ 项 $\det H_{I,S}\det H_{A,I,S^{c}}$ 的带号和，Hadamard 界住每个因子。对 (iii)，$(Z^{\mathsf T}Z)_{t,t'}=\sum_{j=0}^{\omega-1}S_{t-j,t'-j}$ 且 $S_{a,b}=\sum_ic_{i,a}c_{i,b}$，故每一项是至多 $\omega\cdot\#\{I\}$ 个系数之积的和，项数只贡献 $O(n\log n)$ 位。对 (iv)，子式的系数是 $X$、$G$ 的条目中次数为 $\omega$、系数为 $\pm1$ 的多项式，其余方程的系数是 $\pm1$、$h^0$、$g^0$、$D$ 的条目或至多两个这类条目之积。注意 (i) 并不断言任意可行 $L$ 所对应的 $H=LN$ 的条目有任何界。
> **Lean**：`pencilMinor_coeff_bitLen_le`（系数）、`compressedGram_entry_bitLen_le`（Gram 条目）

**定理 2**

对有理输入与每个 $r\ge0$，$\mathrm{DEC}$ 可在

$$
\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)
\tag{26}
$$

个位运算内判定，其中 $\ell=\operatorname{rank}(AN)\le k$ 不依赖自由行的数目 $r$。当 $r=0$ 时该界加强为 $\operatorname{poly}(\mathcal L)$。

> **思路**：$r=0$ 即命题 4；对 $r\ge1$，只需用 $W/W_0\subseteq\mathcal V/W_0$ 的坐标卡坐标参数化每个可行的 $W$。(i) 维数界：可行的 $W$ 满足 $\pi_1(W)=\pi_2(W)=U\subseteq S$，故 $\omega=\dim U\le\dim S=\ell$，再由断言 6 得 $t=\dim(W/W_0)\le\dim W\le2\omega\le2\ell$，这正是算法中 $t\le\min(r,2\ell)$ 与 $\omega\le\ell$ 的范围。(ii) 归约：由断言 4，存在可行的自由块当且仅当存在满足 $W_0\subseteq W\subseteq\mathcal T$、$\dim(W/W_0)\le r$ 的可行 $W$，而断言 7 使界 $r$ 可以取到饱和，故让 $t$ 遍历 $0,\dots,\min(r,2\ell)$ 即可；断言 4 与第 3.3 节同时说明包含检验 $W_0\subseteq W\subseteq\mathcal V$ 不拒绝可行实例，且每个候选落在所枚举的某个坐标卡内。(iii) 公式：断言 2 把式 (2) 化为极大子式无公共复根，断言 9 化为 $\deg g_i<\omega$ 的 Bézout 乘子，断言 10 化为 $e_0^{\mathsf T}\in\operatorname{row}Z(Y)$，断言 11 再化为 $Z(Y)^{\mathsf T}Z(Y)x=e_0$；而 $Z(Y)^{\mathsf T}Z(Y)$ 由 $K(\lambda,\mu)$ 的系数经第 3.4 节的移位恒等式恢复，故检验从不枚举极大子式。(iv) 四个出口各自正确：$r=0$ 由命题 4、$q<q_0$ 由式 (4)、$W_0=0$ 由 $R=0$，其余由 (i)–(iii) 与断言 4、断言 7（补零行至恰 $q$ 行）。
> **Lean**：`theorem2_fpt_conditional`

**计数**：固定 $t$ 时坐标卡数为

$$
\sum_{t}\binom{m'}{t}=2^{m'}\le4^{\ell}.
\tag{27}
$$

在一个坐标卡内、对固定的 $\omega$，被量化的变量是 $Y$ 与证书 $x\in\mathbb R^{2\omega}$，实可行性问题的数据为

$$
\begin{gathered}
N_{\rm var}=t(m'-t)+2\omega\le\tfrac{m'^2}{4}+2\omega\le\ell^2+2\ell,\\
s_{\rm pol}=2\omega+O(1)\le2\ell+O(1),\qquad D_{\max}=O(\ell),\\
\beta=\operatorname{poly}(\mathcal L),
\end{gathered}
\tag{28}
$$

其中 $t$、坐标卡与 $\omega$ 的离散选择是有限析取而非实变量，$\beta$ 是断言 15(iv) 的系数位长（显式地 $\beta\le8\times10^4n^9\mathcal L$）。把式 (28) 代入式 (25)，每卡得 $\operatorname{poly}(\mathcal L)\exp\bigl(O(\ell^2\log(\ell+2))\bigr)$；再乘式 (27) 就把 $\exp(O(\ell))$ 吸收进同一指数，总和即式 (26)。

**推论 3**

同一算法使用 $\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)$ 次算术运算。

> **思路**：算术运算属于定理 2 的位界所计的那些运算，且数据的位长为 $\operatorname{poly}(\mathcal L)$，故把式 (26) 中的位代价换成算术运算次数不改变界。写出 $r$ 个自由行所需的坐标数是 $\kappa_{\rm obs}=r\,d_0\le2rn$，这是唯一可能关于 $n$ 二次的量，而式 (26) 依赖 $\ell=\operatorname{rank}(AN)$ 而不依赖 $\kappa_{\rm obs}$：$\kappa_{\rm obs}$ 记录的是自由行如何写出，不是实例有多难。
> **Lean**：论文层面，无对应声明。

### 4.3 无自由行的情形

当 $r=0$ 时只剩两个条件，且都无需依赖参数的搜索即可判定：式 (1) 是对 $H=L_0N$、$H_A=L_0AN$ 的常秩检验（断言 2(i)），式 (2) 是一度矩阵束 $\lambda X-G$ 的常秩性。先把关于矩阵束的陈述单独列出。

**断言 16**

设 $X,G\in\mathbb Q^{q\times\omega}$，$q\ge\omega\ge1$，并置 $Q(\lambda)=\lambda X-G$。则下列各项等价：

*(i)* 对每个 $\lambda\in\mathbb C$ 有 $\operatorname{rank}Q(\lambda)=\omega$；

*(ii)* $Q$ 的极大 $\omega\times\omega$ 子式没有公共复根；

*(iii)* 极大子式不全为零，且它们在 $\mathbb Q[\lambda]$ 中的最大公因式是非零常数；

*(iv)* 存在 $S(\lambda)\in\mathbb Q[\lambda]^{\omega\times q}$，满足 $S(\lambda)Q(\lambda)=I_\omega$ 且 $\deg S\le2\omega-2$；

*(v)* 存在矩阵 $S_0,\dots,S_{2\omega-2}\in\mathbb Q^{\omega\times q}$，满足有理线性系统

$$
\begin{aligned}
-S_0G&=I_\omega,\\
S_{j-1}X-S_jG&=0\quad(1\le j\le2\omega-2),\\
S_{2\omega-2}X&=0 .
\end{aligned}
\tag{30}
$$

> **思路**：(i)–(iii) 是初等的，且不使用断言 2 的假设：$X$ 列满秩时 $\operatorname{rank}Q(\lambda)=\omega$ 当且仅当极大子式不全在 $\lambda$ 处为零（即 (ii)），而在 $\mathbb Q[\lambda]$ 上这等价于它们不恒为零且最大公因式为非零常数（即 (iii)）。(iii)⇒(iv) 用伴随构造：$\operatorname{adj}(Q_I)E_IQ=f_II_\omega$ 给出 $S=\sum_Ig_I\operatorname{adj}(Q_I)E_I$，其中 $\deg g_I<\omega$（断言 9）且 $\deg\operatorname{adj}(Q_I)\le\omega-1$，故 $\deg S\le2\omega-2$；乘子的系数解线性系统 $A\gamma=b$，其数据有理，而在 $\mathbb R$ 上可解即 $\operatorname{rank}_{\mathbb R}A=\operatorname{rank}_{\mathbb R}[A\ b]$，有理矩阵的秩在 $\mathbb Q$ 与 $\mathbb R$ 上一致，故存在有理解，$S$ 可以取有理。(iv)⇒(v) 比较 $\lambda^0$、$\lambda^k$（$1\le k\le2\omega-2$）与 $\lambda^{2\omega-1}$ 的系数即得式 (30)。(v)⇒(i) 在 $\lambda_0\in\mathbb C$ 处取值即得 $Q(\lambda_0)$ 的左逆，故 $\omega\le\operatorname{rank}Q(\lambda_0)\le\omega$。
> **Lean**：`claim16_i_iff_iii`（(i)–(iii)）、`claim16_iii_implies_iv_of_gcd_isConst`（(iii)⇒(iv)）

式 (30) 的规模由 $\deg S\le2\omega-2$ 确定：未知量是 $2\omega-1$ 个 $\omega\times q$ 矩阵的条目，故 $N_{\rm var}=(2\omega-1)q\omega=O(q\omega^2)$，而 $2\omega$ 个矩阵方程给出 $N_{\rm eq}=2\omega^3$ 个标量方程。所有系数都是 $X$、$G$ 的条目或 $0,\pm1$，清除分母后对整矩阵作无分数（Bareiss）消去（设该阶段矩阵条目的位长为 $O(\mathcal L_0)$）需 $\operatorname{poly}(q,\omega,\mathcal L_0)\subseteq\operatorname{poly}(n,\mathcal L)$ 个位运算，相容性也在该界内判定（附录 A 的断言 21 给出显式常数）。对 $\omega=0$，次数界 $2\omega-2$ 为负，系统不予构造，该分支即命题 4 第 2 步的检验 $H_A=0$。

**注记 4**（构造与算法）

断言 16 中 (iii)⇒(iv) 的伴随构造枚举 $\binom q\omega$ 个极大子式，这在 $q$ 上是指数的；它只用于证明存在次数至多 $2\omega-2$ 的证书，且因每个 $Q_I$ 都是方阵，对每个 $q\ge\omega$ 都无需对 $Q$ 作方阵假设。算法从不构造该和式：它直接在式 (30) 中搜索 $S$ 的系数，而式 (30) 的规模关于 $q,\omega$ 是多项式的。

> **思路**：枚举只出现在存在性证明中，判定发生在系数层面；这一步把关于证书规模的陈述变成判定算法。
> **Lean**：论文层面，无对应声明。

**注记 5**（更高次数）

同一论证适用于次数为 $d$ 的矩阵束：若 $Q$ 的条目次数至多 $d$，则每个极大子式的次数至多 $d\omega$，Bézout 给出满足 $\deg g_I<d\omega$ 的乘子，而伴随矩阵至多贡献 $d(\omega-1)$，故 $\deg S\le(d\omega-1)+d(\omega-1)=2d\omega-d-1$，当 $d=1$ 时即 $2\omega-2$。多项式矩阵左逆的次数界是经典研究对象 [15]；上述界是初等的伴随–Bézout 界，本文只用到 $d=1$ 的情形，对 $d=0$ 该陈述即断言 2(iii) 的秩检验。

> **思路**：次数界只有两个来源——Bézout 的 $\deg g_I<d\omega$ 与伴随的 $d(\omega-1)$，相加即得；$d=0$ 时矩阵束常值，陈述退化为常秩检验。
> **Lean**：论文层面，无对应声明。

**命题 4**

设 $r=0$，故 $L=L_0$。式 (1) 与式 (2) 的可行性可在 $\operatorname{poly}(n,\mathcal L)$ 个位运算内判定。

> **思路**：算出 $N$ 并置 $H=L_0N$、$H_A=L_0AN$，先检验 $\operatorname{rank}[H_A;H]=\operatorname{rank}H$（即式 (1)，断言 2(i)），不成立则拒绝。若 $\omega=\operatorname{rank}H=0$，式 (2) 读作对所有 $\lambda$ 有 $\operatorname{rank}(\lambda H-H_A)=0$，即 $H_A=0$，恰在该情形接受。否则取秩分解 $H=XB$（$X$ 列满秩、$B$ 行满秩），由断言 2(i) 得 $\operatorname{row}H_A\subseteq\operatorname{row}H$ 即 $H_A=FH$，置 $G=FX$，对 $(X,G)$ 运行断言 16 的检验；因 $B$ 行满秩，$\operatorname{rank}(\lambda H-H_A)=\operatorname{rank}(\lambda X-G)$，故断言 16 判定式 (2)。每步都是对至多 $2\omega+1$ 行、$q$ 列、条目位长 $\operatorname{poly}(n,\mathcal L)$（断言 15）的矩阵作秩计算或精确线性求解。
> **Lean**：`prop4_r0_iff_spectral`

**注记 6**（Kronecker 标准形）

矩阵束 $Q$ 在每个有限复值处列满秩，当且仅当其 Kronecker 标准形（按文献 [16] 的意义）既不含右奇异块、也不含有限正则初等因子块。左奇异块与*无穷*正则初等因子是允许的：例如 $Q(\lambda)=1$、$Q(\lambda)=I_2$ 与 $Q(\lambda)=\begin{bmatrix}1&\lambda\\0&1\end{bmatrix}$ 都满足该条件，受约束的只是*有限*谱。

> **思路**：条件是有限直线上秩函数的陈述：一个块恰在某个有限值处使秩降到列数以下时才构成违反——右奇异块在每个有限值处如此，有限初等因子在其自身根处如此；左奇异块行满秩，只增加行而不增加亏量，无穷初等因子作用于 $\lambda=\infty$，而式 (2) 不在该点求值。当 $q>\omega$ 时 $H$ 带一个常值左零向量，它同时也左零化 $\lambda X-G$，这正是该束可以带方阵非奇异束所不能带的结构的原因。
> **Lean**：论文层面，无对应声明。

**注记 7**（见证）

若式 (30) 相容，精确消去返回 $S_0,\dots,S_{2\omega-2}$，从而给出显式的多项式左逆 $S(\lambda)$，可通过把两个多项式矩阵相乘来验证；因此该检验并不只是一个是/否的判定。

> **思路**：证书本身就是消去的有理解，验证只需一次多项式矩阵乘法。
> **Lean**：论文层面，无对应声明。

### 4.4 属于实数的存在理论

本小节把指定阶的判定问题放入实数的存在理论，并记录由两个算法得到的时限。

*约定。* 本节自始至终把谱条件（式 (2)）在 $\lambda\in\mathbb C$ 上量化，而不是在 $\lambda\in\mathbb R$ 上；两者并不等价（例如矩阵束 $\lambda^2+1$ 没有实根，而对旋转 $A=\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}$ 有 $\operatorname{rank}(i\cdot1-A)=1$），下面的编码在每个*复* $\lambda$ 处强制满秩。相应地，Lean 形式化把定理 5 的等价性陈述为针对该判定问题的复化版本 $\mathrm{DEC}_{\mathbb C}$，而不是针对其实 $\lambda$ 读法。

**编码**：固定 $q$ 时，式 (2) 要求 $q\times\omega$ 矩阵束 $Q(\lambda)=\lambda X-G$ 在每个 $\lambda\in\mathbb C$ 处秩为 $\omega$，这比在分式域 $\mathbb C(\lambda)$ 上秩为 $\omega$ 更强（$Q(\lambda)=\begin{bmatrix}\lambda\\ \lambda\end{bmatrix}$ 在 $\mathbb C(\lambda)$ 上秩 1，而 $\operatorname{rank}Q(0)=0$）。由断言 16 的 (i)–(iv) 与主理想整域上的 Quillen–Suslin/Bézout 判据 [14, 15]，该条件等价于存在满足 $\deg S\le2\omega-2$ 的多项式左逆，而编码从不构造它：对每个 $\omega$ 引入 $X\in\mathbb R^{q\times\omega}$、$G\in\mathbb R^{q\times\omega}$、$B\in\mathbb R^{\omega\times k}$、$X_L\in\mathbb R^{\omega\times q}$、$B_R\in\mathbb R^{k\times\omega}$ 与 $S_j\in\mathbb R^{\omega\times q}$（$j=0,\dots,2\omega-2$），并取析取

$$
\Phi=\bigvee_{\omega=0}^{\min(q,k)}\Phi_\omega ,
\tag{31}
$$

其中每个 $\Phi_\omega$ 要求 $H=XB$、$H_A=GB$、$X_LX=I_\omega$、$BB_R=I_\omega$、$S(\lambda)(\lambda X-G)=I_\omega$，再用

$$
X_iB=h_i^0,\qquad G_iB=g_i^0\qquad(1\le i\le r_0)
\tag{32}
$$

精确重现 $r_0$ 个指定行、用

$$
D\begin{bmatrix}(X_iB)^{\mathsf T}\\ (G_iB)^{\mathsf T}\end{bmatrix}=0
\qquad(r_0<i\le q)
\tag{33}
$$

把每个自由行对放入 $\mathcal T=\operatorname{row}[N\ AN]$，其中 $D$ 满足 $\ker D=\mathcal T$。式 (32)–式 (33) 不是可有可无的：没有它们编码会接受任意的对 $(H,H_A)$，而两者都逐行施加，某一行未满足的条件不能靠其他行的组合来满足。

**规模与正确性**：每支有 $O(q\omega+\omega k+k\omega+(2\omega-1)\omega q)=O(n^3)$ 个实变量与多项式多个次数至多二的方程，清除分母后整系数位长为 $\operatorname{poly}(\mathcal L)$，式 (31) 至多有 $n+1$ 个分支；可靠性由式 (33) 取原像 $r_i$ 使 $(X_iB,G_iB)=r_i[N\ AN]$、前 $r_0$ 行取 $L_0$，于是 $H=LN$、$H_A=LAN$，$H_A=GB=(GX_L)XB$ 给出式 (1)，$BB_R=I_\omega$ 与 $S(\lambda)(\lambda X-G)=I_\omega$ 给出式 (2)；完备性由可行的 $L$ 经秩分解 $H=XB$（$B_{:,J}=I_\omega$）、$G=FX$ 与左逆构造直接给出，式 (32)–式 (33) 按构造成立，而 $\omega=0$ 是独立分支 $H=H_A=0$（当 $L_0N=0$ 时由式 (32) 强制，否则拒绝）。

**定理 5**

对每个固定的 $q$ 有 $\mathrm{DEC}(q)\in\exists\mathbb R$。因此对每个 $Q$，阈值问题 $\mathrm{MINDEC}(Q)$ 都属于 $\exists\mathbb R$。

> **思路**：式 (31) 的每个分支都由输入在多项式时间内构造、规模多项式，且其解与可行的 $L$ 一一对应，故 $\Phi$ 是到实数的存在理论的多项式时间归约；属于性是关于归约的陈述，并不使用目标理论的可判定性。对 $\mathrm{MINDEC}(Q)$ 取 $q=r_0,\dots,\min(Q,n)$ 上的有限析取式 (3)，它是同一类归约。
> **Lean**：`DECℂ_iff_exists_encodes_auto`

**推论 6**

对每个 $r\ge0$，位模型中的判定时间满足

$$
T\le
\begin{cases}
\operatorname{poly}(\mathcal L), & r=0,\\[2pt]
\min\bigl\{\mathcal L^{O(q^2)},\
\exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L)\bigr\}, & r\ge1.
\end{cases}
$$

> **思路**：$r=0$ 由命题 4 在 $\operatorname{poly}(\mathcal L)$ 位运算内判定（第 4.3 节）；$r\ge1$ 时算法 1 与算法 2 判定同一语言，故取式 (26) 的界与定理 1 的界中较小者。第二个界的指数在 $r=0$ 时并不缩小（$\ell$ 不涉及 $r$），这正是要把两种情形分开陈述的原因：$r=0$ 的多项式界来自命题 4，而不是来自那个最小值。
> **Lean**：论文层面，无对应声明。

## 五、结论与证据

两个上界都是参数化的，而参数进入各自不同的部分：$q$ 决定 $\mathcal L^{O(q^2)}$ 的指数，$\ell=\operatorname{rank}(AN)$——它不涉及自由行的数目 $r$——决定推论 6 中的因子 $\exp\bigl(O(\ell^2\log(\ell+2))\bigr)$。在两个界中，多项式因子都是关于整个输入长度的多项式（输入包含指定的观测器行分块），因此两个陈述都不是与输入规模无关的断言；与 $r$ 无关的是指数因子。无自由行时该界为 $\operatorname{poly}(\mathcal L)$（第 4.3 节）；实数的存在理论中的成员性对指定阶的问题及其有限阈值版本都成立，即 $\mathrm{DEC}(q),\mathrm{MINDEC}(Q)\in\exists\mathbb R$（定理 5）。同一归约也是姊妹论文中最小阶结果与构造结果的基础。

可行性刻画本身取自 [1, 2, 3, 4]；此处的新内容是压缩到 $O(q^2)$ 个变量（与状态维数无关），以及由此得到的复杂度界。

### 5.1 局限与不声称的内容

本文不声称 $\mathrm{DEC}\in\mathrm P$，不声称它是 $\exists\mathbb R$ 完全的，也不给出任何硬度结果；硬度与构件（gadget）构造不在本文范围之内。两个参数在无限制问题中都没有界，故这两个界与三种结局都相容——$\mathrm{DEC}\in\mathrm P$、$\exists\mathbb R$ 完全性，或某种中间的参数化分类——而本文对其中任何一种都不作声称：$\mathrm{DEC}$ 的无限制复杂度仍然未定。这些备选结局针对的是 $\mathrm{DEC}$；它的多项式时间算法也将一并解决姊妹论文所处理的最小阶问题。

有三项内容仍位于已验证的核心之外。

1. **$r=0$ 分支：算法已解决，附录估计已修订。** 当 $r=0$ 时两个条件归结为对 $H=L_0N$、$H_A=L_0AN$ 的常秩检验与一度矩阵束 $\lambda X-G$ 的常秩性；第 4.3 节用一个精确、确定性的有理线性系统判定后者，该系统具有多项式规模、其形式直接来自次数界 $2\omega-2$，并返回显式见证。附录 A 的位长估计已修订：满足 $FH=H_A$ 的行系数矩阵 $F$ 现在由 $H$ 的一个可逆 $\omega\times\omega$ 子式上的 Cramer 法则构造（而不是由 $H^{\mathsf T}H$ 构造，后者除非 $\omega=k$ 否则是奇异的），由此得到 $h(G)\le20n^2\mathcal L$ 与 $O(n^{21}\mathcal L^2)$ 次位运算；命题 4 的可判定性核心论证不受影响，这些显式估计尚未经过独立审阅。
2. **系数界。** 第 4.2 节的系数规模断言留在论文层面；附录 A 用显式常数推导它（固定阶时 $\beta\le240q\,n^5\mathcal L$，在坐标卡上 $\beta\le8\times10^4n^9\mathcal L$），这些常数尚未经第三方审计。
3. **复杂度核算留在论文层面。** 定理 1、定理 2、推论 6 与命题 4 的计数没有被形式化：工件检查的是代数恒等式与坐标卡点等价性，而不是枚举与计数；断言 14 的坐标卡数据估计与断言 15 的系数估计也留在论文层面。

上述三项的承重程度并不相同：*归约*中的错误会使定理 1 与定理 2 判定错误的问题，于是算法失败的是*正确性*而不只是代价；*计数*中的错误会使其复杂度界失效，正确性不受影响；*后端*中的错误会使该 oracle 失去终止性与代价保证，同样不触及代数部分。断言 1–12 的刻画、断言 6 的结构界以及存在性定理都与这三项无关：它们是关于两个条件的陈述，也正是工件所检查的内容。

### 5.2 证据分层与证据表

这些结果建立在三类证据之上，随附的工件记录了每条陈述依赖于哪一类。

1. *Lean 4 与 Mathlib。* 表 V 对每条编号陈述用两个独立的列回答两个独立的问题。*表述*说明 Lean 定理是什么：本文的陈述（*字面*，逐字）、本文陈述为其特例的更强陈述（*一般*），或是针对线性映射或子模表述的同样内容（*抽象*）。*桥接*说明还缺什么：没有实质缺项（*–*）、从所证明的矩阵族到本文陈述的桥接，或从代价模型到实际运行细化的缺项。表中列出的每条声明都由内核检查，只依赖（`propext`、`Classical.choice`、`Quot.sound`）。归约与复杂度核算留在论文层面，因此这并非对算法定理的形式化验证：命题 4 的精确多项式时间判定过程——式 (30) 上的消元及其位界——留在论文层面，表中的左逆条目只覆盖 $S$ 的存在性与次数界。归约中*确实*被形式化的是两个条件之间的等价性与坐标卡点的存在性：`phiPoint_of_conditions` 由式 (1) 与式 (2) 产生一个坐标卡点，`feasible_of_phiPoint` 则由一个坐标卡点恢复出这两个条件；仍留在论文层面的是坐标卡族有限且可有效枚举、每个坐标卡由后端判定，以及计数。
2. *论文层面的证明。* 证书的 Cauchy–Binet 压缩、系数规模估计以及实数的存在编码。
3. *精确有理算术。* 构造所依赖的恒等式被重新检查，既在随机生成的实例上，也在所构造的族上；这排除了算术失误，但不能取代证明。

断言 10 的按次数加窗的关系已完整形式化，即 `rowSpace_windowMatrix_eq_windowSet` 与 `mem_rowSpace_iff_exists_window`，其中包括系数窗口的单射性。断言 11 的 Gram 恒等式与断言 12 的矩阵证书在极大子式的两种索引方式下都已形式化：形式化用*单射映射*索引（`claim11_iff_gram`、`claim12_iff_gram`），每个子集对因而以两种重排的符号出现 $(\omega!)^2$ 次，故单射索引的 Gram 矩阵是子集索引矩阵的 $(\omega!)^2$ 倍，而非零标量倍具有相同的行空间；这一步转换也已形式化（`rowSpace_windowInj_eq_windowSub`），它给出本文所用子集索引矩阵的证书（`claim11_iff_gram_subset`、`claim12_iff_gram_subset`）。Lean 核心未覆盖的矩阵层面认同——矩阵束与最大公因式的桥接、$\mathcal T$ 的矩阵形式、从多项式左逆到式 (30) 的逆向步骤以及编码——留在论文层面，也正是由精确算术重新检查的内容；在所引用的经典事实中，断言 1、断言 8 与断言 9 的秩恒等式、可解性判据与 Bézout 步骤也在工件中得到证明，因此那里引用只起缩短证明的作用，其余被引用的事实没有被形式化。工件位于 <https://github.com/Zhengshuji/q1-functional-observer>。

**表 V**：本文每条陈述在何处得到验证。*覆盖*：*Lean* 表示除本文的假设之外不含额外假设，*Lean-cond.* 表示相对于所声明的实代数后端。*表述*：*字面* 指本文的陈述，*一般* 指更强的陈述而其特例即本文的陈述，*抽象* 指对线性映射或子模的同一内容。*桥接*：*–* 指没有实质内容留在论文层面，*桥接* 指所证明的矩阵族尚未桥接到本文的，*模型* 指仅证明某个代价模型的算术。归约与计数不是编号陈述，仍停留在论文层面（第 5.1 节）。

| 陈述 | 覆盖 | 表述 | 桥接 | Lean 声明 |
|---|---|---|---|---|
| 断言 1 | Lean | 一般 | – | `rank_vstack_add_rank_mul` |
| 断言 2 | Lean | 一般 | – | `DEC_iff_compressed` |
| 断言 3 | Lean | 抽象 | – | `claim3_attainable` |
| 断言 4（正向） | Lean | 抽象 | – | `claim4_sandwich` |
| 断言 4（逆向） | Lean | 抽象 | – | `claim4_converse` |
| 断言 5 | Lean | 抽象 | – | `claim5_conditions_depend_on_W` |
| 断言 6 | Lean | 抽象 | – | `claim6_struct` |
| 断言 7 | Lean | 一般 | – | `claim7_DEC_succ` |
| 断言 8（秩形式） | Lean | 字面 | – | `claim8_rank_consistency` |
| 断言 8（析取） | Lean | 字面 | – | `claim8_disjunction` |
| 断言 9 | Lean | 字面 | – | `exists_bezout_family_real` |
| 断言 10 | Lean | 一般 | – | `rowSpace_windowMatrix_eq_windowSet` |
| 断言 11 | Lean | 抽象 | – | `claim11_iff_gram` |
| 断言 12 | Lean | 抽象 | – | `claim12_iff_gram` |
| 断言 13 | Lean | 字面 | – | `exists_rational_bases_bounded` |
| 断言 14 | Lean | 字面 | – | `exists_chart_bases` |
| 断言 15（系数） | Lean | 字面 | – | `pencilMinor_coeff_bitLen_le` |
| 断言 15（Gram 条目） | Lean | 字面 | – | `compressedGram_entry_bitLen_le` |
| 断言 15 (iv) ETR 系数高度 | 论文层面 | – | – | – |
| 断言 16 (i)-(iii) | Lean | 字面 | – | `claim16_i_iff_iii` |
| 断言 16 (iii)⇒(iv) | Lean | 字面 | – | `claim16_iii_implies_iv_of_gcd_isConst` |
| 断言 19 | Lean | 抽象 | 模型 | `bareiss_total_bit_cost_le_quadratic` |
| 断言 21 | Lean | 抽象 | 模型 | `bareiss_total_bit_cost_le_n21_L2` |
| 命题 4（归约） | Lean | 字面 | – | `prop4_r0_iff_spectral` |
| 命题 4（位复杂度） | 论文层面 | – | – | – |
| 定理 1 | Lean-cond. | 字面 | – | `theorem1_conditional_params_fixedDeg` |
| 定理 2 | Lean-cond. | 字面 | – | `theorem2_fpt_conditional` |
| 定理 5（编码） | Lean | 字面 | – | `DECℂ_iff_exists_encodes_auto` |
| 定理 5（编码规模） | 论文层面 | – | – | – |
| 推论 3（算术代价） | 论文层面 | – | – | – |
| 推论 6（位模型时间） | 论文层面 | – | – | – |

## 附录 A 显式规模界

本附录用显式常数推导第 4.1 节、第 4.2 节所依赖的系数界，使第 5.1 节所宣布的审计可以逐行核对。全文中 $h(X)$ 表示有理矩阵 $X$ 某元素的位长最大值（分子与分母位长中的较大者），$\tau$ 表示 $(A,C,L_0)$ 某元素的相应位长，$\mathcal L$ 表示输入位长，故 $\tau\le\mathcal L$ 且 $n,p,q,k,\omega,d_0\le n\le\mathcal L$；各断言均对 $\mathcal L\ge4$ 陈述，有限多个更小的输入由同样的算法以常数代价判定。这些常数是故意取得粗糙的、未作优化；每次应用断言 13 都要付出该断言中的因子 $n$，它来自对一个 $n$ 列矩阵逐行清除分母。

**断言 17**（输入数据）

(i) $h(CA)\le3\mathcal L$ 且 $h([C;CA])\le3\mathcal L$。(ii) 取 $\rho=\operatorname{rank}[C;CA]\le n$，则 $\ker[C;CA]$ 的一个基 $N$ 的元素、$\operatorname{row}[C;CA]$ 的一个基的元素，以及满足 $\ker D_0=\operatorname{row}[C;CA]$ 的矩阵 $D_0$ 的元素，其位长均不超过 $16n^2\mathcal L$。

> **思路**：$CA$ 的每个元素是 $n$ 个两输入元素乘积之和，故位长至多 $2\tau+\lceil\log_2 n\rceil\le3\mathcal L$；对断言 13 取 $\tau\le3\mathcal L$、$n$ 列与 $r=\rho$，得 $2\rho(3(n+1)\mathcal L+\log_2(\rho+1)+1)+1\le16n^2\mathcal L$。
> **Lean**：论文层面，无对应声明。

**断言 18**（压缩数据）

$h(AN)\le18n^2\mathcal L$，$h(M)\le18n^2\mathcal L$，$h(D)\le112n^4\mathcal L$，$h(h^0)\le18n^2\mathcal L$ 且 $h(g^0)\le20n^2\mathcal L$。

> **思路**：$AN$ 的每个元素是 $n$ 个乘积之和，而 $M=[N\ AN]$ 含 $N$；对断言 13 取 $\tau=18n^2\mathcal L$、$2k\le2n$ 列与 $r=d_0\le n$ 即得 $h(D)\le112n^4\mathcal L$，$h^0$、$g^0$ 则在 $h(N)$、$h(AN)$ 上各加一个输入元素位长与 $\lceil\log_2 n\rceil$。
> **Lean**：论文层面，无对应声明。

**断言 19**（无自由行情形的数据）

对 $r=0$ 且 $1\le\omega\le\min(q,k)$（$\omega=0$ 的情形是命题 4 的第 2 步）：$h(X)\le18n^2\mathcal L$ 且 $h(G)\le20n^2\mathcal L$；$\lambda X-G$ 的任一极大子式的每个系数位长至多 $22n^3\mathcal L$，$Z^{\mathsf T}Z$ 的每个元素位长至多 $47n^3\mathcal L$。

> **思路**：$X=H_{:,J}$ 是 $H=L_0N$ 的子矩阵；取 $H$ 的可逆 $\omega\times\omega$ 子式 $H_{I,J}$ 为枢轴块，用 Cramer 法则（分子替换*行*，因为 $yH_{I,J}=h$ 是行向量方程组）构造 $F$ 使 $FH=H_A$，Hadamard 给出 $h(F)\le41n^4\mathcal L$，再取 $G=H_{A,J}$ 即得 $h(G)\le20n^2\mathcal L$。极大子式的系数是至多 $\omega!\,2^\omega$ 个 $\omega$ 元乘积的带符号和，$Z^{\mathsf T}Z$ 的每个元素是至多 $\omega\cdot\#\{I\}$ 个两系数乘积之和，项数只贡献 $O(n\log n)$ 位。
> **Lean**：`bareiss_total_bit_cost_le_quadratic`（抽象，桥接模型）

**断言 20**（固定阶算法对应的系统）

$\Phi_{\omega,J}$ 中每个多项式的每个系数位长至多 $240q\,n^5\mathcal L$。

> **思路**：系数是 $\pm1$、$h^0$、$g^0$、$D$ 的元素、至多两个此类元素之积，或 $Z_Q^{\mathsf T}Z_Q$ 的单项式系数；断言 8 的秩相容多项式次数至多 $2t\le2qk$，其系数是至多 $2t$ 个元素之积的和，项数贡献至多 $4qn\mathcal L$ 位；取 $h(D)\le112n^4\mathcal L$ 与 $t\le qn$ 即得。
> **Lean**：论文层面，无对应声明。

**断言 21**（无自由行情形的系统）

系统 (30) 有 $N_{\rm unk}=(2\omega-1)q\omega\le2n^3$ 个未知量与 $N_{\rm eq}=2\omega^3\le2n^3$ 个方程。对每个方程清除一个公分母，得到一个整数系统，其元素位长至多 $\tau_1\le61n^3\mathcal L$。取 $M=\max\{N_{\rm unk},N_{\rm eq}\}\le2n^3$，无分数消元使整数的位长保持在 $M\tau_1+\operatorname{bitLen}(M!)+1\le123n^6\mathcal L$ 以内，并执行 $O(M^3)$ 次算术运算（至多 $8n^9$ 次），即 $O(n^{21}\mathcal L^2)$ 次位运算。

> **思路**：每个标量方程至多涉及 $2q\le2n$ 个系数（只出现相邻块 $S_{j-1},S_j$），故 $\tau_1\le(2n+1)\,20n^2\mathcal L+\log_2(2n+1)\le61n^3\mathcal L$；每个中间量都是整数系统的子式，Leibniz 界给出 $M\tau_1+\operatorname{bitLen}(M!)+1$（Hadamard 只把 $\operatorname{bitLen}(M!)$ 收紧为 $\tfrac M2\log_2M$，两者相差常数因子）。每次算术运算按操作数的 $B$ 位计为 $O(B^2)$，这一计费是正确的，因为消元是无分数的：中间量都是整数、除法是精确整数除法，若改按先作有理除法再作最大公因式归一计费，会得到更弱的 $O(n^{27}\mathcal L^4)$。
> **Lean**：`bareiss_total_bit_cost_le_n21_L2`（抽象，桥接模型）

**断言 22**（坐标卡数据）

$h(E_0)\le130n^4\mathcal L$ 且 $h(E_Q)\le39000n^8\mathcal L$；$\Psi_{t,\omega}$ 中每个多项式的每个系数位长至多 $78500n^9\mathcal L$。

> **思路**：$\mathcal T$ 与 $S$ 的基其元素位长分别至多 $112n^4\mathcal L$、$76n^4\mathcal L$，$W_0$ 的基至多 $130n^4\mathcal L$（界定 $E_0$）；$[A_{\mathcal T}^{\mathsf T};-A_{\mathcal V}^{\mathsf T}]$ 至多有 $2n$ 行、$3n$ 列、元素位长 $112n^4\mathcal L$，其核基位长至多 $2100n^6\mathcal L$，对 $[E_0;F_{\mathcal V}]$ 作行化简得 $h(E_Q)\le39000n^8\mathcal L$；$H(Y),G(Y)$ 关于 $Y$ 仿射，故极大子式的系数至多 $39100n^9\mathcal L$，而 $Z(Y)^{\mathsf T}Z(Y)$ 的系数至多 $78500n^9\mathcal L$。
> **Lean**：论文层面，无对应声明。

**断言 23**（汇总）

进入式 (25) 的系数位长满足：在定理 1 中 $\beta\le240q\,n^5\mathcal L$，在定理 2 中 $\beta\le78500n^9\mathcal L$；而命题 4 的系统具有断言 21 所述的大小与代价。

> **思路**：每一步都是两个初等估计之一的实例——对元素位长已知的整数矩阵的行列式用 Hadamard 不等式，以及 $T$ 个位长为 $b$ 的整数之和其位长至多 $b+\lceil\log_2 T\rceil$；第 4.1 至第 4.2 节的任何估计都没有超出它们。
> **Lean**：论文层面，无对应声明。

**小结**：把上述界按量归并如下。

| 量 | 界 | Lean |
|---|---|---|
| $h(CA)$、$h([C;CA])$ | $\le3\mathcal L$ | 论文层面 |
| $h(N)$、$h(D_0)$（$\ker[C;CA]$） | $\le16n^2\mathcal L$ | 论文层面 |
| $h(AN)$、$h(M)$、$h(h^0)$、$h(X)$ | $\le18n^2\mathcal L$ | 论文层面 |
| $h(g^0)$、$h(G)$ | $\le20n^2\mathcal L$ | 论文层面 |
| $h(D)$ | $\le112n^4\mathcal L$ | 论文层面 |
| 极大子式系数（$r=0$） | $\le22n^3\mathcal L$ | 论文层面 |
| $Z^{\mathsf T}Z$ 的元素 | $\le47n^3\mathcal L$ | 论文层面 |
| $\Phi_{\omega,J}$ 的系数 | $\le240q\,n^5\mathcal L$ | 论文层面 |
| 式 (30) 的整数系统 | $\tau_1\le61n^3\mathcal L$，中间量 $\le123n^6\mathcal L$，$O(n^{21}\mathcal L^2)$ 次位运算 | `bareiss_total_bit_cost_le_n21_L2` |
| $h(E_0)$ | $\le130n^4\mathcal L$ | 论文层面 |
| $h(E_Q)$ | $\le39000n^8\mathcal L$ | 论文层面 |
| $\Psi_{t,\omega}$ 的系数 | $\le78500n^9\mathcal L$ | 论文层面 |

## 参考文献

1. J. A. Fernando, H. Trinh, L. Jennings. Functional observability and the design of minimum order linear functional observers. *IEEE Trans. Automat. Control* 55(5):1268–1273, 2010.
2. M. Darouach, J. A. Fernando. On functional observability and functional observer design. *Automatica*, vol. 173, Art. no. 112115, 2025, doi: 10.1016/j.automatica.2025.112115.
3. J. A. Fernando. A minimum-order functional observer beyond the Darouach and Luenberger constructions. arXiv:2609.33615, 2026 (preprint).
4. J. A. Fernando. Complete characterization of minimum-order functional observers from Darouach to Luenberger. arXiv:2609.37992, 2026 (preprint).
5. Y. Zhang, T. Fernando, M. Darouach. Functional observability, structural functional observability, and optimal sensor placement. *IEEE Trans. Automat. Control*, vol. 70, no. 3, pp. 1592–1607, 2025, doi: 10.1109/TAC.2024.3462558. (arXiv:2307.08923.)
6. P. Dey, N. Balachandran, D. Chatterjee. Complexity of constrained sensor placement problems for optimal observability. *Automatica*, vol. 131, Art. no. 109758, 2021, doi: 10.1016/j.automatica.2021.109758.
7. J. Löfberg. Static output-feedback stabilization is NP-hard. arXiv:2609.16886, 2026 (preprint).
8. G. Barkai, I. Shames. On the NP-hardness of unconstrained static output feedback stabilization. arXiv:2609.38728, 2026 (preprint).
9. Z. Liu. Computational complexity of static output feedback stabilization. arXiv:2610.00390, 2026 (preprint).
10. A. Majumdar. Affine rank minimization is $\exists\mathbb R$ complete. arXiv:2602.14037, 2026 (preprint).
11. R. A. Horn, C. R. Johnson. *Matrix Analysis*. 2nd ed. Cambridge University Press, 2013.
12. J. von zur Gathen, J. Gerhard. *Modern Computer Algebra*. 3rd ed. Cambridge University Press, 2013.
13. I. Z. Emiris, B. Mourrain. Matrices in elimination theory. *J. Symbolic Comput.* 28(1–2):3–44, 1999, doi: 10.1006/jsco.1998.0266.
14. S. Lang. *Algebra*. Revised 3rd ed. Graduate Texts in Mathematics 211, Springer, 2002.
15. A. Fabiano, D. C. Struppa. Bounds for the degrees of the entries of left inverses of polynomial matrices. *Multidimensional Systems and Signal Processing*, vol. 1, no. 1, pp. 67–74, 1990, doi: 10.1007/BF01812207.
16. Th. Beelen, P. Van Dooren. An improved algorithm for the computation of Kronecker's canonical form of a singular pencil. *Linear Algebra Appl.* 105:9–65, 1988.
17. J. Renegar. On the computational complexity and geometry of the first-order theory of the reals. Part II: The general decision problem. *J. Symbolic Comput.* 13(3):301–327, 1992, doi: 10.1016/S0747-7171(10)80004-5.
18. Minimum order and minimum-order construction for functional observers. Companion manuscript, 2026. Cited for the optimization and construction problems and for the spectral lower bound on the minimum order.
