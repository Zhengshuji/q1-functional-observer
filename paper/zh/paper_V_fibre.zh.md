# 自由行纤维：一个多项式判据与函数观测器可行性的几何

*The free-row fibre: a polynomial criterion and the geometry of functional observer feasibility*

> **同步状态（2026-11-30）**：英文 `paper/paper_V_fibre.tex` 与 PDF 是唯一事实源，本文的节序、定理
> 编号与结论跟随该 PDF。两模型之分（全自由模型与规定 `L_0` 的固定行模型）、反例，以及修正后的
> 固定行纤维与固定谱因子（定理 28、29，§V-E）已同步；若英文正文再变，本节与相应章节需在同一
> commit 内跟随，否则在此标注 stale。

**关键词**：函数观测器；多项式矩阵；最大公因式；Grassmann 流形；常秩；单侧随机检验

对原问题中的**规定行模型**，只有 $R$ 变动：$L_0$ 的 $r_0$ 行给出固定的压缩块 $P_0$，自由行只剩 $r=q-r_0$ 行，正确的纤维维数是 $r\,a=(q-r_0)a$ 而不是 $q\,a$。由全自由纤维通向规定行的朴素通道是**假**的：我们给出 $q=3>d'=2$ 的反例——每个纤维点都逐点坏，却不存在与纤维参数无关的谱值。在 $\dim\mathcal B_0<r$（$\mathcal B_0$ 是规定行的 incidence 空间，$P_0^{\mathrm{red}}(\alpha)v=0$）的充分条件下，我们证明修正后的固定行纤维（定理 28）与固定谱因子（定理 29）；全自由模型中的分层闭性与不可行性陈述**不**适用于规定行模型，后者的外层搜索仍未解决；失败检验仍归结为结式恒为零，故单个纤维仍可用单侧（随机）检验判定。本文不对该区域作外部概率界，也不声称任何硬度结论。

## 摘要

对具有量测输出与指定观测器行分块 $L_0$ 的线性系统，$q$ 阶函数观测器（functional observer）存在，当且仅当某个矩阵 $L=[L_0;R]$ 同时满足一个代数秩条件与一个谱秩条件。这样的 $R$ 是否存在是一个量词交替：所问的是观测器行空间的某个子空间，使得某一族矩阵在其上具有常秩。本文直接研究该族矩阵。固定观测器的压缩行空间 $U$ 并转到自由行后，$LA$ 的可取值构成一个仿射空间——即*纤维*（fibre）——在**全自由扩大模型**（全部 $q$ 行都可变）中非空时其维数为 $q\,a$，其中 $a=\dim(U\cap T)$，而 $T$ 是在不可观测子空间上消失的行对所能达到的内在空间。在纤维上，谱条件等价于单个最大公因式的次数为零，该最大公因式在纤维的有理函数域上计算；对每个固定的压缩秩，判据是多项式的，且不需要降秩轨迹（drop locus）递归，即不需要对哪个子式非零作情形区分。随后我们刻画整个纤维失败的情形。在全自由模型中，若观测器行数 $q$ 超过压缩秩 $d'$，且纤维方向对所有行相同——本文正是这种情形——则纤维的失败必然是一个固定的谱因子：公因式与纤维参数无关。于是坏集在每个 $a=\dim(U\cap T)$ 为常数的层上闭（在整个 Grassmann 流形上的闭性一般不成立；第 VI 节 (E)），可行集在该层上相对开，而不可行恰等价于整个相容层都由坏点构成。失败检验归结为检查某个结式是否恒为零，这给出对单个纤维的单侧（随机）检验；在一个显式的参数区域上——当相容性自动成立时——外层存在性问题继承这种单侧接受，且不声称任何外部概率界。该陈述属于**全自由模型**：所检验的纤维是定理 2 的纤维，故此处找到的可行 $U$ 不一定承载规定的行 $L_0$（定理 28）；规定行模型的外层搜索仍未解决。我们还记录了该判据*没有*解决什么：相容性是真实约束的薄层仍然可以可行——薄层不会自动变坏——但在该处判定包含关系仍然开放，且不声称任何硬度结论。

## I 引言

函数观测器在不估计状态本身的前提下估计状态的指定线性函数，其阶可以远低于 Luenberger 观测器的阶。设计问题是定量的：对给定系统与给定的一组泛函，哪些阶可以达到，以及能否廉价地判定？该特征刻画是经典的 [1, 2]，并且最近已按阶逐阶补全 [3, 4]；计算问题尚未解决。姊妹论文 [5] 给出判定指定阶观测器是否存在的参数化上界；姊妹论文 [6] 确定最小阶。两者都在下文引入的压缩对象上工作，但都未分析本文所研究的对象。

两个观测器条件把观测器矩阵与其和系统矩阵的乘积耦合在一起：同一组自由行同时产生两者。记 $L=[L_0;R]$ 为观测器矩阵（矩阵符号不用 $\mathcal L$），输入长度记为 $\mathcal L_{\mathrm{in}}$。取 $K_0=\ker[C;CA]$ 及 $K_0$ 的一组基 $N$，两个条件为

$$
\operatorname{rank}[LA;L;CA;C]=\operatorname{rank}[L;CA;C],\tag{1}
$$

$$
\operatorname{rank}[\lambda L-LA;CA;C]=\operatorname{rank}[L;CA;C] \quad\text{for all }\lambda .\tag{2}
$$

两者都只通过两个压缩块依赖 $L$

$$
H=LN\in\mathbb C^{q\times k},\qquad H_A=LAN\in\mathbb C^{q\times k},\tag{3}
$$

并分别化为一个行空间包含关系与一个常秩条件：

$$
\operatorname{row}H_A\subseteq\operatorname{row}H,\qquad \operatorname{rank}(\lambda H-H_A)=\operatorname{rank}H\quad\forall\lambda .\tag{4}
$$

全文中 $H$ 都是*行满秩*（row-full-rank）的：$\operatorname{rank}H=d'$，其中 $d'\le q$ 为压缩秩。这正是使矩阵束的秩自动被 $d'$ 上界限制的原因——$\lambda H-H_A$ 有 $q$ 行，而 $H_A$ 的各行落在 $H$ 的各行之中——因此下面的判据只需检查下界。若没有该假设，等价性可能失效：取 $H=0_{2\times2}$ 与 $H_A=-I_2$，有 $d'=\operatorname{rank}H=0$，而 $\operatorname{rank}(\lambda H-H_A)=2$ 对每个 $\lambda$ 成立。行对 $(H,H_A)$ 并非任意：它取遍由 $r$ 个自由行可达的行对，这是 $\mathbb C^{2k}$ 的一个子空间，只依赖 $A$、$C$ 与 $L_0$。选择这些行是唯一的设计自由度，而两个条件方向相反——式 (1) 希望 $H_A$ 小，式 (2) 希望矩阵束 $\lambda H-H_A$ 保持其秩。

本文固定 $H$，并考察当 $H_A$ 在自由行所能给出的取值上遍历时 式 (2) 会怎样。答案是仿射空间，即纤维；在该空间上谱条件成为单个多项式次数条件。使之有用的三个事实是：纤维是维数已知的仿射空间；其维数由 $a=\dim(U\cap T)$ 支配——其中 $U$ 是 $H$ 的行空间，$T$ 是行对的内在空间；以及当 $q>d'$（行数超过压缩秩）时，式 (2) 在整个纤维上的失败不可能依赖参数。

### I-A 证明了什么

第 II 节建立纤维并证明它或为空、或是维数 $q\,a$ 的仿射空间（定理 2）。第 III 节证明判据：在纤维上，式 (2) 对某点成立当且仅当 $\lambda H-H_A$ 的所有 $d'$ 阶子式（在纤维的有理函数域上计算）的最大公因式次数为零（定理 4）；判据只依赖内在可达集（定理 6），它产生的见证具有多项式高度（定理 7），而检验它是一个单侧随机过程（定理 8）。第 IV 节刻画整个纤维的失败：当 $q>d'$ 时失败是一个固定的谱因子（定理 13），因此坏集在每个 $a$ 为常数的层上闭（定理 14；整体闭性失效，见例 27），而不可行恰是相容层包含于坏集（定理 15）。第 V 节把这些转化为显式区域上的过程（定理 19），并在不变子空间构成有限集时通过枚举解决 $\tau=1$ 层（定理 22）；§V-E 给出两模型之分的更正：规定行模型下的固定行纤维（定理 28）与固定谱因子（定理 29），并附一个说明朴素通道失效的反例。第 VI 节陈述仍然开放的问题。

### I-B 未声称什么

不声称任何硬度结论，也不声称一般情形的多项式时间判定过程。判据对固定的压缩秩是多项式的，而随机过程只在相容层大到足以抽样的地方判定外层问题；相容性是真实约束的薄层仍然开放（第 VI 节）。我们也不声称纤维判据是*那个*自然算法：它是纤维的几何所提供的判据。

## II 预备

### II-A 记号

矩阵的元素为复数、数据为有理数；$\operatorname{row}M$ 表示行空间，$\operatorname{rank}M$ 表示其维数。对子空间 $U$ 与有 $k$ 列的矩阵 $X$，$UX=\{uX:u\in U\}$ 是子空间；对有 $q$ 行的矩阵 $X$ 与 $U\subseteq\mathbb C^{k}$，用 $U-X$ 表示第 $i$ 行落在 $U-X_i$ 中的矩阵之集；关于 $U-X$ 的陈述按行理解。矩阵束（pencil）是元素为 $\lambda$ 的至多一次多项式的矩阵。

**本系列中的位置。** 这是三篇中的第三篇。Paper I 判定可行性、Paper II 求最小阶；本篇固定压缩行空间，
研究自由行能做什么。它使用 Paper I 的压缩与子式/gcd 工具，并把 Paper II 的最小阶作为背景，但不重证它们
的定理、也不改它们的假设：Paper I 与 II 中没有任何陈述依赖下文的结论。

**与姊妹论文的符号接口。** 全局记号以 Paper I 与 Paper II 为准；本文的对应关系是：

* $L=[L_0;R]$ 是观测器矩阵，$r_0$ 是规定行数，$r=q-r_0$ 是自由行数，$\mathcal L_{\mathrm{in}}$ 是输入长度。
* $d'=\omega=\operatorname{rank}H$，其中 $\omega$ 是 Paper I/II 的压缩秩。
* $\mathcal T_{\mathrm{pair}}=\operatorname{row}[N\ \ AN]$ 是完整可达行对空间；$T_{\ker}=\{lAN:\ lN=0\}$ 是本文使用的第二分量空间，本文简写 $T:=T_{\ker}$，它不等于 $\mathcal T_{\mathrm{pair}}$。
* $a_{\mathrm{fib}}=\dim(U\cap T_{\ker})$ 是纤维交维数；Paper I/II 使用的 $a_0=\operatorname{rank}[U_0;V_0]$ 是另一个不变量。本文的 $a$ 一律指 $a_{\mathrm{fib}}$。
* $t_{\mathrm{quot}}=\dim(W/W_0)$ 是 Paper II 的商空间维数；本文用 $\tau=\dim T_{\ker}$，区域参数是 $\rho=d'+\tau-k$（不是 $r$）。
* $M_{\mathrm{pair}}=[N\ AN]$，$U_0=\operatorname{row}(L_0N)$，$V_0=\operatorname{row}(L_0AN)$，$W_0=\operatorname{row}(L_0M_{\mathrm{pair}})$，$W=\operatorname{row}[H\ H_A]$。注意 $W_0=\operatorname{row}[U_0\ V_0]$：只用 $U_0$ 会丢掉部分规定行信息，故固定行陈述使用整块 $(H_0,H_{A,0})=(L_0N,L_0AN)$。
* $E=AN-NZ'$ 是式 (6) 中的矩阵分解，**不是** $W$；定理 13 与定理 29 的方向矩阵写作 $M_{\mathrm{dir}}$（不是 $M$）。
$\mathbb C^k$ 的 $d'$ 维子空间构成的 Grassmann 流形记为 $\mathrm{Gr}(d',k)$；包含固定 $U_0$ 的子空间写作 $U\supseteq U_0$。对域 $F$ 与集合 $S\subseteq F[\lambda]$，$\gcd S$ 表示首一最大公因式，并约定 $\gcd\varnothing=1$。

### II-B 可达行对与纤维

**引理 1**

当 $L$ 取遍满足 $LN=H$ 的 $q\times n$ 矩阵、$i$ 取遍各行时，第 $i$ 行的行对 $(H_i,(H_A)_i)$ 取遍 $\operatorname{row}[N\ |\ AN]$。因此，令 $U=\operatorname{row}H$ 及

$$
\mathcal K(H)=\bigl\{K\in\mathbb C^{q\times k}:\ (H_i,K_i)\in\operatorname{row}[N\ |\ AN]\ \ \forall i\bigr\},\tag{5}
$$

$H_A$ 取遍 $\mathcal K(H)$，而 式 (1) 即条件 $K\in\mathcal K(H)\cap U^{q}$，也就是对每个 $i$ 有 $K_i\in U$。

**证明**：行 $l\in\mathbb C^{n}$ 给出行对 $(lN,lAN)\in\operatorname{row}[N\ |\ AN]$；反之，该行空间的每个元素都具有这种形式，因为其前半部分在 $K_0$ 上确定 $l$，而 $N$ 是 $K_0$ 的基。把所有行汇集即得。最后一个论断是 式 (1) 在式 (4) 中的定义。∎

为描述纤维，我们使用在 $K_0$ 上消失的行对构成的空间。令

$$
T=\{lAN:\ lN=0\}\subseteq\mathbb C^{k}.\tag{6}
$$

该空间只依赖 $A$ 与 $K_0$，不依赖任何坐标选取：若 $lN=0$，则对每个 $Z'$ 有 $lNZ'=0$，且 $T=\{l(AN-NZ'):lN=0\}$。取 $Z'\in\mathbb C^{k\times k}$ 并记 $E=AN-NZ'$；则 $(lN,lAN)=(lN,\,lNZ'+lE)$，故

$$
H_A=HZ''+G',\qquad Z''=Z'+W_{\mathrm{top}},\qquad G'\in T^{q},\tag{7}
$$

这里 $E=AN-NZ'$ 是 $n\times k$ 的，并按 $E=NE_{\mathrm{top}}+[0;E_{\mathrm{bot}}]$ 分解，其中 $E_{\mathrm{top}}\in\mathbb C^{k\times k}$、$E_{\mathrm{bot}}\in\mathbb C^{(n-k)\times k}$；式 (6) 的空间 $T$ 等于 $\operatorname{row}(E_{\mathrm{bot}})$，且 $Z''=Z'+E_{\mathrm{top}}$。$Z'$ 的不同选取在 $T^{q}$ 内平移 $G'$ 并改变参数化，而不改变矩阵束 $\lambda H-H_A$。

**定理 2**（纤维）

固定 $H$，令 $U=\operatorname{row}H$、$d'=\operatorname{rank}H$。按定义，此 $H$ 的 $H_A$ 的可取值是同时满足 式 (1) 的行对，即 $\mathcal K(H)\cap U^{q}$ 的元素；它们为 $HZ''+\mathcal F_U$，其中

$$
\mathcal F_U=\prod_{i=1}^{q}\bigl(T\cap(U-H_iZ'')\bigr).\tag{8}
$$

或者 $\mathcal F_U=\varnothing$，或者 $\mathcal F_U$ 是维数 $q\,a$ 的仿射空间，其中 $a=\dim(U\cap T)$。此外，$\mathcal F_U\ne\varnothing$ 当且仅当 $UZ''\subseteq U+T$，此时 $\mathcal F_U\cong\prod_i (U\cap T)$。

**证明**：由引理 1，$H_A=HZ''+G'$（$G'\in T^{q}$）对 $H$ 可取，恰为对每个 $i$ 有 $H_iZ''+G_i'\in U$，即 $G_i'\in T\cap(U-H_iZ'')$。集合 $T\cap(U-H_iZ'')$ 是仿射空间与子空间之交，故或为空、或是 $T\cap U$ 的陪集。取乘积得维数 $q\cdot\dim(T\cap U)$。关于非空性：$T\cap(U-x)\ne\varnothing$ 当且仅当 $x\in U+T$；而对 $H_i\in U$ 的各行 $H_iZ''$，对所有 $i$ 满足此条件恰为 $UZ''\subseteq U+T$。∎

*适用范围。* 定理 2 的纤维是 $L$ 的全部 $q$ 行都自由时的纤维。若 $L_0$ 被规定，其 $r_0$ 行固定，正确的纤维维数为 $(q-r_0)a$ 而非 $q\,a$；固定行版本见 §V-E 的定理 28。特别地，$q\,a$ 不是原规定行问题的纤维维数。

**注记 3**

$T$ 是内在的，但 $Z''$ 与 $T$ 的描述随 $\mathbb C^n$ 中补空间的选取而变；下面的定理 6 断言判据不依赖该选取。一切都由 $(H,Z'',T)$ 计算，而不同分解给出的纤维在 $T^{q}$ 内相差一个平移。

## III 判据

全文中 $F=\mathbb C(t)$ 是纤维参数的有理函数域；对 $G'\in F^{q\times k}$ 记 $P(\lambda)=\lambda H-HZ''-G'\in F[\lambda]^{q\times k}$。只有 $(\lambda H-H_A)$ 起作用，故下面的判据对一般的 $K=HZ''+G'\in F^{q\times k}$（$G'\in T^{q}$）陈述。

**定理 4**（判据）

假设 $d'\ge1$ 且 $\mathcal F_U\ne\varnothing$。则以下两条等价。

1. 存在 $G'\in\mathcal F_U$，使得对所有 $\lambda$ 有 $\operatorname{rank}P(\lambda)=d'$。
2. $\deg_\lambda g=0$，其中 $g$ 是 $\lambda H-HZ''-G'$ 的所有 $d'\times d'$ 子式在 $F[\lambda]$ 中的最大公因式。

**证明**：记 $f_j$ 为这些子式。$F[\lambda]$ 上的矩阵对每个 $\lambda\in\overline F$ 具有常秩 $d'$，当且仅当由 $f_j$ 生成的理想包含一个非零常数，即 $\gcd_j f_j\in F^{\times}$；这是多项式矩阵无特征值的标准 gcd 判据，见文献 [8] 第 6 章。关于与“存在某点”的等价性，注意 $f_j$ 是纤维参数 $t$ 的多项式、系数在 $\mathbb C[\lambda]$ 中，故 $\deg g=0$ 表明 $f_j$ 的某个系数在 $\mathbb C[t]$ 中的多项式组合（清分母之后）是非零常数 $D\in\mathbb C[t]$。在满足 $D(t_0)\ne0$ 的 $t_0$ 处取值，得到仿射空间 $\mathcal F_U$ 的一点，在该点处特殊化后的各子式互素，故秩恒为 $d'$。反向不能逐点论证：单个坏点不会使一般 gcd 次数为正，因为降秩点可能随纤维参数移动（例 24 就是一个它不移动的情形）。成立的是推论 10，反向论证用的也正是它：若一般 gcd 次数为正，则其本原代表元具有常数的 $\lambda$ 首项系数（$H$ 的某个非零 $d'$ 阶子式），故由引理 5，纤维的每一点都是坏的。由于 $\mathcal F_U$ 是 $\mathbb C$ 上以 $t$ 为坐标的仿射空间，而 $D$ 是非零多项式，这样的 $t_0$ 存在。∎

使判据有效的那一步是：次数为正的公因式在特殊化下不会消失，只要其在 $\lambda$ 中的首项系数是常数。这是唯一用到子式结构的地方，且它已通过机器检查。

**引理 5**（特殊化）

设 $h\in\mathbb C[t][\lambda]$ 的 $\lambda$ 首项系数等于非零常数 $c$。则对每个 $t_0$ 有 $\operatorname{natDegree}\bigl(h(t_0,\cdot)\bigr)=\operatorname{natDegree}h$；从而 $\mathbb C[t][\lambda]$ 中 $h\mid f$ 蕴含 $h(t_0,\cdot)\mid f(t_0,\cdot)$。

**证明**：写 $h=\sum_{j\le n}h_j\lambda^{j}$，其中 $h_n=c$。$h(t_0,\cdot)$ 中 $\lambda^{n}$ 的系数是 $h_n(t_0)=c\ne0$，故次数不会下降；关于整除性，把环同态 $\mathbb C[t]\to\mathbb C$、$t\mapsto t_0$ 作用于恒等式 $f=qh$。∎

至少一个 $d'$ 阶子式的首项系数是这种常数：行 $I$ 与列 $J$ 上满足 $\det H_{IJ}\ne0$ 的子式，其首项系数为 $\det H_{IJ}$，非零。因此次数为正的 $g$ 具有首项系数为常数的本原代表元，引理 5 适用：纤维的每一点都是坏的。这就是下面推论 10 的内容。

**定理 6**（内在形式）

定理 4 的判据只依赖 $H$ 与式 (5) 的可达集 $\mathcal K(H)$，不依赖 $Z'$、$T$ 的补空间或 $K_0$ 的基的选取：可行性是指存在 $K\in\mathcal K(H)\cap U^{q}$，使得 $\lambda H-K$ 的 $d'$ 阶子式互素。

**证明**：两个对象 $\mathcal K(H)$ 与 $T$ 都只由 $A$、$C$、$K_0$ 定义（引理 1、式 (6)），而由定理 2，映射 $K\mapsto G'=K-HZ''$ 是 $\mathcal K(H)\cap U^{q}$ 与 $\mathcal F_U$ 之间的双射。参数化之间的双射不改变函数域，故 gcd 在同一域中计算、其次数相同。∎

**定理 7**（见证）

设输入 $(A,C,L_0)$ 的元素为有理数、$U$ 在 $\mathbb Q$ 上有定义，且 $\mathcal F_U\ne\varnothing$、$\deg_\lambda g=0$。则存在 $G'\in\mathcal F_U(\mathbb Q)$，其元素的位长为 $\operatorname{poly}(\mathcal L,d',H_D)$，其中 $\mathcal L$ 是输入长度，$H_D$ 是下文构造的结式 $D$ 的系数高度；$D$ 的次数至多 $2d'^{2}$，但用 $\mathcal L$ 表示 $H_D$ 的界在本文中*未*被证明（第 VI 节 (B)），故`位长为 $\operatorname{poly}(\mathcal L,d')$`这一无条件陈述未被声称。若唯一可行的 $U$ 定义在代数扩域上——当 $t\le1$ 时可能发生，此时可行的 $U$ 是 $Z''$ 的不变子空间——则见证可能是代数的，且不声称任何高度界（第 VI 节 (C)）。

**证明**：取各子式的两个常系数组合 $F_1,F_2$，使 $\gcd_{F[\lambda]}(F_1,F_2)=1$（一般组合即可，因为总 gcd 为 1）。其结式 $D=\operatorname{Res}_\lambda(F_1,F_2)\in\mathbb Q[t]$ 非零，而 Sylvester 矩阵的伴随给出 $UF_1+VF_2=D$，其中 $U,V$ 为多项式，故不需要清分母。Sylvester 矩阵的阶至多 $2d'$，元素在 $t$ 中的次数至多 $d'$，故 $\deg_t D\le 2d'^{2}$。次数为 $\delta$ 的非零多项式在网格 $\{0,\dots,\delta\}^{N}$ 上存在不为零的点（对 $N$ 归纳），故存在坐标大小为 $O(\log\delta)$ 的有理 $t_0$ 使 $D(t_0)\ne0$。在该点处特殊化后的各子式互素：任何公因式 $h$ 都会整除 $F_1(t_0),F_2(t_0)$，从而整除 $D(t_0)\ne0$。纤维坐标关于 $t_0$ 是仿射的，而自由行可由解 $l[N\ AN]=K_i$ 从 $K$ 恢复，这只增加多项式高度。∎

**定理 8**（单侧检验）

固定该族中一个 $\lambda^{d'}$ 系数 $\det H_{I,J}$ 非零的元素 $f$（因 $\operatorname{rank}H=d'$ 这样的元素存在，其 $\lambda$ 次数为 $d'$，且在任一特殊化下仍为 $d'$），并从其余元素中取一个常系数组合 $g_c=\sum_j c_jf_j$（其在参数函数域上的 $\lambda$ 次数记为 $m_c$）；令 $D_c=\det S_{d',m_c}(f,g_c)$，即\emph{固定}尺寸 $(d',m_c)$ 的 Sylvester 矩阵的行列式。若纤维是坏的（定义 9），则对每个 $c$ 有 $D_c\equiv0$。若纤维可行，则 $D_c\equiv0$ 只在系数空间的一个真闭子集上成立：对一般的 $c$ 有 $\gcd(f,g_c)=1$ 且 $D_c\not\equiv0$（引理 28）。于是，从网格中抽样 $c$、从网格中抽样 $t_0$，并在 $D_c(t_0)\ne0$ 时判定纤维可行，是单侧的：坏的纤维从不会被报为可行，而可行的纤维被报出的概率至少为 $1-2d'^{2}/|S|-d'/|S_c|$，其中 $|S_c|$ 是系数网格的大小，且两个网格是*独立*抽样的；该界适用于可行的纤维（对坏的纤维接受概率为零，陈述是空的），族的退化情形按附录 A-B 删除。$D_c$ 在 $c$ 中的次数至多 $d'$，因为 $\det S_{d',m_c}(f,g_c)$ 关于 $g_c$ 的系数是 $d'$ 次齐次的，而每个系数关于 $c$ 是线性的。

**证明**：若纤维的每一点都是坏的，则对每个 $t$，特殊化后的各子式有公共根；由于 $f$ 与 $g_c$ 都是该族的成员，故 $\gcd(f(t,\cdot),g_c(t,\cdot))\ne1$。$S_{d',m_c}(f,g_c)$ 的元素是 $t$ 的多项式，故 $D_c(t)$ 是特殊化后矩阵的行列式；有公共根使该矩阵奇异，与 $g_c$ 特殊化后的次数无关（公共因子给出固定尺寸下的非零核向量）。于是对每个 $t$ 有 $D_c(t)=0$，即 $D_c\equiv0$——这里不需要次数保持。若纤维可行，则 $\deg g=0$，故存在纤维中的点 $t_0$，使特殊化后的各子式互素。在该点处，引理 28 的论证（在域 $\mathbb C$ 上施行）产生一个关于*常*系数向量 $c_0\in\mathbb C^{m-1}$ 的非零多项式 $h(c_0)$，其次数至多 $d'$，其零点集包含所有满足 $\gcd(f(t_0),g_c(t_0))\ne1$ 的 $c$。于是使 $D_c\equiv0$ 的常向量 $c_0$ 构成 $\mathbb C^{m-1}$ 中由 $h$ 截出的真闭子集，在其外 $D_c\not\equiv0$。两个抽样步骤（系数向量 $c$ 与纤维点 $t_0$）相互独立，对 $t$ 次数至多 $2d'^{2}$ 的 $D_c$ 应用 Schwartz–Zippel 引理即得所述界。∎

## IV 坏集

**定义 9**

固定 $U_0=\operatorname{row}(L_0N)$。对满足 $U\supseteq U_0$ 的 $U\in\mathrm{Gr}(d',k)$，若 $\mathcal F_U\ne\varnothing$ 且每个 $G'\in\mathcal F_U$ 都在某个依赖于 $G'$ 的 $\lambda$ 处使 式 (2) 失败（逐点意义），则称 $U$ 是*坏的*（bad）；若此外存在单个 $\lambda_0$ 对所有 $G'$ 都成立，即对每个 $G'\in\mathcal F_U$，$\lambda_0H-HZ''-G'$ 的所有 $d'$ 阶子式都为零，则称 $U$ 是*一致坏的*（uniformly bad）。记坏集为 $\mathcal B$，一致坏集为 $\mathcal B_{\mathrm{unif}}$。定理 13 表明，当 $q>d'$ 且纤维方向对所有行相同时，两者重合。

**推论 10**

若 $\deg_\lambda g\ge1$，则纤维的每一点都是坏的：$g$ 的本原代表元具有常数首项系数并整除每个子式，故由引理 5，它在每个 $t_0$ 处都保留一个公因子。

下一个定理是本文赖以构建的结构性陈述：一旦 $q>d'$，失败不可能依赖参数，因为纤维方向对所有行相同。

**命题 11**（系数检验）

把每个非零 $d'$ 阶子式写作 $f_I(\lambda,y)=\sum_e\lambda^{e}\sum_m a_{I,e,m}y^{m}$，并令 $q_{I,m}(\lambda)=\sum_e a_{I,e,m}\lambda^{e}\in\mathbb C[\lambda]$。假设 $\mathcal F_U\ne\varnothing$。则 $U$ 在定义 9 的意义下是*一致*坏的（单个 $\lambda_0$ 对整个纤维都成立）当且仅当族 $\{q_{I,m}\}_{I,m}$ 有公共根。逐点意义是由定理 4 的 gcd 判据刻画的那一个；在定理 13 之下两者一致。当 $q>d'$ 时定义 9 的两个概念重合（定理 13）；当 $q=d'$ 时每个纤维非空的 $U$ 都是逐点坏的，而 $\mathcal B=\mathcal C$ 可能失效，故命题对一致意义陈述，而定理 13 正是把两者联系起来的结果。

**证明**：固定的 $\lambda_0$ 在纤维的每一点处消灭每个子式，恰为每个 $f_I(\lambda_0,\cdot)$ 作为 $y$ 的多项式为零，这等价于对所有 $I,m$ 有 $q_{I,m}(\lambda_0)=0$。故公共根存在恰为某个 $\lambda_0$ 使纤维在每一点处都是坏的。∎

**推论 12**（一致坏集在每个层上闭）

固定 $a=\dim(U\cap T)$ 为常数的层。则 $\mathcal B_{\mathrm{unif}}$ 在该层中闭，且在定理 13 的假设下 $\mathcal B$ 亦如此。在整个 $\mathrm{Gr}(d',k)$ 上的闭性一般不成立：各层只是局部闭的，而 $a$ 的跳跃轨迹是它们的公共边界（例 27，第 VI 节 (E)）。

**证明**：固定 $a$ 并令 $\mathcal S_a=\{U:\dim(U\cap T)=a\}$。构造先在坐标卡 $G_\alpha\cong\mathbb A^{N}$ 内 $\mathcal S_a$ 的单个局部闭片段上进行，然后才作拼装；这个次序是重要的，因为纤维的系数在这种片段上是多项式，而在整个 $G_\alpha$ 上不是。

*第 1 步：多项式标架。* 在 $\mathcal S_a\cap G_\alpha$ 中使收集 $T$ 各行所得矩阵的某个固定 $a\times a$ 子式不为零的片段上，$T\cap U$ 的基可按 Cramer 法则有理地选取，而纤维 $\mathcal F_U$ 作为 $T\cap U$ 的陪集之积，获得一个多项式标架。在该标架中每个 $d'$ 阶子式为 $f_I(\lambda,y)=\sum_e\lambda^{e}\sum_m a_{I,m,e}(p)\,y^{m}$，其中 $a_{I,m,e}$ 是 $p$ 的*多项式*。有限多个这样的片段覆盖 $\mathcal S_a\cap G_\alpha$。

*第 2 步：齐次化并投影。* 在一个片段上，令 $\mathfrak S$ 为使每个 $Q_{I,m}=\sum_{e\le d'}a_{I,m,e}(p)\,\lambda_0^{e}\mu^{d'-e}$ 都为零、且相容性 $UZ''\subseteq U+T$ 成立的 $(\lambda_0:\mu,p)$ 之集。每个 $Q_{I,m}$ 是 $d'$ 次齐次的，而相容性关于 $p$ 是多项式的，故 $\mathfrak S$ 在 $\mathbb P^{1}\times G_\alpha$ 中闭。在 $\mu=0$ 处条件化为对所有 $(I,m)$ 有 $a_{I,m,d'}(p)=0$，即每个 $\lambda^{d'}$ 系数都为零；这些系数包含各子式 $\det H_{IJ}$，它们并非全部为零，故无穷远处的纤维为空。投影 $\pi$ 是闭的（$\mathbb P^1$ 是紧合的），故 $\mathcal B_{\mathrm{unif}}\cap(\text{piece})=\pi(\mathfrak S)$ 在该片段中闭。

*第 3 步：拼装。* 各片段的闭子集的有限并集在 $\mathcal S_a\cap G_\alpha$ 中闭；各坐标卡覆盖 $\mathrm{Gr}(d',k)$；而 $\mathcal B_{\mathrm{unif}}$ 是内在定义的，故这些局部描述是同一个集合的迹。因此 $\mathcal B_{\mathrm{unif}}$ 在 $\mathcal S_a$ 中闭。

*没有做什么。* 这里没有任何一步从“在每个 $\mathcal S_a$ 中闭”过渡到“在 $\mathrm{Gr}(d',k)$ 中闭”：各层只是局部闭的，而 $a$ 的跳跃轨迹是它们的公共边界，故在层内闭的集合的有限并集不必在坐标卡中闭。这一过渡不仅未被证明：它一般地*为假*——例 27 给出聚集在可行极限点上的坏点（第 VI 节 (E)）。还应注意没有对 $\lambda_0$ 作消元，故论证不依赖系数的任何非退化性——这与基于结式的判据相反，后者的消失也可能标志次数下降。∎

**定理 13**（固定谱因子）

设 $U$ 满足 $\mathcal F_U\ne\varnothing$、$q>d'$，并设 $H=XV$ 是行满秩分解、$V^{+}$ 是 $V$ 的右逆。设纤维方向对所有行相同：记 $Y\in\mathbb C^{q\times a}$ 为纤维参数，则矩阵 $H_AV^{+}$ 关于它们仿射，$H_AV^{+}=B_0+YM$，其中 $B_0$ 是它在 $Y=0$ 处的值，$M\in\mathbb C^{a\times d'}$ 是方向矩阵（如式 (8) 的情形）。若纤维的每一点都使 式 (2) 失败（即 $U$ 在定义 9 的意义下是坏的），则 $U$ 是一致坏的且 $g\in\mathbb C[\lambda]$：公因式不依赖纤维参数。

**证明**：在约化矩阵束 $P(Y,\lambda)=\lambda X-B_0-YM$ 中工作，其中 $X\in\mathbb C^{q\times d'}$ 列满秩。两个矩阵束由 $\lambda H-H_A=(\lambda X-B_0)V$ 联系，$V$ 的大小为 $d'\times k$。由 Cauchy–Binet，对行 $I$ 与列 $J$ 上的 $d'$ 阶子式，

$$
\det\bigl[(\lambda H-H_A)_{I,J}\bigr]=\det\bigl[(\lambda X-B_0-YM)_{I}\bigr]\cdot\det\bigl[V_{J}\bigr],
$$

它是约化矩阵束 $\lambda X-B_0-YM$ 相应子式的常数倍；由于 $V$ 行满秩，某些标量 $\det[V_{J}]$ 非零，故两族在 $F[\lambda]$ 中生成同一理想、具有相同的 gcd。考虑关联簇

$$
\begin{aligned}
\mathcal I=\{((Y,\alpha,[v])):&\ (\alpha X-B_0-YM)v=0\}\\
&\subseteq\mathbb C^{qa}\times\mathbb A^{1}\times\mathbb P^{d'-1}.
\end{aligned}
\tag{9}
$$

*(i) 纤维维数。* 对固定的 $(\alpha,[v])$ 且 $M_{\mathrm{dir}}v\ne0$，式 (9) 的解 $Y$ 构成 $\mathbb C^{qa}$ 中维数恰为 $qa-q$ 的仿射子空间：方程组读作 $Y_i\,(M_{\mathrm{dir}}v)=((\alpha X-B_0)_i)v$，$i=1,\dots,q$，而由于 $M_{\mathrm{dir}}v\neq0$，每个方程是对其自身那一行 $Y_i$ 的 $a$ 个坐标的非平凡线性条件，各行具有互不相交的未知量集合。*(ii) 开的部分。* 令

$$
\mathcal I^{\circ}=\{(Y,\alpha,[v])\in\mathcal I:\ M_{\mathrm{dir}}v\ne0\}.\tag{10}
$$

在 $\mathcal I^{\circ}$ 上，到 $\mathbb A^{1}\times\mathbb P^{d'-1}$ 的投影的所有纤维维数都是 $qa-q$，而底空间维数为 $1+(d'-1)=d'$。由可构集的标准纤维维数不等式（纤维维数是上半连续的，故总维数至多等于底维数加纤维维数），

$$
\dim\mathcal I^{\circ}\le qa-q+d'<qa .\tag{11}
$$

下一步我们使用标准事实：可构集在态射下的像之闭包，其维数不超过源集的维数。集合 $Z:=\overline{\pi(\mathcal I^{\circ})}$（其中 $\pi:\mathcal I\to\mathbb C^{qa}$ 是投影）是 $\mathbb C^{qa}$ 的真闭子集：它按定义为闭，且 $\dim Z\le\dim\mathcal I^{\circ}<qa$。这里必须取闭包——$\pi$ 在开的部分 $\mathcal I^{\circ}$ 上*不*是紧合的，故 $\pi(\mathcal I^{\circ})$ 本身不必闭，只有其闭包是闭的。因此对 $Y\notin Z$，$\mathcal I^{\circ}$ 中没有点位于 $Y$ 之上：$P(Y,\cdot)$ 的每个公共根都满足 $M_{\mathrm{dir}}v=0$。在这样的根处方程化为 $(\alpha X-B_0)v=0$，完全不含 $Y$。

接下来要从稠密开集 $\{Y\notin Z\}$ 过渡到整个纤维。按假设纤维是坏的，故对*每个* $Y$ 都存在公共根；而由上一段，$Z$ 之外任一点的每个公共根都来自有限的无参数集合

$$
A=\{\alpha\in\mathbb C:\ \operatorname{rank}(\alpha X-B_0)<d'\}.
$$

它是有限的：取满足 $\det X_I\ne0$ 的行 $I$，多项式 $\det(\alpha X_I-(B_0)_I)$ 的首项系数为 $\det X_I\ne0$、次数为 $d'$，而 $\operatorname{rank}(\alpha X-B_0)<d'$ 迫使它为零，故 $A$ 落在某个 $d'$ 次非零多项式的零点集中。它非空，因为纤维中 $Z$ 之外的点有公共根。令 $\varphi=\prod_{\alpha\in A}(\lambda-\alpha)^{d'}$，使 $\deg\varphi\le d'|A|$，且 $Z$ 之外任一点的公共根都是 $\varphi$ 的根。设 $g$ 是各子式在 $F$ 上的 gcd，次数 $k=\deg g\le d'$。由于 $U$ 是坏的，$k\ge1$：若 $k=0$，定理 4 就会给出一个纤维点使其各子式互素，与坏性矛盾。令 $G=Dg\in\mathbb C[Y][\lambda]$ 是分母为 $D\ne0$、且 $\operatorname{lc}_\lambda G=D$ 的代表元（对首一的 $g$ 清分母；不需要本原性）。对每个子式 $f_j$，在 $F[\lambda]$ 中有 $g\mid f_j$；写 $f_j=g\,h_j$，并取非零 $E_j\in\mathbb C[Y]$ 使 $E_jh_j\in\mathbb C[Y][\lambda]$。令 $E_0=\prod_j E_j$（有限乘积，故非零）。则 $E_0D\,f_j=G\,H_j$，其中 $H_j\in\mathbb C[Y][\lambda]$，于是在 $D E_0\ne0$ 的稠密开集上，特殊化后的 $G(Y,\cdot)$ 整除每个 $f_j(Y,\cdot)$；又因 $\operatorname{lc}_\lambda G(Y,\cdot)=D(Y)\ne0$，归一化多项式 $G(Y,\cdot)/D(Y)$ 是次数为 $k$ 的首一多项式，并且是特殊化后各子式的*公因式*（不必是它们的 gcd，gcd 可能严格更大）；由上一段，它的每个根都在 $A$ 中，故它整除 $\varphi$。次数为 $k$ 且整除一个固定多项式的首一多项式只有有限多个；故 $G(Y,\cdot)$ 在稠密开集上取有限多个值，于是其系数在该处为常数，即 $g\in\mathbb C[\lambda]$。

还需给出单个无参数的根，这里不可约性起作用。对 $\alpha\in A$ 令

$$
E_\alpha=\{Y\in\mathbb C^{qa}:\ \text{every }d'\text{-minor of }P(Y,\cdot)\text{ vanishes at } \alpha\}.
$$

每个 $E_\alpha$ 都闭，且由上一段，稠密开集 $O:=\{Y\notin Z,\ D(Y)E_0(Y)\ne0\}$ 包含于 $\bigcup_{\alpha\in A}E_\alpha$。由于 $\overline O=\mathbb C^{qa}$ 而该并为闭，$\bigcup_{\alpha\in A}E_\alpha=\mathbb C^{qa}$；又因 $\mathbb C^{qa}$ 不可约、$A$ 有限，某个闭集 $E_{\alpha_0}$ 必为整个 $\mathbb C^{qa}$。于是每个 $d'$ 阶子式在 $\alpha_0$ 处*恒等*消失，即 $\lambda-\alpha_0$ 在 $F[\lambda]$ 中整除 $g$，且 $\alpha_0$ 在纤维的每一点处消灭每个子式。与 $g\in\mathbb C[\lambda]$ 合起来即得所声称的一致坏性，并表明 $k\ge1$。∎

**定理 14**（闭；但不一定薄）

假设 $q>d'$ 及定理 13 的公共方向假设，使 $U$ 处的坏性等价于命题 11 的系数多项式 $q_{I,m}$ 在某个固定 $\lambda_0$ 处消失。则在每个 $a=\dim(U\cap T)$ 为常数的层上，集合 $\mathcal B$ 闭，且可行集在相容层 $\mathcal C=\{U\supseteq U_0:\ \mathcal F_U\ne\varnothing\}$ 中相对开。在整个 $\mathrm{Gr}(d',k)$ 上的闭性一般不成立（例 27）；见第 VI 节 (E)。

**证明**：在每个 $a=\dim(U\cap T)$ 为常数的层上，推论 12 给出 $\mathcal B_{\mathrm{unif}}$ 在该层闭，定理 13 给出该层上 $\mathcal B=\mathcal B_{\mathrm{unif}}$；因此 $\mathcal B$ 在该层闭，而可行集 $\mathcal C\setminus\mathcal B$ 在该层相对开。在整个 $\mathcal C$ 上的开性未被声称，且事实上一般不成立（例 27），原因记于推论 12。相容层 $\mathcal C$ 一般**不**闭：取 $k=2$、$d'=1$、$T=\operatorname{span}\{e_1\}$ 与 $Z''=\begin{bsmallmatrix}0&0\\1&0\end{bsmallmatrix}$，每条 $U\ne T$ 的直线满足 $U+T=\mathbb C^{2}$ 从而相容，而 $U=T$ 不相容，故 $\mathcal C=\mathrm{Gr}(1,2)\setminus\{T\}$ 是开的。闭的是 $\mathcal C$ 与每个 $a$ 为常数层之交，那里 $\dim(U+T)$ 固定、相容性成为秩条件。$\mathcal B$ 不必是薄的：当 $q=d'$ 时整个层都是坏的（[5]，方矩阵束的论证），而例 24 展示了一个坏点，它在五个显式验证过的邻近取值处都有可行的邻点——故该特定点在 $\mathcal B$ 的补集中不是孤立点；当 $q=d'$ 时该集合是整个层。∎

**定理 15**（不可行性）

假设 $q>d'$ 与定理 13 的公共方向假设，并固定 $a\ge1$。记 $\mathcal S_a=\{U:\dim(U\cap T)=a\}$、$\mathcal C_a=\mathcal C\cap\mathcal S_a$ 与 $\mathcal B_a=\mathcal B\cap\mathcal S_a$。则 $\mathcal S_a$ 中没有可行的 $U$ 当且仅当 $\mathcal C_a\subseteq\mathcal B_a$；且若 $\mathcal C_a\not\subseteq\mathcal B_a$，则可行集在 $\mathcal C_a$ 的某个不可约分支中稠密。若 $\mathcal C\not\subseteq\mathcal B$，则可行集在 $\mathcal C$ 的、$a$ 为常数的那个层的某个不可约分支中稠密。

**证明**：由定理 14 直接得到：在 $\mathcal S_a$ 内可行集为 $\mathcal C_a\setminus\mathcal B_a$，而 $\mathcal B_a$ 在 $\mathcal C_a$ 中闭，故它在该处相对开，而不可约闭集的非空相对开子集是稠密的。不同分支可以有不同行为——某个分支可能全是坏的——故稠密性按分支、且只在层 $\mathcal S_a$ 内声称。∎

我们记录一个可在线性代数中检验的充分条件，它解释了最小的那些坏例。

**命题 16**（列降秩）

设 $K=HZ''+G'$，并令 $\operatorname{supp}(T)$ 为 $T$ 有支撑的列集。若存在某个 $\lambda_0$ 与某个列集 $J$，满足 $|J|>k-d'$、$J\cap\operatorname{supp}(T)=\varnothing$，且对 $j\in J$ 有恒等式 $(HZ'')_{:,j}=\lambda_0H_{:,j}$，则 $U$ 不可行：或 $\mathcal F_U=\varnothing$，或 $U$ 是坏的。

**证明**：对 $j\notin\operatorname{supp}(T)$，列 $G'_{:,j}$ 在纤维上恒为零，因为 $G'$ 的每一行都在 $T$ 中。故在 $\lambda_0$ 处，列 $P(\lambda_0)_{:,j}$ 对 $j\in J$ 为零：非零列至多 $k-|J|$ 个，于是在纤维的每一点处 $\operatorname{rank}P(\lambda_0)\le k-|J|<d'$，而 式 (2) 处处失败。∎

**命题 17**（列相关）

设 $A\subseteq\mathbb C^{k}$ 是子空间、$\lambda_0\in\mathbb C$，并假设对每个 $G'\in\mathcal F_U$ 有

$$
(T\cap U)\,A=0\quad\text{and}\quad\bigl(\lambda_0H-HZ''-G'\bigr)A=0 .
$$

若 $\dim A>k-d'$，则 $U$ 不可行：或 $\mathcal F_U=\varnothing$，或 $U$ 是坏的。

**证明**：对纤维的每一点，子空间 $A$ 都落在 $P(\lambda_0)$ 的核中，故 $\operatorname{rank}P(\lambda_0)\le k-\dim A<d'$，而 式 (2) 在 $\lambda_0$ 处处处失败。第一个条件正是使第二个条件与 $G'$ 无关的原因：$G'$ 的每一行都在 $T$ 中，而由定理 2，纤维的任意两点相差 $(T\cap U)^{q}$ 中的一个元素，故 $G'A$ 对所有 $G'\in\mathcal F_U$ 相同，条件 $(\lambda_0H-HZ''-G')A=0$ 只需在纤维的一点处检验。∎

**注记 18**（两种机制）

命题 16 是 $A=\operatorname{span}\{e_j: j\in J\}$、$J\cap\operatorname{supp}(T)=\varnothing$ 的情形：此时 $(T\cap U)A=0$ 成立，因为 $T$ 的每个元素在相关列上为零。而 $A=\operatorname{span}\{\alpha\}$、$\alpha$ 不是坐标向量的情形则本质不同：没有列消失，降秩对任何列计数都不可见。例 24 的实例属于后一类（在 $\lambda_0=-3$ 处 $\text{column}_1+\text{column}_2=0$）。两种机制的共同之处，也是 $q>d'$ 时定理 13 所强制的内容，是降秩点 $\lambda_0$ 不随纤维参数移动。

命题 16 是充分的而非必要的，且障碍还有第二种形状，任何列计数都检测不到：在固定的 $\lambda_0$ 处，$P(\lambda_0)$ 的各列可能满足一个非平凡的线性关系，而其中没有任何一列为零。在例 24 的实例中，关系是 $\text{column}_1+\text{column}_2=0$ 以及在 $\lambda_0=-3$ 处的 $\text{column}_3=0$，故尽管有两列被 $HZ''$ 消掉，仍有 $\operatorname{rank}P(\lambda_0)\le1<d'=2$。两种机制的共同之处是降秩点为一个固定的 $\lambda_0$：由定理 13，当 $q>d'$ 时这是被强制的，而这一共同特征正是使命题 11 的系数检验成为对整个纤维（而非单个点）的检验的原因。

## V 算法与例子

**定理 19**（相容性自动成立的区域）

设 $s=\dim(U_0\cap T)$，并假设 $d'+\tau-k\ge s$，其中 $\tau=\dim T$、$d'\ge\dim U_0$，且（对开性与稠密性陈述）$q>d'$ 并满足定理 13 的公共方向假设，同时 $\rho:=d'+\tau-k\ge1$。令 $\mathcal S_\rho=\{U:\dim(U\cap T)=\rho\}$ 为*一般*层；由 $\rho\ge s$，每个包含 $U_0$ 的 $U\in\mathcal S_\rho$ 都满足 $U+T=\mathbb C^{k}$，故相容性在该处自动成立且 $\mathcal S_\rho\subseteq\mathcal C$。则下列过程在*$\mathcal S_\rho$ 内*单侧接受：抽取一个包含 $U_0$ 的有理 $U\in\mathcal S_\rho$，用定理 8 检验纤维，并在找到见证时接受。接受是可靠的——见证就是一个可行的 $U$——故该过程从不把坏层报为可行。三条限制是明确的：只对一般层抽样（维数更低的层 $\mathcal S_a$，$a\neq\rho$，是局部闭集，其上相容性是真实约束，此处排除）；不对周围的 Grassmann 流形抽样，只位于更低层中的可行点会被周围抽样以概率一漏掉（注记 20）；且不声称任何外部概率界。该陈述属于**全自由模型**：所检验的纤维是定理 2 的纤维，故此处找到的可行 $U$ 不一定承载规定的行 $L_0$（定理 28）；规定行模型的外层搜索仍未解决。

**证明**：在假设下一般的 $U$ 满足 $\dim(U+T)=k$，故相容性 $UZ''\subseteq U+T$ 自动成立，$\mathcal C$ 包含 $\mathrm{Gr}(d',k)$ 的一个稠密开子集。在 $a$ 为常数的层上，定理 14 给出可行集相对开，且当它非空时在与之相交的分支中稠密，故*从该层*随机抽取的 $U$ 以正概率可行，只要 $\mathcal S_\rho$ 有理点上的抽样分布对 $\mathcal S_\rho$ 的每个非空相对开子集都赋予正质量。这样的分布是显式存在的，但必须在正确的参数空间中构造：被抽样的对象是*包含* $U_0$ 的 $d'$ 维 $U$，它们是 $\mathrm{Gr}(d'-u,k-u)$ 的点，其中 $u=\dim U_0$（映射 $U\mapsto U/U_0$）。取该 Grassmann 流形在 $\mathbb Q$ 上定义的 Plücker 坐标卡；在其内每个条件 $\dim(U\cap T)\ge j$ 都是行列式的，从而是 Zariski 闭的，且这些条件彼此嵌套。对 $U\supseteq U_0$ 总有 $\dim(U\cap T)\ge\max\{s,\,d'+\tau-k\}=\rho$，其中 $s=\dim(U_0\cap T)$，因为 $U_0\subseteq U$ 贡献 $s$，而 $\dim U+\dim T-k$ 是一般值；等号可以达到，故条件 $\dim(U\cap T)>\rho$，即 $\dim(U\cap T)\ge \rho+1$，是该坐标卡的*真*闭子集。因此 $\mathcal S_\rho$ 与坐标卡之交是该卡的非空 Zariski 开子集。$\mathbb A^{N}$ 中在 $\mathbb Q$ 上定义的非空 Zariski 开子集具有稠密的有理点——这就是所用的有理稠密性陈述，也是论证依附于 $\mathrm{Gr}(d'-u,k-u)$ 的 Plücker 坐标卡、而非一般簇或 $\mathrm{Gr}(d',k)$ 本身的原因。枚举这些有理点并给第 $k$ 个赋权 $2^{-k}$，得到其支撑与 $\mathcal S_\rho$ 的每个非空相对开集都相交的概率分布。定理 8 中使用的两个网格与此选取独立地抽样；对周围的 Grassmann 流形抽样不给出这样的保证（注记 20）；由定理 7，可行点由见证加以证明，而定理 8 以所述概率找到它。若该层全是坏的，则不存在见证，过程从不接受。∎

**注记 20**（没有外部概率界）

定理 19 刻意不声称接受*多快*发生：定理 8 背后的次数界是在纤维坐标中的，它并不控制可行集在 $\mathrm{Gr}(d',k)$ 内的定义多项式。定量的外部界需要 Grassmann 流形的一个显式有理坐标卡、可行集在该处补集的次数界，以及明确陈述的抽样分布；我们没有这些，也不声称它们。

**注记 21**（常数）

检验的失败概率是显式的。系数多项式 $q_{I,m}$ 在 $\lambda$ 中的次数至多 $d'$，故定理 8 的结式 $D$ 的 $t$ 次数至多 $2d'^{2}$。因此从 $|S|\ge8d'^{2}$ 的网格中抽样纤维参数，错过 $D_{c}$ 的零集的概率至多 $1/4$，即以至少 $3/4$ 的概率成功，而系数网格贡献定理 8 中的项 $d'/|S_c|$；对内层检验作 $O(\log(1/\varepsilon))$ 次独立试验可把其失败概率降到 $\varepsilon$ 以下。检验中其余一切都是精确的：各秩、相容性检验 $UZ''\subseteq U+T$，以及结式的取值。这是关于一个纤维的陈述；定理 19 的外层搜索没有这样的界（注记 20）。

定理 19 的过程完整地是：

1. 从定理 19 证明中的分布抽取 $\mathrm{Gr}(d'-u,k-u)$ 的一个有理点 $U/U_0$：枚举目标层 $\mathcal S_r$ 的有理点（在 $\mathbb Q$ 上定义的 Plücker 坐标卡内它们是稠密的），并给第 $k$ 个赋权 $2^{-k}$。这就是证明所用的分布；以全支撑对整个坐标卡抽样得不到该论断，因为真闭子集也可能含有有理点；
2. 精确检验相容性 $UZ''\subseteq U+T$；若失败则重新抽取；
3. 参数化定理 2 的纤维，并从基数至少 $8d'^{2}$ 的网格中选取一个网格点 $G'\in\mathcal F_U$（这是定理 8 的失败概率所需的大小；每个坐标范围为 $2d'^{2}$ 的网格足以保证见证的*存在*，但不足以给出概率界）；
4. 在 $G'$ 处计算定理 8 的结式；若非零，输出 $U$ 并停止；
5. 否则从 (1) 重复，直到找到见证。不声称关于重复次数的任何界——见注记 20。

步骤 (4) 是可靠的：非零结式是 $U$ 可行的见证，故算法从不把坏层报为可行。它不是坏情形的判定过程——那是第 VI 节 (A) 的内容。

**定理 22**（层 $\tau=1$）

假设 $\tau=1$、$d'\ge1$，且 $U$ 可行、$a=\dim(U\cap T)\ge1$——最后一个条件是姊妹工作的一个定理（压缩矩阵束的秩壁垒），此处作为假设。则 $U$ 在 $Z''$ 下不变。因此，当 $Z''$ 的、包含 $T$ 与 $U_0$ 的 $d'$ 维不变子空间构成有限集时（例如 $Z''$ 的特征值互异，故其不变子空间由特征向量张成），存在性问题通过枚举 $Z''$ 的、包含 $T$ 与 $U_0$ 的 $d'$ 维不变子空间并用定理 4 逐一检验来判定。

**证明**：当 $a\ge1$ 且 $\tau=1$ 时有 $T\subseteq U$，故 $U+T=U$，相容性读作 $UZ''\subseteq U$，即不变性。当可行的不变子空间构成有限集时——例如 $Z''$ 的相关特征值互异，故其不变子空间由特征向量张成——枚举并用判据检验；一般地，不变子空间构成 Grassmann 流形的闭子簇，问题化为在该子簇上检验判据，而这不是有限枚举。∎

### V-A 例子

**例 23**（$\tau=1$ 处一个可行的纤维）

取 $k=2$、$q=3$、$d'=2$、$T=\operatorname{span}\{e_1\}$，

$$
H=\begin{bmatrix}2&2\\-1&-1\\2&1\end{bmatrix},\quad Z''=\begin{bmatrix}1&2\\1&1\end{bmatrix},\quad U=\operatorname{row}H=\mathbb C^{2}.
$$

纤维是 $(U\cap T)^{3}$ 的陪集，维数为 $q\,a=3$，故有三个自由参数；$\lambda H-HZ''-G'$ 的三个非零 $2$ 阶子式互素，故由定理 4 纤维可行。相应的观测器可在 $\mathbb Q$ 上以 $n=4$、$p=1$、$r=3$ 实现，而其条件 (1)–(2) 在原始矩阵上成立。

**例 24**（一个有可行邻点的坏点）

取 $k=3$、$q=3$、$d'=2$、$T=\operatorname{span}\{e_1,e_2\}$，

$$
Z''=\begin{bmatrix}-2&-2&0\\-2&1&-2\\1&0&-1\end{bmatrix},\qquad U=\{y:y_3=y_2\},
$$

并取 $H$ 为行为 $e_1^{\mathsf T}$、$(0,1,1)$ 与 $0$ 的 $3\times3$ 矩阵，且 $L_0=0$（故 $U_0=0$），则纤维在每行中是一维的且 $\gcd=\lambda+3$：整个纤维是坏的。邻近的空间 $U_s=\{y:y_3=y_2+s\,y_1\}$ 在 $s\in\{-1,1,2,1/2,3\}$ 处可行（以精确算术验证），故该特定坏点 $s=0$ 不是 $\mathcal B$ 的内点。是否每个 $s\ne0$ 都可行未被声称。

**例 25**（$d'+\tau-k<s$ 本身并不禁止可行性）

$k=3$、$t=2$、$d'=1$、$q=2$、$T=\operatorname{span}\{e_1,e_2\}$、$U=U_0=\operatorname{span}\{e_1\}$、$Z''=0$，$H$ 的两行都是 $e_1$。相容性自动成立，纤维是 $U^{2}$；取 $G'_i=(y_i,0,0)$，矩阵束为

$$
P(\lambda)=\begin{bmatrix}\lambda-y_1&0&0\\ \lambda-y_2&0&0\end{bmatrix},
$$

其 $1$ 阶子式对 $y_1\ne y_2$ 的 gcd 为 $1$（两个非零元素都在第一列，而两个参数相互独立）。注意此处 $Z''=0$，故相容性对每个 $U$ 都自动成立：该例驳斥了启发式“$d'+\tau-k<s$ 蕴含不可行”；此处相容性自动成立（$Z''=0$），而下面的例 26 涵盖它是真实约束的情形。

**例 26**（$Z''\ne0$ 且可行的薄层）

取 $k=4$、$q=3$、$d'=2$、$t=2$、$T=\operatorname{span}\{e_1,e_2\}$、$Z''=e_1e_3^{\top}$，且

$$
H=\begin{pmatrix}e_1^{\top}\\ (e_2+e_3)^{\top}\\ (e_1+e_2+e_3)^{\top}\end{pmatrix},
$$

$$
U=\operatorname{row}H=\operatorname{span}\{e_1,\,e_2+e_3\},\qquad U_0=\operatorname{span}\{e_1\}.
$$

则 $a=\dim(U\cap T)=1$、$s=\dim(U_0\cap T)=1$，故 $d'+\tau-k=0<s$：该层是薄的。此处相容性*不*自动成立，因为 $\dim(U+T)=3<4$，但它确实成立：$UZ''=\mathbb Ce_3\subseteq U+T$。纤维的各行是 $F_1=\{ye_1+e_2\}$、$F_2=\{ye_1\}$、$F_3=\{ye_1+e_2\}$。在整数纤维点 $(y_1,y_2,y_3)=(1,2,5)$ 处，$\lambda H-HZ''-G'$ 的非零 $2$ 阶子式包括 $\lambda^2-\lambda-2$ 与 $\lambda^2-\lambda-4$，其差为非零常数 $2$；相差非零常数的两个多项式互素，故该族的 gcd 为 $1$、$U$ 可行。于是 $Z''\ne0$、相容性为真实约束的薄层确实可以包含可行点。

同一坐标卡也显示相容性在该层中的位置。写 $U=\operatorname{span}\{e_1,(s,1+t,1,u)\}$，它保持 $a=1$ 且 $U\supsetneq U_0$，可算得 $UZ''=\mathbb Ce_3$，而 $e_3=\alpha e_1+\beta e_2+\gamma(s,1+t,1,u)$ 迫使 $\gamma=1$、$\gamma u=0$；故相容性恰为超平面 $u=0$——该层的真非空子集，这就是定理 19 的抽样论证不适用的原因。这些相容点中哪些可行是另一个问题，除上述点外此处不作判定。

压缩数据由一个 $n=8$ 阶的系统实现。取 $K_0=\ker[C;CA]$，其中

$$
C=\begin{pmatrix}0&0&0&0&1&0&0&0\\0&0&0&0&0&1&0&0\end{pmatrix},\quad A=\begin{pmatrix}Z''&0\\ R&B\end{pmatrix},
$$

其中 $R$ 在第 $7,8$ 行携带 $e_1,e_2$，$B$ 在第 $5,6$ 行携带 $e_7,e_8$。则对式 (7) 的分解有 $\ker[C;CA]=\operatorname{col}[I_4;0]$、$P_1AN=Z''$ 与 $\operatorname{row}(P_2AN)=T$，而当 $L=[\,H\mid 0\,]$ 时 $H=LN$，且 $\operatorname{rank}[L;C]=4$。

**例 27**（坏集在 Grassmann 流形上不闭）

取 $k=4$、$q=3$、$d'=2$、$T=\operatorname{span}\{e_1,e_2\}$、$Z''=e_1e_1^{\top}$，以及坐标卡 $U_\epsilon=\operatorname{span}\{e_1,\ e_2+\epsilon e_3\}$，$\epsilon\ne0$；则 $a=1$ 且 $U_\epsilon\cap T=\mathbb Ce_1$。该坐标卡的每个相容点都是坏的：$HZ''$ 的各行落在 $T\cap U_\epsilon=\mathbb Ce_1$ 中，而按纤维的定义 $G'$ 的每一行都落在 $T\cap U_\epsilon$ 中，故在 $\lambda_0=0$ 处矩阵 $-(HZ''+G')$ 的秩对纤维中每个 $G'$ 都至多 $1<d'=2$；因此所有 $2$ 阶子式在 $0$ 处为零，纤维中没有点满足 式 (2)。令 $\epsilon\to0$ 得 $U^\ast=T$。此时 $a=2$ 且 $U^\ast Z''=\mathbb Ce_1\subseteq U^\ast$，故 $U^\ast$ 相容，且 $U^\ast$ 是*可行的*：取 $H$ 的各行为 $e_1,e_2,e_1+e_2$ 且

$$
G'=\begin{pmatrix}0&0&0&0\\0&0&0&0\\2&1&0&0\end{pmatrix},
$$

则 $\lambda H-HZ''-G'$ 的 $18$ 个 $2$ 阶子式的 gcd 是非零常数（精确有理计算，`verification/tests/paper_v/nonclosedness.py`）。于是 $\mathcal B$ 在 $\mathrm{Gr}(d',k)$ 中不闭：$\overline{\mathcal B}\supsetneq\mathcal B$，且可行集不是开的。

### V-B 与姊妹论文的接口

两篇姊妹论文通过枚举候选 $U$ 并用坐标卡系统逐一检验来判定存在性与最小阶。定理 4 是固定 $U$ 时该检验的直接替代：它把逐阶的坐标卡系统换为纤维函数域上的一个 gcd，且不需要对哪个子式非零作情形区分。两个结论是直接的，也正是值得把纤维单独隔离出来的原因。

*固定阶。* 在 [5] 的 $\mathcal L_{\mathrm{in}}^{O(q^2)}$ 固定阶算法内部，每个候选都已在固定压缩秩上处理；用定理 4 替换逐卡系统保持该界，并从内层检验中去掉坐标卡递归。*未*声称的是外层指数的改进：$U$ 的枚举未被触及。

*最小阶。* [6] 的单调搜索对递增的 $q$ 询问是否存在维数 $d'\le q$ 的可行 $U$。定理 15 恰好说明整个维数层何时回答“否”，即当相容层包含于坏集时；定理 19 的区域正是可以用单个样本反驳该包含关系的地方。薄层（第 VI 节 (A)）恰是两篇论文目前都无法用抽样判定的那部分搜索。

### V-C 两层随机化

值得区分两个独立的随机选择，因为它们地位不同。*内层*抽样系数向量 $c$ 与纤维点 $G'$，控制的是*给定* $U$ 被证明可行的概率。*外层*抽样子空间 $U\in\mathrm{Gr}(d',k)$，控制的是搜索是否遇到可行的 $U$。

对内层，界是显式的（定理 8）：条件 $\operatorname{Res}_\lambda(f,g_c)\equiv0$ 在系数空间的一个真闭子集上失效，而结式的 $t$ 次数至多 $2d'^{2}$，故两个网格给出 $2d'^{2}/|S|+d'/|S_c|$。对外层没有这样的界（注记 20）：驱动内层估计的次数界是在纤维坐标中的，对可行集在 Grassmann 流形内的定义多项式一无所说。因此定理 19 只是关于可靠性的陈述。定量的外部界需要显式有理坐标卡、可行集在该处补集的次数界，以及明确指定的抽样分布——三个我们并不具备的成分。

这种不对称不是证明的产物，也不只针对薄层：定理 19 所用的稠密性是*固定层内*的 Zariski 稠密性，故论证只对支撑为该层有理点的分布（定理 19 的显式离散分布）给出正概率，从而使该层的每个非空相对开子集都带正质量。这样的分布关于 Lebesgue 测度是奇异的，此处无害：只用到开集上的正质量，从不使用绝对连续性。对周围的 Grassmann 流形抽样不给出这样的保证，而在薄层上（$d'+\tau-k<s$）该层本身在周围空间中测度为零，故由于这个额外原因，周围路线在那里不可用。因此薄层正是这一特定抽样论证首次不可用的地方；是否有别的随机方法能判定它，仍然开放（第 VI 节 (A)）。

### V-D 结果的状态

对于一篇意在充当参照点的论文，每个陈述的地位在此汇总。“已证明”指本文给出完整证明；“有条件”指在本文陈述但未确立的假设下已证明；“开放”指此处未解决。

| 结果 | 状态 | 备注 |
|---|---|---|
| 定理 2（纤维） | 已证明 | 仿射；非空时维数 $q\,a$ |
| 定理 4（判据） | 已证明 | $d'\ge1$；$\mathcal F_U\ne\varnothing$ |
| 引理 5、推论 10 | 已证明 | 特殊化 |
| 定理 6（内在形式） | 已证明 |  |
| 定理 7（见证） | 有条件 | $U$ 有理；位长关于结式高度 $H_D$ 是多项式的，而非仅关于 $\mathcal L_{\mathrm{in}}$（开放 (B)） |
| 定理 8（单侧检验） | 已证明 | 可靠性；给定网格时的概率 |
| 定理 13（固定因子） | 已证明 | $q>d'$，公共方向 |
| 命题 11（系数检验） | 已证明 | 一致坏性 |
| 推论 12（闭性） | 有条件 | 在每个 $a=\mathrm{const}$ 的层上；整体闭性为假，例 27，(E) |
| 定理 14（闭；不薄） | 有条件 | 同样的层限制；整体陈述为假 |
| 定理 15（不可行性） | 有条件 | $q>d'$ + 公共方向 |
| 命题 16、17 | 已证明 | 充分条件 |
| 定理 19（区域） | 有条件 | $d'+\tau-k\ge s$、$d'\ge\dim U_0$、$q>d'$；在层内抽样 |
| 定理 22（$\tau=1$） | 有条件 | $a\ge1$；不变子空间有限 |
| 定理 28（固定行纤维） | 已证明 | 规定行模型；维数 $r\,a$，需 $G_0\in T^{r_0}$ 且 $H_0Z''+G_0\in U^{r_0}$ |
| 定理 29（固定谱因子） | 已证明 | $d'\ge1$、固定行纤维非空、$r\ge1$、$\dim\mathcal B_0<r$ |

工件中没有经机器检查的定理分三类，原因不同：定理 13 使用 Grassmann 流形与 incidence 对应；推论 12、定理 14 与 15 建在它之上；固定行的定理 28 只需要仿射线性代数，但只形式化了定义与一个退化分支；定理 29 需要上面的 incidence 维数估计，而该估计没有形式化。包括仍留在论文一侧的步骤在内的划分，记录在工件的文档中。定理 4 是边界情形：其充分性方向、其特殊化引理、其求根步骤、从 $\mathbb C(t)[\lambda]$ 上的 gcd 到坐标环上的本原除子的 Gauss 步骤，以及喂入各子式的矩阵实例，都经过内核检查（必要性方向是单个声明 `rank_lt_of_gcd_pos`）。第 VI 节 (E) 的整体闭性问题不仅未被证明：它是假的（例 27），故不存在沿各层加强推论 12 的可能。

### V-E 更正：规定行与自由行

定理 2 中的整数 $q$ 是 $L=[L_0;R]$ 的总行数，因此**包含** $L_0$ 的 $r_0$ 行；只有 $R$ 的 $r=q-r_0$ 行是自由的。定理 2 描述的是全部 $q$ 行都自由时的纤维，它不是原规定行问题的纤维。

**朴素通道会失效。** 取 $n=4$，

$$
A=\begin{pmatrix}0&-1&0&0\\0&0&0&0\\1&0&0&0\\0&0&1&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&0&0&1\end{pmatrix},
$$

$L_0=\begin{pmatrix}1&0&0&0\\2&0&0&1\end{pmatrix}$，$R_y=\begin{pmatrix}0&1&y&0\end{pmatrix}$，即 $q=3$、$r_0=2$、$r=1$。取 $N=[e_1\ e_2]$，则

$$
H=LN=\begin{pmatrix}1&0\\2&0\\0&1\end{pmatrix},\qquad
H_A=LAN=\begin{pmatrix}0&-1\\0&-2\\y&0\end{pmatrix},
$$

有 $d'=2$、$U=\mathbb C^2$、$T=\mathrm{span}\{(1,0)\}$、$a=1$，且式 (1) 对所有 $y$ 成立。压缩束为

$$
P_y(\lambda)=\begin{pmatrix}\lambda&1\\2\lambda&2\\-y&\lambda\end{pmatrix},
$$

其二阶子式为 $0,\lambda^2+y,2(\lambda^2+y)$，gcd 为 $\lambda^2+y$。故每个纤维点都逐点坏，却不存在与 $y$ 无关的 $\lambda_0$ 使所有点同时降秩——这正是朴素通道失效之处。

*固定行纤维。* 记 $H_0=L_0N$、$H_{A,0}=L_0AN$、$G_0=L_0AN-(L_0N)Z''$。规定行贡献固定块 $(H_0,H_{A,0})$，只有 $H_A$ 的最后 $r$ 行变动；等价地，它们贡献固定的行对空间 $W_0=\operatorname{row}(L_0M_{\mathrm{pair}})=\operatorname{row}[U_0\ V_0]$。只保留 $U_0$ 会丢掉 $V_0$，从而丢掉部分规定行信息。

**定理 28**（固定行纤维）

假设 $G_0\in T^{r_0}$ 且 $H_0Z''+G_0\in U^{r_0}$。则固定 $L_0$ 下可取的 $H_A$ 为 $HZ''+G$，其中 $G$ 的前 $r_0$ 行等于 $G_0$，其余各行 $G_i\in T\cap(U-H_iZ'')$。纤维是 $r$ 个 $T\cap U$ 的陪集之积，维数 $r\,a=(q-r_0)a$；否则为空。在两个假设下，它非空当且仅当
$UZ''\subseteq U+T$：规定行本身已相容，而每个自由行相容恰为 $H_iZ''\in U+T$，对 $H_i\in U$ 即
单一条件 $UZ''\subseteq U+T$。

**证明**：前 $r_0$ 行由 $L_0$ 固定；对每个自由行，定理 2 的论证分别适用，故 $r$ 个陪集之积的维数为 $r\dim(T\cap U)$。两个固定行条件恰是要求规定行自身满足 式 (1) 并落在可取值的仿射空间中。

这两个假设是 $H$ 上两个条件在规定行一侧的对应物：$G_0\in T^{r_0}$ 说明 $L_0$ 的各行可达——当 $L_0$ 由系统给出时，它由式 (6) 中 $T$ 的构造自动成立；$H_0Z''+G_0\in U^{r_0}$ 则说明规定行自身满足 式 (1)。固定行陈述在两者都成立时正是关于这个 $L_0$ 的；把它们写成假设，是为了让定理也覆盖并不来自某个设计的抽象块 $(H_0,H_{A,0})$。∎

*固定谱因子。* 取行满秩分解 $H=XV$（$V\in\mathbb C^{d'\times k}$）及右逆 $V^{+}$，定义固定行约化束

$$
P_0^{\mathrm{red}}(\alpha)=(\alpha H_0-H_{A,0})V^{+}\in\mathbb C^{r_0\times d'},
$$

并把自由行约化束写成 $\lambda X-B_0-Y\,M_{\mathrm{dir}}$（$Y\in\mathbb C^{r\times a}$）。令

$$
\mathcal B_0=\{(\alpha,[v]):\ P_0^{\mathrm{red}}(\alpha)v=0\}\subseteq\mathbb A^1\times\mathbb P^{d'-1}.
$$

**定理 29**（固定谱因子）

假设 $d'\ge1$、固定行纤维非空、$r\ge1$，且 $\dim\mathcal B_0<r$。若固定行纤维的每一点都逐点坏，则它是一致坏的：存在与 $Y$ 无关的 $\lambda_0$，使每一点都在该处降秩，等价地 $g\in\mathbb C[\lambda]$。

**证明思路**：若 $a=0$，由定理 28 固定行纤维退化为单点 $Y_0$；逐点坏在 $Y_0$ 处给出 $\lambda_0$ 使 $\operatorname{rank}\begin{bmatrix}P_0^{\mathrm{red}}(\lambda_0)\\ \lambda_0X-B_0-Y_0M_{\mathrm{dir}}\end{bmatrix}<d'$，而纤维只有这一点，故已是一致坏，无须再论证。以下设 $a\ge1$。令

$$
\mathcal I^\circ=\{(Y,\alpha,[v]):\ (\alpha,[v])\in\mathcal B_0,\ M_{\mathrm{dir}}v\ne0,\
(\alpha X-B_0-Y\,M_{\mathrm{dir}})v=0\}.
$$

对固定的 $(\alpha,[v])$（$M_{\mathrm{dir}}v\ne0$），每个自由行给出一个关于其 $a$ 个坐标的独立非平凡线性条件，故该点上的纤维维数为 $r(a-1)$，于是 $\dim\mathcal I^\circ\le\dim\mathcal B_0+r(a-1)<ra$，其投影的闭包 $Z$ 在 $\mathbb C^{ra}$ 中是真子集。若 $Y\notin Z$ 处存在公共根，则 $M_{\mathrm{dir}}v=0$，自由行方程退化为 $(\alpha X-B_0)v=0$，故 $\alpha$ 落在

$$
A_0^{\ker}=\left\{\alpha:\ \operatorname{rank}
\begin{bmatrix}P_0^{\mathrm{red}}(\alpha)\\ \alpha X-B_0\\ M_{\mathrm{dir}}\end{bmatrix}<d'\right\}
$$

中，而 $A_0^{\ker}$ 是 $\mathbb A^1$ 中的 Zariski 闭集。若 $A_0^{\ker}=\mathbb A^1$，则对每个 $\alpha$ 都存在非零 $v$ 同时满足三式，于是每个 $Y$ 都在该 $\alpha$ 处有公共根，纤维一致坏；否则 $A_0^{\ker}$ 有限。接下来对 $R=\mathbb C[Y]$ 上的各 $d'$ 阶子式取 $K=\operatorname{Frac}(R)$ 上的首一 gcd $g$：若 $g=1$，Bézout 给 $\sum_j h_jf_j=1$，清分母得非零 $E(Y)\in(f_1,\dots,f_s)$，于是在 $E(Y)\ne0$ 的非空开集上无公共根，与逐点坏矛盾；故 $k=\deg g\ge1$。剩下要把 $g$ 特殊化说清楚。写 $g=\sum_{j=0}^{k}c_j\lambda^{j}$（$c_k=1$，$c_j\in K$），并对每个 $j$ 写 $f_j/g=h_j\in K[\lambda]$。取 $D\in R$（$D\ne0$）同时清除 $c_0,\dots,c_{k-1}$ 与所有 $h_j$ 系数的分母，令 $G=D\,g\in R[\lambda]$。则在非空开集 $\Omega=\{Y:\ D(Y)\ne0\}$ 上，特殊化 $g_Y=G(\,\cdot\,,Y)/D(Y)$ 是 $\mathbb C$ 上次数为 $k$ 的首一多项式，且整除每个 $(f_j)_Y$（因 $D(Y)\,h_j(Y,\cdot)$ 的系数是多项式）；这一步正是需要公共分母的地方。对 $Y\in\Omega\setminus Z$，$g$ 的根都落在有限的 $A_0^{\ker}$ 中，而每个 $d'$ 阶子式的 $\lambda$ 次数不超过 $d'$，故 $k\le d'$。取 $\varphi(\lambda)=\prod_{\alpha\in A_0^{\ker}}(\lambda-\alpha)^{d'}$，则在 $\Omega\setminus Z$ 上 $g_Y\mid\varphi$；固定次数且整除固定 $\varphi$ 的首一多项式只有有限多个，故 $g$ 作为不可约参数空间上的有理函数的系数为常数，即 $g\in\mathbb C[\lambda]$；其任一零点即所需的统一谱点。∎

*更正的适用范围。* 定理 28、29 取代定理 2、13 在“规定行”读法下的位置；后者对全自由扩大模型仍然成立。上面的反例满足 $q>d'$，但不满足 $\dim\mathcal B_0<r$，故与定理 29 不矛盾。

## VI 开放问题

**A.** *薄层。* 当 $d'+\tau-k<s$ 且相容性是真实约束时，相容轨迹 $\mathcal C_a$ 是固定 $a$ 值层的真子簇，定理 19 的抽样论证不适用。在那里判定 $\mathcal C_a\subseteq\mathcal B_a$——等价地，该受约束层中是否存在可行的 $U$——一般是开放的。

*此处解决了什么。* 薄层*不*自动是坏的，即使 $Z''\ne0$ 且相容性约束确有实质限制：例 26 展示了这种层中一个相容的 $U$，其纤维可行，而例 25 展示了退化情形。故“每个受约束的薄层都不可行”这一猜想是假的，只比较 $d'+\tau-k$ 与 $s$ 的搜索是不可靠的。

*仍然开放的是什么。* 一个统一的、无需枚举相容子空间即可判定 $\mathcal C_a\setminus\mathcal B_a$ 是否为空、或在非空时给出可行点的过程。命题 11 的逐点系数检验与定理 14 的相对闭性逐点地（而非按包含关系）判定该问题，且不声称任何复杂度界。

**B.** *位复杂度。* 定理 4 在算术模型中对固定的压缩秩是多项式的；其位代价，以及定理 14 背后系数检验的位代价，在此未作核算。定理 7 的界是关于见证的，不是关于运行时间的。什么能补上：为系数检验所解的 Bézout 系统给出次数与高度界（定理 7 的结式路线已给出 $\deg_t D\le2d'^{2}$，故缺的是 $D$ 的系数高度，而非其次数）。

**C.** *代数见证。* 定理 7 假设 $U$ 有理。对 $\tau=1$，可行的 $U$ 是 $Z''$ 的不变子空间，可能是代数的，其次数随 $n$ 增长；此时见证也可能是代数的，其高度在此未被界住。什么能补上：对承载可行纤维的不变子空间的次数给出界——注意例 24 是有理的，而有理情形正是第 V 节的算法所产生的情形，故这是一个关于搜索可能不得不接受*哪些*可行 $U$ 的问题，而不是关于判据的问题。

**D.** *硬度。* 两个方向都没有给出归约。由于在区域 $d'+\tau-k\ge s$ 上可行性是被单侧*接受*的（定理 19），硬度证明可以针对薄层 (A)——由例 26，它并非一致不可行，故归约不能靠宣称该层是坏的来推进；反过来，多项式算法必须在其中判定包含关系。此处所证明的内容不强制任一方向。两个方向都开放，且都未被声称。已知的是：在 $d'+\tau-k\ge s$ 上，可行性在层内被单侧接受（定理 19），而对每个层，不可行性就是包含关系 $\mathcal C_a\subseteq\mathcal B_a$（定理 15）；缺的是对该包含关系的多项式检验，或把某个 NP 难问题编码进去的归约。任一方向的证明都将确定本文所分析问题的复杂度；一个能在多项式时间内检验该包含关系的层，或一个归约，都会是决定性的步骤。

**E.** *坏集的整体闭性：已获否定回答。* 推论 12 给出在每个 $a=\dim(U\cap T)$ 为常数的层上的闭性；在整个 $\mathrm{Gr}(d',k)$ 上的闭性是*假的*。由例 27，坏集有一个可行的极限点：该处 $a=1$ 的层全是坏的，而其边界点 $U=T$（$a=2$）容许一个见证。故 $\mathcal B$ 不闭、可行集不开，定理 14 的逐层陈述不能靠拼接各层来升级。仍然开放的是可行集的一个在此类退化下稳定的构造性描述。

### VI-A 可复现性与证据

本文每个定理都在正文附有证明；选定的代数步骤经机器检查，例子经独立验证。划分在工件中陈述。Lean 4 开发形式化了定理 2 的纤维（陪集描述、非空性、逐行乘积与维数 $q\,a$）；带其推论的特殊化引理（引理 5）；判据的首项系数恒等式；其代数核心（各子式互素 $\iff$ 无公共根）；命题 11 的系数检验；命题 16 与 17 的秩步骤；定理 22 的 $\tau=1$ 结构步骤；Bézout/单位理想步骤；子式/秩与取值两座桥；定理 4 的充分性方向；其必要性方向的求根步骤与 Gauss 步骤，以及作为单个声明的矩阵形式必要性（`rank_lt_of_gcd_pos`）；定理 13 证明中的覆盖步骤；定理 8 背后的计数步骤；两网格界的计数核心（Schwartz–Zippel 与并集界，`Probability.lean`）；结式次数核心（$\deg_t\operatorname{Res}_\lambda\le 2d'^2$、互素蕴含非零，以及 Bézout 形式，`ResultantBound.lean`）；可靠性核心（在每个纤维点处有公共根迫使结式为零，`ResultantSoundness.lean`）；以及定理 22 的枚举骨架。公理审计覆盖 79 个声明。*未*形式化的内容也在那里逐条陈述。定理 13 背后的关联簇维数计数、推论 12 与定理 14 的逐层闭性，以及定理 8 背后把结式实例化到矩阵束及其 $c$ 次数界，都是论文证明，未形式化。第 V-A 节的例子由精确有理脚本认证：纤维的隶属系统被完整求解，各子式在 $\mathbb Q$ 上符号计算，gcd 在 $\mathbb Q[\lambda]$ 中取，全部在压缩数据 $(H,Z'',T)$ 上进行。第一个例子作为原始 $(A,C,L_0,L)$ 的实现，以及该处 (1)–(2) 的检验，记录在研究仓库中而非 `verification/checkers/paper_v/fibre.py` 中。提示定理 13 的分类实验与例 25 的反例按此记录；它们不被用作本文任何陈述的证据。

## 附录 A § III 与 § IV 用到的代数引理

### A-A 为什么系数检验是对*所有*纤维的检验

记 $R=\mathbb C[y]$ 为纤维的坐标环，故每个子式是元素 $f_I\in R[\lambda]$，而替换 $\lambda\mapsto\lambda_0$ 就是把环同态 $\operatorname{ev}_{\lambda_0}\colon \mathbb C[\lambda]\to\mathbb C$ 作用于系数；用本文的记号即 $f_I\mapsto f_I(\lambda_0,\cdot)\in R$。命题 11 说 $R$ 中 $f_I(\lambda_0,\cdot)=0$ 恰为 $f_I$ 关于 $\lambda$ 的每个系数都在 $\lambda_0$ 处消失。该命题的要点是量词结构：陈述一次涉及*所有* $y$，而它等价于 $\lambda_0$ 中一个有限的标量方程组。第 IV 节用到两个推论：该条件是仅关于 $\lambda_0$（而非纤维点）的条件，且它是有限多个多项式的消失。

### A-B 一族的求根判据

**引理 30**

设 $K$ 是无限域，$f_1,\dots,f_m\in K[\lambda]$ 非零，且 $g_c=\sum_{j=2}^{m}c_jf_j$，$c\in K^{m-1}$；下面的应用取 $K=\mathbb C(t)$。则对 $K^{m-1}$ 的某个非空 Zariski 开子集中的 $c$，

$$
\gcd(f_1,g_c)=\gcd(f_1,\dots,f_m).
$$

**证明**：令 $h=\gcd(f_1,\dots,f_m)$，写 $f_j=h\tilde f_j$，其中 $\gcd(\tilde f_1,\dots,\tilde f_m)=1$；于是需要证明等于一的是 $\gcd(\tilde f_1,\sum_j c_j\tilde f_j)$。若 $\tilde f_1$ 与 $\sum_{j\ge2}c_j\tilde f_j$ 的公因子 $\delta$ 非常数，则对 $\delta$ 的有限多个根 $\alpha$ 有 $\sum_{j\ge2}c_j\tilde f_j(\alpha)=0$。每个这样的方程都是关于 $c$ 的非零线性条件（向量 $(\tilde f_2(\alpha),\dots)$ 不为零，否则 $\alpha$ 会是所有 $\tilde f_j$ 的公共根）。因此有限多个超平面排除了坏的 $c$，其余集是非空 Zariski 开集。∎

把该引理应用于 $d'$ 阶子式族 $\{f_I\}$（取 $K=\mathbb C(t)$），得到二元族 $(f,g_{c_{\mathrm{gen}}})$，其中 $g_{c_{\mathrm{gen}}}=\sum_{j\ge2}c_{\mathrm{gen},j}f_j$、$c_{\mathrm{gen}}$ 在 $\mathbb C(t)^{m-1}$ 的某个非空开子集中；固定尺寸 Sylvester 行列式 $D_{c_{\mathrm{gen}}}$ 就是定理 8 的多项式 $D_c$（代入一般系数），而它在纤维各点的特殊化正是检验所评估的行列式。定理 8 的概率界中使用的常向量 $c_0\in\mathbb C^{m-1}$ 来自在纤维的某点 $t_0$ 处、在域 $\mathbb C$ 上对特殊化族 $\{f_I(t_0,\cdot)\}$ 应用同一引理；$c_0$ 与 $c_{\mathrm{gen}}$ 是两个不同对象，不能互相代入。恒等式 $\deg\gcd(f,g_c)\ge1\iff\operatorname{Res}_\lambda(f,g_c)=0$ 是正次数两个多项式的经典求根判据，见文献 [8] 第 6 章。

在应用引理之前必须先分离两种退化情形。该族不可能恒为零：行 $I$ 与列 $J$ 上子式的 $\lambda^{d'}$ 系数是 $\det H_{IJ}$，而 $\operatorname{rank}H=d'$ 使其中某些非零。且若某个元素是非零常数，则该族没有公共根、覆盖集为空。除此之外，族中含非零元素 $f$，而恒为零的元素直接删除——它们不施加任何条件——之后引理 28 适用于剩下的非零元素。求根判据是对正次数的两个多项式陈述的；若保留的 $f$ 次数为零，则它是非零常数，上述第二种情形已适用。

### A-C 坐标卡与闭性

$\mathrm{Gr}(d',k)$ 的标准坐标卡是 Plücker 坐标 $\alpha$ 不为零的子空间之集 $G_\alpha$；每个都是带坐标 $p$ 的仿射空间。坐标卡之间的转移是 Plücker 坐标中的有理映射，而推论 12 的论证只用到一点：这些坐标卡是一个开覆盖，同一个内在集合 $\mathcal B$ 在其上被描述。在每个 $a=\dim(U\cap T)$ 为常数的层上论证是局部的：坐标卡的一个子集闭，当且仅当它与该层某个开覆盖的每个成员之交在该处闭。在整个 $\mathrm{Gr}(d',k)$ 上的闭性*不*是由这种方式得到的，而且它是假的（第 VI 节 (E)，例 27）：逐层论证无法跨越 $a$ 的跳跃轨迹拼装起来。

有两点值得强调，因为它们正是粗心阅读容易出错之处。第一，$\mathcal B$ 的内在性使各局部描述描述的是*一个*集合；它本身并不产生那些多项式。多项式来自命题 11，逐坐标卡给出，并以 $a=\dim(U\cap T)$ 分层，如推论 12 的证明；不对 $\lambda_0$ 作消元，而附录 A-B 的结式在别处使用，即定理 8 的单侧检验中。第二，退化情形（元素为零、族消失、常数）在那里处理；特别地，含恒为零元素的族不会使消元变得空洞，因为恒为零的元素在形成一般组合之前已被删除。

## 参考文献

1. T. L. Fernando, H. M. Trinh, L. Jennings. Functional observability and the design of minimum order linear functional observers. *IEEE Trans. Automat. Control* 55(5):1268–1273, 2010.
2. M. Darouach, T. Fernando. On functional observability and functional observer design. *Automatica*, vol. 173, Art. no. 112115, 2025, doi: 10.1016/j.automatica.2025.112115.
3. T. Fernando. A minimum-order functional observer beyond the Darouach and Luenberger constructions. arXiv:2609.33615, 2026 (preprint).
4. T. Fernando. Complete characterization of minimum-order functional observers from Darouach to Luenberger. arXiv:2609.37992, 2026 (preprint).
5. Z. Liu. Deciding functional observer feasibility: compression, certificates, and parameterized algorithms. Companion paper (Paper I).
6. Z. Liu. Minimum order and minimum-order construction for functional observers. Companion paper (Paper II).
7. R. A. Horn, C. R. Johnson. *Matrix Analysis*. 2nd ed. Cambridge Univ. Press, 2013.
8. J. von zur Gathen, J. Gerhard. *Modern Computer Algebra*. 3rd ed. Cambridge Univ. Press, 2013.
9. S. Lang. *Algebra*. Revised 3rd ed. Springer, 2002.
10. I. Z. Emiris, B. Mourrain. Matrices in elimination theory. *J. Symbolic Comput.* 28(1–2):3–44, 1999, doi: 10.1006/jsco.1998.0266.
