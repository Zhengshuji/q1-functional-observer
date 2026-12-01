# Paper V：固定行模型更正（关键）

> **历史记录（2026-11-30）**：本文档记录这次更正的推导与两轮审查过程，其中的定理编号是当时的旧称
> （Theorem 2′/13′）。论文中的最终形式是 §V-E：**定理 28**（固定行纤维）与**定理 29**（固定谱因子，
> 需 $\dim\mathcal B_0<r$）；编号、假设与证明以 `paper/paper_V_fibre.tex` 及其 PDF 为准。

**状态：** 数学更正；已写入论文正文（`paper/paper_V_fibre.tex` 引言的两模型段落与 "Model caveat" 段）。
论文按 `thm:*` 标签编号，**不存在** "Theorem 2′/13′" 或 "§ Model correction" 这两处名字——那是本文档
自己的称呼。本文档不是 Lean 结论。

**Lean 状态（2026-12-01）：** 固定行 Theorem 28 的纤维非空、陪集与维数已形式化并进入 Paper V 审计；Theorem 29 的 `A0ker` 非平凡核、非单射及线性映射秩亏形式也已形式化并进入审计。仍缺显式堆叠矩阵秩桥接、`B0/A0ker` 闭性、固定行 incidence 维数界和固定谱因子主结论。以 [PAPER_V_FIXED_ROW_LEAN_PLAN.md](../development/PAPER_V_FIXED_ROW_LEAN_PLAN.md) 为当前实施状态。
**触发：** 用户指出 Paper V 把固定的 prescribed rows 与 free rows 混为一谈。
**结论：** Paper V 的纤维/Theorem 13 适用于“全部 q 行都可自由变化”的扩大模型；它不能直接
用于原始固定 $L_0$ 的问题。下面的反例给出直接证据。

## 1. 反例（精确计算）

取
$$
A=\begin{pmatrix}0&-1&0&0\\0&0&0&0\\1&0&0&0\\0&0&1&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&0&0&1\end{pmatrix},
$$
固定
$$
L_0=\begin{pmatrix}1&0&0&0\\2&0&0&1\end{pmatrix},
\qquad
R_y=\begin{pmatrix}0&1&y&0\end{pmatrix},\quad y\in\mathbb C,
$$
并令 $L=[L_0;R_y]$，所以 $q=3$、$r_0=2$、$r=1$。

由 $CA=(0,0,1,0)$ 得
$$
K_0=\ker[C;CA]=\operatorname{span}\{e_1,e_2\},\qquad N=[e_1\ e_2].
$$
于是
$$
H=LN=\begin{pmatrix}1&0\\2&0\\0&1\end{pmatrix},\qquad
H_A=LAN=\begin{pmatrix}0&-1\\0&-2\\y&0\end{pmatrix}.
$$
因此 $d'=2$，$U=\mathbb C^2$，$T=\operatorname{span}\{(1,0)\}$，$a=1$，并且 $q=3>d'=2$；
$(5a)$ 对所有 $y$ 成立。

压缩 pencil 为
$$
P_y(\lambda)=\lambda H-H_A=
\begin{pmatrix}\lambda&1\\2\lambda&2\\-y&\lambda\end{pmatrix}.
$$
三个二阶子式为
$$
0,\qquad \lambda^2+y,\qquad 2(\lambda^2+y),
$$
故
$$
\gcd=\lambda^2+y.
$$
对每个 $y$ 都存在 $\lambda$ 使 rank 下降；但不存在与 $y$ 无关的固定 $\lambda_0$ 使所有 $y$
同时下降。因此**原始固定 $L_0$ 的纤维是 pointwise bad，却不是 uniformly bad**。

## 2. 诊断

Paper V 的 Theorem 2 写
$$
\mathcal F_U=\prod_{i=1}^{q}\bigl(T\cap(U-H_iZ'')\bigr),\qquad
\dim\mathcal F_U=qa,
$$
其中 $q$ 是**总行数**，包含 $L_0$ 的 $r_0$ 行。只有 $r=q-r_0$ 行可以自由变化；
$L_0$ 固定后，前 $r_0$ 行的 $(H_i,(H_A)_i)$ 已经固定。正确纤维的自由方向至多为
$$
\dim\mathcal F_{U,L_0}^{\mathrm{fixed}}=(q-r_0)\,a=(q-r_0)\dim(U\cap T),
$$
并且还必须额外检查固定行是否满足 $(5a)$ 与相应的代数条件。

因此 Paper V 的 $qa$ 维 incidence variety 比原始问题的纤维多出 $r_0a$ 个自由参数。
Theorem 13 的维数估计 $\dim\mathcal I^\circ\le qa-q+d'$ 建立在“每行都有独立自由参数”上，
不能直接用于原始问题。

**重要限定：** 这个反例并不否定“全部 q 行自由”的扩大模型中的 Theorem 13；它否定的是
从该扩大模型到原始固定 $L_0$ 问题的**桥接**。在反例中固定行没有自由方向，因而也不满足
Theorem 13 证明中“每一行给出一个独立非平凡线性约束”的实际使用方式。

## 3. 受影响的结论

| 结论 | 判断 |
|---|---|
| Lemma 1（行对） | 单行行对计算正确；未处理固定行集合 |
| Theorem 2（纤维） | 对“全部 q 行自由”的模型正确；作为固定 $L_0$ 的纤维不正确 |
| Theorem 4（GCD 判据） | 代数核心正确；应迁移到修正后的固定行纤维 |
| Theorem 7（有理见证） | 有条件；高度界仍未闭合 |
| Theorem 8（单侧检验） | resultant 思路可保留；应用依赖正确纤维与修正后的 Theorem 13 |
| Theorem 13（固定谱因子） | 对全自由模型思路成立；对原始固定 $L_0$ 问题不能直接使用 |
| Theorem 14/15（闭性、不可行性） | 依赖 Theorem 13，必须在新模型重做 |
| Theorem 19（随机算法） | 单侧搜索；不是保证终止的双侧判定算法 |
| Theorem 22（$t=1$） | 条件性结构结论，仍须加入固定行约束 |

## 4. 修正后的固定行纤维

令
$$
G_0=L_0AN-(L_0N)Z''.
$$
固定行的 $H_0=L_0N$ 与 $G_0$ 都是已知的。正确的纤维应写成
$$
\mathcal F_{U,L_0}=
\{G_0\}\times\prod_{i=r_0+1}^{q}\bigl(T\cap(U-H_iZ'')\bigr),
$$
并要求固定行满足 $G_0\in T^{r_0}$ 与 $H_0Z''+G_0\in U^{r_0}$（即固定行的 $(5a)$）。
其非空时自由方向维数为 $(q-r_0)a$；若固定行不满足这些条件，纤维为空。

## 5. 修正后的 incidence 维数

只给自由行引入参数。记固定行在压缩 pencil 中对应的块为 $P_0(\alpha)$，定义固定行允许的
incidence 基空间
$$
\mathcal B_0=\{(\alpha,[v]):\ P_0(\alpha)v=0\}\subseteq\mathbb A^1\times\mathbb P^{d'-1}.
$$
对 $Mv\ne0$，每个自由行仍给出一个独立线性约束，因此正确的上界是
$$
\dim\mathcal I^\circ\le r a-r+\dim\mathcal B_0,\qquad r=q-r_0.
$$
一个直接的充分条件是
$$
\dim\mathcal B_0<r.
$$
例如：

- 若 $P_0\equiv0$，则 $\dim\mathcal B_0=d'$，需要 $r>d'$；
- 若 $P_0\not\equiv0$，则 $\mathcal B_0$ 是基空间的真闭子集，$\dim\mathcal B_0\le d'-1$，
  于是 $r\ge d'$ 足够。

这是初步充分条件，不是最优刻画。关键几何对象是**固定行允许的谱 incidence 基空间**
$\mathcal B_0$，而不是把全部 $q$ 行都参数化。

## 6. 行动顺序

1. **先修模型**：在 Paper V 中明确区分 $q$（总行数）、$r_0$（固定行数）、$r=q-r_0$（自由行数）；
   Theorem 2/13 要么改写为“全自由模型”，要么改写为固定行纤维版本。
2. **重做 Theorem 13**：从 $\mathcal B_0$ 与修正维数出发；至少证明 $\dim\mathcal B_0<r$ 时的固定谱因子结论。
3. **再谈 Lean**：先形式化修正后的固定行纤维与维数界，再把主定理接入 `MainTheorems`/`ClaimsCheck`/`Audit`；
   在模型修正前，不再扩展旧的 $qa$ 维 Theorem 13 Lean 文件。

## 8. 拟议的修正定理（待 ChatGPT 复核）

以下把 `q` 保留为总行数，`r0` 为固定行数，`r=q-r0` 为自由行数。

### Theorem 2′（固定行纤维）

固定 `H=LN`、`U=row H`、`d'=rank H`，固定 `H0=L0N`、`G0=L0AN-(L0N)Z''`。 admissible
`HA` 为 `HZ''+G`，其中 `G` 的前 `r0` 行等于 `G0`（固定），其余 `r` 行满足
`G_i∈T∩(U-H_iZ'')`。若固定行满足
`G0∈T^{r0}` 且 `H0Z''+G0∈U^{r0}`，则纤维非空且自由方向为
`(T∩U)^r`，维数 `r a`；否则为空。

### Theorem 13′（固定谱因子，prescribed rows）

在 Theorem 2′ 的设定下，取满行秩分解 `H=XV`（`V∈C^{d'×k}`）与右逆 `V^+`，定义**固定行
压缩 pencil**
$$
P_0^{\mathrm{red}}(\alpha)=(\alpha H_0-H_{A,0})V^+\in\mathbb C^{r_0\times d'}.
$$
令 `X,B0,M` 为自由行压缩 pencil 的系数（`λX-B0-YM`，`Y∈C^{r×a}`），并定义
$$
\mathcal B_0=\{(\alpha,[v]):\ P_0^{\mathrm{red}}(\alpha)v=0\}\subseteq\mathbb A^1\times\mathbb P^{d'-1}.
$$
若 `F_{U,L0}≠∅`、`r≥1`、`dim B0<r`，且纤维中每个点都 pointwise bad，则纤维 uniformly bad，
即存在与 `Y` 无关的 `λ0` 使所有点的 pencil 秩下降；等价地 `g∈C[λ]`。

**证明。** 若 `a=0`，则 `C^{r×a}` 只有一个点；该点 pointwise bad 即 uniformly bad，结论平凡。以下设 `a≥1`、`d'≥1`。

令
$$
\mathcal I^\circ=\{(Y,\alpha,[v]):\ (\alpha,[v])\in B0,\ Mv\ne0,\ (\alpha X-B0-YM)v=0\}
\subseteq\mathbb C^{ra}\times\mathbb A^1\times\mathbb P^{d'-1}.
$$
对固定 `(α,[v])∈B0` 且 `Mv≠0`，每个自由行给出一个独立非平凡线性约束，故关于 `Y` 的纤维维数为 `r(a-1)`。于是
$$
\dim\mathcal I^\circ\le \dim B0+r(a-1)<r+r(a-1)=ra.
$$
令 `Z` 为 `I°` 到 `C^{ra}` 的投影的 Zariski 闭包，则 `Z⊊C^{ra}`。

若 `Y∉Z` 有公共根，则根必满足 `Mv=0`，于是自由行方程化为 `(αX-B0)v=0`，固定行为 `P0^red(α)v=0`。**关键是 `v` 还须满足 `Mv=0`**，因此正确的谱集是
$$
A_0^{\ker}
=\left\{\alpha:\ \operatorname{rank}
\begin{bmatrix}P_0^{\mathrm{red}}(\alpha)\\ \alpha X-B0\\ M\end{bmatrix}<d'\right\}.
$$
它等价于存在非零 `v` 同时满足三个方程。

**为什么不能用旧的 `A_0`。** 若只用 `rank[P0^red(α);αX-B0]<d'`，会漏掉 `Mv=0`，下面的反例说明它确实过大：取 `d'=2,r0=1,r=2,a=1`，
`P0(λ)=[λ,-1]`，`X=[[-1,0],[-1,0]]`，`B0=[[0,-1],[0,-1]]`，`M=[1,0]`（这里 `H=XV` 取 `V=I`，故 `P0^red=P0`）。则 `B0` 是仿射线，`dim B0=1<2`；且 `rank[P0(λ);λX-B0]=1<2` 对所有 `λ` 成立（旧 `A_0=A^1`）。但取 `Y=[[1],[0]]`，`P(Y,λ)` 的前两行 `[λ,-1]`、`[-λ-1,1]` 的行列式为 `-1`，故 `rank P(Y,λ)=2` 对所有 `λ` 成立。旧 `A_0=A^1` 的“uniform bad”结论因此是假的。

`A_0^{\ker}` 是 `A^1` 的 Zariski 闭子集，故或有限，或等于 `A^1`。若 `A_0^{\ker}=A^1`，则对每个 `α` 存在非零 `v` 同时满足 `P0^red(α)v=0`、`(αX-B0)v=0`、`Mv=0`；于是对任意 `Y`，`(\alpha X-B0-YM)v=0` 且 `P0^red(α)v=0`，uniform bad 显然。以下设 `A_0^{\ker}` 有限。

**有限谱因子。** 令 `R=C[Y]`、`K=Frac(R)`，`f_1,…,f_s` 为全部 `d'` 阶子式。若所有 `f_j≡0`，则所有参数下所有谱值都秩下降，结论直接成立。否则在 `K[λ]` 中取 monic gcd
$$
g=\gcd(f_1,\dots,f_s).
$$
若 `g=1`，Bézout 恒等式给出 `∑_j h_jf_j=1`，`h_j∈K[λ]`；清分母得到非零 `E(Y)`，它在子式生成的理想中。于是在非空开集 `E(Y)≠0` 上所有子式没有公共根，与“每个 `Y` 都 pointwise bad”矛盾。故 `k=deg g≥1`。

清分母：取非空开集 `Ω`，使 `g` 与所有商 `f_j/g` 的系数分母在 `Ω` 上非零，并令 `g_Y=G(Y,·)/D(Y)` 为 `Ω` 上的 monic 公共因子。对 `Y∈Ω∖Z`，`g_Y` 的根都在有限集 `A_0^{\ker}` 中；又每个 `d'` 阶子式的 `λ` 次数不超过 `d'`，故 `k≤d'`。取
$$
\varphi(\lambda)=\prod_{\alpha\in A_0^{\ker}}(\lambda-\alpha)^{d'}.
$$
则 `g_Y|φ` 对 `Y∈Ω∖Z` 成立。固定次数 `k` 的 monic 多项式若整除固定的 `φ`，只有有限多个可能；故 `g` 的每个系数作为 `Y` 的有理函数在非空开集上只取有限多个值，从而是常数。于是 `g∈C[λ]`。取 `g` 的任意复根 `λ0`，即得所有 `Y` 共享的公共谱因子。证毕。

**与原始反例的关系。** 原始反例中 `r=1`，固定行 `P0(λ)=[[λ,1],[2λ,2]]` 的秩恒为 1，故
`B0` 是 `A^1×{[v]}`，`dim B0=1`，不满足 `dim B0<r=1`；因此它不违反 Theorem 13′，
而正好说明该条件是必要的。

**状态。** GPT 初审指出：incidence 必须限制在 `Mv≠0` 的 `I°`；需补 `a=0` 分支；需补 `g=1` 的 Bézout 矛盾、全零子式分支、`deg g≥1` 与清分母后的 monic 特殊化。上面已按此重写，等待终审。

`dim B0` 按 `B0` 各分层的最大维数理解；维数上界逐层相加。

## 7. 保留价值

- Theorem 4 的 GCD 判据是扎实的代数接口，可原样迁移到修正纤维；
- Theorem 13 的 incidence/有限谱集/不可约性思路值得保留，但必须换到固定行 incidence 空间；
- 现有 Lean 内核（pivot、chart、cover、消去乘积）可复用，但“q 行自由”的覆盖结论不能直接作为原始问题的证明。

## 9. GPT 终审

2026-11-30：按初审意见补上 `I^\circ` 的 `Mv≠0` 限制、`a=0` 分支、`g=1` 的 Bézout 矛盾、全零子式分支与清分母后的 monic 特殊化；又按终审把固定行 pencil 改为 `P_0^{\\mathrm{red}}=(\\alpha H_0-H_{A,0})V^+`，并同步论文摘要。ChatGPT 终审回复：

> 论文修正通过，可以进入 Lean。

论文 `paper/paper_V_fibre.tex` 的引言已写明两模型之分（全自由 vs 固定 `L_0`）、给出 $q=3>d'=2$ 的
反例，并在 $\dim\mathcal B_0<r$ 条件下陈述修正后的固定行纤维与固定谱因子定理。论文不使用
Theorem 2′/13′ 的编号，也没有名为 "Model correction" 的章节。
下一步按修正后的固定行模型继续 Lean。
