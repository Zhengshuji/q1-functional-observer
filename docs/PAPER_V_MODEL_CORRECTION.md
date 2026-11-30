# Paper V：固定行模型更正（关键）

**状态：** 数学更正；截至 2026-11-30 尚未在修订版论文中完成。不是 Lean 结论。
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

## 7. 保留价值

- Theorem 4 的 GCD 判据是扎实的代数接口，可原样迁移到修正纤维；
- Theorem 13 的 incidence/有限谱集/不可约性思路值得保留，但必须换到固定行 incidence 空间；
- 现有 Lean 内核（pivot、chart、cover、消去乘积）可复用，但“q 行自由”的覆盖结论不能直接作为原始问题的证明。
