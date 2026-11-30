# 数学符号表

只收**全局**符号：输入数据、归约后的对象、问题名。证明内部的中间量（某个 chart 的坐标
$X,B,G,x$、某个引理里的辅助矩阵等）不收——它们随证明走，不是跨论文的词汇。

"出现"列用 I / II / V 表示该符号在哪篇论文里承担定义或主要使用。同一个字母在两篇里含义不同时
分行写，并在备注里点明冲突。

## Paper I — 判定复杂度

| 符号 | 含义 | 出现 | 备注 |
|---|---|---|---|
| $A$ | 状态矩阵，$n\times n$ | I, II, V | 三篇共用；V 里 $A$ 直接出现在 $T=\{lAN:lN=0\}$ 的定义中 |
| $C$ | 输出矩阵，$p\times n$ | I, II | |
| $L_0$ | 规定的行块，$r_0\times n$ | I, II | 观测器前 $r_0$ 行被钉死 |
| $R$ | 自由行块，$r\times n$ | I, II | 判定问题要求解的未知量 |
| $\mathcal L=[L_0;R]$ | 观测器，$q\times n$，$q=r_0+r$ | I, II | $L$ 也简写 $\mathcal L$；$LA$ 是 $\mathcal L A$ |
| $(5a)$ | $\operatorname{rank}[LA;\mathcal L;CA;C]=\operatorname{rank}[\mathcal L;CA;C]$ | I, II | 代数条件 |
| $(5b)$ | 对每个 $\lambda$，$\operatorname{rank}[\lambda\mathcal L-LA;CA;C]=\operatorname{rank}[\mathcal L;CA;C]$ | I, II | 谱条件；$\lambda$ 取复数 |
| $\mathrm{DEC}(q)$ | 存在 $R$（$r$ 行，$q=r_0+r$）使 $(5a)\wedge(5b)$ | I, II | Lean：`Q1Paper.PaperI.DEC` |
| $\mathrm{DEC}_{\mathbb C}(q)$ | 同上，但 $R$ 取实、秩在 $\mathbb C$ 上算 | I, II | 论文自己的规格；Lean：`Q1Paper.PaperI.DECℂ` |
| $\mathrm{MINDEC}(Q)$ | 存在 $r$ 使 $r_0+r\le Q$ 且 $\mathrm{DEC}(r_0+r)$ | I | 阈值形式；Lean：`Q1Paper.PaperI.MINDEC` |
| $K_0$ | 不可见子空间 $\ker[C;CA]$ | I | 一切压缩的去处 |
| $d_0$ | $d_0=\dim K_0$ | I | $N$ 的列数；Lean 的类型参数常写作 $k$ |
| $N$ | $K_0$ 的基，$n\times d_0$ | I, II, V | 三篇共用的压缩基 |
| $H=\mathcal L N$ | 压缩观测块，$q\times d_0$ | I, II, V | Lean：`Q1Paper.PaperI.compressedH` |
| $H_A=LA\,N$ | 压缩后的 $LA$，$q\times d_0$ | I, II, V | Lean：`Q1Paper.PaperI.compressedHA` |
| $\omega$ | $\omega=\operatorname{rank}H$ | I, II | I 里是压缩块的秩；II 里是 $\dim\pi_1W$（由 $W=\operatorname{row}[H\ H_A]$ 即 $\operatorname{rank}H$） |
| $W$ | 可达行空间中的子空间（行对空间） | I, II | "存在 $R$" 化为 "存在 $W$" 的载体 |
| $W_0$ | $W_0=\operatorname{row}(L_0M)$，sandwich 下端 | I, II | Lean：`Q1Paper.PaperII.W0` |
| $T$ | $T=\operatorname{row}M$，可达行空间，sandwich 上端 | I, II | II 的 Lean 名：`Q1Paper.PaperII.TR`；V 的含义不同，见 §3 |
| $\pi_1,\pi_2,\pi_\lambda$ | 行对空间的两个投影与 pencil 投影 | I, II | Lean：`Q1Subspace.pi1`／`pi2`／`piLam` |
| $\kappa_{\text{obs}}$ | 自由度 $\kappa_{\text{obs}}=r\,d_0$ | I | Claim 3 |
| $Z$ | 窗口矩阵：列索引 $\omega\times\omega$ 极大子式，行是系数向量 | I | Gram 系统 $Z^{\mathsf T}Zx=e_0$ |
| $\ell$ | $\ell=\operatorname{rank}(AN)$，有效维数 | I, II | FPT 参数；也是 $t$ 的上界 $2\ell$ 的一半 |
| $\beta$ | chart 数据的系数位长 | I | Theorem 1/2 代价里的参数 |
| $L$ | 输入的位长 | I | **与观测器 $L$ 同名**：Theorem 1/2 的 $L$ 是位长，按上下文区分 |

## Paper II — 最小阶

| 符号 | 含义 | 出现 | 备注 |
|---|---|---|---|
| $r_0,r,q$ | 规定行数、自由行数、阶 $q=r_0+r$ | I, II | |
| $t$ | 商维数 $t=\dim(W/W_0)$ | II | Lean：`Q1Paper.PaperII.t` |
| `IsFeasible` | $W$ 可行：$\pi_2W\le\pi_1W$ 且 $\forall\lambda,\ \dim\pi_\lambda W=\dim\pi_1W$ | II | 与压缩条件等价 |
| $t_{\min}$ | $\min\{t:\ W\text{ 可行},\,W_0\le W\le T\}$，不可行取 $+\infty$ | II | Lean：`tMin : WithTop ℕ` |
| $q_{\min}$ | 最小阶 $q_{\min}=r_0+t_{\min}$ | II | Proposition 1 |
| $t_{\min}^{\mathbb R}$ | 只允许实设计时的最小商维数 | II | 对应 $\mathrm{DEC}_{\mathbb C}$ |
| $a$ | $a=\operatorname{rank}[U_0;V_0]=\dim(\pi_1W_0\sqcup\pi_2W_0)$ | II | Proposition 2 |
| $s_0$ | $s_0=\dim W_0$ | II | Proposition 2 |
| $(G,b)$ | 图扩张的数据：$G$ 是线性映射，$b$ 是一个向量 | II | Proposition 3 |
| $W(G,b)$ | 图扩张：$\pi_1W(G,b)=U$，$\pi_\lambda W(G,b)=(\lambda I-G)U+\operatorname{span}\{b\}$ | II | 紧性的候选 |
| $\mathrm{DecOrder}$ | II 的判定谓词，读取 I 的 `DECℂ` | II | Lean：`Q1Paper.PaperII.DecOrder` |

## Paper V — 自由行纤维

| 符号 | 含义 | 出现 | 备注 |
|---|---|---|---|
| $q$ | 观测器的全部行数（all-free 模型里全部变动） | V | 与 I/II 的阶同义 |
| $H$ | 压缩观测块，$q\times k$（固定） | V | 论文固定 $H$ 再变动 $H_A$ |
| $U$ | $U=\operatorname{row}H$（固定的压缩行空间） | V | 纤维问题的不动点 |
| $d'$ | $d'=\operatorname{rank}H$ | V | 判据里子式的阶 |
| $Z''$ | 压缩后的系统块 | V | 使 $UZ''$ 有定义 |
| $G'$ | 压缩后的自由行参数块 | V | 判据里的 $\lambda H-HZ''-G'$ |
| $T$ | 纤维方向 $T=\{lAN:\ lN=0\}$，$T\subseteq U$ | V | **与 I/II 的 $T=\operatorname{row}M$ 不同名不同物** |
| $a$ | $a=\dim(U\cap T)$ | V | 纤维维数是 $q\cdot a$ |
| $F_i$ | 单行纤维 $\{x\in T:\ x+H_iZ''\in U\}$ | V | 逐行的集合 |
| $F_U$ | 总纤维 $F_U=\prod_i\bigl(T\cap(U-H_iZ'')\bigr)$ | V | 或空，或是 $T\sqcap U$ 的陪集 |
| 坏集 | 使 $(5b)$ 失败的 $H_A$ 的集合 | V | 判据：$d'$-子式的 gcd 次数 $>0$ |
| all-free / prescribed-row | 全部 $q$ 行变动 / 只变动 $R$ 的两个模型 | V | 两者不能朴素互换 |

## 三处必须记住的记号冲突

1. **$L$**：在 I 的复杂度定理里是输入位长，在别处是观测器行块。
2. **$T$**：I/II 里是可达行空间 $\operatorname{row}M$（sandwich 的上端）；V 里是纤维方向 $\{lAN:lN=0\}$。
3. **$\omega$**：I 里是压缩块的秩 $\operatorname{rank}H$；II 里写成 $\dim\pi_1W$，数值上与 $H$ 的秩一致。
