# 系列范围与中英对照台账

三篇论文的研究问题、依赖关系、适用假设与复杂度口径，集中写在这里；各篇 Introduction 末段只保留一句
系列定位。配套的机器检查：`check_bilingual_numbering.py`（定理/公式编号一致）、`check_evidence_table.py`
（证据表一致）、`check_paper_independence.py`（每篇的 `\ref` 必须在本篇解析）。

## 1. 系列总览

| 论文 | 核心问题 | 独立贡献 |
|---|---|---|
| **I — DEC** | 给定阶数 $q$，是否存在函数观测器？ | 压缩、子空间归约、有限代数证书、参数化判定算法 |
| **II — OPT/FIND** | 最小可行阶是多少，如何构造？ | 可行阶的单调性与饱和、谱下界、最小阶公式、OPT/FIND |
| **V — 纤维** | 固定压缩行空间后，自由行的可行性有怎样的几何结构？ | 纤维、坏集、极大子式 gcd 判据、分层几何与局部算法 |

递进关系是**认知上的**：I 建立基础，II 在其上加优化，V 换视角看固定 $U$ 的纤维。数学上则是
**两条依赖加一条无依赖**：I 是共同基础；II 与 V 都建立在 I 上；II 与 V 之间没有定理依赖
（V 只把 II 的最小阶当作背景）。详见 `PAPER_DEPENDENCIES.md`。

## 2. 依赖图与禁止的反向引用

```text
Paper I ──（严格依赖）──▶ Paper II
   │
   └────（直接依赖）────▶ Paper V          Paper II ⇢ Paper V：仅背景，无定理依赖
```

**Paper II 使用 I 的这些结果，且只引用不重证**：压缩等价（(5a)(5b) ↔ 行空间包含 + 常数秩）；可达行对
空间 $\mathcal T=\operatorname{row}[N\ AN]$；夹逼 $W_0\subseteq W\subseteq\mathcal T$ 与
$\dim(W/W_0)\le r$；结构界 $\omega+1\le\dim W\le2\omega$；$\ell=\operatorname{rank}(AN)$；DEC 的有限证书
与参数化复杂度。

**Paper V 使用 I 的**：公共核压缩、$(H,H_A)$ 与矩阵束、可达行对空间、极大子式与 gcd 判据、压缩秩
$\omega=d'$。它改变的是研究对象（固定 $U$，看 $H_A$ 的纤维），不是重建 DEC。

**禁止**：I 的证明里出现"由 II/V 可知"；II 用 V 的几何结果证明最小阶；V 反过来加强或修改 I/II 的定理。
`check_paper_independence.py` 把第一条做成机器检查（跨篇 `\ref` 直接报错）。

## 3. 假设与范围矩阵

| 维度 | Paper I | Paper II | Paper V |
|---|---|---|---|
| 核心对象 | DEC | OPT / FIND | 固定 $U=\operatorname{row}H$ 的纤维 |
| 规定行 $L_0$ | 固定，**不要求**与测量行独立 | 固定，**要求** $\operatorname{rank}[C;L_0]=p+r_0$ | 分两个模型：全自由 / 固定行 |
| 设计变量 | $R$ | $R$ | 固定 $H$ 后研究 $H_A$ |
| 域 | 实设计，复谱参数 $\lambda$ | 实设计，复谱参数 | 复代数几何 |
| 核心参数 | $q,\ \ell$ | $t_{\min},\ \ell$ | $d',\ a,\ \tau,\ \rho$ |
| 复杂度 | DEC 的 XP / FPT 位复杂度 | OPT 的 $O(\log(\ell+2))$ 次 DEC 调用；FIND 的 FPT 位复杂度 | 固定压缩秩下的算术判据；单侧随机检验 |
| 一般情形是否解决 | 是（DEC 有算法） | **仅在独立性假设下** | 固定行模型的外层搜索仍开放 |

### 3.1 Paper I 的 $q_{\min}$ 上界需要独立性假设

$\eqref{eq:range}$（$q_0\le q_{\min}\le n_0-p$）的**上界**只在 $\operatorname{rank}[C;L_0]=p+r_0$ 时成立；
去掉该假设上界会失效：取 $A=\begin{pmatrix}0&1\\1&0\end{pmatrix}$、$C=(1\ 0)$、$L_0=I_2$，则 $p=1$、
$r_0=2$、$n_0=2$、$q_{\min}=2>n_0-p=1$。Paper I 正文已按此限定表述；Paper II 的反例给出完整论证。

### 3.2 单调性与饱和性分属两篇

| 性质 | 归属 |
|---|---|
| 基本单调性：$\mathrm{DEC}(q)\Rightarrow\mathrm{DEC}(q+1)$（补零行） | **Paper I**（Claim `lem:monotone`，FPT 算法要用） |
| 饱和性：自由行数达到 $m=\dim(\mathcal T/W_0)$ 后可行性不再变化 | Paper II |
| 最小商维数 $t_{\min}$、最小阶公式 $q_{\min}=r_0+t_{\min}$、OPT 搜索 | Paper II |

### 3.3 Paper V 的两个模型不能互推

| 模型 | 纤维维数 | 定理 |
|---|---|---|
| 全自由（$q$ 行都变） | $q\,a$ | 定理 2、13（固定谱因子需要 $q>d'$） |
| 固定行（只 $r=q-r_0$ 行变） | $r\,a$ | 定理 28、29；定理 29 还需 $\dim\mathcal B_0<r$ |

全自由模型的固定谱因子结论**不能**直接搬到固定行模型——这正是 `MODEL_CORRECTION.md` 记录的反例所要
说明的。另外 Paper V 的几何工作在该系列的复域框架内进行，**复设计点存在 ⇒ 实设计点存在**不成立，因此它
不是实设计 DEC 的完整判定算法。

### 3.4 复杂度口径

| 问题 | 可以声称 | 不可声称 |
|---|---|---|
| I：DEC | 固定阶 XP、参数 $\ell$ 下 FPT、$r=0$ 多项式时间 | DEC ∈ P，或已证硬度 |
| II：OPT | $O(\log(\ell+2))$ 次 DEC 调用及对应位复杂度 | 有最小阶闭式公式 |
| II：FIND | 精确采样 + 提升的 FPT **位**复杂度上界 | 该上界已被 Lean 形式化（`CLAIMS.md` 列为未形式化） |
| V：纤维判据 | 固定压缩秩下的多项式算术判据 | 一般外层问题已有位复杂度算法 |
| V：随机检验 | 单个纤维的单侧随机检验、特定区域的外层结论 | 一般固定行模型已有外部概率界 |

## 4. 中英对照台账

| 英文（事实源） | 中文（汇报版） | 对应关系 | 最近同步 |
|---|---|---|---|
| `paper/paper_I_dec.tex` | `paper/zh/paper_I_dec.zh.md` | 节序、定理/公式编号、假设与限定一致；证明可压缩 | 2026-12-01（$q_{\min}$ 上界假设、单调性归属） |
| `paper/paper_II_minorder.tex` | `paper/zh/paper_II_minorder.zh.md` | 同上；FIND 讨论见 `docs/development/PAPER_II_FIND_NOTES.md`（不在正文） | 2026-12-01（§2.1 假设表述、第六章移出） |
| `paper/paper_V_fibre.tex` | `paper/zh/paper_V_fibre.zh.md` | 同上；两模型段落逐句对应 | 2026-12-01（$E_{\mathrm{top}}$ 符号） |

**规则**：定义与假设、定理编号与结论、复杂度界、反例与"不声称"的内容必须一致；证明可以在中文稿里压缩；
研究笔记不得混入正文。英文改动须在同一 commit 同步中文，或在该中文文件顶部标 `stale`。
