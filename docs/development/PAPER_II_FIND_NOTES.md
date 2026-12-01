# Paper II：FIND 的构造——研究笔记（不属于论文正文）

**来源。** 本文是从 `paper/zh/paper_II_minorder.zh.md` 第 6 章移出的研究材料（2026-12-01）。英文 `paper/paper_II_minorder.tex` 没有对应章节，因此按 CONVENTIONS §1.1（中英同节序）它不能留在汇报稿里。

**状态。** 其中两条结论已经并入英文正文：4.2 改用图册坐标（解决了 6.1 的计数不一致），引理 1 与推论 6 给出位模型上界（算术、输出长度与端到端位运算）。仍属论文外推导的是 6.2 的关系表示、6.3 的 excess 分层与 6.6 的 Lean 接口规划——它们是研究线索，不是本文的定理。

**引用方式。** 本文件不是论文的一部分；论文中没有任何结论依赖它。

---

## FIND 的构造：接口审计与新线索（讨论稿）

**说明。** 本章记录对 4.2 节 FIND 接口的审计与后续推导。其中两条已并入正文：4.2 改用图册坐标（解决了 6.1 的计数不一致），引理 1 与推论 6 给出**位模型**上界（算术、输出长度与端到端位运算），取代原来的算术模型陈述。仍属论文外推导的是 6.2 的关系表示、6.3 的 excess 分层与 6.6 的 Lean 接口规划。状态标记：*[已并入正文]*、*[已核对]*、*[待核实]*、*[待完成]*。

### 6.1 变量计数：两种参数化不能混用 [已并入正文]

上一版 4.2 节把见证系统 $\Psi_{t,\omega}$ 的未知量写成 $X,G\in\mathbb R^{q\times\omega}$ 与 $x\in\mathbb R^{2\omega}$（原始计数 $2q\omega+2\omega$），同一段又引用"$\ell^2+2\ell$ 个变量"；这两个数字来自不同的参数化，不能互相替换。

- **(X,G,x) 系统。** 对 $i\le r_0$，等式 $X_iB=h_i^0$、$G_iB=g_i^0$ 由已知的 $h^0,g^0$ 唯一确定 $X_i$、$G_i$（$B$ 行满秩，故 $X_i\mapsto X_iB$ 是单射），真正自由的只有 $i>r_0$ 的 $t$ 行，再加证书向量：$N_{\rm pivot}=2t\omega+2\omega\le4\ell^2+2\ell$。
- **Grassmann 图册系统。** Paper I 的固定参数算法用 $Y\in\mathbb R^{t\times(m'-t)}$ 参数化 $W/W_0$，其中 $m'=\dim\mathcal V-s_0\le2\ell$，故 $t(m'-t)\le(m')^2/4\le\ell^2$，变量数为 $N_{\rm chart}=t(m'-t)+2\omega\le\ell^2+2\ell$。

| 参数化 | 未知量 | 变量数 | 出处 |
|---|---|---|---|
| 主元块 | $X,G\in\mathbb R^{q\times\omega}$，$x\in\mathbb R^{2\omega}$ | $2t\omega+2\omega\le4\ell^2+2\ell$ | 上一版 4.2 节的 $\Psi_{t,\omega}$ |
| 图册坐标 | $Y\in\mathbb R^{t\times(m'-t)}$，$x\in\mathbb R^{2\omega}$ | $\le\ell^2+2\ell$ | Paper I 第 4.2 节 |

结论：引用变量数时必须写明参数化。现行的 4.2 节已改用图册坐标，$K=t(m'-t)+2\omega$ 与 $s,d=O(\ell+1)$ 同属一套计数，与复杂度陈述一致；主元块计数只剩固定阶算法那一侧还在用。这张表保留下来，是因为 6.3 的 excess 分层仍以图册坐标为准，而两种计数不能混算。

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

### 6.4 位复杂度：已并入正文 [已核对]

上一版的注记 4 说"位界要另立定理"。当前正文把 Safey–Zhi 第 2.1 节 SamplingPoints 的位复杂度
$\beta J^{k+1}D^{O(k)}$ 代入图册系统：$K\le\ell^2+2\ell$、$s,d=O(\ell+1)$、$\beta=\operatorname{poly}(\mathcal L)$，得到 FIND 的位运算上界；输出表示的次数与系数位长由同一接口给出，提升步骤只做有理线性组合与清分母，不改变该界。

该接口的位复杂度在 sz10 第 2.1 节明确给出：$\beta J^{k+1}D^{O(k)}$ 次位运算，输出次数 $O(D)^{k}$、系数位长 $\beta D^{O(k)}$（原文用 $\ell$ 表示输入系数位长，本文记为 $\beta$）。BPR 的采样章节是它的底层参考，不是额外的未证步骤。

代入图册参数 $K\le\ell^2+2\ell$、$s,d=O(\ell+1)$、$\beta=\operatorname{poly}(\mathcal L)$，即得

$$
T_{\mathrm{FIND}}\ \le\ \exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L),
$$

与 DEC、OPT 同阶。sz10 第 2.1 节的接口已对照原文；原文的变量数记作 $k$，本文记作 $K$，系数位长记作 $\beta$。

**提升两种写法 [已核对]。** 正文用广义逆 $M^\sharp=V_RU_L$（由秩分解 $M=UV$ 给出）；等价的坐标写法是取 $M$ 的一个 $d_0$ 阶非零子式 $M_{I,J}$，令 $u$ 在 $I$ 上等于 $w_JM_{I,J}^{-1}$、其余为零，则 $uM=w$。两者都是固定的有理线性截面，故提升不引入新的代数数，位代价被采样输出支配。

### 6.5 边界与待办

- **可形式化**（与现有 Lean 兼容）：6.2 的引理 C（关系表示与 $\pi_\lambda$ 公式）、PBH 与 Kalman 的等价、6.3 的分解恒等式；对应接口可命名为 `relation_graph`、`pbh_iff_kalman`、`excess_identity`。注意 6.2 的 $\Gamma$ 与正文的压缩块 $G$ 不是同一个对象（本章用 $\Gamma$ 区分），$\mathcal B$ 也与因子矩阵 $B$ 无关。
- **不可形式化**（属算法后端）：采样点算法的执行、位界与精确实代数编码。
- **待办**：① 6.1 的计数修正已并入英文正文，中文稿跟随 tex/PDF；② 若要写 excess 界，先补 6.3 的系统化与系数位长估计。

### 6.6 形式化落点（Lean）

**已落地的部分。** 随正文更新新增了 `Q1Paper/PaperII/Algorithms/FIND/Lift.lean`，提供三个要素级声明：`exists_generalizedInverse`（秩分解给出广义逆，含秩为零）、`lift_chart_coordinates`（提升后的矩阵等式）、`affine_lift_sharedDenominator`（清分母与仿射提升交换），并已进入 `ClaimsCheck` 与 `Audit`。

**尚未落地的部分。** 仓库里已有 `Q1Subspace.pi1/pi2/piLam`、`graphMap/graphExt` 与 `graphExt_pi1`、`graphExt_pi2_le`、`graphExt_piLam`、`graphExt_feasible`（`Q1Paper/PaperII/Tightness/GraphConstruction/Main.lean`），6.2 的引理 C 正好是这条链的推广：把一维 $\mathcal B=\operatorname{span}\{b\}$ 换成任意子空间。建议新增一个模块，接口按下列顺序：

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

**状态。** 上表接口仍是提案，尚未落地（仓库的 Lean 由 CI 编译；落地后按 `Q1Paper/PaperII/CLAIMS.md` 的口径纳入审计）。也不该把 6.2–6.3 全部 Lean 化：按"只形式化关键核心"的原则，只有"关系表示 + 维数记账"这一层值得先做；引理 1 的提升部分已由 `Algorithms/FIND/Lift.lean` 覆盖。

**与正文的关系。** 6.1 与 6.4 的结论已并入正文（4.2 改用图册坐标，引理 1 与推论 6 给位界）；6.2 的关系表示与 6.3 的 excess 分层仍是论文外的推导，不改变命题 1–3、定理 4、推论 5–6 的陈述。


