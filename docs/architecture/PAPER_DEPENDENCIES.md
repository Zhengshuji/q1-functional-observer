# 论文依赖：数学复用与 Lean import

本文有两张图：**(a) 数学依赖与复用**（一个结论的证明用到另一篇的哪些结论）和
**(b) Lean import 依赖**（一个模块的编译闭包包含哪些模块）。两者方向和粒度都不同，
§3 专门说明为什么"数学关联"不等于"Lean 依赖"。

## 1. (a) 数学依赖与复用

```text
                    ┌──────────────────────────────────────────────┐
                    │ Paper I  判定复杂度                          │
                    │  (5a)/(5b)、压缩 (H,H_A)、W、sandwich、ω      │
                    └───────┬───────────────────────┬──────────────┘
         Claim 2–7 + DEC/DECℂ│                       │(5b)、极大子式 gcd、U/T/ω
                            ▼                       ▼
        ┌───────────────────────────┐   ┌───────────────────────────┐
        │ Paper II  最小阶           │   │ Paper V  自由行纤维        │
        │  t、(G,b)、t_min、接口定理 │   │  U 固定，纤维全失败         │
        └───────────────────────────┘   └───────────────────────────┘
                    （II 与 V 之间没有边）
```

| 边 | 复用的数学内容 | 证据 |
|---|---|---|
| I → II | Claim 2 压缩等价；Claim 3 可达行对；Claim 4 sandwich 正/逆；Claim 5 W-条件；Claim 6 结构界；Claim 7 单调（编号按 Paper I）；`DECℂ` 作为判定谓词 | `Q1Paper/PaperII/CLAIMS.md`（标 `reused` 的行）、`docs/paper_ii/PROOF_MAP.md` §II |
| I → V | 谱条件 $(5b)$；压缩块 $(H,H_A)$；极大子式 gcd 为常数这条等价；$\omega=\operatorname{rank}H$ | `docs/paper_v/GUIDE.md`、`Q1Paper/PaperV/Claims.lean` §II–III |
| II → V | 无 | —— |
| V → II | 无 | —— |

**II 在 I 之上新增**：商维数 $t=\dim(W/W_0)$、最小阶 $q_{\min}=r_0+t_{\min}$、谱下界
$a-s_0+1\le t_{\min}$、紧性（图扩张 $W(G,b)$）、接口定理与二分调用次数。

**V 在 I 之上新增**：纤维作为 $T\sqcap U$ 的陪集及其维数 $q\cdot a$、纤维上的 gcd 次数判据、
$q>d'$ 时的固定谱因子、坏集的分层闭性。

## 2. (b) Lean import 依赖

```text
        Core (7 模块)
          ▲  32 条 import 边
          │
      PaperI (123 模块) ──── 1 条 import 边 ────▶ PaperII (29 模块)

      PaperV (60 模块) ──── 0 条 import 边 ────▶ Core / PaperI / PaperII
```

实测（统计 `Q1Paper/**/*.lean` 中以 `import Q1Paper` 开头的行，按**源文件顶层目录 → import 目标
顶层目录**聚合；数字可用 `grep -rn '^import Q1Paper' Q1Paper` 复核）：

| 源 | 目标 | 边数 | 说明 |
|---|---|---|---|
| Core | Core | 2 | 内部依赖 |
| PaperI | Core | 32 | 论文 I 建在通用线代/行空间/子空间上 |
| PaperI | PaperI | 288 | 论文 I 内部 |
| PaperII | PaperI | 1 | 唯一一条：`Q1Paper/PaperII/Bridges/PaperI/API.lean` 里的 `import Q1Paper.PaperI.API` |
| PaperII | PaperII | 82 | 论文 II 内部 |
| PaperV | PaperV | 94 | 论文 V 内部 |
| PaperV | Core/PaperI/PaperII | 0 | 完全独立 |
| Core | PaperI/PaperII/PaperV | 0 | Core 不反向依赖 |

**闭包实测**（沿 import 边传递，不含入口自身）：`PaperI.MainTheorems` 113 个模块（Paper I 106 +
Core 7）；`PaperII.MainTheorems` 66 个（Paper II 15 + Paper I 44 + Core 7）；`PaperV.MainTheorems`
26 个（全部属于 PaperV）；`PaperV.Research.All` 26 个（全部属于 Research）。

**收窄依赖的那一层**：`Q1Paper/PaperI/API.lean` 只 import 14 个 Paper I 模块，闭包 50 个；Paper II
的 44 个 Paper I 模块全部经它进来。`API.lean` 文件的规则写在它的模块注释里：往这个文件加一行
import 就是对 Paper II 的承诺，删一行就是一次 Paper II 的改动。

## 3. 数学关联不等于 Lean 依赖

三条实测证据，任何一条都足以否掉"数学上相关 ⇒ 代码里该 import"的推理：

1. **Paper V 与 I/II 共享对象，却 0 条边。** $U$、$T$、$(5b)$、极大子式 gcd 都是三篇共用的数学
   对象；Paper V 的 94 条 import 边全部落在 `Q1Paper.PaperV.*` 内。两篇的联系写在论文与本文，
   不写进代码。
2. **Paper II 在数学上大量复用 Paper I，Lean 只有 1 条边。** 它的 44 个 Paper I 模块不是 44 条
   边，而是 1 条边加一个显式出口 `API.lean`。若按数学关联去建 import，Paper II 会重新拉进
   Paper I 的整条证明链（113 个模块），而实际闭包是 66。
3. **Core 在数学上不是任何一篇的定理，却是 Paper I 的 32 条边的目标。** 通用线代、行空间、
   子空间投影属于"工具"而非"结论"；Lean 依赖可以由图**工具**产生，而不只是由**定理**产生。

所以两张图必须分开读：图 (a) 回答"证明用了谁的结论"，图 (b) 回答"编译器按什么顺序加载谁"。

## 4. 与检查器一致的方向规则

`scripts/checks/lean/check_import_graph.py` 把方向写成四条可执行规则（违反时打印
`路径:行号: 说明` 并退出码 1）：

1. Paper II 只能从 `PaperII/Bridges/PaperI/` 里 import `Q1Paper.PaperI.*`；
2. Paper V 不得 import Paper I、Paper II 或 Core；
3. Core 不得 import 任何论文；
4. 除 `PaperV/Research/` 内部外，任何模块不得 import `Q1Paper.PaperV.Research.*`。

运行 `python scripts/checks/lean/check_import_graph.py` 即可复核 §2 的图；这四个顶层目录的职责、
入口与四个管理文件的分工见 `LEAN_ARCHITECTURE.md`。
