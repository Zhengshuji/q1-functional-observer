# Lean 架构

## 1. 四个顶层目录

`Q1Paper/` 根下只有这四个目录和三个聚合入口（`PaperI.lean`、`PaperII.lean`、`PaperV.lean`），
没有承载数学内容的 `.lean` 文件（`scripts/checks/repository/check_file_policy.py` 的第 1 条规则；
仓库根另有聚合入口 `Q1Paper.lean`）。

| 目录 | 模块数 | 职责 | 允许 import |
|---|---|---|---|
| `Core/` | 7 | 通用线代：秩恒等式、秩可加性、行空间、子空间商与投影。不属于任何一篇论文 | 只有 `Core` |
| `PaperI/` | 123 | 论文 I 的全部形式化。按角色分六个子目录：`Model/`(2)、`Reduction/`(20)、`Certificate/`(30)、`Algorithms/`(43)、`Bridges/`(12)、`Read/`(11)，加 5 个顶层文件 | `Core`、`PaperI` |
| `PaperII/` | 29 | 论文 II。子目录：`Bridges/PaperI/`(2)、`Reduction/`(3)、`MinimumOrder/`(3)、`SpectralLowerBound/`(1)、`Tightness/`(3)、`RealDesigns/`(2)、`Algorithms/`(2)、`Appendix/`(1)、`Read/`(8)，加 4 个顶层文件 | `PaperII`；`PaperI` 只能经 `Bridges/PaperI/` |
| `PaperV/` | 60 | 论文 V。子目录：`Models/`(24，其中 `ExpandedAllRowsFree/` 23、`PrescribedRows/` 1)、`Algebra/`(3)、`Read/`(3)、`Research/`(26)，加 4 个顶层文件 | 只有 `PaperV` |

## 2. 入口与构建目标

`lakefile.toml` 声明 `lean_lib Q1Paper`、`defaultTargets = ["Q1Paper"]`，Mathlib 固定在
`v4.35.0`（与 `lean-toolchain` 一致）。实际构建的入口分三层：

| 入口 | 内容 |
|---|---|
| `Q1Paper.PaperI.MainTheorems` / `PaperII.MainTheorems` / `PaperV.MainTheorems` | 每篇的正式链，各自 110 / 15 / 26 条 import |
| `Q1Paper.lean`（仓库根） | 总入口：只 import `Q1Paper.PaperI`、`Q1Paper.PaperII`、`Q1Paper.PaperV` |
| `Q1Paper/PaperI.lean`、`PaperII.lean`、`PaperV.lean` | 每篇的聚合入口，只 import 该篇的 `MainTheorems`；`lake build Q1Paper.PaperI` 等即以此命名 |
| `Q1Paper.PaperV.Research.All` | 研究代码的唯一入口，26 条 import |
| `Q1Paper.PaperV.Models.PrescribedRows.FixedRow` | 固定行模型的独立目标，不在任何 `MainTheorems` 的闭包里 |

`Audit.lean` 是构建期报告，不被任何入口 import：`Q1Paper/PaperI/Audit.lean` 的注释明说它不被
`Q1Paper/PaperI.lean` import，"it is a build-time report"。

## 3. 允许的 import 方向

```text
Core ──▶ PaperI ──▶ PaperII          （PaperII 经 Bridges/PaperI/ 单向依赖 PaperI）
PaperV                                （独立：不 import 前三者中的任何一个）
PaperV/Research/                      （只被 Q1Paper/PaperV/Research/All.lean import）
```

四条规则由 `scripts/checks/lean/check_import_graph.py` 执行，违反即构建失败：

| # | 规则 | 违反示例（检查器会打印） |
|---|---|---|
| 1 | Paper II 只能从 `PaperII/Bridges/PaperI/` import `Q1Paper.PaperI.*` | `PaperII/<模块>.lean:N: Paper II imports … outside Bridges/PaperI/` |
| 2 | Paper V 不得 import Paper I、Paper II 或 Core | `Paper V imports …; Paper V must stay independent` |
| 3 | Core 不得 import 任何论文 | `Core imports …; Core may not depend on a paper` |
| 4 | 除 `PaperV/Research/` 内部外，任何模块不得 import `Q1Paper.PaperV.Research.*` | `imports research module …; only the research aggregate may` |

实测（`grep -rn '^import Q1Paper' Q1Paper` 按顶层目录聚合）：Paper I → Core 32 条、Paper II →
Paper I 只有 1 条（`Q1Paper/PaperII/Bridges/PaperI/API.lean`）、Paper V → 其他顶层目录 0 条、Core → 论文
0 条。完整数字与闭包见 `PAPER_DEPENDENCIES.md`。

## 4. Claims / ClaimsCheck / Audit / MainTheorems 的分工

四个文件的分工写在 `Q1Paper/PaperI/MODULES.md` 的开头，三篇一致：

| 文件 | 分工 | Paper I | Paper II | Paper V |
|---|---|---|---|---|
| `MainTheorems.lean` | "Lean 必须加载什么"——实现，import 列表就是正式链 | 110 import | 15 import | 26 import |
| `Claims.lean` | "论文声称什么、在哪证明"——纯叙述，零声明；改名会让 `ClaimsCheck` 失败 | 生成（由 `generate_paperI_claims.py`） | 手写 | 手写，带 complete/partial/paper-only 三档 |
| `ClaimsCheck.lean` | `#check` 索引：一个条目一行，名字必须解析 | 26 个 `#check` | 87 个 | 93 个 |
| `Audit.lean` | 公理足迹：每条被审计声明一行 `#print axioms` | 443 行 `#print`（文件 499 行） | 194 行（文件 283 行） | 93 行（文件 158 行） |
| `CLAIMS.md` / `MODULES.md` | 给不读 Lean 的读者的同一张表；由生成器产出 | 有 | 有 | 无（以 `Claims.lean` 代替） |

要点：**审计的声明数 ≠ 条目数**。Paper I 的 26 个 `#check` 对应 26 个带声明的条目，而 443 条审计
覆盖这些条目背后的整条证明链；Paper V 的 93 与 93 恰好相等，是它"`#check` 集合 = `#print` 集合"
的硬约束（`scripts/checks/lean/check_paperV_counts.py` 强制两边同集合，并检查文档里的数字）。

## 5. 这些文件由谁守住

| 检查 | 守住什么 |
|---|---|
| `generate_paperI_claims.py --check`、`generate_paperII_claims.py --check` | `CLAIMS.md` 与声明树不漂移 |
| `generate_paperI_modules.py --check`、`generate_paperII_modules.py --check` | `MODULES.md` 与模块树不漂移 |
| `generate_audit.py --check` | `Q1Paper/PaperII/Audit.lean` 与声明树不漂移（Paper I/V 的审计是手写的） |
| `check_audit_coverage.py` | `Q1Paper/PaperI/CLAIMS.md` 里每个条目的声明都出现在 `Q1Paper/PaperI/Audit.lean` |
| `check_axiom_audit.py` | 每条审计只依赖 `propext`、`Classical.choice`、`Quot.sound`（`sorryAx` 会失败） |
| `check_paperV_counts.py` | Paper V 的 `Audit` = `ClaimsCheck`（93 = 93），且文档中的"n declarations"与之一致 |
| `check_import_graph.py` | §3 的四条方向规则 |
| `check_consistency.py` | 模块 docstring 自述路径、文档里提到的模块/声明名确实存在 |

## 6. Research 与 MainTheorems 的边界

**正式链的定义**：`MainTheorems.lean` 的 import 闭包。实测（不含入口自身）：Paper I 113 个模块、
Paper II 66 个（其中 Paper I 44、Core 7）、Paper V 26 个（全部属于 PaperV）。换成本篇模块计：
Paper I 链上 107/123，Paper II 链上 16/29，Paper V 链上 27/60。

**Research 的定义**：`PaperV/Research/` 下 26 个模块。它们能编译、是真实数学，但

- 不被 `MainTheorems.lean` import（规则 4 的反向：只有 `Q1Paper/PaperV/Research/All.lean` 能引它们）；
- 不出现在 `ClaimsCheck.lean` 与 `Audit.lean`（93 条里没有它们）；
- 状态语言是 `docs/paper_v/GUIDE.md` 的三级：**Experimental**（可独立编译）/ **Integrated**
  （被 `MainTheorems` 引用且接口已证）/ **Audited**（在 `ClaimsCheck`/`Audit` 中）。26 个研究模块
  都只到 Experimental 一档：`MainTheorems` 不能 import 它们，`Audit.lean` 与 `ClaimsCheck.lean`
  只 import `MainTheorems`，因此它们的名字不可能出现在 93 条审计里。

**第三类：独立编译，既不在链上也不在 Research**。`Q1Paper/PaperV/Models/PrescribedRows/FixedRow.lean`
（固定行模型）与 `Q1Paper/PaperI/Algorithms/FixedOrder/RenegarFaithful.lean` 都有 CI 里的单独构建目标。

**审计范围可以大于链，但不能小于链**。`Q1Paper/PaperII/Audit.lean` 显式 import 25 个模块（含 `Algorithms/OPT`
与 `Appendix/`），这两个不在 `MainTheorems` 里但仍在 194 条审计内；反过来，链上的声明必须进审计，
由 `check_audit_coverage.py` 保证。

## 7. 为什么这样切

1. **目录就是编译边界**：`Bridges/PaperI/` 是唯一允许出现 Paper I 名字的地方，因此"跨篇依赖"
   是可数的（1 条），不是弥漫的。
2. **`MainTheorems` 是唯一的"正式链"判据**：不是目录名、不是文件位置，而是它的 import 列表。
   研究代码因此可以先长在 `Research/` 里，成熟后经一次显式改动（改 `MainTheorems` + 审计 + 声明表）
   才进入论文。
3. **研究代码不污染审计数字**：93／194／443 这三个数字只有在"审计集合有明确边界"时才有意义；
   边界由第 4 节的四个文件与第 5 节的检查器共同维持。
