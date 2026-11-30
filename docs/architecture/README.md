# docs/architecture

重构期间的工作文档。它记录"仓库要变成什么形状、每个文件去哪、凭什么这样定"，
不记录数学内容——数学在各篇论文与 `docs/paper_*` 里。

| 文件 | 用途 | 阶段 |
|---|---|---|
| `REFACTOR_BASELINE.md` | 重构前基线：commit、CI run、三篇规模、16 项 Python 检查、不可改变项 | Phase 0 |
| `LEAN_MODULE_INVENTORY.md` | 215 个 Lean 文件 + 2 个入口：声明数、反查数、入口可达、目标路径、动作、把握 | Phase 1 |
| `PYTHON_MODULE_INVENTORY.md` | 34 个 Python 文件（`verification/` + `scripts/`）的目标与动作 | Phase 1 |
| `IMPORT_GRAPH.md` | 真实 import 依赖：三篇闭包、跨篇边、Paper II 实际用到的 Paper I 声明、26 个零反查模块 | Phase 1 |
| `MIGRATION_PLAN.md` | 目标树、对草案的调整、八个阶段与验收、待裁定项、文档迁移表 | 全程 |

## 关于"生成物"的说明

`LEAN_MODULE_INVENTORY.md` 与 `PYTHON_MODULE_INVENTORY.md` 是 **Phase 1 的分析快照**，
不是 CI 守护的生成物：它们描述的是重构前的状态，Phase 2 一开工就会开始过期。
生成它们的脚本是本地一次性工具（`scripts/local/`，按 `CONVENTIONS.md` §1 不公开）。

Phase 6 会用两个真正可重放的检查替换它们：

- `scripts/checks/lean/check_import_graph.py`：守住"论文之间的 import 方向"（Paper II 只能经
  `Bridges/PaperI` 依赖 Paper I，Paper V 不依赖前两篇）；
- `scripts/checks/repository/check_file_policy.py`：守住"哪些目录允许放什么"（研究模块不得被
  `MainTheorems` 导入、`paper/` 只放 tex/pdf、一次性脚本不得进 `scripts/`）。

Phase 8 合并回 `main` 时，本目录只保留 `LEAN_ARCHITECTURE.md`、`RESEARCH_MAP.md`、
`PAPER_DEPENDENCIES.md`、`MATHEMATICAL_NOTATION.md`、`FORMALIZATION_SCOPE.md`、`VERIFICATION_POLICY.md`
六份长期文档；本 README 与四份阶段文档随重构结束归档。
