# Phase 0 基线（2026-11-30）

重构前必须有一份可比较的"现状"。本文件记录 Phase 0 的全部结果；Phase 2 之后的每个阶段都对着它
逐项复核，任一项变化都必须能解释。

## 1. 代码状态

| 项 | 值 |
|---|---|
| 重构前 HEAD | `83143d722e7f289a28e125e625076d6a8552ab2d`（`main`，与 `origin/main` 一致） |
| 工作区 | 干净（`git status --short` 为空） |
| 归档分支 | `archive/pre-refactor-2026-11-30` → 已推送到 `origin`，指向同一 commit |
| 工作分支 | `refactor/repository-architecture`（从 83143d7 拉出） |
| Lean 工具链 | `leanprover/lean4:v4.35.0`（`lean-toolchain`），Mathlib `v4.35.0`（`lake-manifest.json`） |

## 2. 基线 CI

`main@83143d7` 的 CI 是绿的：run [46362083752](https://github.com/Zhengshuji/q1-functional-observer/actions/runs/46362083752)，
8m38s，三个 job（`lean`、`paper` 三篇、`verify`）全过。
推归档分支时再触发一次 run 46398501528，作为"冻结快照也可构建"的独立证据。

注意：**本机没有可用的 Lean 构建**，所以 kernel 检查的唯一口径是 GitHub Actions：

- Windows 侧没有 `elan`/`lake`（`~/.elan/bin` 不存在）；
- WSL 里 `/home/zsj/WorkSpace/lean4/Q1Paper` 存在（218 个 `.lean`），但它**不是 git 仓库**，
  且 `.lake/packages/` 里**没有 mathlib**，`lake build` 无法解析依赖；
- 按 `Q1Paper/AGENTS.md` 的记录，WSL 曾是构建树、Windows 是发布副本，这个双树工作流现在已经
  与仓库布局脱节（WSL 树比仓库多 3 个文件，且没有 `.git`），不能当作验收环境。

推论：Phase 2–8 的每一步都必须 `push` 到 `refactor/repository-architecture` 并等 CI 绿，
否则等于没验收。一轮约 8–9 分钟。

## 3. 三篇论文的规模基线

| 项 | Paper I | Paper II | Paper V |
|---|---|---|---|
| `.lean` 文件（`Q1Paper/Paper*/`） | 99 | 27 | 59 |
| `MainTheorems` 闭包（模块数） | 114 | 128 | 27 |
| 其中属于本篇的模块 | 84 | 14 | 27 |
| `Read.All` 闭包 | 125 | 137 | 30 |
| `Audit.lean` 的 `#print axioms` 行数 | **443** | **188** | **79** |
| `ClaimsCheck.lean` 的 `#check` 行数 | 26 | 87 | 79 |

审计行数这一列就是重构的硬指标：Phase 2–5 结束时必须一字不差。

**注意文档现存的漂移**：`README.md`（§"What is kernel-checked"）与 `docs/START_HERE.md`（两处）
写的是 Paper I 439 条、Paper II 106 条，与仓库里的实际文件（443、188）不一致。
`scripts/generate_audit.py --check` 自己报的是 188，说明 106 是旧数字没跟上
（`docs/PAPER_II_LEAN_PLAN.md` 里还留着"106"这一代的历史记录，可以确认它是旧值）。
Paper V 的 79 有 `check_paperV_counts.py` 守着，I/II 没有守望者——这是漂移的直接原因，
Phase 7 修（见 `MIGRATION_PLAN.md` §6）。

## 4. Python 检查基线（2026-11-30 实跑）

16 项，全部通过。命令与环境如下（Windows，`python` = Anaconda 3.12）：

| # | 命令 | 结果 |
|---|---|---|
| 1 | `python scripts/generate_paperI_claims.py --check` | ok，28 items |
| 2 | `python scripts/generate_paperI_modules.py --check` | ok |
| 3 | `python scripts/generate_paperII_claims.py --check` | ok |
| 4 | `python scripts/generate_paperII_modules.py --check` | ok |
| 5 | `python scripts/generate_audit.py --check` | ok，**188 declarations** |
| 6 | `python scripts/paper_lean_index.py --check` | ok，28 items，0 unlocated |
| 7 | `python scripts/check_consistency.py` | ok，217 modules / 1620 declarations |
| 8 | `python scripts/check_audit_coverage.py` | ok，26 declarations |
| 9 | `python scripts/check_zh_md.py` | ok，三篇中文稿 |
| 10 | `python scripts/check_paperV_counts.py` | ok，79 declarations |
| 11 | `python verification/test_decide.py` | PASS 8/8 |
| 12 | `python verification/test_fpt.py` | PASS |
| 13 | `python verification/ci/c317_cauchy_binet_random.py` | PASS，200 random pencils |
| 14 | `python verification/ci/c773_paperV_fibre.py` | PASS，三个例子 |
| 15 | `cd verification && PYTHONPATH=. python ci/c318_r0_linear_system.py` | PASS（**必须**带 `PYTHONPATH=.`） |
| 16 | `cd verification && PYTHONPATH=. python ci/c319_encoding_and_rowspace.py` | PASS（同上；负控制按设计跳过） |

第 15、16 项是可复现性的实证缺陷：把命令换成 `python verification/ci/c318_r0_linear_system.py`
（在仓库根、不设 `PYTHONPATH`）就是 `ModuleNotFoundError: No module named 'spectral_gcd'`。
CI 之所以绿，是因为 `.github/workflows/build.yml` 的 `verify` job 同时设了
`working-directory: verification` 和 `PYTHONPATH: "."`。这个隐式前提没有写在
`verification/README.md` 里，也没有写在脚本自身——Phase 6 包化后消灭它。

`c319` 的第 [4] 步按设计跳过：负控制依赖的"two-gap example"数据不在本仓库（在论文的研究仓库里），
脚本会打印跳过说明而不是失败。这一条要保留说明，不能让 CI 依赖不可获得的本地文件。

## 5. 重构期间不得改变的东西

- 任何声明（`theorem`/`lemma`/`def`/`structure`/`instance`）的**全名、类型、假设**；
- 三篇 `Audit.lean` 的行数与声明集合（443 / 188 / 79）；
- 三篇 `ClaimsCheck.lean` 的 `#check` 集合（26 / 87 / 79）；
- 允许的公理集合：`propext`、`Classical.choice`、`Quot.sound`；
- 树的"无 `sorry`、无 `admit`、无自定义 `axiom`"约束；
- `paper/` 下的 `.tex`/`.pdf`/`zh/*.zh.md`（Paper V 有平行工作线，论文与 Lean 重构解耦）。

## 6. 复现命令

```bash
# 1. CI 基线（任意分支）
gh run list --branch main --limit 1

# 2. 审计行数
grep -c '^#print axioms' Q1Paper/PaperI/S00_Interface/Audit.lean   # 443
grep -c '^#print axioms' Q1Paper/PaperII/Audit.lean                # 188
grep -c '^#print axioms' Q1Paper/PaperV/Audit.lean                 # 79

# 3. Python 基线
python scripts/check_paperI_axioms.py --help    # 需 Lean 日志，本机不可跑
cd verification && PYTHONPATH=. python ci/c318_r0_linear_system.py

# 4. 清单本身可重放（本地工具，未公开）
python scripts/local/refactor_inventory.py --check
```
