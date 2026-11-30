# 重构施工图：把 q1-functional-observer 变成以论文为主线的研究仓库

状态：**Phase 0–4 完成**（2026-11-30）。Phase 5 起为执行计划，文件尚未动。
已落地：Phase 0 基线、Phase 1 清单、Phase 2a/2b（API + Core 7 个）、Phase 3（Paper I 五段式）、
Phase 4（Paper II 分层，15 个文件）。
配套材料：`LEAN_MODULE_INVENTORY.md`（217 行逐文件表）、`PYTHON_MODULE_INVENTORY.md`（34 行）、
`IMPORT_GRAPH.md`（真实依赖证据）、`REFACTOR_BASELINE.md`（Phase 0 基线）。

## 0. 分支与现状

| 分支 | 内容 | 处理 |
|---|---|---|
| `main` | 83143d7，"固定行 Theorem 2′/13′ 的 Lean 分层" | **不动**，作为发布线，直到 Phase 8 合并 |
| `archive/pre-refactor-2026-11-30` | 83143d7 的冻结快照，已推送远端 | 留档；不再改 |
| `refactor/repository-architecture` | 重构工作分支，从 83143d7 拉出 | 本次及后续所有重构提交 |

用户说"对主分支进行大规模重构、并留档一个分支"。字面矛盾，按 Phase 0 的写法处理：
**归档分支留档、主分支保持可发布、重构在 `refactor/` 上做、Phase 8 一次性合回 `main`。**
任何时刻 `main` 都等于重构前状态，重启成本为零。

## 1. 为什么可以搬：迁移的安全边界

Lean 4 的声明全名由 `namespace` 决定，**与文件路径无关**（仓库自己的 `CONVENTIONS.md` §4 已如此规定）。
因此：

- 搬文件**不改任何定理名**，`Audit.lean` 的 443 条 `#print axioms`、`ClaimsCheck.lean` 的 `#check`
  全部原样有效——这是这次重构最大的安全垫，Phase 2–5 不需要重写证明、不需要重跑审计口径。
- 真正要改的只有五类东西：
  1. 每个文件的 `import` 行；
  2. 模块全名（`Q1Paper.PaperI.S00_Interface.MainTheorems` → `Q1Paper.PaperI.MainTheorems`）；
  3. 每个模块 docstring 第一行的"自路径"（`scripts/check_consistency.py` 会校验它等于模块路径，
     不修改文件头则 CI 必红）；
  4. `lake build` 目标列表（`.github/workflows/build.yml`、`scripts/check.sh`）；
  5. 生成器与检查器里的硬编码路径（`paper_lean_index.py`、`generate_*.py`、`check_*.py`）。

由此得到每个阶段的统一验收口径（不满足就不进入下一阶段）：

```text
CI（GitHub Actions）绿
+ Paper I/II/V 的 Audit.lean 行数仍是 443 / 188 / 79
+ 三篇 ClaimsCheck 仍通过
+ 所有生成器 --check 通过（生成的映射与源码不漂移）
+ 本地 python 检查 16 项全过
```

## 2. 目标树（对用户草案的 5 处调整）

用户草案的整体形状采用，但以下五处按**实测证据**调整，否则目录会承诺不存在的事实。

### 2.1 Core 只放 7 个模块

草案把 7 个 root 模块列为 Core 候选：`Basic`、`RankAdditivity`、`RankIdentity`、`RankIdentityMatrix`、
`RowSpaceAlgebraic`、`SubspaceProjection`、`SubspaceQuotient`。**采纳，且只放这 7 个。**

理由是实测的，不是审美的：

- Paper V 的 `MainTheorems` 闭包**不含任何** `Q1Paper.Core.*` / `Q1Paper.PaperI.*` / root 模块
  （`IMPORT_GRAPH.md` §2），即 Paper V 今天与另外两篇在 Lean 层零共享；
- Paper II 到 Paper I 只有 **3 条 import 边**，其中 1 条（`Interface → PaperI.MainTheorems`）是要拆掉的粗边。

所以"至少被两篇实际复用"这个 Core 判据，今天只有 Paper I 内部成立；Core 现阶段的真实作用是
**给 `PaperI/API.lean` 一个稳定、不随论文章节变动的面**。结论：Core 建，但保持 7 个；
其余 23 个 root 模块按论文条目下沉到 `PaperI/` 对应章节（逐文件见 inventory），
**不设大而空的 `Support/`**——只有 Phase 3 真的发现"任何章节都属于不上"的模块才建目录，
0 个文件就不建。

### 2.2 不预建空的模型分支

草案的 `PaperV/Models/PrescribedRows/` 下有 `Fibre/`、`FixedRow/`、`BadSet/`，但固定行模型
目前只有 `FixedRow.lean` 一个文件（`A₀^ker` 退化分支）。**先只建 `Models/PrescribedRows/`，
把 `FixedRow.lean` 放进去；`Fibre/`、`BadSet/` 等 Theorem 2′/13′ 真正落地再建。**
理由：目录结构一旦暗示"固定行模型已按三块形式化"，读者就会误以为覆盖了——这正是草案 §一.2
要防的错误。

### 2.3 `Research/All.lean` 必须建

现在 CI 和 `scripts/check.sh` 各自维护了 20 多条逐文件的 `lake env lean Q1Paper/PaperV/Chart*.lean`。
目录一搬，这 40 多行全要改，而且两边都要改。建 `Q1Paper/PaperV/Research/All.lean` 之后收敛为一
条 `lake build Q1Paper.PaperV.Research.All`，研究模块与正式链的编译/审计彻底分开
（正式链仍只由 `MainTheorems` + `Audit` 决定）。

### 2.4 verification 采用五层 + 包化

`common/ algorithms/ checkers/ tests/ fixtures/` 采纳；**额外要求 Python 包化**（每个目录放
`__init__.py`，全部以 `python -m verification.tests.paper_i.r0_linear_system` 方式运行）。
今天的实证：`verification/ci/c318_r0_linear_system.py` 只有在 `cwd=verification` 且
`PYTHONPATH=.` 时才能 `import spectral_gcd`，从仓库根直接跑必然 `ModuleNotFoundError`
（Phase 0 实测，见 `REFACTOR_BASELINE.md` §4）。这不是洁癖，是当前 CI 之外无法复现的根因。

### 2.5 scripts 合并同类生成器，但保留论文差异

采纳 `ci/ checks/{lean,documents,repository}/ generate/{lean,docs}/` 三层。合并口径：

- Paper I 与 Paper II 的 claims/modules 生成器合并为 `--paper I|II` 两个脚本；
- Paper V 的条目表结构与两篇不同（79 条、模型标注），**不强行合并**，先保留独立路径；
- `check_paperI_axioms.py` → `check_axiom_audit.py`（它早已用于三篇）；
- `check_paperV_counts.py` → `check_claims.py`，并扩展到三篇（见 §6 的计数漂移）。

## 3. 跨论文依赖策略

```text
                Core（7 个模块）
                   │
                Paper I ──API.lean──▶ Paper II
                   │                     │
                Paper V（独立）      （数学关联，不 import）
```

- **`PaperI/API.lean` 新建**：只导出 Paper II 真正用到的声明。实测 Paper II 引用到的 Paper I 声明
  集中在 10 个模块（`IMPORT_GRAPH.md` §4）：`Interface`（DEC/compressedAlgebraic/compressedSpectral）、
  `CompressionMatrix`（4 条压缩等价）、`Claims38`（Claim 3–7 + `pairRowSpace`）、`Claim4Converse`、
  `RankFactorization`、`DecComplex`/`Complexify`（`rank_map_ofReal*`）、`RowSpaceAlgebraic`（2 条）、
  `SubspaceProjection`（6 条）、`BoundLower`（4 条）、`MonotoneBlocks`。API 的 import 列表必须由
  Phase 2 的编译反查生成，不能照抄这段文字。
- **`PaperII/Bridges/PaperI/`**：`API.lean`（转发）、`Encoding.lean`（`Φ` 与两种编码，来自现
  `Interface.lean` 的前半）。`Interface.lean` 的后半（`W`、`t = dim(W/W₀)`、`DecOrder`）随 Paper II
  留在 `Reduction/Definitions.lean`。这是 Phase 4 唯一的**代码拆分**（不是搬家），风险最高，
  单独一个提交。
- **不建 `CrossPaper.lean`**。Paper V 将来若真需要 Paper I 的定理，再建一条显式桥接模块。
- 三篇的数学关系写进 `docs/architecture/PAPER_DEPENDENCIES.md` 与 `RESEARCH_MAP.md`，不写进 import。

## 4. 逐文件迁移表

- Lean：`LEAN_MODULE_INVENTORY.md`，217 行（215 个源文件 + `PaperI.lean`、`Q1Paper.lean`），
  列：当前路径 / 声明数 / 反查数 / import 方 / 入口可达 / 目标路径 / 动作 / 把握 / 备注。
  动作分布：`move` 165、`move+rename` 19、`split` 1、`keep` 30、`delete` 1、`rewrite` 1。  把握：高 200、中 15、低 2（两个低置信项就是待裁定的 Claim 14 归属，见 §7）。
- Python：`PYTHON_MODULE_INVENTORY.md`，34 行，动作分布 `move` 15、`move+rename` 12、
  `merge` 2、`keep` 2、`delete` 3。
- 文档：`MIGRATION_PLAN.md` §8 的表（24 项：移动 13、新建 6、重写 2 + 改写 1、删除 2）。

"入口可达"列是判断归属的主证据（从 `MainTheorems` 出发的闭包），"反查"列是模块级依赖数；
两者都不足以定归属时，才看备注里的论文章节。

## 5. 分阶段执行（每阶段独立提交，CI 绿才继续）

| Phase | 内容 | 验收 |
|---|---|---|
| 0 ✅ | 归档分支、基线记录、CI 基线 | 已推送；main@83143d7 CI success |
| 1 ✅ | 全量清单 + import 依赖图 + 逐文件迁移表 | 本目录四份文档 |
| 2 | 建 `Core/`（7 个）+ `PaperI/API.lean`；Paper II 改走 API | CI 绿；`PaperII` 的 import 里不再出现 `PaperI.*MainTheorems`；443/188/79 不变 |
| 3 | Paper I 按 `Reduction/ Certificate/ Algorithms/ Bridges/` 落位（83 个章节模块 + `Interface`，共 84 个），S00 四个管理文件上移 | `lake build Q1Paper.PaperI.MainTheorems` + `Read.All` + Audit 通过；443 不变 |
| 4 | Paper II：`Bridges/PaperI`、`Reduction`、`MinimumOrder`、`Tightness`、`RealDesigns`、`Algorithms`、`Appendix`；拆 `Interface` | 同上，188 不变 |
| 5 | Paper V：`Models/ExpandedAllRowsFree`、`Models/PrescribedRows`、`Research/Theorem13`、`Research/Counterexamples`、`Research/All.lean` | 79 不变；`Research.All` 独立编译；`MainTheorems` 不含 Research 模块 |
| 6 | verification 五层 + 包化；scripts 三层；删三个一次性脚本；CI 测试改名 | 16 项本地检查全过；CI verify job 绿；任何目录下都能 `python -m ...` 运行 |
| 7 | 文档重排（`docs/architecture`、`docs/paper_{i,ii,v}`）、README 重写、CI/`check.sh` 收敛到 `scripts/ci/*.sh` | 生成器 `--check` 全绿；文档里不再有旧路径；计数与新事实一致 |
| 8 | 聚合入口 `Q1Paper/PaperI.lean`、`PaperII.lean`、`PaperV.lean`；`PaperI.lean` 删除；`Q1Paper.lean` 改为三篇入口；合并回 `main` | `lake build Q1Paper` 通过；三篇 Audit 与 ClaimsCheck 全绿 |

每阶段的固定收尾动作：

```bash
git push -u origin refactor/repository-architecture
gh run watch          # 或 gh run list --branch refactor/repository-architecture
```

**本机没有可用的 Lean 工具链**（Windows 无 elan；WSL 的 `/home/zsj/WorkSpace/lean4/Q1Paper`
不是 git 仓库、`.lake/packages` 里没有 mathlib），所以 kernel 检查只能靠 GitHub Actions
（一轮 8–9 分钟）。这不是可以绕过的步骤：任何"没跑 CI 就搬完"的阶段都等于没验收。

## 6. 顺手要修的三处既有缺陷（Phase 7）

1. **审计计数漂移**：`README.md` 与 `docs/START_HERE.md` 说 Paper I 439 条、Paper II 106 条；
   实测 `Audit.lean` 是 **443** 和 **188** 条（`generate_audit.py --check` 也报 188）。
   Paper V 的 79 有 `check_paperV_counts.py` 守着，I/II 没有守望者——这就是漂移原因。
   修法：把 `check_paperV_counts.py` 扩成三篇通吃的 `check_claims.py`，并在 Phase 7 改文档数字。
2. **`check_paperV_counts.py` 依赖 `docs/LEAN_MAP.md`**（该文件被 `.gitignore` 排除）：本地存在时会被
   检查、CI 里被静默跳过，同一提交在本地与 CI 上判定不同。改 `check_claims.py` 时一并去掉。
3. **`verification/ci` 的运行前提没有写下来**：必须在 `verification/` 下且 `PYTHONPATH=.`，否则
   `c318`/`c319` 直接崩。包化后这条隐式前提消失，`verification/README.md` 重写时写清运行方式。
4. **Paper I 有两份 `CLAIMS.md`，其中一份是陈旧副本**：生成器 `generate_paperI_claims.py` 写的是
   `Q1Paper/PaperI/S00_Interface/CLAIMS.md`；而 `Q1Paper/PaperI/CLAIMS.md` 是同名旧文件，两份
   MD5 不同（`0931418B…` vs `91C72736…`），后者早就没被更新过。Phase 3 上移管理文件时，
   动作是"生成器改写到 `PaperI/CLAIMS.md`，删掉 `S00_Interface/CLAIMS.md`"，**不是**
   把旧的 `PaperI/CLAIMS.md` 当最新版搬来搬去。`PaperI/MODULES.md` 恰好相反：它才是生成器的
   目标，保持不动。

5. **`check_consistency.py` 只扫 `docs/*.md`（非递归）**：`docs` 一旦分成 `paper_i/`、`paper_v/`
   等子目录，文档里"模块名 / 全限定声明名"的校验会**静默失效**——不报错、也不再检查。
   同一文件还把 `Q1Paper/PaperI/S00_Interface/CLAIMS.md` 写成常量。Phase 7 必须：
   `glob("*.md")` → `rglob("*.md")`，并把 CLAIMS 路径改成移动后的位置。
   这是本次重构里最容易被忽略的一处"检查退化"。

`Q1Paper/` 里的非 Lean 文件清单（共 6 个，全部要在 Phase 3/5 处理）：

| 当前 | 动作 | 备注 |
|---|---|---|
| `PaperI/MODULES.md` | 保留 | `generate_paperI_modules.py` 的目标 |
| `PaperI/CLAIMS.md` | 删除 | 陈旧副本 |
| `PaperI/S00_Interface/CLAIMS.md` | 移到 `PaperI/CLAIMS.md` | 生成器输出（改路径后重新生成） |
| `PaperII/CLAIMS.md`、`MODULES.md`、`README.md` | 保留 | 已在正确位置 |
| `PaperV/`（无 CLAIMS.md / MODULES.md / README） | 新建三份 | 目标树承诺了它们，现在不存在 |


## 7. 待作者裁定（8 条，Phase 2 前）

1. `Claim14.lean` / `Claim14_Bases.lean` 归 `Algorithms/FixedOrder`（论文 §IV.1）还是
   `Reduction/Subspace`（历史位置，inventory 标"低把握"）。
2. `Claim16.lean` / `Claim16_Gcd.lean` 归 `Algorithms/ZeroFreeRows`（论文 §IV.3 的用途）还是
   `Certificate/Minors`（论文 §III.4 的证书身份）。
3. root 的 `Monotone.lean` 与 Paper II 的 `Monotone.lean` 同名不同论域（前者 Claim 7 秩论，后者
   实设计单调性）。是否给其中一个改名（如 `MonotoneRank` / `MonotoneReal`）。
4. `docs/PAPER_II_LEAN_PLAN.md`（40KB 开发日志，被 `MainTheorems` 的 docstring 引用）：按
   `CONVENTIONS.md` §1 本不该公开，但删掉会在 docstring 里留下悬空引用。删、还是标 historical 保留？
5. `docs/PAPER_II_RESTRUCTURE.md`（自述 historical）、`docs/READABILITY_PLAN.md`（已完成）是否
   移出公开树（inventory 标"低把握"）。
6. `verification/audit_independent.py` 的目标名：`common/exact_linear_algebra.py` 还是
   `common/independent_check.py`（它的实际职责是独立复算，不只是线代）。
7. `paper_lean_index.py` 拆成 `generate_proof_maps.py` + `generate_module_maps.py`，还是保留一个
   脚本两个 `--target`？（它现在同时产出 PROOF_MAP 与 MODULE_MAP。）
8. Phase 8 的合并方式：`refactor/` 上保留完整提交链再 merge，还是压成 3–4 个语义提交？
   （建议前者：8 个 Phase 的提交本身就是重构的审计线索。）

## 8. 文档迁移表

| 当前 | 目标 | 动作 | 备注 |
|---|---|---|---|
| `README.md` | `README.md` | 重写 | 现在的 Layout 段是旧结构 |
| `docs/START_HERE.md` | `docs/START_HERE.md` | 重写 | 唯一阅读入口，改成"七问导航" |
| `docs/CONVENTIONS.md` | `docs/CONVENTIONS.md` | 改写 | §1 出版范围、§3 生成顺序、§4–5 命名/重命名规则随新结构改 |
| `docs/PAPER_I_MATHEMATICAL_GUIDE.md` | `docs/paper_i/MATHEMATICAL_GUIDE.md` | 移动 | |
| `docs/PAPER_I_PROOF_MAP.md` | `docs/paper_i/PROOF_MAP.md` | 移动+改名 | 生成物 |
| `docs/PAPER_I_MODULE_MAP.md` | `docs/paper_i/MODULE_MAP.md` | 移动+改名 | 生成物 |
| `docs/ALGORITHM_CORRECTNESS_MAP.md` | `docs/paper_i/ALGORITHM_CORRECTNESS_MAP.md` | 移动 | |
| `docs/PAPER_I_RENEGAR_FAITHFUL.md` | `docs/paper_i/RENEGAR_FAITHFUL.md` | 移动+改名 | |
| `docs/PAPER_II_PROOF_MAP.md` | `docs/paper_ii/PROOF_MAP.md` | 移动+改名 | 生成物 |
| `docs/PAPER_II_MODULE_MAP.md` | `docs/paper_ii/MODULE_MAP.md` | 移动+改名 | 生成物 |
| `docs/PAPER_II_LEAN_PLAN.md` | `docs/paper_ii/HISTORY_LEAN_PLAN.md` | 移动+改名 | 待裁定 4 |
| `docs/PAPER_II_RESTRUCTURE.md` | — | 删除 | 待裁定 5 |
| `docs/PAPER_V_GUIDE.md` | `docs/paper_v/GUIDE.md` | 移动+改名 | |
| `docs/PAPER_V_DEPENDENCIES.md` | `docs/paper_v/DEPENDENCIES.md` | 移动+改名 | |
| `docs/PAPER_V_THEOREM13_SPEC.md` | `docs/paper_v/THEOREM13_SPEC.md` | 移动+改名 | |
| `docs/PAPER_V_MODEL_CORRECTION.md` | `docs/paper_v/MODEL_CORRECTION.md` | 移动+改名 | 模型分歧的权威记录 |
| `docs/PAPER_V_FIXED_ROW_LEAN_PLAN.md` | `docs/paper_v/FIXED_ROW_LEAN_PLAN.md` | 移动+改名 | |
| `docs/READABILITY_PLAN.md` | — | 删除 | 待裁定 5 |
| — | `docs/architecture/RESEARCH_MAP.md` | 新建 | 三篇各解决什么问题 |
| — | `docs/architecture/PAPER_DEPENDENCIES.md` | 新建 | 只记数学依赖与形式化依赖 |
| — | `docs/architecture/MATHEMATICAL_NOTATION.md` | 新建 | 全局符号对应（局部量不入表） |
| — | `docs/architecture/FORMALIZATION_SCOPE.md` | 新建 | 已 Lean 化 / 仅纸面 / Research 三分 |
| — | `docs/architecture/LEAN_ARCHITECTURE.md` | 新建 | 目录职责与 import 方向 |
| — | `docs/architecture/VERIFICATION_POLICY.md` | 新建 | 证据分级（见下） |

`verification/README.md` 重写时按用户草案的五档证据分级（Exact identity check / Independent checker /
Algorithm implementation / Regression test / Lean kernel proof），并写清每一档"能说明什么、不能说明什么"。

## 9. Phase 2a 已落地（2026-11-30，`refactor/` 分支）

新增 `Q1Paper/PaperI/API.lean`（14 个 import，无声明），把 Paper II 的三条 Paper I 依赖边
（`Interface`、`Realification`、`FindLift`）全部改走它。声明名、假设、审计口径都没动。

实测效果（`git ls-files` 重算闭包，CI 绿于 8445145）：

| 指标 | 改前 | 改后 |
|---|---|---|
| `PaperII.MainTheorems` 闭包 | 128 个模块 | **65** 个 |
| 其中 Paper II 自己 | 14 | 14 |
| 其中 Paper I / Core 侧 | 114 | **51** |
| 被拉进来的 root 模块 | 30 | 24 |
| `Paper II → Paper I.MainTheorems` 的 import | 1 条 | 0 条 |

也就是说一次改动就砍掉了 Paper II 一半的编译依赖，而三篇的审计行数（443 / 188 / 79）与
`ClaimsCheck` 全部不变。这次还暴露了两个可复用的事实：

1. **`import` 必须写在文件最前面**，模块 docstring 只能放在 import 之后（第一版 API.lean 把
   `/-!` 放前面，CI 直接报 `invalid 'import' command`）。仓库里已有的入口文件都是这个顺序。
2. 51 个模块里最大的一块是 `Claims38`（Claims 3–8 的桥，自己 import 9 个模块）。Paper II 其实
   只用到 Claim 3/4/5/6/7 与 `pairRowSpace`；**Phase 3 可以把 `Claims38` 按 Claim 拆开**，
   让 Paper II 只拿需要的两三个 —— 这是下一步最划算的依赖削减，但属于代码拆分，单独提交。

### Phase 2b 已落地（commit 6735a8f，CI 绿）

7 个模块搬进 `Q1Paper/Core/`：`LinearAlgebra/{Basic,RankAdditivity,RankIdentity,RankIdentityMatrix}`、
`RowSpaces/RowSpaceAlgebraic`、`Subspaces/{SubspaceProjection,SubspaceQuotient}`。
同步了 20 个文件的 import 与 docstring 自路径，并重新生成 MODULES / CLAIMS / PROOF_MAP / 阅读条目。
CI 全绿（五个 job），三个不变量都成立：

| 指标 | Phase 2a 后 | Phase 2b 后 |
|---|---|---|
| Paper I 闭包 | 114 | 114（root 30 → 23，Core 0 → 7） |
| Paper II 闭包 | 65 | 65（root 24 → 17，Core 7） |
| Paper V 闭包 | 27 | 27（仍不碰 Core） |
| 审计行数 | 443 / 188 / 79 | 443 / 188 / 79 |
| 工作区 root 层 `.lean` | 30 | 23 |

值得记录的坑：`scripts/paper_lean_index.py`、`generate_paperI_claims.py`、`generate_paperI_modules.py`
都会把模块路径写进生成物，**搬完文件后必须按 CONVENTIONS §3 的顺序全部重生成**，否则 CI 的
`--check` 会红；这四步是机械的，但没有捷径。

## 10. 不做的事
- 不动 `paper/`：`.tex`、`.pdf`、`zh/*.zh.md` 的目录与编译链路保持现状（Paper V 有平行工作线，
  论文源的搬迁必须与 Lean 重构解耦）。
- 不动任何定理陈述、假设、命名。这次重构只改"东西放在哪"，不改"说了什么"。
- 不把 `verification/` 里真正支撑论文结论的反例与验证程序移出公开树；只清一次性脚本。
