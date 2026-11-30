<!-- Phase-1 snapshot, generated 2026-11-30 @ 83143d7 by scripts/local/refactor_inventory.py (local, unpublished) -->

# Python 文件迁移表（Phase 1 快照）

`verification/` 16 个、`scripts/` 18 个，共 34 个被 git 跟踪的文件。
（`verification/archive/`、`verification/debug/`、`scripts/local/` 与 `scripts/*` 里
被 `.gitignore` 排除的 5 个维护脚本不在表内——它们本来就不该出现在公开树里。）

**层次。** `verification/common` = 独立精确计算基础设施；`algorithms` = 算法实现/原型；
`checkers` = 给定实例的精确判定；`tests` = 恒等式与定理实例的回归测试；`fixtures` = 输入实例。
`scripts/ci` = CI 调度；`scripts/checks` = 一致性检查；`scripts/generate` = 生成器。

**动作。** `move` 只换路径；`move+rename` 换路径且改用可读名（去掉 `c317` 这类 attempt 编号，
编号留在文件头注释里）；`merge` 并入另一个脚本（I/II 的 claims/modules 生成器各合并成一份）；
`delete` 从公开树移除（一次性迁移工具，git 历史保留）；`keep` 原地保留。

| 当前路径 | 行 | 首行自述 | 目标路径 | 动作 | 把握 | 备注 |
|---|---|---|---|---|---|---|
| `scripts/check_audit_coverage.py` | 55 | Every declaration named in the paper's evidence table must be axiom-au | `scripts/checks/lean/check_audit_coverage.py` | move | high | 扩展到三篇 |
| `scripts/check_consistency.py` | 168 | Consistency check for the Lean tree and the documents that describe it | `scripts/checks/documents/check_consistency.py` | move | high |  |
| `scripts/check_paperI_axioms.py` | 103 | Check the Paper I axiom audit. | `scripts/checks/lean/check_axiom_audit.py` | move+rename | high | 已用于三篇，名字不该带 PaperI |
| `scripts/check_paperV_counts.py` | 104 | Paper V's declaration count has one source of truth: `Q1Paper/PaperV/A | `scripts/checks/lean/check_claims.py` | move+rename | medium | 现在是 Paper V 专用；并修掉对 docs/LEAN_MAP.md（已 gitignore）的依赖 |
| `scripts/check_pdf_fresh.py` | 88 | Fail if a committed PDF is older than the .tex files it is built from. | `scripts/checks/documents/check_pdf_fresh.py` | move | high |  |
| `scripts/check_zh_md.py` | 90 | Sanity checks for the Chinese Markdown reports in paper/zh. | `scripts/checks/documents/check_zh_md.py` | move | high |  |
| `scripts/generate_audit.py` | 103 | generate_audit.py -- the axiom-footprint module of Paper II, generated | `scripts/generate/lean/generate_audit.py` | move | high | 扩展为三篇 |
| `scripts/generate_paperII_claims.py` | 212 | generate_paperII_claims.py -- the Paper II claim table, in one place. | `scripts/generate/lean/generate_claims.py` | merge | high | 并入上面的同一生成器 |
| `scripts/generate_paperII_modules.py` | 124 | generate_paperII_modules.py -- a generated index of the Paper II Lean  | `scripts/generate/lean/generate_modules.py` | merge | high |  |
| `scripts/generate_paperI_claims.py` | 272 | generate_paperI_claims.py -- one table, three artefacts. | `scripts/generate/lean/generate_claims.py` | move+rename | high | 合并 I/II 为 --paper 参数 |
| `scripts/generate_paperI_modules.py` | 141 | generate_paperI_modules.py -- a generated index of the Lean modules. | `scripts/generate/lean/generate_modules.py` | move+rename | high | 合并 I/II |
| `scripts/generate_reading_entries.py` | 385 | Generate the per-section reading entries for Paper I. | `scripts/generate/lean/generate_reading_entries.py` | move | high |  |
| `scripts/move_to_sections.py` | 130 | P3: file each Paper I module under the section of the paper it belongs | `-` | delete | high | 一次性迁移工具，已完成 |
| `scripts/paper_lean_index.py` | 246 | Locate the defining file of every Paper I claim. | `scripts/generate/docs/generate_proof_maps.py` | move+rename | medium | 同时产出 PROOF_MAP 与 MODULE_MAP；也可拆两个 |
| `scripts/plan_sections.py` | 92 | P3 planning: propose a section for every Paper I module, from what it  | `-` | delete | high | 一次性分区工具，已完成；git 历史保留 |
| `scripts/rename_module.py` | 106 | P2: rename a Lean module and fix every reference to it. | `-` | delete | high | 一次性重命名工具；CONVENTIONS §4–5 引用它，需同步改文 |
| `scripts/verify_paperII_example.py` | 144 | verify_paperII_example.py -- exact rational certificate for the append | `verification/tests/paper_ii/published_example.py` | move | high | 不是维护工具，是论文实例的精确验证 |
| `verification/audit_independent.py` | 445 | r | `verification/common/exact_linear_algebra.py` | move+rename | medium | 名称待定：它做独立精确复算 |
| `verification/cb_gram.py` | 236 | cb_gram.py -- the Cauchy-Binet compression of Algorithm 2's window Gra | `verification/checkers/paper_i/cb_gram.py` | move | high |  |
| `verification/ci/c317_cauchy_binet_random.py` | 94 | Exact checks for the Cauchy-Binet / shifted-index compression. | `verification/tests/paper_i/cauchy_binet.py` | move+rename | high | 去掉 attempt 编号，历史编号留在文件头注释 |
| `verification/ci/c318_r0_linear_system.py` | 341 | Exact checks for the r=0 linear-system test (expert report 85, Proposi | `verification/tests/paper_i/r0_linear_system.py` | move+rename | high |  |
| `verification/ci/c319_encoding_and_rowspace.py` | 254 | Exact checks for the paper's remaining bookkeeping items (freeze audit | `verification/tests/paper_i/encoding_rowspace.py` | move+rename | high | 负控制跳过要注明 |
| `verification/ci/c773_paperV_fibre.py` | 35 | Exact checks for Paper V: the fibre criterion and the three examples o | `verification/tests/paper_v/fibre_examples.py` | move+rename | high |  |
| `verification/ci/c804_paperV_noclose.py` | 129 | Exact check for Example 20 of Paper V: the bad set is not closed on th | `verification/tests/paper_v/nonclosedness.py` | move+rename | high |  |
| `verification/decide.py` | 1298 | r"""decide.py -- Algorithm 1 of Paper I ("Deciding DEC(q) for a fixed  | `verification/algorithms/paper_i/decide.py` | move | high | 三值 DEC 搜索，可能返回 unknown |
| `verification/decide_r0.py` | 336 | decide_r0.py -- an end-to-end decision procedure for the r = 0 branch  | `verification/algorithms/paper_i/decide_r0.py` | move | high | 只实现 r=0 分支 |
| `verification/fibre.py` | 126 | The free-row fibre of Paper V, and the criterion of Theorem 4, in exac | `verification/checkers/paper_v/fibre.py` | move | high | Paper V 的纤维求解器 |
| `verification/fpt.py` | 483 | fpt.py -- the front end of Algorithm 2 (``alg:fpt``), the FPT decision | `verification/algorithms/paper_i/fpt.py` | move | high |  |
| `verification/spectral_gcd.py` | 234 | r"""精确 (S) 判据：铅笔 $P(\lambda)=[(\lambda I-A)V\mid Z]$ 的**极大子式 gcd**（有理系 | `verification/common/polynomial_gcd.py` | move+rename | high | gcd 参考实现 |
| `verification/test_decide.py` | 333 | test_decide.py -- tests for decide.py (Algorithm 1 of Paper I, end to  | `verification/tests/paper_i/test_decide.py` | move | high |  |
| `verification/test_fpt.py` | 99 | test_fpt.py -- Algorithm 2's control flow against Algorithm 1, on smal | `verification/tests/paper_i/test_fpt.py` | move | high |  |
| `verification/verify_candidate.py` | 103 | verify_candidate.py -- check one candidate observer against the paper' | `verification/checkers/observer/verify_candidate.py` | move | high | 给定候选的精确判定 |
| `verification/README.md` | 137 | Exact verification scripts | `verification/README.md` | keep | high | 重写：证据分级 + 目录职责 |
