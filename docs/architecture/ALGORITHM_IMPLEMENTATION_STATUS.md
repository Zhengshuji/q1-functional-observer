# 算法实现状态：论文、Lean、程序

这份文档回答一个和目录结构无关的问题：**论文里的每个算法，到底有没有可运行的程序？**
四件事必须分开看，混为一谈就会把"论文描述了算法"读成"仓库实现了算法"：

| 层次 | 含义 | 判据 |
|---|---|---|
| **论文算法** | 数学上描述了一个完整过程 | 论文中 Algorithm/Procedure 的伪代码或构造 |
| **Lean 形式化** | 算法中的部分数学性质被内核检查 | 声明在 `Audit.lean` 内，且有对应定理 |
| **程序实现** | 有可执行代码，按论文步骤运行 | `verification/` 下的程序 |
| **完整且受控实现** | 代码覆盖算法全部分支，并给出正确性/复杂度保证 | 本仓库**尚无**任何一个算法达到此档 |

判定口径：`verification/` 是 Python 包（见 `VERIFICATION_POLICY.md`）。凡"可能返回 unknown"的，
都不是二值判定器。

## 总表

| 论文 | 算法 | Python | Lean | 完整程度 | 缺什么 |
|---|---|---|---|---|---|
| I | Algorithm 1（固定阶 DEC） | `verification/algorithms/paper_i/decide.py` | `PaperI/Algorithms/FixedOrder/*`、`Bridges/ChartEquivalence/*` | **部分**：三值（feasible / infeasible / unknown） | 实代数可行性后端；找不到见证且无反证时只能答 unknown |
| I | Algorithm 2（FPT DEC） | `verification/algorithms/paper_i/fpt.py` | `PaperI/Algorithms/FixedParameter/*` | **部分**：有限格点搜索 + 精确不变量 | 同上；且网格是 `{-1,0,1}` 的实验性搜索，不是论文的判定过程 |
| I | Proposition 4 的 `r = 0` 分支 | `verification/algorithms/paper_i/decide_r0.py` | `PaperI/Algorithms/ZeroFreeRows/Prop4.lean`、`Claim16*.lean` | **完整（该分支内部）**：YES 给解、NO 给 Farkas 证书，并与 gcd 判据交叉验证 | 只覆盖 `r = 0`；不是整个 DEC |
| II | OPT（`q_min` 的二分） | 无通用程序 | `PaperII/Algorithms/OPT/BinarySearch.lean`（`bisectGo` 及其算术界） | **仅形式化数学骨架**：`decOrderPred` 是非计算谓词 | 可执行的 DEC 判定器（依赖 Paper I 的后端）；`+∞` 分支 |
| II | FIND（最小阶见证的构造） | 无通用程序 | `PaperII/Algorithms/FIND/Lift.lean`（广义逆、提升、公共分母） | **仅形式化数学骨架** | 精确采样、图册可行性判定、见证恢复流程 |
| II | 附录实例（`q_min = 4`） | `verification/tests/paper_ii/published_example.py` | `PaperII/Appendix/Main.lean`（λ=0 切片） | **实例级精确验证** | 不是算法实现；只验证这一个实例 |
| V | 固定纤维的判据（给定 `(H,Z'',T)`） | `verification/checkers/paper_v/fibre.py` | `PaperV/Models/ExpandedAllRowsFree/Criterion/*` | **检查器完整**：完整解纤维隶属系统，再算 gcd | 外层问题（存在某个 `U` 使纤维可行）不在其中 |
| V | Theorem 19（单侧随机化判定） | 无 | `PaperV/Models/ExpandedAllRowsFree/Algorithms/{Probability,Resultant*}.lean` | **仅形式化计数核** | 采样过程、参数选择的实现 |
| V | Theorem 22（`t = 1` 的枚举） | 无 | `PaperV/Models/ExpandedAllRowsFree/Algorithms/Enumeration.lean` | **仅逻辑骨架**：给定完整有限表，搜索等价于原问题 | 构造那张有限表的程序 |
| V | Theorem 13（固定谱因子） | 无 | `PaperV/Research/Theorem13/**`（研究线，未进审计） | **论文证明 + 研究性 Lean** | incidence 维数论证的形式化 |

## 由这张表推出的三件事

1. **唯一可以称为"完整"的程序是 `r = 0` 分支**（`decide_r0.py`），因为它的两个方向都有可核对的证书。
   `decide.py` / `fpt.py` 的 `unknown` 是**弃权**，不是"不可行"。
2. **Paper II 的 OPT/FIND 没有通用程序**，它们卡在 Paper I 的 DEC 后端上：DEC 有完整可执行判定，
   OPT 的二分才有意义。依赖顺序是
   `Paper I 的实代数后端 → Paper II 的 OPT/FIND → Paper V 的外层算法`。
3. **`Q1Paper/PaperV/Research/` 不是算法实现**。它编译、含真实引理，但不在论文定理链、不在审计；
   `Research/All.lean` 是它唯一的构建入口。

## 与其它文档的关系

- 每个结果的**证明状态**（Formal / Partial / …）见 `FORMALIZATION_SCOPE.md`；本文只讲**程序**。
- 证据等级与"实例验证 ≠ 证明"的规则见 `VERIFICATION_POLICY.md`。
- Paper I 的算法边界，逐条论证见 `docs/paper_i/ALGORITHM_CORRECTNESS.md`。

## 下一步（按依赖排序，不是按论文顺序）

1. **Paper I：补齐实代数可行性后端**（Renegar 或等价的分支定界），让 `decide.py`/`fpt.py` 从三值变成
   二值。这是唯一阻塞后续所有算法工作的点。
2. **Paper II：把 OPT 接到可执行的 DEC 上**，再实现 FIND 的精确采样与见证提升；验收用附录实例。
3. **Paper V：外层算法**（存在 `U` 的搜索）与 Theorem 22 有限表的构造，前者依赖 Paper I/II 的判定器。

前三项都不需要改目录结构；它们都是 `verification/` 里的新模块，加一个 `tests/` 用例即可接入 CI。
