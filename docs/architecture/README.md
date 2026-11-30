# docs/architecture

Documents that describe the project as a whole.  They are part of the published tree: unlike
`docs/development/`, they describe the current state, not a plan.

| document | question it answers |
|---|---|
| [RESEARCH_MAP.md](RESEARCH_MAP.md) | what each of the three papers solves, what it contributes, how they relate to each other, what is open |
| [PAPER_DEPENDENCIES.md](PAPER_DEPENDENCIES.md) | which paper uses which result of another — separately as *mathematics* and as *Lean imports* (they are not the same graph) |
| [MATHEMATICAL_NOTATION.md](MATHEMATICAL_NOTATION.md) | the global symbols (input data, reduction objects, problem names), and where each appears |
| [FORMALIZATION_SCOPE.md](FORMALIZATION_SCOPE.md) | for each main result, which of `Formal / Partial / Conditional / Paper-only / Research / Computational` it is, and the evidence |
| [ALGORITHM_IMPLEMENTATION_STATUS.md](ALGORITHM_IMPLEMENTATION_STATUS.md) | the papers' algorithms against the actually runnable programs: what is complete, what is three-valued, what has no program at all |
| [LEAN_ARCHITECTURE.md](LEAN_ARCHITECTURE.md) | what each directory is for, which import directions are allowed, and the four-file split of `MainTheorems` / `Claims` / `ClaimsCheck` / `Audit` |
| [VERIFICATION_POLICY.md](VERIFICATION_POLICY.md) | what each kind of computational evidence can and cannot show |
| [PAPER_SERIES_RULES.md](PAPER_SERIES_RULES.md) | the three papers' division of labour, and the five rules a revision must obey |

Two of them are enforced rather than trusted:

* the import rules of `LEAN_ARCHITECTURE.md` are checked by `scripts/checks/lean/check_import_graph.py`;
* the directory contract (no `.lean` at the `Q1Paper/` root, `scripts/` grouped, `paper/` source-only,
  `verification/` free of `sys.path` tricks) by `scripts/checks/repository/check_file_policy.py`.

Both checkers have negative controls (`scripts/checks/selftest_policies.py`): a rule that has never
failed is not evidence.
