import Q1Paper.PaperI.Model.Interface
import Q1Paper.PaperI.Reduction.Compression.CompressionMatrix
import Q1Paper.PaperI.Reduction.Attainability.Claims38
import Q1Paper.PaperI.Reduction.Attainability.Claim4Converse
import Q1Paper.PaperI.Reduction.Subspace.RankFactorization
import Q1Paper.PaperI.Algorithms.ExistsReal.T5Auto
import Q1Paper.PaperI.Algorithms.ExistsReal.T5DecC
import Q1Paper.PaperI.Algorithms.ExistsReal.Theorem5
import Q1Paper.PaperI.Bridges.ChartEquivalence.Complexify
import Q1Paper.PaperI.Bridges.ChartEquivalence.DecComplex
import Q1Paper.PaperI.Reduction.Subspace.MonotoneBlocks
import Q1Paper.Core.RowSpaces.RowSpaceAlgebraic
import Q1Paper.Core.Subspaces.SubspaceProjection
import Q1Paper.PaperI.Reduction.Subspace.BoundLower

/-!
Q1Paper/PaperI/API.lean

Paper I's surface for Paper II — and only that surface.

Paper II used to import `PaperI.S00_Interface.MainTheorems`, which pulled Paper I's whole
proof chain (114 modules: compression, the certificate layers, the chart machinery, the
complexity bounds) into Paper II's build.  The dependency was one coarse edge, not one
hundred real ones: the declarations Paper II actually names live in the modules listed
above (evidence: `docs/architecture/IMPORT_GRAPH.md` §4).

Contents, by Paper I section.
* `S00_Interface/Interface` — the model: `DEC`, `compressedAlgebraic`, `compressedSpectral`.
* `S01_Compression/CompressionMatrix` — Claim 2, the four compression equivalences.
* `S02_Subspace/Claims38` — Claims 3-7 and `pairRowSpace`.
* `S02_Subspace/Claim4Converse` — `claim4_converse`.
* `S02_Subspace/RankFactorization` — `exists_rank_factorization_of_rank` (FIND).
* `S07_ExistsReal/Theorem5`, `T5DecC`, `T5Auto` — `fromRows` lemmas and the `DEC` handles.
* `S08_ChartEquivalence/Complexify`, `DecComplex` — real/complex rank transport.
* `MonotoneBlocks` — Claim 7's bookkeeping, imported directly by Paper II's FIND layer.
* `RowSpaceAlgebraic`, `SubspaceProjection`, `BoundLower` — row spaces, product projections,
  and the structural bound `ω + 1 ≤ dim W`.

Rule.  Adding an import here is a promise to Paper II; removing one is a Paper II change.
`PaperII/Bridges/PaperI/` is the only place allowed to import this module (the two
remaining fine-grained edges, `Realification` and `FindLift`, go through here as well).
-/
