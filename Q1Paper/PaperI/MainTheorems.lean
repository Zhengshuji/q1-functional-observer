
import Q1Paper.Core.LinearAlgebra.Basic
import Q1Paper.Core.LinearAlgebra.RankIdentity
import Q1Paper.Core.LinearAlgebra.RankIdentityMatrix
import Q1Paper.PaperI.Reduction.Compression.Compression
import Q1Paper.PaperI.Reduction.Compression.CompressionIdentity
import Q1Paper.Core.LinearAlgebra.RankAdditivity
import Q1Paper.Core.RowSpaces.RowSpaceAlgebraic
import Q1Paper.Core.Subspaces.SubspaceQuotient
import Q1Paper.PaperI.Algorithms.FixedParameter.KappaObs
import Q1Paper.PaperI.Reduction.Attainability.FreeRows
import Q1Paper.Core.Subspaces.SubspaceProjection
import Q1Paper.PaperI.Model.ConstantRankPencil
import Q1Paper.PaperI.Reduction.Subspace.RowEqualityStep
import Q1Paper.PaperI.Reduction.Subspace.BoundLower
import Q1Paper.PaperI.Reduction.Subspace.Monotone
import Q1Paper.PaperI.Reduction.Subspace.MonotoneBlocks
import Q1Paper.PaperI.Reduction.Subspace.RankConsistency
import Q1Paper.PaperI.Certificate.Gram.GramRankAugmented
import Q1Paper.PaperI.Certificate.Bezout.BezoutDeg
import Q1Paper.PaperI.Certificate.Bezout.BezoutReal
import Q1Paper.PaperI.Certificate.Bezout.SpectralCertificate
import Q1Paper.PaperI.Certificate.Window.Window
import Q1Paper.PaperI.Reduction.Subspace.LeftInverseAdjugate
import Q1Paper.PaperI.Reduction.Subspace.LeftInverse
import Q1Paper.PaperI.Reduction.Subspace.LeftInverseCoefficient
import Q1Paper.PaperI.Certificate.Minors.DegreeBounds
import Q1Paper.PaperI.Algorithms.FixedOrder.FixedOrder
import Q1Paper.PaperI.Algorithms.FixedParameter.FPT
import Q1Paper.PaperI.Model.Interface
import Q1Paper.PaperI.Reduction.Compression.CompressionMatrix
import Q1Paper.PaperI.Certificate.Gram.GramSystem
import Q1Paper.PaperI.Certificate.Window.Claim11_Window
import Q1Paper.PaperI.Certificate.Minors.MinorRank
import Q1Paper.PaperI.Certificate.Minors.SpectralMinor
import Q1Paper.PaperI.Bridges.ChartEquivalence.Complexify
import Q1Paper.PaperI.Certificate.Minors.Claim11_MinorsGram
import Q1Paper.PaperI.Certificate.Gram.Claim12
import Q1Paper.PaperI.Certificate.Minors.CauchyBinet
import Q1Paper.PaperI.Certificate.Gram.GramKernel
import Q1Paper.PaperI.Certificate.Gram.GramCoefficients
import Q1Paper.PaperI.Certificate.Gram.GramCompression
import Q1Paper.PaperI.Certificate.Minors.MinorFamilyBridge
import Q1Paper.PaperI.Certificate.Window.FibreSum
import Q1Paper.PaperI.Certificate.Window.FibreCard
import Q1Paper.PaperI.Certificate.Window.WindowSign
import Q1Paper.PaperI.Certificate.Gram.GramFamilyBridge
import Q1Paper.PaperI.Certificate.Gram.GramSubspace
import Q1Paper.PaperI.Certificate.Window.RowSpanBridge
import Q1Paper.PaperI.Algorithms.Rationality.BitLen
import Q1Paper.PaperI.Algorithms.Rationality.BitLenAdd
import Q1Paper.PaperI.Algorithms.Rationality.InputLen
import Q1Paper.PaperI.Algorithms.BitComplexity.BareissBase
import Q1Paper.PaperI.Algorithms.BitComplexity.DesnanotJacobi
import Q1Paper.PaperI.Algorithms.BitComplexity.BareissTableau
import Q1Paper.PaperI.Algorithms.BitComplexity.BareissAssemble
import Q1Paper.PaperI.Algorithms.ZeroFreeRows.Claim16
import Q1Paper.PaperI.Algorithms.ZeroFreeRows.Claim16Gcd
import Q1Paper.PaperI.Reduction.Attainability.Claims38
import Q1Paper.PaperI.Algorithms.ExistsReal.Theorem5
import Q1Paper.PaperI.Reduction.Subspace.RankFactorization
import Q1Paper.PaperI.Algorithms.Rationality.RationalBasis
import Q1Paper.PaperI.Algorithms.Rationality.Claim15Arithmetic
import Q1Paper.PaperI.Algorithms.Rationality.MinorCoeff
import Q1Paper.PaperI.Algorithms.Rationality.Claim15
import Q1Paper.PaperI.Algorithms.FixedOrder.Claim14
import Q1Paper.PaperI.Algorithms.ExistsReal.T5Complete
import Q1Paper.PaperI.Algorithms.ExistsReal.T5DecC
import Q1Paper.PaperI.Algorithms.ExistsReal.T5Auto
import Q1Paper.PaperI.Algorithms.BitComplexity.CostCore
import Q1Paper.PaperI.Reduction.Subspace.SolveCriterion
import Q1Paper.PaperI.Algorithms.BitComplexity.Hadamard
import Q1Paper.PaperI.Algorithms.BitComplexity.CostBareiss
import Q1Paper.PaperI.Algorithms.BitComplexity.ComplexityCounts
import Q1Paper.PaperI.Algorithms.Rationality.BitLenMatMul
import Q1Paper.PaperI.Algorithms.Rationality.RatDescent
import Q1Paper.PaperI.Algorithms.FixedOrder.Claim14Bases
import Q1Paper.PaperI.Reduction.Compression.KernelBasis
import Q1Paper.PaperI.Certificate.Bezout.BezoutBounded
import Q1Paper.PaperI.Algorithms.FixedOrder.ChartCount
import Q1Paper.PaperI.Algorithms.Rationality.TauMConst
import Q1Paper.PaperI.Algorithms.Rationality.ColsConcat
import Q1Paper.PaperI.Algorithms.BitComplexity.TotalCost
import Q1Paper.PaperI.Algorithms.BitComplexity.ExactDiv
import Q1Paper.PaperI.Algorithms.FixedOrder.Thm1Cond
import Q1Paper.PaperI.Algorithms.FixedOrder.Thm1Bite
import Q1Paper.PaperI.Algorithms.FixedOrder.RenegarParams
import Q1Paper.PaperI.Algorithms.FixedParameter.FptCore
import Q1Paper.PaperI.Reduction.Attainability.Claim4Converse
import Q1Paper.PaperI.Algorithms.FixedParameter.FptSpec
import Q1Paper.PaperI.Algorithms.ZeroFreeRows.Prop4
import Q1Paper.PaperI.Certificate.Gram.GramBitLength
import Q1Paper.PaperI.Certificate.Gram.CompressedGram
import Q1Paper.PaperI.Algorithms.ZeroFreeRows.DecR0Iface
import Q1Paper.PaperI.Algorithms.Rationality.DenOne
import Q1Paper.PaperI.Algorithms.ZeroFreeRows.FinReindex
import Q1Paper.PaperI.Reduction.Subspace.Claim8_SumSquares
import Q1Paper.PaperI.Reduction.Subspace.Claim8_Disjunction
import Q1Paper.PaperI.Reduction.Subspace.Claim8_ElemSymm
import Q1Paper.PaperI.Bridges.ChartEquivalence.ChartComplete
import Q1Paper.PaperI.Bridges.ChartEquivalence.FromRowsMap
import Q1Paper.PaperI.Bridges.ChartEquivalence.ChartComplex
import Q1Paper.PaperI.Bridges.ChartEquivalence.ReindexAlgebraic
import Q1Paper.PaperI.Bridges.ChartEquivalence.ReindexSpectral
import Q1Paper.PaperI.Bridges.ChartEquivalence.Soundness
import Q1Paper.PaperI.Bridges.ChartEquivalence.DecComplex
import Q1Paper.PaperI.Bridges.ChartEquivalence.KernelLift
import Q1Paper.PaperI.Bridges.ChartEquivalence.ComplexSoundness
import Q1Paper.PaperI.Bridges.ChartEquivalence.ComplexCompression
import Q1Paper.PaperI.Bridges.ChartEquivalence.ComplexCompleteness
import Q1Paper.PaperI.Certificate.Gram.GramIndexBridge
/-!
Q1Paper/PaperI/MainTheorems.lean

Paper I entry point: it imports exactly the modules that belong to Paper I
(feasibility, compression, finite certificate, fixed-order and FPT upper
bounds) and nothing from the companion papers (minimum order, hyperplane layer,
c2 layer).

The imported modules are the formalized material; the paper-level statements
and their status are recorded in `docs/PAPER_I_PROOF_MAP.md` and `docs/START_HERE.md`.  This
file is an index, not a proof: the theorems live in the modules imported below,
under the namespaces `Q1Paper`, `Q1Subspace` and `KappaObs`.
-/


/-!
## What is imported here

* compression / rank identity: `Basic`, `RankIdentity`, `G4RankIdentity`,
  `Compression`, `Q1Compression`;
* row spaces and subspaces: `Q1RankInclusion`, `Q1RowSpace`, `Q1Subspace`,
  `KappaObs`, `FreeRows`, `Q1Projection`, `Q1Pencil`, `Q1Step3`, `BoundLower`;
* monotonicity: `Monotone`, `MonotoneBlocks`;
* the certificate: `RankConsistency`, `G5GramRank`, `BezoutDeg`, `BezoutReal`,
  `SpectralCertificate`, `Window`;
* the zero-free-row algebra: `G3Adjugate`, `G3LeftInverse`, `G3Coeff`,
  `DegreeBounds`;
* the algorithms' algebraic interfaces: `FixedOrder`, `FPT`;
* the statement layer: `PaperI.Interface`;
* the matrix-level Claim 2: `PaperI.CompressionMatrix`
  (`rawAlgebraic_iff_compressed`, `rawSpectral_iff_compressed`,
  `rawAlgebraic_iff_rowSpace`, `DEC_iff_compressed`).

## What is *not* imported

`MinOrder`, `TightDim` (Paper II), `Strata`, `FullRank`, `HyperplaneAvoid`,
`HyperplaneDirection`, `HyperplanePrescribed`, `HyperplaneFibre` (Paper III).
-/
