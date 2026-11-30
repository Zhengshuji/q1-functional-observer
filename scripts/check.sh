#!/usr/bin/env bash
# Build the Paper I Lean project and audit its axioms -- the local equivalent of the `lean` CI job.
#
# Kept in step with .github/workflows/build.yml.  If a step is added there, add it here too.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# 1. the mathematics compiles
lake build Q1Paper.PaperI.S00_Interface.MainTheorems
lake build Q1Paper.PaperI.S06_Algorithms.ChartCount
lake env lean Q1Paper/PaperI/S06_Algorithms/RenegarFaithful.lean > "${TMPDIR:-/tmp}/paperI_renegar_faithful.log"
lake env lean PaperI.lean
lake build Q1Paper.PaperI.Read.All

# 2. the axiom audit
lake env lean Q1Paper/PaperI/S00_Interface/Audit.lean > "${TMPDIR:-/tmp}/paperI_audit.log"
python3 scripts/check_paperI_axioms.py "${TMPDIR:-/tmp}/paperI_audit.log" Q1Paper/PaperI/S00_Interface/Audit.lean

# 2b. Paper II
lake build Q1Paper.PaperII.MainTheorems
lake build Q1Paper.PaperII.Complexity Q1Paper.PaperII.Appendix
lake env lean Q1Paper/PaperII/ClaimsCheck.lean
lake build Q1Paper.PaperII.Read.All
lake env lean Q1Paper/PaperII/Audit.lean > "${TMPDIR:-/tmp}/paperII_audit.log"
python3 scripts/check_paperI_axioms.py "${TMPDIR:-/tmp}/paperII_audit.log" Q1Paper/PaperII/Audit.lean

# 2c. Paper V
lake build Q1Paper.PaperV.MainTheorems
lake build Q1Paper.PaperV.ParamField Q1Paper.PaperV.AlgebraicDependence Q1Paper.PaperV.ChartParam Q1Paper.PaperV.Dependence Q1Paper.PaperV.ChartIndex Q1Paper.PaperV.ChartRational Q1Paper.PaperV.ChartMap Q1Paper.PaperV.ChartEmbed Q1Paper.PaperV.ChartPoint Q1Paper.PaperV.ChartScale Q1Paper.PaperV.ChartCover Q1Paper.PaperV.ChartElimination Q1Paper.PaperV.AwayEval Q1Paper.PaperV.PivotUnit Q1Paper.PaperV.AwayChart
lake env lean Q1Paper/PaperV/ClaimsCheck.lean
lake build Q1Paper.PaperV.Read.All
lake env lean Q1Paper/PaperV/Audit.lean > "${TMPDIR:-/tmp}/paperV_audit.log"
python3 scripts/check_paperI_axioms.py "${TMPDIR:-/tmp}/paperV_audit.log" Q1Paper/PaperV/Audit.lean
python3 scripts/check_paperV_counts.py
lake env lean Q1Paper/PaperV/ThinCounterexample.lean > "${TMPDIR:-/tmp}/paperV_thin.log"
lake env lean Q1Paper/PaperV/DiagonalComponents.lean > "${TMPDIR:-/tmp}/paperV_diag.log"
lake env lean Q1Paper/PaperV/RhoCounterexample.lean > "${TMPDIR:-/tmp}/paperV_rho.log"
lake env lean Q1Paper/PaperV/QuotientRank.lean > "${TMPDIR:-/tmp}/paperV_quotient.log"
lake env lean Q1Paper/PaperV/MvDetDegree.lean > "${TMPDIR:-/tmp}/paperV_mvdet.log"
lake env lean Q1Paper/PaperV/IncidenceFiberDim.lean > "${TMPDIR:-/tmp}/paperV_ifd.log"
lake env lean Q1Paper/PaperV/AlgebraicDependence.lean > "${TMPDIR:-/tmp}/paperV_algdep.log"
lake env lean Q1Paper/PaperV/ParamField.lean > "${TMPDIR:-/tmp}/paperV_paramfield.log"
lake env lean Q1Paper/PaperV/ChartParam.lean > "${TMPDIR:-/tmp}/paperV_chartparam.log"
lake env lean Q1Paper/PaperV/ImageCoordRing.lean > "${TMPDIR:-/tmp}/paperV_icr.log"
lake env lean Q1Paper/PaperV/Dependence.lean > "${TMPDIR:-/tmp}/paperV_dependence.log"
lake env lean Q1Paper/PaperV/ChartIndex.lean > "${TMPDIR:-/tmp}/paperV_chartindex.log"
lake env lean Q1Paper/PaperV/ChartRational.lean > "${TMPDIR:-/tmp}/paperV_chartrational.log"
lake env lean Q1Paper/PaperV/ChartMap.lean > "${TMPDIR:-/tmp}/paperV_chartmap.log"
lake env lean Q1Paper/PaperV/ChartEmbed.lean > "${TMPDIR:-/tmp}/paperV_chartembed.log"
lake env lean Q1Paper/PaperV/ChartPoint.lean > "${TMPDIR:-/tmp}/paperV_chartpoint.log"
lake env lean Q1Paper/PaperV/EliminationProduct.lean > "${TMPDIR:-/tmp}/paperV_elimprod.log"
lake env lean Q1Paper/PaperV/ChartScale.lean > "${TMPDIR:-/tmp}/paperV_chartscale.log"
lake env lean Q1Paper/PaperV/ChartCover.lean > "${TMPDIR:-/tmp}/paperV_chartcover.log"
lake env lean Q1Paper/PaperV/ChartFlatten.lean > "${TMPDIR:-/tmp}/paperV_chartflatten.log"
lake env lean Q1Paper/PaperV/ChartElimination.lean > "${TMPDIR:-/tmp}/paperV_chartelim.log"
lake env lean Q1Paper/PaperV/Specialization.lean > "${TMPDIR:-/tmp}/paperV_spec.log"
lake env lean Q1Paper/PaperV/AwayEval.lean > "${TMPDIR:-/tmp}/paperV_away.log"
lake env lean Q1Paper/PaperV/AwayChart.lean > "${TMPDIR:-/tmp}/paperV_awaychart.log"
lake env lean Q1Paper/PaperV/PivotUnit.lean > "${TMPDIR:-/tmp}/paperV_pivotunit.log"
lake env lean Q1Paper/PaperV/FixedRow.lean > "${TMPDIR:-/tmp}/paperV_fixedrow.log"

# 3. the generated indexes must match the sources
python3 scripts/generate_paperI_claims.py --check
python3 scripts/generate_paperI_modules.py --check
python3 scripts/generate_paperII_modules.py --check
python3 scripts/generate_paperII_claims.py --check
python3 scripts/generate_audit.py --check
python3 scripts/paper_lean_index.py --check
python3 scripts/generate_reading_entries.py --check
python3 scripts/check_consistency.py
python3 scripts/check_pdf_fresh.py
python3 scripts/check_audit_coverage.py

echo "all checks passed"
