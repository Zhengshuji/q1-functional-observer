#!/usr/bin/env bash
# The Lean half of the checks: build the three papers' entry points, audit their axioms,
# and confirm that every generated index still matches its sources.
#
# This is the file GitHub Actions calls; `scripts/check.sh` calls it too, so the local
# command and CI cannot drift apart.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"

TMP="${TMPDIR:-/tmp}"
PY=python3

# ---- the three per-paper entry points ----------------------------------------------
lake build Q1Paper.PaperI
lake build Q1Paper.PaperII
lake build Q1Paper.PaperV

# ---- Paper I -----------------------------------------------------------------------
lake build Q1Paper.PaperI.MainTheorems
lake build Q1Paper.PaperI.Algorithms.FixedOrder.ChartCount
lake env lean Q1Paper/PaperI/Algorithms/FixedOrder/RenegarFaithful.lean
lake build Q1Paper.PaperI.Read.All
lake env lean Q1Paper/PaperI/Audit.lean 2>&1 | tee "$TMP/paperI_audit.log"
$PY scripts/checks/lean/check_axiom_audit.py "$TMP/paperI_audit.log" Q1Paper/PaperI/Audit.lean

# ---- Paper II ----------------------------------------------------------------------
lake build Q1Paper.PaperII.MainTheorems
lake build Q1Paper.PaperII.Algorithms.OPT.BinarySearch Q1Paper.PaperII.Algorithms.OPT.Oracle Q1Paper.PaperII.Appendix.Main
lake env lean Q1Paper/PaperII/ClaimsCheck.lean
lake build Q1Paper.PaperII.Read.All
lake env lean Q1Paper/PaperII/Audit.lean 2>&1 | tee "$TMP/paperII_audit.log"
$PY scripts/checks/lean/check_axiom_audit.py "$TMP/paperII_audit.log" Q1Paper/PaperII/Audit.lean

# ---- Paper V -----------------------------------------------------------------------
lake build Q1Paper.PaperV.MainTheorems
lake build Q1Paper.PaperV.Research.All
lake build Q1Paper.PaperV.Models.PrescribedRows.FixedRow
lake build Q1Paper.PaperV.Models.PrescribedRows.FixedRowFibre
lake build Q1Paper.PaperV.Models.PrescribedRows.FixedRowFibreDim
lake build Q1Paper.PaperV.Models.PrescribedRows.FixedRowA0ker
lake env lean Q1Paper/PaperV/ClaimsCheck.lean
lake build Q1Paper.PaperV.Read.All
lake env lean Q1Paper/PaperV/Audit.lean 2>&1 | tee "$TMP/paperV_audit.log"
$PY scripts/checks/lean/check_axiom_audit.py "$TMP/paperV_audit.log" Q1Paper/PaperV/Audit.lean
$PY scripts/checks/lean/check_paperV_counts.py

# ---- generated indexes must match the sources ---------------------------------------
$PY scripts/generate/lean/generate_paperI_claims.py --check
$PY scripts/generate/lean/generate_paperI_modules.py --check
$PY scripts/generate/lean/generate_paperII_modules.py --check
$PY scripts/generate/lean/generate_paperII_claims.py --check
$PY scripts/generate/lean/generate_audit.py --check
$PY scripts/generate/docs/paper_lean_index.py --check
$PY scripts/generate/lean/generate_reading_entries.py --check
$PY scripts/checks/docs/check_consistency.py
$PY scripts/checks/lean/check_audit_coverage.py

# ---- architecture rules (the directory layout must mean something) ------------------
$PY scripts/checks/lean/check_import_graph.py
$PY scripts/checks/repository/check_file_policy.py
$PY scripts/checks/selftest_policies.py

# ---- Paper I claims index is machine-checked ----------------------------------------
lake env lean Q1Paper/PaperI/ClaimsCheck.lean
