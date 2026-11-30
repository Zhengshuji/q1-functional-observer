#!/usr/bin/env bash
# Run every published check: the same three scripts GitHub Actions runs, in the same order.
#
#   bash scripts/check.sh
#
# Requires: elan/lake with Mathlib available, python3 with the packages in
# verification/requirements.txt, and the LaTeX PDFs already built (this script checks that
# they are at least as new as their sources; it does not compile them).
set -euo pipefail
cd "$(dirname "$0")/.."

bash scripts/ci/lean.sh
bash scripts/ci/verification.sh
bash scripts/ci/papers.sh

echo "all checks passed"
