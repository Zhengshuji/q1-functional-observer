#!/usr/bin/env bash
# The exact-verification half: the same modules the `verify` CI job runs, as a package,
# from the repository root (no PYTHONPATH, no working-directory special case).
set -euo pipefail
cd "$(dirname "$0")/../.."

PY=python3

$PY -m verification.tests.paper_i.cauchy_binet
$PY -m verification.tests.paper_i.r0_linear_system
$PY -m verification.tests.paper_i.encoding_rowspace
$PY -m verification.tests.paper_v.fibre_examples
$PY -m verification.tests.paper_v.nonclosedness
$PY -m verification.tests.paper_ii.published_example
$PY -m verification.tests.paper_i.test_decide
$PY -m verification.tests.paper_i.test_fpt
