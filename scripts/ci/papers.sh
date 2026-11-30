#!/usr/bin/env bash
# The paper-side checks: the committed PDFs must be at least as new as their sources,
# and the Chinese reports must keep the English section/equation numbering.
#
# The LaTeX compilation itself stays in the `paper` CI job (one job per paper); locally,
# build with `cd paper && pdflatex <name>.tex` twice or `latexmk -pdf`.
set -euo pipefail
cd "$(dirname "$0")/../.."

PY=python3

$PY scripts/checks/docs/check_pdf_fresh.py
$PY scripts/checks/docs/check_zh_md.py
$PY scripts/checks/docs/check_evidence_table.py
$PY scripts/checks/docs/check_bilingual_numbering.py
$PY scripts/checks/docs/check_paper_independence.py
