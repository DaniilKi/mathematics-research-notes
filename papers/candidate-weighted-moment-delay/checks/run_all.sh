#!/bin/bash
# Quick replay (about 15 s). Cap 7: python -X utf8 cap_macaulay.py 7 101 (9626 x 4845 matrix, a few minutes, run alone).
cd "$(dirname "$0")"; set -e; PY="python -X utf8"
$PY moment_reduction.py | tail -1
$PY log_term_check.py | tail -1
$PY existence_profiles.py | tail -1
for m in 3 4 5 6; do $PY cap_macaulay.py $m 101 | tail -1; done
$PY gen_caps_lean.py | tail -1
echo "ALL PASS"
