#!/bin/sh
# Replays every check; each prints PASS/FAIL lines and ends with RESULT: PASS or RESULT: FAIL.
cd "$(dirname "$0")"
for f in check_basics check_chebyshev check_degree2 check_degree3 check_stable; do
  python -X utf8 $f.py > $f.log 2>&1 || { echo "FAILED: $f"; exit 1; }
  tail -1 $f.log
done
echo "ALL CHECKS PASS"
