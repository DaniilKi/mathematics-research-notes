#!/usr/bin/env bash
# Replays every finished exact check of the paper, one script at a time (no parallelism).
# Usage:  bash run_all.sh        (from any directory; needs python with sympy and python-flint)
# Each script prints its parameters and a final PASS / FAIL line and exits non-zero on failure.
# Total time: about one minute.  The unfinished Groebner runs for the residual family R
# (small_boundary_f2d6.py, small_boundary_f2d6_eval.py) are NOT part of this driver.
set -u
cd "$(dirname "$0")"
fail=0
run() {
  echo "=== $* ==="
  python -X utf8 $* > run_all.last.log 2>&1
  rc=$?
  tail -n 14 run_all.last.log
  [ "$rc" -eq 0 ] || { echo "FAILED: $*"; fail=1; }
}
run check_chain_identities.py
run check_thmBC_numeric.py
run check_exceptional_general_root.py
run small_boundary.py f0d2
run small_boundary.py f1d4
run small_boundary_f1d4_alt.py
run check_airy_independent.py
# scripts of the first version of the paper (unchanged copies)
run check_boundary_identities.py
run check_410_enumeration.py
run check_airy_pcurvature.py
rm -f run_all.last.log
if [ "$fail" -eq 0 ]; then echo "ALL PASS"; else echo "SOME FAILED"; exit 1; fi
