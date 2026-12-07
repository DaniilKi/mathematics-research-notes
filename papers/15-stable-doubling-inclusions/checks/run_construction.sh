#!/bin/bash
# Replays of the construction section (C.1-C.10), one script at a time. Needs python-flint and sympy.
# Default: everything except the two long transverse cases (about 15 min in all).
# Full:    bash run_construction.sh full   (adds p = 11, 13 with lambda = 1+2r^5+r^9: about 40 more min).
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
fail=0
run() { echo "=== $*"; python -X utf8 "$@" > run_construction.last.log 2>&1; rc=$?; tail -n 1 run_construction.last.log; [ $rc -eq 0 ] || { echo "FAILED (exit $rc): $*"; fail=1; }; }
run check_fibre.py
run check_transverse.py
run check_polynomial.py
run check_converse.py
run check_centre_modp.py fibre=7,11,13,17,19,23 transverse=
run check_centre_modp.py fibre= "transverse=7:1,7:1+r^5,7:1+2r^5+r^9"
run check_centre_modp.py fibre= "transverse=11:1,11:1+r^5,13:1,13:1+r^5"
run check_chart_classical.py
if [ "${1:-}" = "full" ]; then
  run check_centre_modp.py fibre= "transverse=11:1+2r^5+r^9"
  run check_centre_modp.py fibre= "transverse=13:1+2r^5+r^9"
fi
rm -f run_construction.last.log
if [ $fail -eq 0 ]; then echo "ALL PASS"; else echo "SOME FAILED"; exit 1; fi
