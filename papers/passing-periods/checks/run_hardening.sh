#!/bin/bash
# New checks of the hardening pass. Run ONE AT A TIME; total about 25 minutes, each under 2 GB.
# Lean files in ../lean are compiled separately (gate script or plain `lake env lean`); recorded outputs are ../lean/*.out.
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd "$(dirname "$0")"
set -e
python -X utf8 check_H_geometry.py | tail -1
python -X utf8 check_ansatz_bounds.py | tail -1   # reads orig/logs/verify_periods*.log (recorded outputs of orig/run_all.sh)
python -X utf8 check_rotation_trace.py | tail -1
python -X utf8 check_lean_tables.py | tail -1
python -X utf8 test_triangularity.py | tail -1      # ~2.5 min
python -X utf8 verify_points.py orig/pstar.json 17 110 | tail -1    # ~5 min, prime 67108859
python -X utf8 verify_points.py orig/pstar2.json 22 135 | tail -1   # ~5 min
python -X utf8 verify_points.py orig/pstar.json 17 110 67108763 | tail -1    # second prime
python -X utf8 verify_points.py orig/pstar2.json 22 135 67108763 | tail -1
echo "ALL PASS"
