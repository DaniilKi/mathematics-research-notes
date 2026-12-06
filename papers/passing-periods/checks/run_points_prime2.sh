#!/bin/bash
# Second-prime replay of the many-point check (round 2). One script at a time, single thread.
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd "$(dirname "$0")"; mkdir -p logs
python -X utf8 verify_points.py orig/pstar.json 17 110 67108763 > logs/verify_points_pstar_p2.log 2>&1
python -X utf8 verify_points.py orig/pstar2.json 22 135 67108763 > logs/verify_points_pstar2_p2.log 2>&1
