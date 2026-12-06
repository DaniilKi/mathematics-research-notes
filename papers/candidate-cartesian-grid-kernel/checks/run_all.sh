#!/bin/bash
# Quick replay (about 30 s). Heavy: ratio_two_rank.py over [61,1400] (chunks.sh), run alone.
cd "$(dirname "$0")"; set -e; PY="python -X utf8"
$PY grid_kernel_dims.py | tail -1
$PY grid_roots_modp.py | tail -1
$PY axis_general_nodes.py 4 | tail -1
$PY axis_s2_boundary.py | tail -1
$PY grid_small_instances.py | tail -1
$PY gen_gridsmall_lean.py | tail -1
$PY ratio_two_rank.py 2 60 | tail -1
echo "ALL PASS"
