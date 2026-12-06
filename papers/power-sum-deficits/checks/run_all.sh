#!/bin/bash
# Replay of all checks of the hardening pass (one script at a time; total about 25 minutes, the long ones are marked).
# Run from this folder:  bash run_all.sh   Each script ends with PASS or FAIL and exits non-zero on failure.
# Lean files are replayed separately through the resource gate, see the .out files in ../lean/.
set -u
log=$(mktemp)
cd "$(dirname "$0")"
for f in arithmetic_and_profiles.py fibre_exact.py residues_second_method.py hand_proof_steps.py m2_direct.py \
         n3_m3_profiles.py n3_odd_m_fibre.py n3_pm0_exact.py n3_m4_double_point.py "n3_general_m.py 3" "n3_general_m.py 4" "n3_general_m.py 5" \
         "n3_general_m.py 6" ref2_m4_newton.py "ref2_groebner_count.py 6" local_length_eigen.py; do   # n3_general_m.py 6: about 2 min; local_length_eigen.py: about 9 min
  echo "=== $f"
  python -X utf8 $f > "$log" 2>&1; rc=$?; tail -3 "$log"; [ $rc -eq 0 ] || { echo "FAILED: $f"; rm -f "$log"; exit 1; }
done
rm -f "$log"
echo "run_all done"
