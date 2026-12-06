#!/bin/sh
# Replays every check of this unit, one script at a time (no parallelism). Lean files are NOT run here:
# use  lake env lean -j 1 -M 6000 lean/<File>.lean (Mathlib project, see the manuscript) for Cheb, Poisson, PoissonHom, StableF, Charts.
cd "$(dirname "$0")"
sh replay/run_all.sh || exit 1
for f in check_alpha_D check_indep_fibres check_general_danielewski check_parity_cartier; do
  timeout 900 python -X utf8 $f.py > $f.log 2>&1 || { echo "FAILED: $f"; exit 1; }
  tail -1 $f.log
done
# independent exact code written by the referee (parity formula, Proposition X charts, Theorem F from scratch)
for f in my_parity my_propX my_stable; do
  timeout 900 python -X utf8 referee_independent/$f.py > referee_independent/$f.log 2>&1 || { echo "FAILED: $f"; exit 1; }
  tail -1 referee_independent/$f.log
done
echo "ALL CHECKS PASS (python)"
