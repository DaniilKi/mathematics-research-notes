#!/usr/bin/env bash
# Runs the checks one at a time (no parallelism). Total about 1 to 1.5 minutes (67 s and 90 s measured); the heavy classification windows are listed at the end (not run by default).
set -e
cd "$(dirname "$0")"
for f in check_pair.py check_generic.py dcoef.py; do echo "== $f"; python "$f" | tail -1; done
for f in check_operator_rep.py check_injectivity.py check_no_limit.py check_lemma1_lemma2_window.py; do echo "== $f"; python "$f" | tail -1; done
echo "== check_classify.py 2 2 2"; python check_classify.py 2 2 2 | tail -1
echo "== check_classify.py -1/3 2 2"; python check_classify.py -1/3 2 2 | tail -1
echo "== q_minus_one.py (q=-1: strictly larger family)"; python q_minus_one.py | tail -1
echo "== check_order3_nonexhaustive.py (q = cube root of unity: strictly larger family)"; python check_order3_nonexhaustive.py | tail -1
echo "== check_minus_one_nonexhaustive.py (q = -1: explicit infinite family P_k)"; python check_minus_one_nonexhaustive.py | tail -1
echo "== check_lemma2_sharp_window.py 2 6 7 8 9 (lowest level = -floor(J/3), evidence)"; python check_lemma2_sharp_window.py 2 6 7 8 9 | tail -1
for qq in 2 -1/3; do echo "== check_degenerate_component.py $qq 2"; python check_degenerate_component.py $qq 2 | tail -1; done
# note: check_degenerate_component.py -1 2 stops with an AssertionError by design (q=-1 has the extra component)
echo "ALL DEFAULT CHECKS DONE"
# heavy (run singly): python check_lemma2_sharp_window.py 2 10 11 12 13 14 (4.5 min) ; python check_lemma2_sharp_window.py -3/7 8 9 10 11 12 (1.5 min)
# heavy (4-5 minutes each, run singly): python check_classify.py 3 3 3 ; python check_classify.py -1/3 3 3 ; python check_classify.py 2 3 3
