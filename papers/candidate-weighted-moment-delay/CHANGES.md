# Changes to candidate-weighted-moment-delay (hardening pass, 6 December 2026)

Source: claude/papers/notes-revisions/candidate-weighted-moment-delay/candidate-weighted-moment-delay.md

1. "Proof of the reduction" rewritten in full: the identity tau(E^i F^j) = sum_l C(i,l+1) C(j,l) mu_{i+j-l} with its derivation, the leading coefficient k 2^(k-1) and the induction that gives the equivalence of hiding with mu_1 = ... = mu_N = 0. The original proof was a sketch ("Extraction at x^-1 therefore gives a linear combination..."); the statement was correct.
2. Examples: added the exact N = 3 profile W = X + w X^3, 5 w^2 + 18 w + 21 = 0, and the count of all six solutions of the cap-5 system.
3. Finite certificate: caps 3 to 7 also certified by an independent Macaulay-rank computation modulo 101 (matrix sizes listed); cap 8 rerun modulo 101 and modulo 71; the cap-m to cap-(m-1) reduction stated for general m with p = m^2-m-1, and the reason the table is not extended (cap 9 modulo 89 does not fit the resource limits; not run).
4. Batenkov-Binyamini: exact reference (arXiv:1504.02208, Theorem 1, eq. (5), p. 2), index conventions checked (moments with k >= 0, first nonzero mu_j has j <= m + 3(m-1)^2).
5. New section "Lean verification" (tau_E_F, hide_iff, and the N=1,2 examples) and rewritten Status.
No statement was found wrong or weakened.
Replay material: checks/ (moment_reduction.py, cap_macaulay.py, existence_profiles.py, log_term_check.py) and lean/MomentReduction.lean.

## Referee pass (6 December 2026)
- Status paragraph: states which parts a second agent rebuilt (reduction, small examples, N=3 profile count) and that the cap six to eight computations were not checked by a second agent. No mathematical change.

## Round 2 (6 December 2026, second hardening session)
6. Section "Lean verification": the lower bounds at caps three and four are Lean-checked (`MomentReduction.lean`: closed forms of mu_1..mu_3 for a general W of degree at most 2, rational cofactors with a_i^D = sum g_k mu_k, D = 2 and 4, then `cap3_poly`, `cap4_poly`, and via `hide_iff` `no_hiding_cap3`, `no_hiding_cap4`). Caps five to eight stay computer-assisted, not Lean-checked.
7. Status: says exactly that only the cap-three and cap-four cases of the necessity of degree N+2 are Lean-checked, and that this Lean work has not been refereed. Header "second session".
8. `revised/weighted-moment-delay/lean/` and `checks/` hold `MomentReduction.lean` (+ .out), the check scripts named in the text, `gen_caps_lean.py` and `checks/run_all.sh` (15 s).
No statement was weakened or found wrong.
