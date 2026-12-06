# Changes to candidate-green-differential (hardening pass, 6 December 2026)

Source: claude/papers/notes-revisions/candidate-green-differential/candidate-green-differential.md

1. Header: revision date.
2. Batchenko-Gesztesy: full reference (J. Anal. Math. 95 (2005), arXiv:math/0312200) and the dictionary between their notation and ours, after opening the source (p. 2 eq. (1.4), p. 6 eqs. (2.14)-(2.15)).
3. Classification: added an elementary argument for the non-exactness of dx/y for squarefree a of degree >= 2 (odd part of a primitive is t = yR, equation 2a(N'M-NM')+a'NM = 2M^2), Lean-checked, and the full set of rational solutions in degrees 0 and 1 (R = x/c + k; R = 2/a').
4. Controls: the potential of the Darboux example is made explicit (V = z + 2/x^2) and the flat matrix B is displayed; second independent checker mentioned.
5. New section "Lean verification" (four files: GreenDifferential, GreenGauge (new), GreenMate, GreenNoSol) with models and what is not modelled.
6. Status rewritten: what is Lean-checked, what remains a hand proof (rebuilt step by step by a second agent, no gap), Goodearl 1983 identified exactly (Rocky Mountain J. Math. 13, 573-618) and recorded as not opened.
No statement of the original was found wrong; the sign of V in the Darboux control was implicit in the original (a first run of my checker with the wrong sign failed, my own typo).
Replay material: checks/green_controls.py, lean/Green*.lean.

## Referee pass (6 December 2026)
- Status paragraph: "the identities behind the explicit mate" (Lean) with the Ore field and the descent to K(x) stated as hand arguments; the "rebuilt by a second agent" sentence now says what the referee rebuilt (denominator lemma, pole-order argument, right-evaluation step) and what no second agent has rebuilt in full (jets to compatible matrix, normalised trace).

## Round 2 (6 December 2026, second hardening session)
7. Status: Goodearl 1983 was opened (obtained copy). The sentence now says exactly what it contains and what it does not: Corollary 5.2 and Proposition 5.3 (p. 609: the Ore quotient division ring), Proposition 5.7 (pp. 611-612: the centraliser of an operator a in the quotient ring consists of the fractions u v^-1 with u in the centraliser of a in the operator ring and v in F[a]; its proof uses Corollary 1.10, p. 585). That is the centraliser equation [Q,a] = 0; the denominator lemma of this note concerns [Q,P] = 1, which Goodearl does not state; our proof is a different finiteness argument. We call it a variant of Goodearl's mechanism, not a new method. Reason: the earlier text said "could not open" and cited the paper for its subject only.
8. Section "Why arbitrary Ore denominators are covered": one added sentence giving the operator-level form of the passage from a mate to the compatible matrix B (right division by P - z, remainders), which needs no solution y. Reason: this is the form in which the step was rebuilt in round 2; no mathematical change.
9. Status: the passage between mates and compatible matrices and the normalised-trace step were rebuilt again in the second session (hand, recorded in NOTES.md, item R2 2c) with no gap; this rebuild has not been refereed. Previously these two steps were stated as not rebuilt by a second agent.
10. Header "second session"; `revised/green-differential/lean/` and `checks/` hold the four Lean files and `green_controls.py` with outputs.

## Round-2 referee corrections (6 December 2026)
11. Status, Goodearl sentence: the symbols a, z, F, R, u, v (used there with Goodearl's meanings, clashing with the note's own spectral parameter z and F = K(z)(x), and with an undefined a, R) replaced by Goodearl's statement in its own notation: R a differential field with constants C_R, S = R[d;delta], script Q its Ore quotient division ring, nonzero alpha in S, centraliser of alpha in script Q = {u v^-1 : u in C_S(alpha), 0 != v in C_R[alpha]}, using dim_{C_R}(J/zeta S) <= (ord zeta)^2 for J = {s in S : s zeta in zeta S} (Cor. 1.10, p. 585). Script Q instead of the referee's Q so as not to clash with the note's own operator Q in [Q,P] = 1; the following sentence now reads [Y,alpha] = 0 for Y in script Q. Checked against `goodearl1983-rmjm-13.txt` (Prop. 5.7, pp. 611-612; Cor. 1.10; Cor. 5.2 and Prop. 5.3, p. 609).
12. Status: "in the Weyl division ring setting" replaced by "for R = K(x), delta = d/dx, which is Goodearl's setting" (the setting is the same; what differs is the equation). "which Goodearl does not treat" replaced by "which we did not find stated there (his results concern centralisers)" (only his Weyl/normaliser/commutator terms were searched, not all 46 pages).
13. Status: the sentence that the second rebuild "has not been refereed" is replaced by what the round-2 referee did: rebuilt the mates/compatible-matrices passage (operator level), the z-independent gauge and the normalised trace from the file text alone with no gap, and confirmed in exact arithmetic that the Darboux matrix B is compatible, [T,P] = P for T = 1/4 - (x/2)D, and compatibility for a = x from T = -xD (`claude/reviews/hardening-grid-green-moment/round2/green_boundary.py`, all True; I reran it, all True).
PDF rebuilt; page 5 inspected.
No statement was weakened or found wrong.
