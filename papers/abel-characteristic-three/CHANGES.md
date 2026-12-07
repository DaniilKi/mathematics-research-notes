# Changes in the revised manuscript (abel-characteristic-three)

Revised 6 December 2026. `SOURCE.md` is the full revised manuscript (the public repository calls this file
`manuscript.md`); `abel-characteristic-three.pdf` is built from it with `claude/papers/build_pdf.py`.
New files: `lean/` (two Lean files and their compiler outputs, local paths removed), `checks/` (new scripts, the
driver `run_all.sh` and its log). The `.cocoa5` inputs and the scripts of the first version stay as they are in
the public copy; three of its Python scripts are repeated here unchanged because the driver runs them.

## Statements

| Change | Reason |
|---|---|
| Title: "the degree bound d <= 2f+1" became "the degree bounds d <= 2f+2 and (conditionally) d <= 2f+1". | The bound d <= 2f+1 is not proved unconditionally. The orchestrator may prefer to keep the old title; nothing else depends on it. |
| Theorem A is now a theorem with a complete proof in the paper: for separable ratio, d <= 2f+2, and d = 2f+2 only for (f,d) = (2,6) inside the residual family R. The old Theorem A (d <= 2f+1 for all marked solutions) is now Theorem A', conditional on Statement Q and Fact IV. | The first version proved Theorem A only from four quoted facts. Two of them are now proved here, the third is reduced to Statement Q, the fourth remains. |
| New Sections 3 and 4 (Lemmas 3.1, 3.2, Proposition 3.3, Lemmas 4.1-4.3, Theorems 4.4, 4.6, Definition 4.5). | They prove the old Fact II (d <= 2f+2) and the old Fact III (boundary normal form), the latter now for f >= 3 instead of f >= 4. |
| Theorem B is stated for every f >= 1 in the ordinary normal form (Definition 4.5), with the conclusion f+v-1 <= k <= 2+sigma-4v. | Same proof; the wider statement is needed for (f,d) = (2,6). |
| New Lemma 5.1 (exceptional case: b is odd). | The first version used it inside the proof of Theorem A without stating it. |
| New Section 7 (Propositions 7.1-7.3, the residual family R, Statement Q, Remark 7.4). | Replaces the old Fact I ("every marked solution has f >= 3"), of which Theorem A only needs the three profiles (0,2), (1,4), (2,6). |
| Fact IV: the clause "f >= 6" is dropped. **WITHDRAWN on 6 December 2026 (second referee, F4): the clause is restored in the statement of Fact IV; see "Second referee" below.** | Not used. (Superseded: the source proof of the strip bound is written under f >= 6.) |
| New Theorem D' (support of the characteristic polynomial for every r, n, including p dividing r+n). | Cheap extension: the proof of Theorem D gives it with the prime-to-p part of r+n. |
| f = 3: "d <= 7" is now Remark 4.7, a consequence of Theorems 4.4 and 4.6. | It was part of the quoted Fact I. |

## Corrections

| Change | Reason |
|---|---|
| Theorem C, exceptional case: the root of G_1 is a general rho; no dilation. | The first version dilated to put the root at 1, which destroys the normalisation used in the same proof. The eliminant is now -rho delta^2 (beta - rho)^2. |
| Theorem C, exceptional case: the sentence "K is coprime to L (Theorem B, Step 4 applies verbatim)" is deleted. | Step 4 uses t != 0, which fails in the exceptional case; the sentence is not needed. |
| Proof of Theorem A: f = 5 exceptional case is cited to Lemma 5.1, not to Theorem B. | Theorem B as stated does not cover it. |
| Definition 1.1: paragraph "The case H = 0". | H = 0 was not excluded; it is impossible (two lines). |
| Section 2: Lemma 2.2 needs an algebraically closed field (it extracts roots); said so. Remark that no further dilation is used. | The first version said "perfect". |
| Notation: k = deg K (was h); Xi, Q, g_1, g_2 in Theorem B; Omega_0 in Lemma 2.3; sigma_0 for the slack; G_1, H_1, Sigma in Theorem C. | The first version used h, S, H, G, W, C, p, q with two meanings each. |
| Reference [3]: authors are J. A. Guccione, J. J. Guccione and C. Valqui (J. Algebra 471 (2017)); cited Corollary 6.6. | The first version attributed arXiv:1401.1784 to another author. |
| Introduction: gcd >= 16 holds for every counterexample (Heitmann, Theorem 2.23), not only for one "of minimal degree". Reference [6] added, with the corrigendum. | Checked in the original. |
| Reference [1]: journal data and theorem number (Theorem 2). | Checked in the original. |
| Theorem D, Step 1: Katz's Proposition 5.2 gives the commutation; the statement about coefficients in k[a^p] is attributed as classical, with [7, Section 3]. | Katz 1970 does not state it in that form. |
| Section 10: prior work paragraph with [7]-[12]; Katz 1987 names the family (Airy operators of bidegree (n,m)). | Prior-art search. |

## Status, checks, Lean

| Change | Reason |
|---|---|
| New Section 11: table of 32 Lean declarations with the paper statement each one checks, the trust boundary, and a table of the exact computations. | Lean and computation status in one place. |
| "Status and scope" rewritten: what is proved, what is conditional (Statement Q, Fact IV), history of the argument, Lean, review (first agent, second agent, referee), corrections, sources opened and not opened. | Honest status. |
| "What the computer adds" (Section 10): second independent script, 200 cases, p in {2,3,5,7,11}. | Independent implementation. |
| Section 9 (characteristic zero): two sentences of commentary removed; the four status items are unchanged. | Not re-examined. |
| Remarks 3.1, 3.2 of the first version are Remarks 8.1, 8.2. | Renumbering. |

## Not changed

The statements and proofs of Lemmas 2.1-2.3, Theorem B (Steps 1-4), Theorem C (ordinary case) and Theorem D are
those of the first version up to notation. The description of the first version's CoCoA checks is kept, with the
sentence that they were not rerun.

## Second referee, 6 December 2026

A second fresh AI referee read Lemma 5.1, Theorem B, the exceptional case of Theorem C, Theorem D', Lemma 2.2 and the
status logic from the text alone, with its own exact checks, and found no mathematical error. Its corrections F1-F9
are applied to `SOURCE.md` as follows. No outside specialist has reviewed the paper.

| No. | Change applied | Where |
|---|---|---|
| F1 | Title now reads "... the degree bound d <= 2f+2 for separable ratios, the conditional bound d <= 2f+1, and the p-curvature of generalised Airy equations". | Title |
| F2 | Abstract: Theorem D' is stated as a necessary condition on the support only ("confines the monomials of that polynomial to an explicit finite set (which is in general not exhausted)"). | Abstract |
| F3 | Abstract: the link to the Valqui-Guccione-Guccione equation is said to arise in the project files and not to be re-derived here. | Abstract |
| F4 | Fact IV: the clause f >= 6 is restored in the statement and explained as part of the quotation (not used in the deduction of Theorem A'); "Status and scope" and Remark 8.1 reworded accordingly. The earlier row "Fact IV: the clause f >= 6 is dropped" above is marked withdrawn. | Section 8, Status and scope |
| F5 | Lean claim narrowed: 32 explicit identities and integer computations listed in Section 11, with the identities not covered named; the theorems are not formalised. | Abstract, Status and scope |
| F6 | Lemma 2.2, proof: lambda is chosen first, then beta = (lambda^b lc B)^(-1). | Section 2 |
| F7 | Opening parenthesis of Section 2 reworded: Lemma 2.1 needs a perfect field of characteristic three, Lemma 2.3 holds over such a field for solutions with A and B monic, Lemma 2.2 needs an algebraically closed field. | Section 2 |
| F8 | "extended from f >= 4 to f >= 3" replaced by "stated for f >= 3 (the new case f = 3 is excluded outright, because 3 | f is impossible on the boundary)". The earlier row "Fact III ... now for f >= 3 instead of f >= 4" above should be read the same way: the case f = 3 has no content. | Status and scope (History) |
| F9 | New Remark 8.3 (the Wronskian condition (M4) is essential): a quintuple over F_3 satisfying (M0)-(M3) with (f,d) = (0,5) that violates (M4). Found by a referee agent by exhaustive search over F_3 and checked by hand by that agent only. | Section 8 |
| - | "Status and scope", Review: one sentence added on this second referee pass. | Status and scope |

Not rechecked by this referee: Statement Q and Fact IV themselves, Sections 3, 4 and 7, the SymPy Groebner runs of
Propositions 7.1 and 7.2, the CoCoA certificates, Lean compilation, the bibliography.

## Provenance update, 7 December 2026 (`claude/reviews/sweep2-abel-char3/REPORT.md`, F5 and R-b; register draft B, R2-55)

| No. | Change applied | Where |
|---|---|---|
| F5 | Remark 8.3, provenance: "checked by hand by that agent only" now reads "checked by hand by that agent; on 7 December 2026 a second agent checked it again, by hand and with its own exact computation over F_3." The mathematics of the remark is unchanged. | Section 8 |
