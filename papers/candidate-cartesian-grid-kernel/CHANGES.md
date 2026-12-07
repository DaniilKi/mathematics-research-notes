# Changes to candidate-cartesian-grid-kernel (hardening pass, 6 December 2026)

Source: claude/papers/notes-revisions/candidate-cartesian-grid-kernel/candidate-cartesian-grid-kernel.md

1. Abstract: addendum sentence now says Theorem 4 is extended to arbitrary positive nodes (same set on both axes) and that two ingredients are Lean-checked. Reason: new Theorem 4'.
2. Section 5 (Theorem 3, real nodes) and Section 6 (roots of unity): pointers to the new Lean section. Reason: `GridPivot.lean` and `GridRoots.lean` compile.
3. Section 7: the sources behind the Crainic-Crainic comparison are now stated as opened (Sec. 2, 2.6, Thm 3.11, few-derivatives Cor. 1 and Sec. 5.1, Crainic 2004 Thm 1.1); web search repeated.
4. Section 8: new Theorem 4' (arbitrary positive nodes, same set on both axes, rows a_i^2 a_j) with proof; remark that positivity is needed (nodes {-1,1} give D=1) and that different node sets on the two axes give D=2s (observed, s<=4, not proved).
5. Proposition 5: range raised from s<=400 to s<=1400 with an independent rank certificate (whole coefficient matrix, p = 10^9+7); earlier-certificate statement to 1500 kept; all-s statement still open.
6. New Section 9 "Lean verification" (declarations, model, what is not modelled); Status moved to Section 10 and rewritten: it states what is Lean-checked, the new checks, and who rebuilt what.
No statement of the original was found wrong. Nothing was weakened.
Replay material: checks/ (grid_kernel_dims.py, grid_roots_modp.py, axis_general_nodes.py, ratio_two_rank.py, chunks.sh) and lean/GridPivot.lean, lean/GridRoots.lean.

## Referee pass (6 December 2026)
7. Sec. 6, Sec. 9: the degree n+2 of the witness is now Lean-checked both ways (`witness_totalDegree_ge` added, `GridRoots.lean` recompiled); earlier text claimed more than the Lean file proved.
8. Theorem 4' proof, (iii): deleted the parenthetical exchanging l and m in the swapped chart (wrong table); added that the construction is chart-independent.
9. Remark after Theorem 4': positivity is sufficient, not necessary; the condition that cannot be dropped is C(w) != 0 (exact s = 2 data for nodes {-1,1}, {1,-2}, {-1,-2}).
10. Proposition 5 and Sec. 10: the project's earlier certificate to s = 1500 has its recorded checksums reproduced only to s = 300 in this revision; `checks/ratio_two_rank.py` named.
11. Sec. 10: Theorem 4' is the hardening agent's own extension, rebuilt by a second agent in the referee pass.
12. `revised/cartesian-grid-kernel/checks/` and `lean/` now contain the scripts and Lean files the text links to.

## Round 2 (6 December 2026, second hardening session)
13. Abstract, Sec. 9, Sec. 10: new Lean file `GridSmall.lean` (2x2 and 3x3 instances of Theorem 1 on the integer grids {0,1}^2 and {0,1,2}^2: additive below T, dimension s-1 at T = 2s, explicit non-additive witnesses); "Two files" became "Three files"; "Two ingredients" became "Three ingredients". Reason: the item "a concrete small instance of Theorems 1 and 2 in Lean" of the owed list. Not modelled and stated: general s, other node sets, three axes, Theorem 2.
14. Sec. 7: Schauz is now cited at the theorem (Theorem 3.3(i) and Corollary 3.4, p. 16 of arXiv:1212.5694v1) after opening it; the sentence says our Lagrange identity is its one-variable case. Reason: source check.
15. Remark after Theorem 4': the script behind the boundary cases is named (`checks/axis_s2_boundary.py`, new, PASS). Reason: the remark was backed only by a rerun of the referee's code.
16. Header/status: "second session"; the Lean instances and the Schauz comparison are marked as not yet refereed.
17. `revised/cartesian-grid-kernel/lean/` and `checks/` now contain every Lean file and script the text names (with their .out files and a quick `checks/run_all.sh`, 5 s). Unchanged: Lorentz's monograph is still not opened beyond its front matter (paywalled).

## Round-2 referee correction (6 December 2026)
18. Sec. 9, GridSmall bullet: after "dimension exactly 1 = C(2,2)(s-1)" and after "dimension is exactly 2" the sentence that the passage from the Lean declarations (g22_dim_le, wit22_ker, and the 3x3 analogues) to dim(K_T/U_T), namely that kernel elements with all mixed coefficients zero are additive, is a one-line hand argument and not a Lean declaration. Reason: the Lean declarations bound and exhibit mixed coefficients; the identification of K_T/U_T with the image of the mixed-coefficient map is not formalised. The referee's exact nullspace data (kernel dimension, rank of mixed image) = (7,1) for s = 2, d = 4 and (10,2) for s = 3, d = 6, and 0 for d = 2s-1; rank 3 = s-1 for s = 4, d = 8, agree with the theorem. PDF rebuilt; page 9 inspected.
No statement was weakened or found wrong.

## Finish pass (7 December 2026)
11. Proposition 5, its replay paragraph and Sec. 10: the project's earlier ratio-two certificate was rerun in full to s = 1500 on 6 December 2026 (2 minutes); its final cumulative SHA-256 equals the value recorded on 5 December. The sentences "reproduced only up to s = 300" now say so, with the remark that this is the same program rerun (modular selected minors), not an independent implementation. No statement changed.
