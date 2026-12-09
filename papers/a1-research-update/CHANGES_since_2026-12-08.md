# Changes since the update of 8 December 2026

This list covers *The Dixmier conjecture for the first Weyl algebra: a research update (9 December 2026)*, which replaces the version dated 8 December 2026. Statuses are as stated in the note. All refereeing is by independent AI agents; no human has checked these proofs. No candidate counterexample has appeared.

## Correction

The 8 December version said, in Part V, that the smallest tree shapes surviving every condition were at orders (48,64) and (56,196). Unpublished drafts of the update also named r = 10, a = 30 as the smallest open case. Both statements were wrong.

- (48,64) has maximal degree 64 < 101, so the degree bound (Proposition 7) excludes it.
- The tree at (56,196) is one of the ten rows excluded by the frozen-block argument (register entry 349).
- (r, a) = (10, 30) is the shape of the row (50,75), which the degree bound already excludes.

The correct statement: for an operator in C-form, deg P = a + 2r. By Theorem 6, every case with deg P ≤ 41 is excluded, so orders up to 41 are excluded. The first open C-form shape is (r, a) = (12, 18), on the degrees (42,147). At r = 10 the first open shape is (10, 40). In the language of frozen classes, the smallest surviving tree is at orders (42,147).

## New results (9 December 2026)

1. **Theorem 12.** A second reduction: the Dixmier conjecture for A₁ is equivalent to Conjecture C, which says that no operator in C-form has a partner. Refereed twice.
2. **Theorem 13.** Conjecture C holds for D-order r ≤ 9, for r prime and for gcd(a, r) = 1. The prime case is due to Han–Pan–Chen (arXiv:2407.11291, Thm 3.9) and the coprime case is known (their Lemma 3.8); our proofs of them are independent. Refereed twice for r ≤ 9 and for r prime. The clause gcd(a, r) = 1 rests on one referee, through Theorem 14.
3. **Lemma I, the edge equation and Theorem 14 (the corner squeeze).** gcd(a, r) is composite and the top is a chain. Refereed once. What remains open is the *chain case* (Proposition CH).
4. **Theorems 15–18 on the test row (50,75).** Each is refereed once and conditional as stated:
   - Theorem 15: the finite-element squeeze;
   - Theorem 16: threefold symmetry and descent;
   - Theorem 17: landing in a Weyl algebra at the top φ = θ + 2;
   - Theorem 18: the two-ended trace.

   The top φ = θ + 2 is now excluded three ways. The row (50,75) was already excluded by the degree bound, so **no new degree pair is excluded.** On the first open row, (42,147), work is in progress; it is unrefereed and the row is not excluded.
5. **A false conjecture** (unrefereed). The claim that every unit pair in D(ℂ\*) is standard is false.

## Changes to statements of 8 December

- **Theorem O** is refereed twice, with corrections now built into its wording.
- **Theorem L** (the torsion form) is refereed twice.
- **Theorem 11** is refereed by two agents, by two routes. No single route has had every link checked twice.
- **Conjecture Z.** The list of trees it would exclude now names (42,147), not (48,64) and (56,196).
- **Reachability.** It now notes that the tree at (56,196) is excluded by entry 349.

## Prior work, newly cited

A new section, "What is new and what is not", gives a verdict and the closest published statement for each claim. "Not found" there is not a claim of novelty. The main changes:

- Theorem R is essentially known (Joseph 1975; Guccione–Guccione–Valqui 2014, Thm 4.1).
- The string formula for Λ in Theorem 10 is known (Klebanov–Hashimoto, hep-th/9409064, eq. (4.1)).
- Han–Tan, Cor. 3.10 with Thm. 3.7, and Han–Pan–Chen, Prop. 2.11, give the clause gcd(a, r) ≥ 2 of Theorem 14 (open question 4).
- The transfer of Moh's degree bound to A₁ is in print: Adjamagbo–van den Essen, arXiv:math/0608009v1, Thm 7(1). Only v1 was checked, and the degree notion has still to be matched to ours.
- Proposition W, an input of Theorem 13, is Han–Tan, Comm. Algebra 52 (2024), Thm 3.7.
- Lemma I follows from the commutator-degree lemma. The edge equation is Guccione–Guccione–Valqui, Thm 2.11(1). Theorem G has the form of the Shestakov–Umirbaev estimate; no Weyl-algebra version was found.
- Proposition TE (Theorem 18) follows from Etingof–Klyuev–Rains–Stryker together with Farinati–Solotar–Suárez-Álvarez. For m ≥ 2, Musson (arXiv:math/0504543, Lemma 7.1) and Hodges (1993) give the nearby known realisation.
- The exclusion of (80,112) is credited to Valqui–Guccione–Guccione, Pro Mathematica 27 (2013).
- Bibliographic data were completed for [GGV14], [HT], [PH] and [Jos75].

## Presentation

- A new section, "How the work got here", gives the history with links to the public repositories.
- A list headed "Under investigation (unrefereed)" now holds the claims from 9 December that have no referee yet.
- The section "How to read this note" keeps its published wording. A paragraph after it explains the labels *unrefereed* and *conditional*.
- Proof sketches for Theorems 12–15 are in an appendix.
