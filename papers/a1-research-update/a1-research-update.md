---
title: "The Dixmier conjecture for the first Weyl algebra: a research update (9 December 2026)"
subtitle: "What has been established, what failed, and what is still open. This version replaces the update of 8 December 2026"
author: "Daniil Kiselev"
date: "9 December 2026"
lang: en
---

## How to read this note

This note summarises work done since 3 December 2026 on the Dixmier conjecture for the first Weyl algebra A₁ and on the plane Jacobian conjecture. It replaces the update of 8 December 2026, whose last part contained an error about the smallest open cases (see the **Correction** in Part V and the changelog `CHANGES_since_2026-12-08.md`). A separate paper ([a2-weyl-self-embedding](https://github.com/DaniilKi/a2-weyl-self-embedding)) gives an explicit non-surjective endomorphism of the second Weyl algebra A₂. Most of this note concerns the case that example leaves open, A₁.

Theorem numbers of the 8 December version keep their meaning (Theorems 1–11, Theorem A, Theorem R, Theorem O, and so on). New results are numbered 12 to 18. Numbers such as "entry 377" refer to the internal register of results; replay files are kept in the author's workspace, and the entry number identifies the owning proof.

I am not a specialist, and I do this work with AI agents. Every statement below carries its status, in one of these forms:

- *hand proof*: a written proof, usually with exact computer checks (rational or algebraic-number arithmetic);
- *refereed once* or *refereed twice*: one or two independent AI agents rebuilt the proof from the written files alone and re-ran their own exact checks;
- *formalised in Lean 4*: kernel-checked;
- *not yet refereed*.

**All refereeing so far is by independent AI agents. No human has checked any of these proofs.** Where I write "we found no source", the search covered our local library of papers and, for some items, a web search by an agent; it is not a claim of novelty. I can send the full proofs and the scripts for any item.

In this version two further labels are used: *unrefereed* means one agent's claim (the same as "not yet refereed"), and *conditional* means that the statement uses results whose status is weaker than its own, listed with it. "Not found in the literature searched" has the same meaning as "we found no source". **No candidate counterexample to the Dixmier conjecture for A₁ has appeared**: every statement below is a constraint on a hypothetical counterexample, an equivalent reformulation, or an obstruction to a method.

**What is new in this version.** A second reduction, to one operator (Theorem 12); Conjecture C for D-order r ≤ 9 (Theorem 13; the case r prime is due to Han–Pan–Chen [HPC, Thm 3.9], and gcd(a, r) = 1 is known [HPC, Lemma 3.8]); a degree inequality for the finite element E = Q^{d′} − γP^{e′} and the corner squeeze (Theorem 14), which leaves the *chain case* open; four results on one test row, (50,75), which the degree bound already excludes (Theorems 15–18), so **no new degree pair is excluded**; a false conjecture; a section "What is new and what is not" with the prior work for each claim; updated statuses for Theorem O and Theorem L; and the correction of Part V.

## How the work got here

In July 2026 L. Alpöge announced a polynomial map of ℂ³ with constant nonzero Jacobian determinant that is not injective: a counterexample to the Jacobian conjecture in dimension three [Alp26]. The work summarised here began on 3 December 2026 with an exact check of that map. A first note explains how three distinct inputs can share one output: after one change of coordinates each line of the construction is tangent to a parametrised curve, different tangents meet, and an inverse cubic counts the preimages (the tangent-line interpretation is D. Speyer's). That note, and a companion note on the fibre sizes of Gao's higher-dimensional maps [Gao26], are in [alpoge-tangent-lines](https://github.com/DaniilKi/alpoge-tangent-lines).

Four explicit differential operators define an injective, non-surjective endomorphism of the second Weyl algebra A₂: the generator x maps to the reducible element x(2 − 3xq), while x itself is irreducible, so the map is not onto. Hence the Dixmier conjecture fails for A_n, n ≥ 2. The same polynomial appears in C. D. Long's earlier rank-two Poisson construction [Long], which gives an endomorphism of the fourth Weyl algebra by a Hamiltonian lift; the paper credits it. The paper, its exact checks and a Lean formalisation of existence and properness are in [a2-weyl-self-embedding](https://github.com/DaniilKi/a2-weyl-self-embedding) (Zenodo, doi:10.5281/zenodo.24897505).

That example says nothing about rank one. The Dixmier conjecture for A₁ is implied by the plane Jacobian conjecture (Tsuchimoto; Belov-Kanel and Kontsevich), so the work went two ways. On the plane side, Theorem 1 below (a Keller pair whose first coordinate is a field generator is an automorphism) is formalised in Lean; its papers and Lean files are in [keller-field-generator](https://github.com/DaniilKi/keller-field-generator) (Zenodo, doi:10.5281/zenodo.24946576). On the A₁ side the work went from conditions at infinity on a hypothetical counterexample (Parts II–III), through two reductions of the conjecture (Part IV), to constraints on the reduced operator (Part IV″) and tests of a mechanism on one row (Part IV‴). This note and the other working manuscripts are in [mathematics-research-notes](https://github.com/DaniilKi/mathematics-research-notes).

The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## Part I. The plane Jacobian side: what is new

The link to A₁: JC<sub>2n</sub> implies DC<sub>n</sub> (Tsuchimoto; Belov-Kanel and Kontsevich), so the plane Jacobian conjecture implies the Dixmier conjecture for A₁ [T05, BKK05, Thm 1].

**Theorem 1 (rational fibre).** Let k be algebraically closed of characteristic 0, and let F, G ∈ k[x, y] have Jacobian determinant a nonzero constant. If F is a field generator (k(F, t) = k(x, y) for some t), then (F, G) is an automorphism of k[x, y].

*Status:* hand proof, rebuilt once. Formalised in Lean 4 with Mathlib (standard axioms only); two AI referees checked the Lean work, for fidelity to the hand proof and for the clean rebuild. The equivalence "field generator ⟺ generic fibre of genus 0" is cited from Cassou-Noguès and Daigle [CND], not formalised. We found no proof of this statement in print: Chau (arXiv:0804.3172v3, §5) calls the case open, and the two printed sources that assert it trace back to a replaced preprint or to a conjecture.

**Theorem 2 (genus one).** Let (F, G) be a Keller pair over ℂ that is not an automorphism, with generic F-fibre of genus 1. Let r<sub>f</sub> be the number of places at infinity of the generic F-fibre.

- If every finite fibre of F is reduced, then r<sub>f</sub> ≥ 12.
- Without that hypothesis, r<sub>f</sub> ≥ 7, and in fact r<sub>f</sub> ≥ 8.

*Status:* hand lemmas on the relatively minimal elliptic surface, with exhaustive exact lattice enumerations. The bound 12 is refereed twice; the bound 7 twice, but only inside a stated computational model (project lemmas used as filters, a few cited inputs not re-proved); the bound 8 once. Not checked for novelty.

**Proposition 3 (boundary values).** For a plane Keller map that is not an automorphism, in every polynomial coordinate system of the target a generic line meets the non-proper set in at least three points.

*Status:* hand proof with exact checks, refereed once. Part of it follows from Chau [Ch99, Thm 4.6].

## Part II. The first Weyl algebra: definitions

Let A₁ = ℂ⟨x, D⟩ with Dx − xD = 1. A **unit pair** is (P, Q) with [Q, P] = QP − PQ = 1. It defines the endomorphism x ↦ P, D ↦ Q, which is injective because A₁ is simple. Q is called a **mate** or **partner** of P. Dixmier's question [Dix68, Problème 11.1] is whether every unit pair generates A₁.

We work in the larger ring 𝔻 = ⋃<sub>h</sub> ℂ((x<sup>−1/h</sup>))[D] of operators with Puiseux-series coefficients at x = ∞. After a generic linear symplectic change we take P monic in D of order m ≥ 1, and Q of order n. Write g = gcd(m, n), d = m/g and e = n/g.

**Weights and leading forms.** For σ > −1 give x<sup>i</sup>D<sup>j</sup> the weight i + σj. The leading form of L is written x<sup>δ</sup>φ(z), with z = ξx<sup>−σ</sup> and ξ the symbol of D.

**Polar paths and shears.** A polar path is η = Σ c<sub>i</sub>x<sup>σ<sub>i</sub></sup> with exponents σ₁ > σ₂ > … > −1. The shear τ<sub>η</sub> is D ↦ D + η. It maps unit pairs to unit pairs.

**Classes.** For a polar path η, the operator τ<sub>η</sub>L has a top homogeneous component x<sup>ν</sup>A(θ), with θ = xD, for the grading in which x<sup>i</sup>D<sup>j</sup> has degree i − j. Put ν<sub>η</sub>(L) = ν and b<sub>η</sub>(L) = deg A. We call η a *class* of L if b ≥ 1.

- For L = P − a, the classes are the exponential classes e<sup>∫η</sup> of the formal (Levelt–Turrittin) decomposition at x = ∞ of M<sub>a</sub> = A₁/A₁(P − a).
- b is the regular rank of the class.
- ν equals Σ<sub>c′≠c</sub> b<sub>c′</sub>δ<sub>cc′</sub> − b<sub>c</sub>, where δ<sub>cc′</sub> is the leading exponent of η<sub>c</sub> − η<sub>c′</sub>.
- The roots of A are the **exponents** of the class.

**Moving and frozen classes.** A class is **moving** if ν < 0 and **frozen** if ν > 0.

**The tree at infinity.** Following all classes of P − a and of Q − b down their polar paths gives a Newton–Puiseux tree. Its branches separate at nodes σ, and each node carries the leading forms φ<sub>σ</sub>, γ<sub>σ</sub> of the sheared P and Q.

**Further notation (used from Theorem 12 on).** Here θ = xD throughout. (In the 8 December version θ was also written E; here **E denotes the finite element** defined below.)

- **Rows and tops.** In the grading of "Classes" above (x of weight 1, D of weight −1), every element of A₁ is a finite sum Σ<sub>w</sub> x^w g_w(θ) with g_w ∈ ℂ[θ]; for w < 0 the row x^w g_w(θ) lies in A₁ only if g_w is divisible by θ(θ − 1)⋯(θ − |w| + 1). The **top** of P is its highest nonzero row x^a g_a(θ); a is the **top weight**.
- **C-form.** P ∈ A₁ is in C-form if P = Σ_{w ≤ a} x^w g_w(θ) with a ≥ 1 and deg g_a = r = ord_D P ≥ 1: the top row carries the full D-order of P. Example: x²D = x·θ (a = 1, r = 1). Write p(x) for the coefficient of D^r; deg p = a + r, and the total degree of P is a + 2r. The polynomial p may have several distinct roots; Theorem 13 covers every p. That p is a single power (x − x₀)^{a+r} is proved inside Theorem 14 when k = 1, and on the row (50,75) it is entry 377(c) (refereed once, conditional).
- **Conjecture C.** No P ∈ A₁ in C-form has a partner in A₁. (Not to be confused with Theorem C of Part III.)
- **ℓ₁₁(P)**: the homogeneous part of P of top total degree, a binary form in x and ξ. A pair is **two-factor** if ℓ₁₁(P) has exactly two distinct linear factors.
- **Two uses of r, a and ν.** In Parts IV and IV′, r is the rank of Theorem O, a is an eigenvalue (as in P − a) and ν is the exponent of a class. From Theorem 12 on, r and a are the D-order and top weight of a C-form operator, ν is the Frobenius number defined below, and the class exponent is written ν<sub>η</sub>.
- **Unit node.** A node on a Newton–Puiseux path of P (at x = ∞ or at a root of p) at which the leading forms of P and Q are coprime and their bracket produces the constant λ (Theorem A, case (M)).
- **Homogeneous centraliser.** K = ℂ(θ)((x; σ)), the skew Laurent series with x θ = (θ − 1) x. The homogeneous elements of K commuting with the top of P are the powers cYⁿ of one homogeneous Y = x^δ φ(θ), δ > 0 (Lemma C).
- **Chain top.** Write P_T = αY^{n₁}, Q_T = βY^{n₂} for the tops of P and of a partner Q, k = gcd(n₁, n₂), (d′, e′) = (n₁, n₂)/k, X = Y^k. The top is a **chain** if k ≥ 2, i.e. X has a proper root in K. Then X = x^{w_X} f(θ) with f = c ∏_{i<k} φ(θ + i w_X/k), where w_X = a/d′ is the weight of X (so P_T = αX^{d′}).
- **The finite element.** For a pair with [Q, P] = λ ≠ 0, coprime d′, e′ ≥ 1 and a constant γ ≠ 0 (in Theorem 14 chosen to cancel the tops):
  E = Q^{d′} − γP^{e′},  [E, P] = d′λQ^{d′−1},  [E, Q] = γe′λP^{e′−1};
  ν = d′e′ − d′ − e′ (the Frobenius number of the semigroup ⟨d′, e′⟩).
- **Row (50,75).** The case r = 10, a = 30, p = c(x − x₀)⁴⁰ (entry 377(c), conditional): P has total degree 50 and Q total degree 75. **This row is already excluded by the degree bound** (Proposition 7); it serves as a test bed. Families **A, C44, C422** are the three local unit-node trees at the root x₀ found in the r = 10 enumeration (entry 377); the bottom form of P at x₀ is c_Pψ² with ψ a quintic with root 0 (equations in the Appendix).
- **3-chain** (row (50,75) only). The top of P is x³⁰ f(θ + 15) f(θ) with f rational of net degree 5; f is a 3-chain if f = κ φ(θ) φ(θ + 3) φ(θ + 6) φ(θ + 9) φ(θ + 12) with φ rational of net degree 1. Write π_N = ∏_{i<N} φ(θ + 3i); then the tops of P and Q are, up to constants, x³⁰π₁₀ and x⁴⁵π₁₅. **The 1292 tops.** The φ for which π₉, π₁₀ and π₁₅ are all polynomials are, up to θ ↦ θ + c and scalars, exactly 1292 functions φ_S, one for each semimodule S over the numerical semigroup ⟨9, 10, 15⟩ with min S = 0 (the top-list lemma; refereed once, entry 387). The simplest is φ = θ + 2 (S = ℕ).

## Part III. The first Weyl algebra: established results

**Theorem 4 (irreducibility at infinity implies generation).** Let P, Q ∈ A₁ with [Q, P] = 1, P monic in D of order m ≥ 1. If P − a is irreducible in ℂ((1/x))[D] for one a ∈ ℂ, then P and Q generate A₁.

*Idea of proof.* Reduce modulo a Zariski-dense set of maximal ideals of a finitely generated ℤ-algebra. In characteristic p the p-curvature of A₁/A₁(P − a) has characteristic polynomial P<sup>p</sup> − a<sup>p</sup> (Bostan–Caruso–Schost [BCS14]) and irreducibility at infinity survives, so the fibre P<sup>p</sup> = a<sup>p</sup> of the centre map (P<sup>p</sup>, Q<sup>p</sup>), a plane Keller map once p exceeds the product of the degrees, is an affine line; by Belov-Kanel–Kontsevich [BKK05], this at a dense set of primes forces generation.

*Status:* all four steps rebuilt by hand; refereed twice, the second time lemma by lemma.

**Theorem A (moving/frozen dichotomy).** Let (P, Q) be a unit pair in 𝔻, with P monic of order m and Q of order n. Then:

- the leading coefficient of Q is constant;
- no class of P − a, for any a ∈ ℂ, has ν = 0;
- every class of P − a is of exactly one of two kinds, (M) or (F) below.

**(M)** b = 1 and ν = −n(1 + σ<sub>V</sub>)/(m + n) < 0, where σ<sub>V</sub> > −1 is the unique *unit node* on its path. At the unit node the leading forms φ, γ of P and Q are squarefree, coprime and of degrees (jd, je). With δ<sub>P</sub>, δ<sub>Q</sub> their weights,

  δ<sub>P</sub>·φγ′ − δ<sub>Q</sub>·γφ′ = 1.

**(F)** ν > 0, the path does not depend on a, and the class is also a class of Q − b for every b, with (b<sub>Q</sub>, ν<sub>Q</sub>) = (n/m)(b<sub>P</sub>, ν<sub>P</sub>). Along the whole path the forms of P and Q are (ψ<sup>d</sup>, ψ<sup>e</sup>) for one polynomial ψ.

Consequences for P, Q ∈ A₁ with d ≥ 2 (the reduced situation):

- every frozen class has d | b and d | hν, where h is the ramification of its path; in particular no frozen class has rank one;
- a frozen class has b < m/2;
- a monic P of order 4 has no frozen class, for any mate order;
- the operators (D − x)²D⁷ and (D − x)³D⁹ have no mate in A₁.

*Status:* hand proof, refereed twice. With a generic frame, the same proof gives lattice conditions on the tree (integrality of the exponents and of the node data, full Galois orbits of roots with equal multiplicities), also refereed twice. **Prior work:** operator analogue of Chau's Newton–Puiseux analysis at infinity for plane Keller maps [Ch99, Main Lemma 3.3, Thm 3.6]: his dicritical series are our frozen classes, with the same formula for ν. The one-step similarity of leading forms is classical [Dix68; GGV14].

**What Theorems 4 and A give together.** A non-generating unit pair with P monic has either a frozen class (*the frozen branch*), or only moving classes lying in at least two Galois orbits. The second alternative is excluded for m ≤ 60 by the enumeration behind Theorem 6, and in general by Theorem 11 (Part IV).

**Proposition 5 (commuting tops at a frozen leaf).** At a frozen class with ν<sub>P</sub> = dκ, the top components x<sup>dκ</sup>A(θ) and x<sup>eκ</sup>B(θ) of the sheared P and Q commute if and only if A(θ + eκ)B(θ) = B(θ + dκ)A(θ). Group the roots of A and B into cosets of κℤ, and record each coset C by multiplicity polynomials α<sub>C</sub>(t), β<sub>C</sub>(t). The condition then holds if and only if

  α<sub>C</sub> = [d]<sub>t</sub>·π<sub>C</sub>,  β<sub>C</sub> = [e]<sub>t</sub>·π<sub>C</sub>,

for an integer Laurent polynomial π<sub>C</sub> such that both products have non-negative coefficients. Here [k]<sub>t</sub> = 1 + t + … + t<sup>k−1</sup>. Solutions exist for every κ > 0 and every rank.

*Status:* hand proof, refereed once. Consequence: the leading data at a frozen leaf are never contradictory by themselves.

**Theorem R (exactness at nodes).** Let u > −1 be rational and P ∈ 𝔻 with leading form x<sup>δ</sup>φ(z) for the weight u, δ ≠ 0. If some Q ∈ 𝔻 has [Q, P] = 1, then φ<sup>s</sup>dz is exact, s = −(1 + u)/δ. Equivalently, there is g ∈ ℂ[z, 1/φ] with δφg′ − (1 + u)gφ′ = δφ. This holds after every shear, at every node.

*Idea of proof:* a trace on a weighted symbol algebra kills commutators, so trace(P<sup>s</sup>) = trace(P<sup>s</sup>[Q, P]) = 0. If s is an integer and φ has two or more distinct roots, the node is impossible. We also transferred to A₁ a node condition of [GGV16, Cor. 7.2] (a divisibility between the denominators and the root multiplicities of nested nodes).

*Status:* both refereed twice. **Prior work:** Theorem R is essentially known. It goes back to Joseph [Jos75, Lemma 2.2, Cor. 3.5] and is Guccione–Guccione–Valqui [GGV14, Thm 4.1, eq. (4.1)] for Laurent-polynomial coefficients and δ > 0; the extension to formal coefficients is a routine extension by the same proof.

**Theorem 6 (low orders).** Let P be monic in D of order m ≤ 41 with coefficients in ℂ((1/x)) (no ramification), and suppose P has a mate of any order. Then P − a has no frozen class. Hence every unit pair in A₁ with deg P ≤ 41 generates A₁.

*Status:* m = 6 by hand; the other orders by exhaustive exact enumeration of trees under Theorem A, Theorem R and the unramified lattice conditions, finite over all mate orders by proof, not by a cut-off. Refereed once, with an independent enumerator agreeing tree by tree. The first order the method leaves open is m = 42 with mate order 147. **Novelty is small:** the gcd bound of Guccione–Guccione–Valqui with Euclidean descent already gives 31, and in the plane the list of Guccione–Guccione–Horruitiner–Valqui [GGHV17] has (42,147) as its smallest pair of reduced type (2, e).

**Proposition 7 (degrees below 125).** Let (P, Q) be a non-generating unit pair in A₁ with Bernstein degrees (a, b) and max(a, b) < 125. Then (a, b) is (72,108), (108,72) or (108,108). If neither degree divides the other, {a, b} = {72, 108}.

*Status:* refereed once. **What is imported:**

- A non-automorphism of A₁ with degrees (a, b) gives a non-invertible plane Keller map of degrees exactly (a, b): our transfer, run on Belov-Kanel–Kontsevich's argument [BKK05, §4]; refereed once. The degree-wise transfer is in print: Adjamagbo–van den Essen [AvdE06, Thm 7(1)] (the plane Jacobian conjecture in degree ≤ d implies the Dixmier conjecture for A₁ in degree ≤ d); only arXiv v1 was checked, and their degree (the maximum total degree of the images) has still to be matched to ours.
- The plane exclusions of Moh [Moh83], of Guccione–Guccione–Horruitiner–Valqui [GGHV17, GGHV22] and, for (80,112), of Valqui–Guccione–Guccione [VGG13].
- A reduction lemma (refereed once) dropping their minimality hypothesis.

Using only conditions proved inside A₁, twelve degree pairs below 125 remain open. At (72,108) our tree conditions reduce the possible trees at infinity from 2602 to two (refereed twice for the final count).

**Theorem 8 (no frozen sub or quotient; finite poles).** Let [Q, P] = 1 in A₁, P monic in a generic frame.

- **(FL)** M<sub>a</sub> = A₁/A₁(P − a) has no submodule and no quotient all of whose formal factors at infinity are frozen.
- **(F)** For a monic pair with coefficients in ℂ[x, 1/x] or ℂ(x), every class at a finite point is frozen (the leading coefficient has local degree 2m there, and every class has ν ≥ κ − m).
- For such rings, and for convergent unramified series at ∞, a frozen class at ∞ requires m, n ≥ 42.

*Status:* hand proofs, refereed once each.

**Theorem 9 (a formal monic pair with a frozen class).** There are P, Q ∈ ℚ((x<sup>−1/3</sup>))[D] with:

- P monic of order 6, with no D⁵ term;
- Q = (L⁹)<sub>+</sub> + (49389/4)(L⁶)<sub>+</sub> − 123840(L³)<sub>+</sub> + c₀, where L = P<sup>1/6</sup>;
- [Q, P] = ε = −489862934387/24 (rescale Q to get 1);
- the following tree at infinity. The top root form of P is (z − z₁)(z − z₂)² with z₁ = −2z₂. Through z₁ there is a frozen class with path −2x, (b, ν) = (2, 2) for P − a and every a, and (3, 3) for Q. Through z₂ there is a unit node at σ = −4/9 carrying four moving classes of rank one.

*"Certified" means:* the commutator was checked exactly over ℚ on the first 80 graded pieces of the weight filtration, and a hand extension lemma, using the explicit determinant of the linearised equation of each further piece (no root beyond k = 42), extends it to a full formal pair with the same tree. A second pair on another branch is certified in the same way.

*Status:* computer-assisted with hand lemmas; refereed once (the referee rebuilt the level operator in its own engine). Convergence was not examined.

**Consequence.** This pair satisfies Theorem A, the lattice conditions, Theorem R in all its forms, both node conditions and every residue condition we know. **So no condition valid for formal ramified pairs can exclude the frozen branch for monic P**: a proof must use unramified, and in the end polynomial, coefficients.

**Theorem 10 (an invariant that vanishes on polynomial pairs).** Let P be monic of order m with coefficients in ℂ((x<sup>−1/h</sup>)), let Q be a differential operator, and suppose [Q, P] = ε ≠ 0. Put L = P<sup>1/m</sup> and let τ be the Adler residue trace: the coefficient of x<sup>−1</sup>D<sup>−1</sup>. Define

  Λ = −τ(x·L).

Then:

1. Λ is unchanged under every first-order deformation with h fixed, P monic and Q differential (the differential mate is essential), and under x ↦ λx and x ↦ x + c.
2. Λ is the same for P, for Q, and for every monic element of the algebra they generate.
3. Λ = 0 whenever the coefficients are polynomial. It is also 0 for every monic P of order ≤ 41 over ℂ((1/x)) with a differential mate.

*Values:*

- For Q = (L<sup>n</sup>)<sub>+</sub> (string equations), Λ = −(m − 1)(n − 1)/(24(m + n − 1)), checked exactly in eleven cases with m ≤ 5. Painlevé I gives −1/48.
- On the two certified (6,9) pairs of Theorem 9, Λ = 1/36 and Λ = −35/36, so Λ is not a function of the bare tree; the two branches differ in their frozen exponents ({−1, −2} against {0, −3} for P).

*Status:* hand proofs and exact computation, refereed once. Λ is the coefficient of log x in log τ (the tau function). **The string formula is known:** it is the genus-one (torus) free energy of the (p, q) minimal model coupled to gravity, eq. (4.1) of Klebanov–Hashimoto [KH94], who credit it to Bershadsky–Klebanov (1990; not opened by us). Our part is the exact algebraic check on eleven cases and the definition through the Adler trace.

**About §6.2 of A. Zheglov's preprint [Zh26] (a question, not a refutation).** In §6.2, after the shear x ↦ x + ∂<sup>N</sup>, by our computation the constants a and b of the paper depend on N through normal ordering (a = a₀ + N·dn(dn − 1)/2, b = b₀ + N·M̃(M̃ + 1)/2); the N² terms cancel, and the remaining N-dependence is proportional to a₀<sup>W</sup>, the coefficient of x<sup>dn−1</sup>y<sup>ln−1</sup> in the Weyl symbol of P<sub>n</sub>.

Separately we prove (*Theorem C*, from HH₁(A₁) = 0 and the residue trace) that for any operator P ∈ A₁ with a mate, coefficient 1 at a corner x<sup>K</sup>∂<sup>J</sup> of its support, (K, J) ≠ (1, 1), we have a₀<sup>W</sup> = u·v, where u and v are the coefficients of x<sup>K−1</sup>∂<sup>J</sup> and x<sup>K</sup>∂<sup>J−1</sup>. For the operators P<sub>n</sub> of §6.2, v = 0, so a₀<sup>W</sup> = 0. In normal ordering this says that the coefficient at (p − 1, L − 1) of a polynomial pair with corner (p, L) equals pL/2.

If our reading of the conventions is right, this is the exact value of the second coefficient on the highest diagonal, and the last step of §6.2 does not give a contradiction. We have not checked §§2–5 or other ways to finish.

*Status:* the shear constants are exact computations by four independent codes; the cancellation and Theorem C are each refereed once.

## Part IV. The reductions (8 and 9 December 2026)

**Notation.** N = Σ |ν<sub>c</sub>| over the moving classes of P − a. F<sub>P</sub> = Σ b<sub>c</sub>ν<sub>c</sub> over the frozen classes, and F<sub>Q</sub> likewise for Q. Put

  r = N + (e/d)F<sub>P</sub>.

This is an integer read off the tree, with r ≥ N and equality if and only if there is no frozen class (hand proof, refereed once). In this part B = ℂ⟨P, Q⟩ is the subalgebra generated by a unit pair, and P has constant leading coefficient (a linear change of variables achieves this).

**Theorem O (A₁ as a flat bundle on the eigenvalue plane).** Make A₁ a module over ℂ[u, v] by u·X = PX and v·X = XQ, and put ∂<sub>u</sub> = ad Q, ∂<sub>v</sub> = −ad P. For every unit pair with orders m, n ≥ 1:

- A₁ is a free ℂ[u, v]-module of finite rank r (the r above), and (∂<sub>u</sub>, ∂<sub>v</sub>) is a flat algebraic connection on it;
- dim A₁/((P − a)A₁ + A₁(Q − c)) = r at every point (a, c), so there is no singular curve;
- r = 1 if and only if P and Q generate A₁.

Bernstein's lemma for B ⊗ B<sup>op</sup> ≅ A₂, as in Bavula [Bav24, Thm 3, Cor 2], gives holonomicity. Coherence comes from the constancy of an Euler characteristic (Deligne's index formula, and Theorem A applied in both directions). Freeness is Quillen–Suslin.

*Status:* two independent derivations; refereed twice, each time with corrections built into the wording above. The first referee recomputed controls with its own code (tame pairs give rank 1; (x², D) and (x, D²) give 2) and rebuilt r = 393 for the tree at (48,64) by hand; the second rebuilt every step by hand but did not check the rank formula r = N + (e/d)F<sub>P</sub>. Levelt–Turrittin and Deligne's index formula are cited, not re-derived.

**Theorem 11 (no frozen class implies generation, all orders).** Let [Q, P] = 1 in A₁. If P − a has no frozen class at infinity, then P and Q generate A₁.

*Proof idea.* On the line v = c the connection of Theorem O has irregularity e(d + e)F<sub>P</sub>/d², and on u = a it has irregularity (d + e)F<sub>P</sub>/d. If F<sub>P</sub> = 0 the horizontal sections are polynomial on every line of both families, hence polynomial: r independent algebraic horizontal sections, which centralise B, whose centraliser is ℂ; so r = 1. A second proof avoids Theorem O: in characteristic p the pair generates if and only if the induced map of centres is finite for a Zariski-dense set of maximal ideals of the coefficient ring, and without a frozen class a coordinate function has a pole at every place at infinity.

*Status:* refereed by two independent agents, by two routes, with corrections (the compactification must be ℙ¹×ℙ¹ with both families of lines). No single route has had every link checked twice. This replaces the earlier restriction to m ≤ 60.

**Corollary (the reduction).** The Dixmier conjecture for A₁ holds if and only if no unit pair in A₁ has a frozen class at infinity.

**Equivalent forms** (refereed twice unless stated). For a unit pair, generation is equivalent to each of: ad P locally nilpotent on A₁ (classical [Dix68, 4.2, 6.6, 9.1]); A₁ = ℂ + PA₁ + A₁Q, i.e. A₁ = ℂ[P] ⊕ A₁Q (given Theorem O; in general r − 1 = dim A₁/(B + PA₁ + A₁Q)); A₁ = (Q − c′)A₁ + A₁(Q − c) for c′ ≠ c (the codimension is F<sub>Q</sub>); the support of A₁ as a module over ℂ[ad P, ad Q] (the Fourier transform of the module of Theorem O) being the origin; and, with Theorem 11, f(ad P, ad Q)·x = 0 for some non-zero polynomial f (*Theorem L*: at a frozen class, x generates a free module over ℂ[ad P, ad Q]). That Frac B = Frac A₁ is known for every A<sub>n</sub> [LT, Thm 4.3], with flatness over the image [LT, Thm 2.6].

**A model outside A₁.** In D(ℂ\*), with y = x², the pair P = ∂<sub>y</sub> + y, Q = (∂<sub>y</sub> − y)/2 satisfies [Q, P] = 1 and does not generate. The analogue of Theorem O holds with rank 4, and there is no frozen class. The step of Theorem 11 that fails is an Euler characteristic on the x-line (1 on ℂ, 0 on ℂ\*), so the proof of Theorem 11 uses the absence of a puncture at exactly one place.

**Three settings where the statement fails, for three different reasons:** D(ℂ\*) (the puncture, as above); formal ramified pairs (Theorem 9: a genuine frozen class); A₂ (the separate example; flatness and the fraction-field criterion still hold there). A proof must fail in each of them.

### A second reduction, to one operator (9 December 2026)

**Theorem 12 (Theorem B and the equivalence).** Let P, Q ∈ A₁(ℂ) with [Q, P] = 1.

(a) Suppose ℓ₁₁(P) has exactly two distinct linear factors, of multiplicities A ≥ B. In a generic linear frame (P monic, roots z₁ of multiplicity A and z₂ of multiplicity B) there is c′ ∈ ℂ such that after the shear D ↦ D + z₂x + c′ the σ-leading form of P is the single monomial c·x^A ξ^B for every σ ∈ (−1, 1). Hence A > B, and the smaller root group is a single frozen, unramified class η = z₂x + c′ of P − a (for every a ∈ ℂ), of rank b = B and exponent ν_η = A − B = m − 2b ≥ 1, where m = deg P = A + B (the notation of Theorem A; ν_η is not the Frobenius number ν of Part II).

(b) The linear map x ↦ x + D/(z₁ − z₂), together with Lemma 6.7 of Guccione–Guccione–Valqui [GGV14], puts P in C-form with a = A − B ≥ 1 and r = B.

(c) **The Dixmier conjecture for A₁ is equivalent to Conjecture C, with no degree bound.**

*Proof:* sketch in the Appendix.

*Status.* Hand proof; refereed twice (the second referee read GGV Prop. 6.9 line by line). Inputs: Theorems R and A (twice), GGV Lemma 6.7, entries 369(a) and 371(a) (once each). Exact checks on 400 instances of the key step and 1380 tame or generating pairs (none in C-form). Conjecture C is equivalent to Dixmier both with and without the condition r = ord_D P; without it, Dixmier 1968, Lemma 8.7 is needed.

*Prior work.* The two-factor shear is in the proof of [GGV14, Prop. 6.9], for minimal pairs, followed by their Lemma 6.7 (subrectangularity). Han, Pan and Chen [HPC, Prop. 3.2] prove: Dixmier ⟺ no element with a partner is of "rectangular type" (k, n), k > n ≥ 1; Han and Tan [HT, Prop. 3.9] give a half-plane criterion up to automorphisms. Theorem 12 sharpens these: C-form is the rectangle together with the half-plane i − j ≤ k − n. Not found in the literature searched: any unit pair rather than a minimal one, the monomial form for every σ ∈ (−1, 1), and the identification as a single unramified frozen class. Joseph 1975 [Jos75], read by a literature agent, contains no equivalent statement.

*Note.* The formal ramified (6,9) pair of Theorem 9 satisfies the conclusion of (a) on its smaller root. So Conjecture C cannot be proved by formal (local-at-infinity) arguments either.

## Part IV′. Earlier partial results on the frozen branch

**Conjecture Φ.** For a frozen class F, write ν<sub>F</sub> for its ν and ρ<sub>F,i</sub> for its exponents (the roots of A(θ), with their mean). Then

  Λ = r/24 − Σ<sub>F</sub> Σ<sub>i</sub> (ρ<sub>F,i</sub> − mean<sub>F</sub>)² / (2ν<sub>F</sub>).

*Status:* it fits every computed case (tests refereed); proved, not refereed, for m = 2 and for orders (m, 2) with m odd. The frozen term was fitted on classes with ν = b only.

**Reachability (one referee: holds with corrections).** Assume Φ and that the frozen exponents are integers. Then Λ = 0, which every polynomial pair satisfies, excludes both candidate trees at degrees (72,108), and 63 of the 70 candidate trees of monic unramified order m ≤ 80 that survive the leading-order conditions. However, seven trees, at orders (56,196), (60,210), (64,224), (70,245), (72,252), (75,125) and (80,280), have Λ = 0 with regular integer exponents. **So Λ alone cannot prove the conjecture.** (The tree at (56,196) is excluded by another argument, entry 349; see Part V.) Caveat: 64 of the 70 rows use an untested normalisation of the frozen term.

**Lemma K (frozen exponents; one referee: holds in corrected form).** For unramified coefficients, let a frozen class have regular ranks (dw, ew) in P and Q. Its exponents lie in at most w residue classes mod ℤ; if w = 1, its formal solutions have no logarithms; for w ≥ 2 the absence of logarithms is open, and leading data cannot decide it.

**Lemma S (one referee: holds under the no-logarithm hypothesis, so unconditionally when w = 1).** The joint frozen solutions of P̂y = ay, ∂<sub>a</sub>y = −Q̂y (P̂, Q̂ the sheared operators) never have coefficients polynomial in a.

## Part IV″. Conjecture C: proved cases and the finite element (9 December 2026)

By Theorem 12, a counterexample to the Dixmier conjecture for A₁ gives a C-form operator P with a partner. This part collects what is known about such a P.

**Theorem 13 (Conjecture C for small D-order and for coprime (a, r)).** Let P ∈ A₁(ℂ) be in C-form with top weight a and D-order r. If r ≤ 9, or r is prime, or gcd(a, r) = 1, then P has no partner in A₁. Consequence with Theorem 12: in a non-generating two-factor unit pair the smaller multiplicity B = r is composite and at least 10.

*Proof:* sketch in the Appendix.

*Status.* Hand proofs with exact enumerations; refereed twice for r ≤ 9 and for r prime. The second referee wrote its own enumerator and rebuilt by hand the part of entry 313(b) that is used, so that use is checked twice. The gcd(a, r) = 1 clause was found by the second referee and is reproved independently by Theorem 14 (refereed once); it has had no separate referee. **Prior work:** a C-form P lies in Han–Pan–Chen's class A₁(a + r, r), and [HPC, Lemma 3.8, Thm. 3.9] show that no element of A₁(k, n), k > n ≥ 1, with gcd(k, n) = 1 or with k or n prime has a partner. Since gcd(a + r, r) = gcd(a, r), the clause "r prime" is theirs and "gcd(a, r) = 1" is known (their Lemma 3.8); our proofs of them are independent. The cases r = 4, 6, 8, 9 were not found in the literature searched. Proposition W, an input, is a special case of Han–Tan [HT, Thm 3.7 and its proof]. **No row of our earlier list of candidate degrees is excluded by Theorem 13 or Theorem 14**: all those rows have r ≥ 10 composite and gcd(a, r) composite.

**Lemma I (degree inequality in every direction).** Let P, Q ∈ A₁(ℂ), [Q, P] = λ ≠ 0, E = Q^{d′} − γP^{e′}. For a weight u = (u_x, u_D) put deg_u(x^i D^j) = u_x i + u_D j and |u| = u_x + u_D. For every u with |u| ≥ 0,

  deg_u E ≥ max( (d′ − 1) deg_u Q − deg_u P , (e′ − 1) deg_u P − deg_u Q ) + |u|,

with equality in the first (resp. second) bound if and only if the bracket of the u-leading forms (for |u| = 0, their commutator in the θ-graded algebra) of E and P (resp. E and Q) is nonzero. The proof is two lines from [E, P] = d′λQ^{d′−1} and the standard commutator-degree lemma [Dix68; GGV14, Prop. 2.4]. It holds in ℂ[x, 1/x][D] too, so by itself it gives no contradiction. **Theorem G** gives the analogous bound for any G(P, Q); it has the same form as the Shestakov–Umirbaev degree estimate [SU04, Thm 3, Cor. 11] with the degree of the bracket replaced by |u|. That estimate and its free associative version [MLY08] were read; both are commutative or free associative, and no Weyl-algebra version was found.

**Edge equation.** Where the bound is tight on an edge of slope s and depth g on which P_u = αH^{d′}, H = x^{−g}ψ(z), z = x^sθ, deg ψ = M, the u-form of E is x^{−νg−s}e(z), and e solves

  −g ψ e′ + (νg + s) ψ′ e = κ ψ^{ν+1} with a constant κ ≠ 0,

so e vanishes to order ≥ νμ + 1 at each root of ψ of multiplicity μ, and deg e ∈ {νM + 1, νM + sM/g}. The equation is an instance of Guccione–Guccione–Valqui's bracket identity [GGV14, Thm 2.11(1)] applied to (E, P); the root-order and degree analysis is ours.

**Theorem 14 (the corner squeeze, Theorem CS).** Let P be in C-form (top weight a ≥ 1, deg g_a = r = ord_D P) with a partner Q, with tops P_T = αY^{n₁}, Q_T = βY^{n₂}, Y a generator of the homogeneous centraliser of P_T in K, k = gcd(n₁, n₂), (d′, e′) = (n₁, n₂)/k. Put w_X = a/d′ and r_X = r/d′ (both integers). If d′, e′ ≥ 2, then k ≥ 2: the top is a chain, f = c ∏_{i<k} φ(θ + i w_X/k), and k divides gcd(w_X, r_X).

**Corollary (P-only form).** A C-form P ∈ A₁(ℂ) with a partner has P_T = αY^{n₁} with n₁ composite. In particular gcd(a, r) is composite (≥ 4).

*Proof:* sketch in the Appendix.

*Scope.* With the descent, Theorem 14 reproves the cases r prime and gcd(a, r) = 1 of Theorem 13 (due to [HPC, Lemma 3.8, Thm. 3.9]) from Proposition W and GGV Thm. 2.11(2) only, and excludes every case with gcd(a, r) prime. It does not by itself cover r = 4, 6, 8, 9; at r = 10 it forces 10 | a; it excludes none of the eight r = 12 local classes when p has a single root. (10,10) and (10,20) (and all (r, a) with a + 2r ≤ 41) are excluded by Theorem 6. With the r = 10 local enumeration (entry 377(c), refereed once, conditional on the inputs of Theorem 13) every r = 10 case needs a ≥ 30.

*The chain case (Proposition CH).* Assume k ≥ 2 and that p has a single root. Then the reduction of E stops at an element E\*\* whose top is cYⁿ with k ∤ n. Either (CH-a) n/k = ν + s/g and the u_s-edge form of E\*\* is x^{−(n/k)g}e(z) with e = −(κ/g)ψ^{n/k}∫ψ^{−s/g}dz for a suitable branch of the integral, so this expression must be a polynomial (of degree (n/k)M), or (CH-b) ψ is a perfect power, which is impossible if ψ has a simple root. The edge equation alone cannot rule out CH-a (an example is in the Appendix). On (50,75): k = 5, s = 4, g = 5, n = 9, top weight 27, ord_D E\*\* = 9.

*Status.* Hand proof; refereed once. The referee rederived every step, found no mathematical gap, corrected the statement (the P-only corollary is the referee's) and added two inputs (GGV Thm. 2.11(2), and A₁ at the end of the descent). Exact checks of Lemma I, Theorem G, the edge equation and 600 random tame pairs. **No element of A₁ satisfying all hypotheses is known, so the theorem could only be tested piecewise.** Not checked: the proof of GGV Thm. 2.11(2); the comparison with the commutative bounds.

**Theorem 15 (the squeeze on the row (50,75), Theorem E).** *Hypotheses H* (in B = ℂ[x, 1/x][θ]; membership in A₁ is not used): P has top row x³⁰ f(θ + 15) f(θ) and Q has top row x⁴⁵ f(θ + 30) f(θ + 15) f(θ), with f rational of net degree 5; for the grade w − 4j of x^w θ^j, P has grades ≥ −10 with lowest form c_P ψ², and Q grades ≥ −15 with lowest form c_Q ψ³, ψ a quintic in z ↔ x⁴θ; [Q, P] = λ ≠ 0, with both ends in the same coordinates. Under H:

(a) if ψ has at least two distinct roots, then f is a 3-chain, and some partial product π_n = ∏_{i<n} φ(θ + 3i) with 6 ≤ n ≤ 29, 5 ∤ n, is a polynomial; if ψ also has a simple root (true for the three families A, C44, C422: the root 0), then n = 9: π₉ is a polynomial;

(b) in the 3-chain case the reduction of E = Q² − P³ stops at an element E\*\* of weight 27, supported in the triangle {w ≤ 27, w − 4j ≥ −9}, with top c x²⁷π₉ and a bottom form of degree 9; a degree-9 solution of the bottom equation with λ ≠ 0 exists exactly on the equations of the three families.

*Proof:* sketch in the Appendix.

*Status.* Hand proof; refereed once. The referee rebuilt the proof and a parallel proof by a second agent with its own code, and sharpened the conclusion to the partial-product condition. **Application to the families is conditional** on the r = 10 local trees (entry 377; refereed once, conditional on the inputs of Theorem 13), on the frame of the (50,75) analysis (dictionary confirmed by a separate referee), and on the shape of the tops (Lemma L5 of the (50,75) analysis: the tops of P and Q have the form in Hypotheses H with f rational; refereed once in this rational form; that f is a polynomial is not proved). **No positive control exists**: a scaled-down analogue has no pair with λ ≠ 0. Not rechecked by the referee: other quintic shapes, and the identification of the unit-node coefficient in the by-products (Appendix).

*Honesty point.* No non-generating unit pair has degrees (50,75): every endomorphism of A₁ with maximal Bernstein degree ≤ 100 is an automorphism (Proposition 7 and Moh's theorem [Moh83], used as stated). **Theorem 15 adds no new degree.** It tests a mechanism that does not use the degree.

**Local structure at the roots of p (entries 376–384).** Further local results at the roots of p, each refereed once and several conditional on the r = 10 local trees (377) and on the inputs of Theorem 13, are listed in the Appendix.

## Part IV‴. The test row (50,75), continued (9 December 2026, late)

The three results below continue Theorem 15 on the same test row. **The row (50,75) was already excluded by the degree bound, so no new degree pair is excluded.** What they test is a mechanism that does not use the degree: a symmetry of the top forces a symmetry of the pair, the pair descends to a smaller chart, and there it meets an obstruction. Each is refereed once.

**Theorem 16 (threefold symmetry and descent on the 3-chain stratum; Theorems FI and D).** Work in B = ℂ[x^{±1}][D]; membership in A₁ is not used. Let [Q, P] = λ ≠ 0, where P has rows ≤ 30, grade ≥ −10 and top row π₁₀(φ_S), Q has rows ≤ 45, grade ≥ −15 and top row π₁₅(φ_S), φ_S is one of the 1292 tops of Part II, and the reduced element E\*\* lies on the triangle {w ≤ 27, w − 4j ≥ −9} with top row c·π₉, c ≠ 0.

(a) *Full invariance.* (P, Q) = e^f (P′, Q′) e^{−f} with f = c₁/x + c₂/x² + c₄/x⁴, and (P′, Q′) is invariant under x ↦ ωx, ω³ = 1.

(b) *Descent.* In the coordinate u = −1/(3x³), with d/du = x⁴D, the pair (P′, Q′) is monic of orders (10, 15) with coefficients in ℂ[u, 1/u], with the same commutator constant up to a nonzero factor.

(c) *Theorem D.* No such pair exists: (b) contradicts Theorem 6's enumeration at order 10 (for unramified monic order 10 only mates of reduced order e = 1 occur).

*Idea of proof.* Induction on depth: at depths not divisible by 3 the new rows lie in the kernel of a linear map that depends only on the top; that kernel consists of the gauge directions at depths 1, 2, 4 and is zero at the other such depths up to 40 (exact over ℚ, at all 1292 tops).

*Status.* Refereed once, with corrections; the referee rebuilt the kernels with its own code, exact over ℚ at all 1292 tops, and found nothing known that is wrongly excluded. Depends on Theorem 6 (entry 337, refereed once; its tree list twice) and Theorems A and R. It is a statement about pairs in D(ℂ\*), not only in A₁. **Consequence for A₁ (further conditional):** no unit pair on the 3-chain stratum of the row (50,75) for pairs satisfying H with ψ having at least two distinct roots and a simple root (families A, C44, C422); this rests on Theorem 15(a), (b), the commuting-top lemma, Theorem 16(c) and the top-list lemma, each refereed once. **Not covered:** ψ = (z − a₁)³(z − a₂)², and ψ with a single root. Extensions to other rows are conditional on invariance after a gauge, computed only for the (50,75) tops.

**Theorem 17 (monodromy rigidity and landing in a Weyl algebra at the simplest top).**

(a) *Lemma 1d.* Let P ∈ ℂ((u))[d] of order n be Fuchsian at u = 0 with exponents c, c + 1, …, c + n − 1. Then the no-logarithm conditions do not depend on z, and P − z has scalar monodromy at u = 0 if and only if u^{−c}Pu^{c} has coefficients in ℂ[[u]]. If [Q, P] = λ the same holds for Q, and with Laurent-polynomial coefficients both gauged operators lie in the Weyl algebra A₁(u).

(b) *Monodromy rigidity* (a conditional statement, not used in (c), (d)): if the module of Frobenius solutions is simple, the monodromy is scalar; simplicity holds for coprime orders (one step a sketch) and is undecided for (10, 15).

(c) *Landing.* Under H, Theorem 15(b) and Theorem 16(a), at the top φ = θ + 2 of the row (50,75): after the gauge of Theorem 16 and the scalar gauge u^{2/3}, every solution of the level system lies in A₁(u), u = −1/(3x³). Exact computation with a hand induction on levels (no excess at levels 1 to 13); it holds for every λ, including 0. The hypothesis that does the work is "E\*\* on the order-9 triangle with top coefficient nonzero", not λ ≠ 0. A hand proof that the excess is always 0 is open.

(d) *Exclusion of that top without entry 337.* The gauged pair is a unit pair in A₁ with total degrees exactly 10 and 15 and top forms d¹⁰, d¹⁵. By [GGV14, Cor. 7.4] (the bound B > 15 there) it generates; for an automorphism one top form is a power of the other unless both degrees are 1 (Makar-Limanov [ML84, proof of Thm 2, p. 362]); contradiction.

(e) The same linear closure fails at the other 1291 tops; they remain excluded only through Theorem 16(c), that is, through entry 337.

*Status.* Refereed once, with corrections: (c) confirmed by an independent rebuild, exact over ℚ; (d) confirmed with the citation corrected; (b) confirmed as a conditional statement, its coprime case a sketch. Lemma 1d is the classical criterion for removing a Fuchsian point with consecutive exponents by a gauge.

**Theorem 18 (two-ended trace: no unit pair is regular at both ends).** Characteristic 0. For m ≥ 1 let ι_m be the substitution u = x^{−m} (so θ_u = u d/du ↦ −θ/m), and for g ∈ ℂ[x, 1/x] let tw_g be the twist θ ↦ θ + g.

(a) *Proposition TE.* For s ∈ ℂ the ring R_{s,m} = A₁(x) ∩ tw_s ι_m(A₁(u)) carries a linear form τ with τ(1) = 1 that vanishes on all commutators, given explicitly by the weight-0 row. Hence R_{s,m} contains no pair with [Q, P] = λ ≠ 0, for all orders and degrees. Corollary: no unit pair in A₁(x) is tw_g ι_m of a pair in A₁(u) for g ∈ ℂ + xℂ[x] + x^{−m}ℂ[x^{−m}].

(b) *Lemma TW (topped twists).* For a twist g = s + Σ_{e≤m+1} g_e x^{−e} with g_{m+1} ≠ 0, the ring A₁(x) ∩ tw_g ι_m(A₁(u)) is isomorphic, through a Fourier transform, a triangular change u ↦ u + p(d) and a scaling, to a ring R_{s′,1} with s′ = s − (m − 1)/2; so it carries such a trace and contains no unit pair.

(c) *Scope limit.* The top term is necessary. For m = 3, s = 2 and the untopped twist g = 2 + g₂x^{−2} (+ g₁x^{−1}), g₂ ≠ 0, the constant 1 **is** a sum of four commutators: an exact certificate. In a bounded scan, twists whose top exponent is m − 1 lose the trace exactly at s = (m + 1)/2.

(d) *Application.* Under H, Theorem 15(a), (b), Theorem 16(a) and Theorem 17(c), at the top φ = θ + 2 of (50,75), P and Q lie in a ring of (b) with m = 3, g = 2 + g₁/x + g₂/x² + g₄/x⁴ and g₄ ≠ 0 forced (s′ = 1). Hence no unit pair at that top, without entry 337, GGV, Makar-Limanov or minimality. The condition g₄ ≠ 0 is load-bearing: s = 2 is exactly the bad value for untopped twists.

(e) *A conditional statement.* The Dixmier conjecture for A₁ holds if every non-generating unit pair in C-form is invariant under μ_m after a gauge e^f, f = Σ_{e≤m+1} c_e x^{−e} with c_{m+1} ≠ 0 or f = 0, and descends to A₁(u) after one scalar gauge. Given Lemma TW, assuming both for all pairs is equivalent to the conjecture; the statement has content only where the two properties are derived, so far at one top of one row.

*Status.* Refereed once, with corrections. **Prior work:** R_{s,m} is a generalized Weyl algebra over ℂ[θ]; its traces are described by Etingof–Klyuev–Rains–Stryker [EKRS21, Prop. 2.3] and its zeroth Hochschild homology (of dimension m) by Farinati–Solotar–Suárez-Álvarez [FSS03, Thm 2.1], so Proposition TE is a direct consequence of published results. For m = 1 the ring is a primitive quotient of U(sl₂) (Beilinson–Bernstein, recalled). For m ≥ 2 the nearby known realisation is Hodges' algebra [Hod93] (not opened by us), which Musson [Mus05, Lemma 7.1] identifies as a spherical cyclic Cherednik algebra inside the μ_m-invariants of D(ℂ\*). Not found in the literature searched: the description of this ring as the operators regular at both ends, Lemma TW and the certificate.

So the top φ = θ + 2 of (50,75) is now excluded three ways: through entry 337 (Theorem 16), through degrees (Theorem 17(d)) and through the trace (Theorem 18(d)), each conditional as stated.

**A false conjecture (unrefereed).** We conjectured that every homomorphism A₁ → D(ℂ\*) = ℂ[x, 1/x][D] is the inclusion composed with automorphisms on both sides and the maps x ↦ x^m. This is false: an explicit pair of orders (4, 6) in D(ℂ\*), regular at x = 0 except for one term 1/(24x), is not of this form (the refutation depends on a register entry refereed once). A classification with a longer list of primitive pairs is not excluded.

**What this changes.** Nothing about degrees. The mechanism has been carried through on one test row, conditionally. On the first row that nothing excludes, **(42,147)** (C-form shape (12,18)), work is in progress; it is unrefereed and the row is not excluded. **No candidate counterexample has appeared.**

## What this work contributes, and what it does not

A *reduction* replaces the conjecture by an equivalent statement. A *constraint* is a property any counterexample would have to have. An *obstruction to a method* shows that a whole class of arguments cannot settle the question. For prior work on each item see the next section.

**(a) Reductions.**

- *Frozen classes* (Theorem 11 and its Corollary; refereed twice, by two routes, though no single route has had every link checked twice): the conjecture holds iff no unit pair in A₁ has a frozen class at infinity.
- *The module picture* (Theorem O and the equivalent forms of Part IV, refereed twice): A₁ is a flat bundle of rank r on the plane of eigenvalues of P and Q, and the conjecture says r = 1.
- *Conjecture C* (Theorem 12, refereed twice): the conjecture holds iff no operator in C-form has a partner.

**(b) Constraints proved on any counterexample** (a non-generating unit pair in A₁).

- It has a frozen class at infinity; in the reduced situation every frozen class has rank divisible by d, never one, and below m/2 (Theorem A, refereed twice).
- deg P ≥ 42 (Theorem 6, refereed once). Its maximal Bernstein degree is at least 101, and below 125 only (72,108), (108,72), (108,108) remain (Proposition 7, refereed once); this rests on Moh's plane theorem and the plane exclusions cited there. The bound 100 follows from Moh by a degree-wise transfer that is in print [AvdE06, Thm 7(1); degree notion still to be matched]; the pairs between 101 and 124 also use our per-pair transfer and reduction lemma (each refereed once).
- Its invariant Λ is 0 (Theorem 10, refereed once).
- In C-form (Theorem 12): r is composite and at least 10 (Theorem 13, refereed twice); gcd(a, r) is composite and the top is a chain (Theorem 14, refereed once); at r = 10, a ≥ 30 (entry 377(c), refereed once, conditional).
- At a frozen class, x generates a free module over ℂ[ad P, ad Q] (Theorem L, refereed twice).

**(c) Obstructions to methods.**

- *Formal arguments at infinity*: the formal ramified (6,9) pair (Theorem 9, refereed once) satisfies every leading-order condition we know and the conclusion of Theorem 12(a), so a proof must use polynomial (at least unramified) coefficients.
- *Λ alone*: even granting Conjecture Φ, seven candidate trees have Λ = 0 (Part IV′, one referee).
- *Punctured line*: the pair in D(ℂ\*) shows that a proof must use the absence of a puncture.
- *Traces need a topped twist*: for untopped twists 1 can be a sum of commutators (Theorem 18(c), exact certificate).
- Further unrefereed obstructions (trace identities, Dixmier's classes, index counts, approximate roots) are in Part V. Lemma I alone holds in ℂ[x, 1/x][D].

**(d) The A₂ result** is a separate paper (see "How the work got here"); it says nothing about A₁.

**(e) What is not claimed.** No proof of the Dixmier conjecture for A₁: Conjecture C and the chain case are open. No counterexample and no candidate counterexample. No new excluded degree row: the row (50,75) used as a test bed is already excluded by the degree bound, and on the first open row (42,147) work is in progress, unrefereed; the row is not excluded. No human verification of any A₁ proof: "refereed" means rebuilt by an AI agent from the files. Several results are conditional on results refereed once (entries 313(b), 369(a), 371(a), 377, Lemma L5, the top-list lemma), and Theorems 14–18 and entries 376–384 are themselves refereed once; nothing from 9 December is formalised in Lean.

## What is new and what is not

Two literature agents checked, on 9 December, the claims listed in the table (Theorems 1, 2, 4, 8, Propositions 3, 5, Theorem C and Theorem L were not part of this check), assuming each known until not found. Their reports are unrefereed. **"Not found" means not found in the literature searched; it is not a claim of novelty.** The last column lists sources that the agents identified as relevant but did not open; any of them could change the verdict.

| Claim | Verdict | Closest published statement | Not yet opened |
|---|---|---|---|
| Theorem A | sharpens known | operator analogue of [Ch99, Thm 3.6]; ancestor [Jos75, Thm 4.2]. Rank and divisibility statements not found | Dixmier 1968 (not re-read) |
| Theorem R | known (cite) | [Jos75, Lemma 2.2, Cor. 3.5]; [GGV14, Thm 4.1] | — |
| Theorem 6 | sharpens known | plane list [GGHV17] (smallest (2, e) pair (42,147)); [GGV14, Cor. 7.4] gives 31. New only for (2g, eg), 16 ≤ g ≤ 20, e ≥ 7 | — |
| Transfer of Moh's bound (Prop. 7) | known (cite) | [AvdE06, Thm 7(1)]; also [T05, Prop. 7.1], [BKK05, Prop. 3]. Only arXiv v1 checked; degree notion to be matched | journal version of [AvdE06] |
| Theorem 9 | not found | ramified formal solutions classical for coprime orders | — |
| Theorem 10: string formula | known (cite) | [KH94, eq. (4.1)] | Bershadsky–Klebanov 1990, 1991 |
| Theorem 10: rest | not found | — | Jimbo–Miwa–Ueno |
| Theorem O | not found as stated | holonomicity [Bav24, Cor. 2] | Bitoun; van den Bergh |
| Theorem 11 | sharpens known | plane analogue [Ch99, Rem. 3.5(iv)] | — |
| Entry 349 (ten rows) | not checkable | no published A₁ row list | Segal–Wilson; Wilson |
| Theorem 12 | sharpens known | proof of [GGV14, Prop. 6.9]; [HPC, Prop. 3.2]; [HT, Prop. 3.9] | — |
| Theorem 13: r prime, gcd(a, r) = 1 | known (cite) | [HPC, Lemma 3.8, Thm 3.9] | — |
| Theorem 13: r = 4, 6, 8, 9 | not found | [HPC, Lemma 3.7] excludes some composite cases; [HT, Cor. 3.10] excludes tops that are not proper powers in the skew Laurent ring (see open question 4) | — |
| Proposition W (input) | known (cite) | [HT, Thm 3.7] | — |
| Lemma K of entry 374 (input) | follows from known | close to [HPC, Lemma 3.3], [HT, Prop. 3.1, Lemma 3.4] | — |
| Lemma I | follows from known | [Dix68]; [GGV14, Prop. 2.4] | — |
| Theorem G | same form as a known estimate; no Weyl-algebra version found | [SU04, Thm 3, Cor. 11] (commutative); [MLY08] (free associative); both read | Kuroda; Drensky–Yu |
| Edge equation | follows from known | [GGV14, Thm 2.11(1)] | — |
| Theorem 14 | not found (its weakest clause known) | gcd(a, r) ≥ 2 follows from [HT, Cor. 3.10, Thm 3.7] with [HPC, Prop. 2.11] (checked once); composite gcd, chain statement and finite element stronger than [HPC] | — |
| Theorem 15 | not found; technique known | approximate roots (Abhyankar–Moh) | Joseph 1975 (for a lemma) |
| Entry 377 | not found / not checkable | — | — |
| Theorem 16 | not found | descent step standard: D(ℂ\*)^{μ_m} = D(ℂ\*/μ_m) | — |
| Theorem 17: Lemma 1d | known (classical) | Frobenius theory (Ince) | Ince; Duistermaat–Grünbaum; Wilson |
| Theorem 17(b) | follows from known formalism | implicit in Luu–Schwarz | — |
| Theorem 17(c): landing | not found | — | — |
| Theorem 18: Proposition TE | follows from known | [EKRS21, Prop. 2.3]; [FSS03, Thm 2.1] | — |
| Theorem 18: the ring for m ≥ 2 | nearby realisation known; "regular at both ends" not found | m = 1: Beilinson–Bernstein; [Mus05, Lemma 7.1], [Hod93] | [Hod93] |
| Theorem 18: Lemma TW, certificate | not found | — | — |

## Part V. Where it stands

The Dixmier conjecture for A₁ is open. By the Corollary of Part IV and by Theorem 12 it is equivalent to each of two statements:

> No unit pair in A₁ has a frozen class at infinity.

> No operator P ∈ A₁ in C-form has a partner in A₁ (Conjecture C).

**The open problem is the chain case.** A C-form operator with a partner has composite D-order r ≥ 10, composite gcd(a, r) and a chain top (Theorems 13, 14). What remains, when p has a single root, is to exclude case CH-a of Proposition CH degree-free, and case CH-b when ψ has no simple root; the chain case with p having several roots is not reduced to Proposition CH. On (50,75) the expression in CH-a can be a polynomial, so the contradiction must come from interior coefficients; Theorems 16–18 show how this happens on that row, conditionally, and do not yet transfer to other rows.

**Smallest open cases.** A C-form P has total degree a + 2r. With Theorem 6 (deg P ≤ 41 generates) every (r, a) with a + 2r ≤ 41 is excluded. (10, 30) is the shape of the row (50,75), which the degree bound already excludes (a test of the mechanism only; see the honesty point of Theorem 15). With the tree list, the smallest open case is (r, a) = (12, 18), deg P = 42, on the row (42,147). At r = 10 the first open case is (10, 40). (The tree-list step reads Theorem 12(a) as giving one unramified frozen class with b = r and ν_η = a; this step has one checker.)

**In the language of frozen classes**, the smallest surviving tree is at orders (42,147). Of the 70 candidate trees with m ≤ 80 (the tree list and its table of frozen blocks are refereed twice), ten are excluded by the frozen-block argument of entry 349 (refereed twice, conditional on that list and table); by entry 369 (refereed once) the other 60 reduce to 37 two-factor rows; and the rows of maximal degree below 125 other than (72,108) are excluded by the degree bound (Proposition 7).

**Correction to the 8 December version.** Part V of that version said that "the smallest tree shapes that survive every condition we have are at orders (48,64) and (56,196)". This was wrong. (48,64) has maximal degree 64 < 101, so the degree bound excludes it; the tree at (56,196) is one of the ten rows excluded in entry 349. Unpublished drafts of this update also named r = 10, a = 30 as the smallest open C-form case; that was wrong too, for the reasons in "Smallest open cases" above. The correct statements are those two paragraphs.

**Under investigation (unrefereed).** One agent's claims, each awaiting a referee; none is a result.

- *Partners as roots* (2CH): every partner of a C-form P is the polynomial part of F(P^{1/g}), g = gcd(a, r), for a polynomial F; new only as packaging, it reproves the case gcd(a, r) = 1 in a few lines.
- *Dual form*: Conjecture C holds iff every C-form P admits a linear functional on A₁ that vanishes on [A₁, P] and equals 1 at 1; a reformulation, with no new content yet.
- *String-equation dictionary* for the descended pair of Theorem 16; the symmetry step for all coprime orders reduces to an integer-root statement for one determinant (checked at all 1292 tops).
- *Trace with a cuspidal far end*: an analogue of Theorem 18 for rings of operators preserving a monomial curve; it does not by itself reach the other 1291 tops.
- *Pairs in D(ℂ\*)*: a structure theory (pairs of D-order one are standard; a D-order reduction), conditional on entry 337.
- *The descent chain beyond (50,75)*: a ranked list of the gaps between Theorems 16–18 and Conjecture C; the principal one is a chain root of D-order greater than one.
- *Symmetry for chain tops*: a hand proof that for chain tops whose root has D-order one the symmetry after a gauge holds at every depth, with three exact examples showing that the symmetry principle fails without the chain hypothesis.
- *The row (42,147)*: work in progress (unrefereed); the mechanism of Theorems 16–18 does not carry over directly, and the row is not excluded.
- *Conjecture Z* (from the 8 December version, open): no unit pair in A₁ has positive top weights for P and Q with non-constant top x<sup>a</sup>g(θ); equivalently, no frozen class has a polynomial polar part. It is false in D(ℂ\*) and for the formal pair of Theorem 9 after a twist. If true it would exclude 51 of the 70 candidate trees, including (42,147). Exact searches find no solution for small orders (some rest on a Gröbner computation without a certificate).
- *A Painlevé I pair at a regular point* (8 December): a convergent unramified pair, not monic and not in A₁, with tops of the shape Conjecture Z excludes; so integer weights and convergence do not suffice for Conjecture Z.

**Open problems.** (1) The chain case, as above. (2) On (50,75), the 3-chain cases not covered by Theorem 16 (ψ = (z − a₁)³(z − a₂)², and ψ with a single root), and the other 1291 tops without entry 337. (3) The open (r, a) of the Scope of Theorem 14 not covered by Theorem 6 or the tree list, from (12, 18) on (at r = 10 from (10, 40)), and the r = 12 local classes with single-root p. (4) Second referees for Theorems 14–18 and entries 376–384; first referees for the items under investigation. (5) Does the string-equation form of the chain case match known results on string equations with non-coprime orders? (6) Novelty of Theorem 13 for r = 4, 6, 8, 9, and of Theorem 14.

**Approaches that failed, and why.** Each item names the reason; details are in the replay files. As of 8 December:

- *Leading-order conditions at infinity* (Theorem R, node conditions, residue and exponent-sum identities, commuting tops), *second-order (Fuchs, Chern-number) relations* and *integrality of frozen exponents*: all hold for the formal (6,9) pair of Theorem 9.
- *Stokes data and growth in a*: they see only |x| > R and cannot separate polynomial pairs from Painlevé I at a pole.
- *Genus of the centre curves P<sup>p</sup> = c*: the tree bounds the genus only from above, and the plane genus 0 and 1 theorems never apply to a surviving tree.
- *Plane constraints on dicritical series* (Chau's theorems transferred): implied by Theorem A above exponent −1; below −1 the data are fixed by p-curvature, not by the tree.
- *"Every dicritical is unramified"*: circular in its geometric form, false in its literal tree form.
- *Euler characteristic, index and rigidity of the (x, a) connection*; *global index identities on the x-line*: not functions of the tree, or consistent on all 70 candidate trees.
- *p-curvature, K-theory and Hochschild numbers of B ⊂ A₁, integrability, analytic continuation of exp(s·ad P)*: each also holds for A<sub>n</sub>, for formal pairs, or in completions on which A₁ does not act.
- *Repairing the last step of §6.2 of [Zh26] by showing a₀<sup>W</sup> ≠ 0*: Theorem C forces a₀<sup>W</sup> = 0.

From 9 December (unrefereed):

- *Trace and Hochschild identities* to kill the unit-node coefficient: each also holds in ℂ[x, 1/x][D], where a pair with a nonzero value exists.
- *Dixmier's classification of E*: E = Q² − P³ lies in Dixmier's class Δ₅ [Dix68, §9] for every unit pair, so it cannot separate. A literature agent places this next to Pan–Han [PH, Thm 3.8(6), Prop. 3.9], which are stated for their Ω-types; the translation into Dixmier's Δ-classes is ours.
- *Degeneration to the cusp*: [E₁, S] = S² gives only a theory of leading rows.
- *Euler-characteristic and index counts for the fibres of E*: intersection numbers with the image curve, blind to the covering degree.
- *Approximate-root tower on the chain case*: every leading-form condition at its end follows from those at the level of E\*\*; not covered: gcd(k, n) > 1.
- *"Every unit pair in D(ℂ\*) is standard"*: false (the (4, 6) pair of Part IV‴).

## Open questions about prior work

1. Is a formal pair like that of Theorem 9 known, for instance among solutions of string equations with ramified coefficients and non-coprime orders?
2. The string formula for Λ is known [KH94]. Are the rigidity of Λ, its vanishing on pairs with polynomial coefficients, or its values on non-coprime pairs known, for instance as a tau-function exponent?
3. Is Theorem O, A₁ as a flat connection on the eigenvalue plane via ad Q and ad P, or the reduction to frozen classes (Theorem 11 and its Corollary), known in the circle of Bavula's or Belov-Kanel–Kontsevich's work?
4. Is the equivalence with C-form (Theorem 12), or the corner squeeze (Theorem 14), known? By Han–Tan (arXiv:2210.00257v1, Cor. 3.10 with Thm. 3.7) and the uniqueness of Joseph's normal form (Han–Pan–Chen, Prop. 2.11), a C-form P can have a partner only if its top component y = x^a g_a(θ) has centraliser larger than ℂ[y]; an elementary computation (checked once by an AI referee) shows this holds iff y is a proper power Y^k, k ≥ 2, k | gcd(a, r), in the skew Laurent ring ℂ(θ)[x^{±1}; θ ↦ θ+1] — it need not be a power in A₁. So the clause gcd(a, r) ≥ 2 of the chain-top theorem follows from published results; the composite-gcd clause, the chain statement and the finite element do not.
5. For m ≥ 2, is the description of these rings as the operators regular at both ends of the line (Theorem 18) in Hodges' paper [Hod93] or in Crawley-Boevey–Holland's work? Musson's identification [Mus05, Lemma 7.1] is the closest statement we have read.

Proofs, referee reports and scripts with their exact outputs are available on request.

## Appendix: proof sketches

### Theorem 12

*Proof sketch.* (a) After the shear by z₂x the point (A, B) is a vertex of the support of P. At the first σ₁ < 1 where another support point ties, a form with k ≥ 2 distinct roots would need, by the integer clause of Theorem R, B(1 + σ₁)/(A + σ₁B) to be an integer ≥ 2, but it is ≤ 1; a form c(z − c″)^B forces σ₁ = 0, and a constant shear removes the tie. The same argument on (−1, 0) leaves no tie. So the class through z₂ has b = B and ν_η = A − B; Theorem A excludes ν_η = 0. (b) The linear map preserves all σ-forms for σ < 1; σ → −1 gives i − j ≤ A − B on the support, and GGV Lemma 6.7 bounds it by [0, A] × [0, B]. (c) A non-generating pair is lowered by automorphisms (GGV Prop. 6.9; entry 369(a)) while ℓ₁₁(P) is a power of one linear form; Theorem R at σ = 1 allows at most two factors; so one reaches a two-factor pair, which (a), (b) put in C-form. Conversely no generating pair has P in C-form (Lemma M, entry 371).

### Theorem 13

*Inputs.* **Proposition W** (a special case of Han–Tan [HT, Thm 3.7 and its proof]; we also have a hand proof): if P has a partner and D-order ≥ 1, then at every point s of the line P has a monomial (x − s)^i D^j with i < j, so λ never enters an edge polynomial at a finite point. **Lemma K of entry 374** (hand proof; not the Lemma K of Part IV′): if [Q, P] is a nonzero constant and ρ < 0 < σ, ρ + σ > 0, a degree-0 leading form of P is constant. **Theorem A0** (hand proof): Theorem A carried to a root x₀ of p; λ enters the local data at x₀ exactly when some path there has a unit node. **Global step** (the part of our entry 313(b) that is used, rebuilt by two referees, with stationary phase [Ar, Cor. 2.3; Sab, Thm. 5.1]): applied to the Fourier transform of a shear of P, which has constant leading coefficient, it forces the spectral parameter into an exponential factor at some root of p, which therefore carries a path with a unit node. Also Theorem R at a finite point (only at r = 8), and the **C-form lemma** (hand, rebuilt by both referees): every partner Q of a C-form P is in C-form, with (a_Q, r_Q) = (r_Q/r)(a, r).

*Proof sketch.* r = 1 follows from Prop. W and Lemma K alone. For r ≥ 2, with d = r/gcd(r, r_Q) ≥ 2, the global step forces a root of p carrying a path with a unit node. There every top-level edge polynomial of P is a d-th power ψ^d, and a convexity argument down to the unit node forces a root multiplicity μ with j_\* + d ≤ μ ≤ r − j_\*, where j_\* (a multiple of d) is the θ-degree of the lowest-weight row of P expanded at x₀; hence r ≥ 2j_\* + d ≥ 3d. This excludes all r ≤ 5 and every prime r (d = r). r = 6 and r = 9 have hand proofs (r = 6 by the author, rederived by the second referee; r = 9 by both referees), and three independent exact enumerations of local trees find no survivor there. For r = 8 the enumerations leave only partners with e = 1, which reduce by hand to r = 4. The case gcd(a, r) = 1 needs only the start of the argument and the commuting-tops condition.

### Theorem 14

*Proof sketch* (the author's steps as rederived by the referee). A centraliser lemma (Lemma C) shows that the homogeneous centraliser of the top is {cYⁿ}. In the D-order direction the leading forms of P and Q Poisson-commute, so Q is in C-form too. If k = 1, reduce E from the top, subtracting cP^iQ^j while the top weight exceeds νw_X; this stops at E\* with top weight ≤ νw_X. In the D-order direction Lemma I and the edge equation then force p = c(x − x₀)^{a+r} (first use of A₁). On the left edge of the Newton polygon at x₀ = 0 the edge forms of P and Q are dependent (GGV Thm. 2.11(2)), so both are powers of H = x^{−g}ψ(z), and ψ(0) = 0 because an element of A₁ has no support point x^wθ⁰ with w < 0 (second use of A₁). (Edges with g ≤ 0 are handled by Proposition W; the borderline case (d′ + e′)g = s is excluded by membership in A₁.) On that edge Lemma I for E\* is strict, contradicting the top bound, or tight, so deg e ≥ νM + #roots(ψ) while deg e ≤ νM + 1; then ψ = z^M and the edge is a point: contradiction. If e′ = 1, a descent through partners in C-form of smaller top weight ends at a case with d′, e′ ≥ 2.

*Example for Proposition CH.* The edge equation alone cannot rule out CH-a: with ν = 1, s/g = 3/2, ψ = z(z − 1), e = 2z²(z − 1)²(2z − 1) = −ψ^{5/2}∫ψ^{−3/2}dz is a polynomial.

### Theorem 15

*Proof sketch.* Reduce E = Q² − P³ from the top to E\* = E − c₁₁PQ − c₂₀P² − c₀₁Q − c₁₀P − c₀₀, which satisfies [E\*, P] = 2λQ − λc₁₁P − λc₀₁. By a commuting-top lemma (x^w h commutes with the top of P iff 15 | w and h is the matching product of shifts of f, or f is a 3-chain and 3 | w), the reduction reaches weight ≤ 15 unless f is a 3-chain with a polynomial partial product. At the bottom, the grade −15 part of [E\*, P] is 2λc_Q ψ³ ≠ 0, which forces the lowest form e of E\* to have grade −9 and degree ≤ 6; e solves −10 e′ψ + 18 e ψ′ = 2λ′ψ², λ′ ≠ 0, so ord e = μ + 1 at each root of multiplicity μ and deg e ≥ 5 + #roots(ψ) ≥ 7 when ψ has two or more roots: contradiction. With a simple root the 3-chain reduction stops at weight 27 (n = 9); within each family shape a degree-9 bottom solution with λ ≠ 0 exists exactly at the family parameters (other quintic shapes not checked by the referee). By-products: f with two or more poles is impossible, and λ = 3N³/8 on the unit edge, with the unit-node coefficient N a coefficient of E (edge forms normalised as in entry 377; that identification not rechecked by the referee). The referee's witness for sharpening the conclusion to the partial-product condition: f with roots 0, 153, 306, 459, 612 is a polynomial 3-chain that the argument still excludes.

### Local structure at the roots of p

**Local structure at the roots of p (entries 376–384).** Each item is a hand proof with exact checks, **refereed once**; several are conditional on the r = 10 local trees (377) and on the inputs of Theorem 13. At every root x₀ of the leading coefficient p_m of P, res_{x₀}(p_{m−1}/p_m) = m·ord_{x₀}(p_m)/2 (our Theorem S, entry 350, carried to a finite point; Theorem S itself is not stated in this note); this is false in ℂ[x, 1/x][D], so it uses A₁; and a partner in A₁ exists iff local partners at 0 and at ∞ exist and their difference lies in a sum of centralisers (376). For r = 10 two local families survive at the root carrying the unit node (A and C, the latter with two variants, C44 and C422; with the bottom form of P at the root equal to c_Pψ², ψ = z(z − 1)³(z − ζ), 3ζ² − 7ζ + 7 = 0 for A; z(z − 1)²(z − ζ)², ζ² − 3ζ + 1 = 0 for C44; z(z − 1)²(z − β₁)(z − β₂), β₁ + β₂ = 3, β₂² − 3β₂ + 3 = 0 for C422), every r = 10 survivor has a ≥ 30, and on (50,75) p = c(x − x₀)⁴⁰; for r = 12, seven classes with d = 2 and one with d = 3 survive, patterns with three or more free roots not covered (377). If P agrees with a square S² down to low rows, the unit-node coefficient vanishes (Theorem SU); on (50,75) this excludes the three families for generic polynomial tops f (378, 380). When p is a single power, the two-ended condition gives nothing new (Lemma DD, 379). The unit-node coefficient is a residue of a level form of P^{1/2} (Theorem RN), and for C44 and C422 (A only in part) P^{1/2} has no θ^{−n} term below level 7 (381, 383). For seven r = 10, 12 classes with single-root p and polynomial top f, a partner forces two roots of f to be "resonant" (382). Entry 384 is a degree-free residue calculus for the level root of P.

## References

- [Alp26] L. Alpöge, counterexample to the Jacobian conjecture in dimension three, announced 19 July 2026; original example: https://github.com/MMVFIRM/alpoge-fable-jacobian-counterexample.
- [AvdE06] K. Adjamagbo, A. van den Essen, *On the equivalence of the Jacobian, Dixmier and Poisson Conjectures in any characteristic*, arXiv:math/0608009v1 (2006), Thm 7(1), with Notations 7 (only v1 checked).
- [Ar] D. Arinkin, *Fourier transform and middle convolution for irregular D-modules*, arXiv:0808.0699, Cor. 2.3 and §3.3 (read at source by two referees).
- [Bav24] V. V. Bavula, *Holonomic modules and 1-generation in the Jacobian Conjecture*, C. R. Math. Acad. Sci. Paris 362 (2024), 731–738.
- [BCS14] A. Bostan, X. Caruso, É. Schost, *A fast algorithm for computing the characteristic polynomial of the p-curvature*, arXiv:1405.5341 (2014).
- [BKK05] A. Belov-Kanel, M. Kontsevich, *The Jacobian Conjecture is stably equivalent to the Dixmier Conjecture*, arXiv:math/0512171v2 (2005); Moscow Math. J. 7 (2007).
- [CND] P. Cassou-Noguès, D. Daigle, arXiv:1906.08614, Def. 1.1 and Rem. 1.4.
- [Ch99] Nguyen Van Chau, *Non-zero constant Jacobian polynomial maps of ℂ²*, Ann. Polon. Math. 71 (1999).
- [Dix68] J. Dixmier, *Sur les algèbres de Weyl*, Bull. Soc. Math. France 96 (1968), 209–242.
- [EKRS21] P. Etingof, D. Klyuev, E. Rains, D. Stryker, *Twisted traces and positive forms on quantized Kleinian singularities of type A*, SIGMA 17 (2021), 029; arXiv:2009.09437.
- [FSS03] M. A. Farinati, A. L. Solotar, M. Suárez-Álvarez, *Hochschild homology and cohomology of generalized Weyl algebras*, Ann. Inst. Fourier 53 (2003), 465–488.
- [Gao26] Gao, arXiv:2608.00222 (account of Alpöge's map and higher-dimensional maps).
- [GGV14] J. A. Guccione, J. J. Guccione, C. Valqui, *The Dixmier conjecture and the shape of possible counterexamples*, J. Algebra 399 (2014), 581–633; arXiv:1111.6100v3.
- [GGV-II] J. A. Guccione, J. J. Guccione, C. Valqui, *The Dixmier conjecture and the shape of possible counterexamples II*, arXiv:1205.6827.
- [GGV16] J. A. Guccione, J. J. Guccione, C. Valqui, *On the shape of possible counterexamples to the Jacobian Conjecture*, arXiv:1401.1784v3 (2016).
- [GGHV17] J. A. Guccione, J. J. Guccione, R. Horruitiner, C. Valqui, *Some algorithms related to the Jacobian Conjecture*, arXiv:1708.07936 (2017).
- [GGHV22] J. A. Guccione, J. J. Guccione, R. Horruitiner, C. Valqui, *Increasing the degree of a possible counterexample to the Jacobian Conjecture from 100 to 108*, arXiv:2204.14178 (2022).
- [HPC] G. Han, Z. Pan, Y. Chen, *Normal forms of elements in the Weyl algebra and Dixmier Conjecture*, arXiv:2407.11291 (2024); Prop. 2.11, Prop. 3.2, Lemmas 3.3, 3.7, 3.8, Thm. 3.9.
- [Hod93] T. J. Hodges, *Noncommutative deformations of type-A Kleinian singularities*, J. Algebra 161 (1993), doi:10.1006/jabr.1993.1219 (not opened by us).
- [HT] G. Han, B. Tan, *Some progress in the Dixmier Conjecture*, Comm. Algebra 52 (2024), 2033–2051 (Thm 3.7 cited as published); arXiv:2210.00257 (Cor. 3.10 cited from v1; printed numbering unconfirmed).
- [Jos75] A. Joseph, *The Weyl algebra — semisimple and nilpotent elements*, Amer. J. Math. 97 (1975), 597–615.
- [KH94] I. R. Klebanov, A. Hashimoto, *Non-perturbative solution of matrix models modified by trace-squared terms*, arXiv:hep-th/9409064 (1994), eq. (4.1).
- [LT] N. Lauritzen, J. F. Thomsen, *Two properties of endomorphisms of Weyl algebras*, arXiv:1508.02499 (2015).
- [Long] C. D. Long, *An Explicit Counterexample to the Rank-Two Poisson Conjecture*, arXiv:2608.23777.
- [ML84] L. Makar-Limanov, *On automorphisms of Weyl algebra*, Bull. Soc. Math. France 112 (1984), 359–363.
- [MLY08] L. Makar-Limanov, J.-T. Yu, *Degree estimate for subalgebras generated by two elements*, J. Eur. Math. Soc. 10 (2008), 533–541.
- [Moh83] T. T. Moh, *On the Jacobian conjecture and the configurations of roots*, J. reine angew. Math. 340 (1983).
- [Mus05] I. M. Musson, *Noncommutative deformations of type A Kleinian singularities and Hilbert schemes*, J. Algebra 293 (2005), 102–129; arXiv:math/0504543, Lemma 7.1.
- [PH] Z. Pan, G. Han, *Types of elements in non-commutative Poisson algebras and Dixmier Conjecture*, arXiv:2503.12000.
- [Sab] C. Sabbah, *An explicit stationary phase formula for the local formal Fourier–Laplace transform*, arXiv:0706.3570, Thm. 5.1 and (5.8)–(5.10) (read at source by two referees).
- [SU04] I. P. Shestakov, U. U. Umirbaev, *Poisson brackets and two-generated subalgebras of rings of polynomials*, J. Amer. Math. Soc. 17 (2004), 181–196, Thm 3 and Cor. 11.
- [T05] Y. Tsuchimoto, *Endomorphisms of Weyl algebra and p-curvatures*, Osaka J. Math. 42 (2005), 435–452.
- [VGG13] C. Valqui, J. A. Guccione, J. J. Guccione, *A differential equation for polynomials related to the Jacobian conjecture*, Pro Mathematica 27 (2013), 83–98; arXiv:1310.8249.
- [Zh26] A. Zheglov, *The Conjecture of Dixmier for the first Weyl algebra is true*, arXiv:2410.06959v5 (January 2026).
