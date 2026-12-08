---
title: "The Dixmier conjecture for the first Weyl algebra: a research update"
subtitle: "What has been established, what failed, and what is still open"
author: "Daniil Kiselev"
date: "8 December 2026"
lang: en
---

## How to read this note

This note summarises work done since 3 December 2026 on the Dixmier conjecture for the first Weyl algebra A₁ and on the plane Jacobian conjecture. A separate paper ([a2-weyl-self-embedding](https://github.com/DaniilKi/a2-weyl-self-embedding)) gives an explicit non-surjective endomorphism of the second Weyl algebra A₂. Most of this note concerns the case that example leaves open, A₁.

I am not a specialist, and I do this work with AI agents. Every statement below carries its status, in one of these forms:

- *hand proof*: a written proof, usually with exact computer checks (rational or algebraic-number arithmetic);
- *refereed once* or *refereed twice*: one or two independent AI agents rebuilt the proof from the written files alone and re-ran their own exact checks;
- *formalised in Lean 4*: kernel-checked;
- *not yet refereed*.

**All refereeing so far is by independent AI agents. No human has checked any of these proofs.** Where I write "we found no source", the search covered our local library of papers and, for some items, a web search by an agent; it is not a claim of novelty. I can send the full proofs and the scripts for any item.

## Part I. The plane Jacobian side: what is new

The link to A₁ is the theorem of Tsuchimoto and of Belov-Kanel and Kontsevich: JC<sub>2n</sub> implies DC<sub>n</sub>, so the plane Jacobian conjecture implies the Dixmier conjecture for A₁ [T05, BKK05, Thm 1].

**Theorem 1 (rational fibre).** Let k be algebraically closed of characteristic 0, and let F, G ∈ k[x, y] have Jacobian determinant a nonzero constant. If F is a field generator (k(F, t) = k(x, y) for some t), then (F, G) is an automorphism of k[x, y].

*Status:* hand proof, rebuilt line by line once. Formalised in Lean 4 with Mathlib: the whole import closure was rebuilt from source, only the standard axioms are used, and a kernel replay of all modules passes. Two AI referees checked the Lean work, one for fidelity to the hand proof and one for the clean rebuild. The equivalence "field generator ⟺ generic fibre of genus 0" is cited from Cassou-Noguès and Daigle [CND], not formalised. We found no proof of this statement in print. Chau's preprint arXiv:0804.3172v3, §5, calls the case of one rational coordinate open; two printed sources assert the statement, but each traces back to a replaced preprint or to a conjecture.

**Theorem 2 (genus one).** Let (F, G) be a Keller pair over ℂ that is not an automorphism, with generic F-fibre of genus 1. Let r<sub>f</sub> be the number of places at infinity of the generic F-fibre.

- If every finite fibre of F is reduced, then r<sub>f</sub> ≥ 12.
- Without that hypothesis, r<sub>f</sub> ≥ 7, and in fact r<sub>f</sub> ≥ 8.

*Status:* hand lemmas on the relatively minimal elliptic surface, with exhaustive exact lattice enumerations. The bound 12 is refereed twice. The bound 7 is refereed twice at every step, but only inside a stated computational model: a list of configuration lemmas proved in the project and used as filters, plus a few cited inputs that were not re-proved. The bound 8 is refereed once. Not checked for novelty.

**Proposition 3 (boundary values).** For a plane Keller map that is not an automorphism, in every polynomial coordinate system of the target a generic line meets the non-proper set in at least three points.

*Status:* hand proof with exact checks, refereed once. Part of it follows from Chau [Ch99, Thm 4.6].

## Part II. The first Weyl algebra: definitions

Let A₁ = ℂ⟨x, D⟩ with Dx − xD = 1. A **unit pair** is (P, Q) with [Q, P] = QP − PQ = 1. It defines the endomorphism x ↦ P, D ↦ Q, which is injective because A₁ is simple. Dixmier's question [Dix68, Problème 11.1] is whether every unit pair generates A₁.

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

## Part III. The first Weyl algebra: established results

**Theorem 4 (irreducibility at infinity implies generation).** Let P, Q ∈ A₁ with [Q, P] = 1, P monic in D of order m ≥ 1. If P − a is irreducible in ℂ((1/x))[D] for one a ∈ ℂ, then P and Q generate A₁.

*Idea of proof.* Spread the coefficients over a finitely generated ℤ-algebra and reduce modulo a Zariski-dense set of maximal ideals. In characteristic p the characteristic polynomial of the p-curvature of A₁/A₁(P − a) is P<sup>p</sup> − a<sup>p</sup> (Bostan–Caruso–Schost [BCS14]), and irreducibility at infinity survives reduction. So the fibre P<sup>p</sup> = a<sup>p</sup> of the centre map (P<sup>p</sup>, Q<sup>p</sup>), which is a plane Keller map once p is larger than the product of the degrees, is an affine line. By Belov-Kanel–Kontsevich [BKK05], an affine line in a fibre at a dense set of primes forces generation.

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

*Status:* hand proof, refereed twice. With a generic frame, the same proof gives lattice conditions on the tree (integrality of the exponents and of the node data, full Galois orbits of roots with equal multiplicities); these are also refereed twice. **Prior work:** this is the operator analogue of Chau's analysis of Newton–Puiseux series at infinity for plane Keller maps [Ch99, Main Lemma 3.3, Thm 3.6]. His dicritical series correspond to our frozen classes, and his formula for ν is the same. The one-step similarity of leading forms is classical [Dix68; GGV14]. New here are only the operator setting with formal coefficients and the consequences listed.

**What Theorems 4 and A give together.** A non-generating unit pair with P monic has either a frozen class, or only moving classes lying in at least two Galois orbits. We call the first alternative *the frozen branch*. The second alternative is excluded for m ≤ 60 by the enumeration behind Theorem 6. In general it is excluded by Theorem 11 below (Part IV).

**Proposition 5 (commuting tops at a frozen leaf).** At a frozen class with ν<sub>P</sub> = dκ, the top components x<sup>dκ</sup>A(θ) and x<sup>eκ</sup>B(θ) of the sheared P and Q commute if and only if A(θ + eκ)B(θ) = B(θ + dκ)A(θ). Group the roots of A and B into cosets of κℤ, and record each coset C by multiplicity polynomials α<sub>C</sub>(t), β<sub>C</sub>(t). The condition then holds if and only if

  α<sub>C</sub> = [d]<sub>t</sub>·π<sub>C</sub>,  β<sub>C</sub> = [e]<sub>t</sub>·π<sub>C</sub>,

for an integer Laurent polynomial π<sub>C</sub> such that both products have non-negative coefficients. Here [k]<sub>t</sub> = 1 + t + … + t<sup>k−1</sup>. The polynomial π<sub>C</sub> may have negative coefficients, for example 1 − t + t², so commuting tops need not be powers of a common element. Solutions exist for every κ > 0 and every rank.

*Status:* hand proof, refereed once. Consequence: the leading data at a frozen leaf are never contradictory by themselves.

**Theorem R (exactness at nodes).** Let u > −1 be rational and P ∈ 𝔻 with leading form x<sup>δ</sup>φ(z) for the weight u, δ ≠ 0. If some Q ∈ 𝔻 has [Q, P] = 1, then φ<sup>s</sup>dz is exact, s = −(1 + u)/δ. Equivalently, there is g ∈ ℂ[z, 1/φ] with δφg′ − (1 + u)gφ′ = δφ. This holds after every shear, at every node.

*Idea of proof:* a trace on a weighted symbol algebra kills commutators, and P<sup>s</sup> commutes with P, so trace(P<sup>s</sup>) = trace(P<sup>s</sup>[Q, P]) = 0. For Laurent-polynomial coefficients and δ > 0 this is Guccione–Guccione–Valqui [GGV14, Thm 4.1, eq. (4.1)]; the extension to formal coefficients is ours. An immediate corollary: if s is an integer and φ has at least two distinct roots, the node is impossible. We also transferred to A₁ a node condition of Guccione–Guccione–Valqui [GGV16, Cor. 7.2] (a divisibility between the denominators and the root multiplicities of nested nodes).

*Status:* both refereed twice.

**Theorem 6 (low orders).** Let P be monic in D of order m ≤ 41 with coefficients in ℂ((1/x)) (no ramification), and suppose P has a mate of any order. Then P − a has no frozen class. Hence every unit pair in A₁ with deg P ≤ 41 generates A₁.

*Status:* m = 6 by hand. The other orders follow by exhaustive exact enumeration of trees under Theorem A, Theorem R and the unramified lattice conditions; the search is finite over all mate orders by proof, not by a cut-off. Refereed once, with an independent enumerator agreeing tree by tree. The first order that the method leaves open is m = 42 with mate order 147. **Novelty is small:** the gcd bound of Guccione–Guccione–Valqui with Euclidean descent already gives 31.

**Proposition 7 (degrees below 125).** Let (P, Q) be a non-generating unit pair in A₁ with Bernstein degrees (a, b) and max(a, b) < 125. Then (a, b) is (72,108), (108,72) or (108,108). If neither degree divides the other, {a, b} = {72, 108}.

*Status:* refereed once. **What is imported:**

- A non-automorphism of A₁ with degrees (a, b) gives a non-invertible plane Keller map of degrees exactly (a, b). This is our transfer, run on Belov-Kanel–Kontsevich's argument [BKK05, §4]; refereed once.
- The plane exclusions of Moh [Moh83] and Guccione–Guccione–Horruitiner–Valqui [GGHV17, GGHV22].
- A reduction lemma (refereed once) showing that their minimality hypothesis can be dropped.

Using only conditions proved inside A₁, twelve degree pairs below 125 remain open. At degrees (72,108) our tree conditions reduce the possible trees at infinity from 2602 to two (refereed twice for the final count).

**Theorem 8 (no frozen sub or quotient; finite poles).** Let [Q, P] = 1 in A₁, P monic in a generic frame.

- **(FL)** M<sub>a</sub> = A₁/A₁(P − a) has no submodule and no quotient all of whose formal factors at infinity are frozen.
- **(F)** For a monic pair with coefficients in ℂ[x, 1/x] or ℂ(x), every class at a finite point is frozen (the leading coefficient has local degree 2m there, and every class has ν ≥ κ − m).
- For such rings, and for convergent unramified series at ∞, a frozen class at ∞ requires m, n ≥ 42.

*Status:* hand proofs, refereed once each. No example tests (FL), since no monic pair with a frozen class at infinity and polynomial coefficients is known.

**Theorem 9 (a formal monic pair with a frozen class).** There are P, Q ∈ ℚ((x<sup>−1/3</sup>))[D] with:

- P monic of order 6, with no D⁵ term;
- Q = (L⁹)<sub>+</sub> + (49389/4)(L⁶)<sub>+</sub> − 123840(L³)<sub>+</sub> + c₀, where L = P<sup>1/6</sup>;
- [Q, P] = ε = −489862934387/24 (rescale Q to get 1);
- the following tree at infinity. The top root form of P is (z − z₁)(z − z₂)² with z₁ = −2z₂. Through z₁ there is a frozen class with path −2x, (b, ν) = (2, 2) for P − a and every a, and (3, 3) for Q. Through z₂ there is a unit node at σ = −4/9 carrying four moving classes of rank one.

*"Certified" means:* the commutator was checked exactly over ℚ by direct multiplication on the first 80 graded pieces of the weight filtration. In addition, the linearised equation of each further piece has determinant C(k − 30)²(k − 33)²(k − 36)²(k − 39)(k − 42), C ≠ 0. A hand extension lemma shows that a pair exact through piece 78 or beyond, with no root of this determinant beyond, extends to a full formal pair with the same tree. A second pair on another branch of the same tree is certified in the same way.

*Status:* computer-assisted with hand lemmas; refereed once (the referee rebuilt the level operator in its own engine). Convergence was not examined.

**Consequence.** This pair satisfies Theorem A, the lattice conditions, Theorem R in all its forms, both node conditions and every residue condition we know. **So no condition valid for formal ramified pairs can exclude the frozen branch for monic P.** A proof must use unramified, and in the end polynomial, coefficients.

**Theorem 10 (an invariant that vanishes on polynomial pairs).** Let P be monic of order m with coefficients in ℂ((x<sup>−1/h</sup>)), let Q be a differential operator, and suppose [Q, P] = ε ≠ 0. Put L = P<sup>1/m</sup> and let τ be the Adler residue trace: the coefficient of x<sup>−1</sup>D<sup>−1</sup>. Define

  Λ = −τ(x·L).

Then:

1. Λ is unchanged under every first-order deformation with h fixed, P monic and Q differential. It is also invariant under x ↦ λx and x ↦ x + c. The differential mate is essential: D² + c·x<sup>−2</sup> has a pseudo-differential mate, and its Λ = −c/2 moves.
2. Λ is the same for P, for Q, and for every monic element of the algebra they generate.
3. Λ = 0 whenever the coefficients are polynomial. It is also 0 for every monic P of order ≤ 41 over ℂ((1/x)) with a differential mate.

*Values:*

- For Q = (L<sup>n</sup>)<sub>+</sub> (string equations), Λ = −(m − 1)(n − 1)/(24(m + n − 1)). This is checked exactly for (m, n) = (2,3), (2,5), (2,7), (2,9), (3,4), (3,5), (3,7), (4,5), (4,6), (4,7), (5,6). Painlevé I gives −1/48.
- On the two certified (6,9) pairs of Theorem 9, Λ = 1/36 and Λ = −35/36. So Λ is not a function of the bare tree. The two branches differ in their frozen exponents ({−1, −2} against {0, −3} for P).

*Status:* hand proofs and exact computation, refereed once. Λ is the coefficient of log x in log τ (the tau function). The string formula is probably the known genus-one constant of the (m, n) minimal model; we did not open that source.

**About §6.2 of Zheglov's preprint [Zh26] (a question, not a refutation).** In §6.2 the shear x ↦ x + ∂<sup>N</sup> is applied. By our computation, the constant a in the component (dn·Γ₁ + a)∂<sup>…</sup> is not independent of N. With the paper's conventions it equals a₀ + N·dn(dn − 1)/2, from normal ordering, and the analogous constant b equals b₀ + N·M̃(M̃ + 1)/2. With these values the N² terms cancel, and the remaining N-dependence of the final expression is proportional to a₀<sup>W</sup>, the coefficient of x<sup>dn−1</sup>y<sup>ln−1</sup> in the Weyl symbol of P<sub>n</sub>.

Separately we prove (*Theorem C*, from HH₁(A₁) = 0 and the residue trace) that for any operator P ∈ A₁ with a mate, coefficient 1 at a corner x<sup>K</sup>∂<sup>J</sup> of its support, (K, J) ≠ (1, 1), we have a₀<sup>W</sup> = u·v. Here u and v are the coefficients of x<sup>K−1</sup>∂<sup>J</sup> and x<sup>K</sup>∂<sup>J−1</sup>. For the operators P<sub>n</sub> of §6.2, v = 0, so a₀<sup>W</sup> = 0. In normal ordering this is the statement that the coefficient at (p − 1, L − 1) of a polynomial pair with corner (p, L) equals pL/2.

If our reading of the conventions is right, this is the exact value of the second coefficient on the highest diagonal, and the last step of §6.2 does not give a contradiction. We have not checked §§2–5 or other ways to finish.

*Status:* the shear constants are exact computations by four independent codes; the cancellation and Theorem C are each refereed once.

## Part IV. The reduction (8 December 2026)

**Notation.** N = Σ |ν<sub>c</sub>| over the moving classes of P − a. F<sub>P</sub> = Σ b<sub>c</sub>ν<sub>c</sub> over the frozen classes, and F<sub>Q</sub> likewise for Q. Put

  r = N + (e/d)F<sub>P</sub>.

This is an integer read off the tree, with r ≥ N and equality if and only if there is no frozen class (hand proof, refereed once). In this part B = ℂ⟨P, Q⟩ denotes the subalgebra generated by a unit pair, and P is taken with constant leading coefficient, which a linear change of variables always achieves.

**Theorem O (A₁ as a flat bundle on the eigenvalue plane).** Make A₁ a module over ℂ[u, v] by u·X = PX and v·X = XQ, and put ∂<sub>u</sub> = ad Q, ∂<sub>v</sub> = −ad P. For every unit pair:

- A₁ is a free ℂ[u, v]-module of finite rank r (the r above), and (∂<sub>u</sub>, ∂<sub>v</sub>) is a flat algebraic connection on it;
- dim A₁/((P − a)A₁ + A₁(Q − c)) = r at every point (a, c), so there is no singular curve;
- r = 1 if and only if P and Q generate A₁.

Finiteness is Bernstein's lemma for B ⊗ B<sup>op</sup> ≅ A₂, as in Bavula [Bav24, Thm 3, Cor 2]. Coherence comes from the constancy of an Euler characteristic (Deligne's index formula and Theorem A). Freeness is Quillen–Suslin.

*Status:* two independent derivations; refereed once, holds with corrections to wording; the controls were recomputed by the referee with its own code (tame pairs give rank 1; the non-unit pairs (x², D) and (x, D²) give 2). The referee rebuilt r = 393 for the tree at (48,64) by hand. The classical inputs (Levelt–Turrittin, Deligne's index formula) were cited, not re-derived. We found no source for the statement.

**Theorem 11 (no frozen class implies generation, all orders).** Let [Q, P] = 1 in A₁. If P − a has no frozen class at infinity, then P and Q generate A₁.

*Proof idea.* On the line v = c the connection of Theorem O has irregularity e(d + e)F<sub>P</sub>/d², and on u = a it has irregularity (d + e)F<sub>P</sub>/d. If F<sub>P</sub> = 0 the horizontal sections are polynomial on every line of both families, hence polynomial. That gives r independent algebraic horizontal sections; these centralise B, and the centraliser of B is ℂ, so r = 1. A second proof avoids Theorem O: in characteristic p the pair generates if and only if the induced map of centres is finite for a Zariski-dense set of maximal ideals of the coefficient ring, and without a frozen class a coordinate function has a pole at every place at infinity.

*Status:* each proof refereed by two independent agents, with corrections (the compactification must be ℙ¹×ℙ¹ with both families of lines). No single chain has every link checked twice, because Theorem O has one referee. This replaces the earlier restriction to m ≤ 60.

**Corollary (the reduction).** The Dixmier conjecture for A₁ holds if and only if no unit pair in A₁ has a frozen class at infinity.

**Equivalent forms.** For a unit pair, each of the following is equivalent to generation.

- *Classical* [Dix68, 4.2, 6.6, 9.1]: ad P is locally nilpotent on A₁; equivalently (ad P)<sup>k</sup>x = 0 for some k. This is not new.
- *Division form* (given Theorem O; refereed once): A₁ = ℂ + PA₁ + A₁Q; equivalently A₁ = ℂ[P] ⊕ A₁Q. In general r − 1 = dim A₁/(B + PA₁ + A₁Q).
- *Frozen number as a fibre* (refereed once): for c′ ≠ c, dim A₁/((Q − c′)A₁ + A₁(Q − c)) = F<sub>Q</sub>. So generation is equivalent to A₁ = (Q − c′)A₁ + A₁(Q − c).
- *Support* (refereed once): ad P and ad Q commute, and A₁ as a module over ℂ[ad P, ad Q] is the Fourier transform of the module of Theorem O. Generation holds if and only if its support lies in a line, if and only if the support is the origin.
- *Same fraction field*: Frac B = Frac A₁. This is known, for every A<sub>n</sub> [LT, Thm 4.3], together with flatness of A<sub>n</sub> over the image [LT, Thm 2.6]. We rederived it for A₁ before finding the source.

**A model outside A₁.** In D(ℂ\*), with y = x², the pair P = ∂<sub>y</sub> + y, Q = (∂<sub>y</sub> − y)/2 satisfies [Q, P] = 1 and does not generate. The analogue of Theorem O holds with rank 4, and the pair has no frozen class. The step of Theorem 11 that fails is an Euler characteristic on the x-line: it is 1 on ℂ and 0 on ℂ\*. So the proof of Theorem 11 uses the absence of a puncture at exactly one place.

**Three settings where the statement fails, for three different reasons.**

- *D(ℂ\*), the pair above:* the puncture changes an Euler characteristic; there is no frozen class.
- *Formal ramified pairs (Theorem 9):* a genuine frozen class.
- *A₂:* the example of the A₂ paper; flatness and the fraction-field criterion still hold there.

Any proof that polynomial pairs have no frozen class must fail in the second setting. Arguments about the Weyl algebra as an abstract ring tend to hold in the third.

## Part IV′. Earlier partial results on the frozen branch

**Conjecture Φ.** For a frozen class F, write ν<sub>F</sub> for its ν and ρ<sub>F,i</sub> for its exponents (the roots of A(θ), with their mean). Then

  Λ = r/24 − Σ<sub>F</sub> Σ<sub>i</sub> (ρ<sub>F,i</sub> − mean<sub>F</sub>)² / (2ν<sub>F</sub>).

*Status:* it fits every computed case, and those tests were refereed. It is proved, not yet refereed, for m = 2 (any h and n, where Λ = r/24) and for orders (m, 2) with m odd. The frozen term was fitted on classes with ν = b only.

**Reachability (one referee: holds with corrections).** Assume Φ and that the frozen exponents are integers. Then Λ = 0, which every polynomial pair satisfies, excludes both candidate trees at degrees (72,108). It also excludes 63 of the 70 candidate trees of monic unramified order m ≤ 80 that survive the leading-order conditions. However, seven trees, at orders (56,196), (60,210), (64,224), (70,245), (72,252), (75,125) and (80,280), have Λ = 0 with regular integer exponents. **So Λ alone cannot prove the conjecture.**

The referee's caveat: Φ has been tested only where every frozen class has ν = b. Off that case, 64 of the 70 rows, including all four named trees, use an untested normalisation of the frozen term.

**Lemma K (one referee: holds in corrected form).** For unramified coefficients, let a frozen class have regular ranks (dw, ew) in P and Q.

- Its exponents lie in at most w residue classes mod ℤ.
- If w = 1, its formal solutions have no logarithms.
- For w ≥ 2, the absence of logarithms is open, and leading data cannot decide it.

**Lemma S (one referee: holds under the no-logarithm hypothesis, so unconditionally when w = 1).** The joint frozen solutions of P̂y = ay, ∂<sub>a</sub>y = −Q̂y (P̂, Q̂ the sheared operators) never have coefficients polynomial in a. The operator Q̂ + ∂<sub>a</sub> acts on the polynomial-in-a solution basis by a polynomial matrix M(a). Its leading part has determinant c·a<sup>k</sup> with c ≠ 0, and the resulting connection in a has slope (d + e)/d at a = ∞.

## Part V. Where it stands

The Dixmier conjecture for A₁ is open. By the Corollary of Part IV, one statement remains:

> No unit pair in A₁ has a frozen class at infinity.

Theorem 9 shows that a proof must use polynomial, or at least unramified, coefficients. The family at (56,196) shows that it must use more than Λ. The smallest tree shapes that survive every condition we have are at orders (48,64) and (56,196), out of 70 candidates with m ≤ 80.

**In progress, not refereed.** These are working statements and may change.

- *Conjecture Z.* Give x weight 1 and D weight −1, and let x<sup>a</sup>g(E), E = xD, be the top-weight part of P. Conjecture: no unit pair in A₁ has positive top weights for P and Q with g non-constant. Equivalently, no frozen class has a polynomial polar part. It is false in D(ℂ\*) and for the formal pair of Theorem 9 after a twist, whose tops are 81x²(E+1)(E+2) and 729x³(E+1)(E+2)(E+3). If true it would exclude 51 of the 70 candidate trees, including (48,64) and (56,196); the other 19 have only ramified frozen blocks. By exact computation the polynomial system has no solution for these top shapes with orders up to (2,3), and for monic P up to (4,6); some of these runs rest on a Gröbner computation without a certificate.
- *A Painlevé I pair at a regular point.* P = ∂<sub>y</sub>² + u, Q = ∂<sub>y</sub>³ + (3/2)u∂<sub>y</sub> + (3/4)u′ with u″ = 4y − 3u² regular at y = 0, read in x = −1/y, is a convergent unramified pair with [Q, P] = 1 and tops x²E(E+1), x³E(E+1)(E+2). It is not monic in D and not in A₁. So integer weights and convergence do not suffice for Conjecture Z; a proof must use the constant leading coefficient or polynomiality.
- *Theorem L (referee in progress).* If a unit pair has a frozen class, then x generates a free module over ℂ[ad P, ad Q]. With Theorem 11: a pair generates if and only if f(ad P, ad Q)·x = 0 for some non-zero polynomial f.

**Approaches that failed, and why:**

- *Leading-order conditions at infinity* (Theorem R, node conditions, residue and exponent-sum identities, commuting tops). Each holds for the formal (6,9) pair of Theorem 9, so none can exclude the frozen branch.
- *Stokes data and growth in a.* The argument sees only |x| > R. Painlevé I at a pole is a convergent, non-monic pair with a frozen class, so such an argument cannot separate polynomial pairs from it.
- *Genus of the centre curves P<sup>p</sup> = c.* The tree bounds the genus only from above, and the known plane theorems for genus 0 and 1 never apply to a surviving tree.
- *Plane constraints on dicritical series* (Chau's theorems transferred). Above exponent −1 they are implied by Theorem A. Below −1 the data are fixed by p-curvature, not by the tree.
- *"Every dicritical is unramified."* In its geometric form it is equivalent to generation, so the argument is circular. In its literal tree form it is false on the leaf data of the surviving trees.
- *Second-order relations (a Fuchs or Chern-number identity).* Every local second-order relation holds on every formal pair.
- *Euler characteristic, index and rigidity of the (x, a) connection.* The Euler characteristic is not a function of the tree. r is not Katz's rigidity index: the Weber operator is Katz-rigid with r = 1. The Kodaira–Spencer class of the a-family vanishes for all formal pairs.
- *Integrality of frozen exponents.* It does not separate the cases: the formal (6,9) pairs already have integer frozen exponents.
- *Global index identities on the x-line.* Every Euler characteristic of Hom between A₁/A₁(P − a) and A₁/A₁(Q − c) is integral and consistent on all 70 candidate trees. The formal pair fails integrality only through its ramification, not through its frozen class.
- *p-curvature.* P<sup>p</sup> and Q<sup>p</sup> are central modulo p, so the connection of Theorem O has zero p-curvature; but this holds equally for A<sub>n</sub> and for formal pairs.
- *K-theory and Hochschild numbers of the extension B ⊂ A₁.* B ⊂ A₁ is flat and separable, and A₁ ⊗<sub>B</sub> A₁ = A₁ ⊕ K with K = 0 if and only if B = A₁; but the constraints obtained are satisfied in the A₂ setting as well.
- *Integrability (Weyl relations, Stone–von Neumann).* The pair in D(ℂ\*) above is the commutation-relation form of the classical examples on a branched cover. Integrability holds automatically only in completions on which A₁ does not act.
- *Analytic continuation of exp(τ·ad P).* It is entire in the bundle of Theorem O for every pair, and this coexists with poles of the symbol flow; reading off a symbol is not continuous there.
- *Repairing the last step of §6.2 of [Zh26] by showing a₀<sup>W</sup> ≠ 0.* Theorem C forces a₀<sup>W</sup> = 0.

## Open questions about prior work

1. Is a formal pair like that of Theorem 9 known, for instance among solutions of string equations with ramified coefficients?
2. Is Λ known, for instance as the genus-one constant of string equations or as a tau-function exponent? Is the string formula −(m − 1)(n − 1)/(24(m + n − 1)) in print?
3. Is Theorem O, A₁ as a flat connection on the eigenvalue plane via ad Q and ad P, or the reduction to frozen classes (Theorem 11 and its Corollary), known in the circle of Bavula's or Belov-Kanel–Kontsevich's work?

Proofs, referee reports and scripts with their exact outputs are available on request.

## References

- [Bav24] V. V. Bavula, *Holonomic modules and 1-generation in the Jacobian Conjecture*, C. R. Math. Acad. Sci. Paris 362 (2024), 731–738.
- [BCS14] A. Bostan, X. Caruso, É. Schost, *A fast algorithm for computing the characteristic polynomial of the p-curvature*, arXiv:1405.5341 (2014).
- [BKK05] A. Belov-Kanel, M. Kontsevich, *The Jacobian Conjecture is stably equivalent to the Dixmier Conjecture*, arXiv:math/0512171v2 (2005); Moscow Math. J. 7 (2007).
- [CND] P. Cassou-Noguès, D. Daigle, arXiv:1906.08614, Def. 1.1 and Rem. 1.4.
- [Ch99] Nguyen Van Chau, *Non-zero constant Jacobian polynomial maps of ℂ²*, Ann. Polon. Math. 71 (1999).
- [Dix68] J. Dixmier, *Sur les algèbres de Weyl*, Bull. Soc. Math. France 96 (1968), 209–242.
- [GGV14] J. A. Guccione, J. J. Guccione, C. Valqui, *The Dixmier conjecture and the shape of possible counterexamples*, arXiv:1111.6100v3 (2013).
- [GGV16] J. A. Guccione, J. J. Guccione, C. Valqui, *On the shape of possible counterexamples to the Jacobian Conjecture*, arXiv:1401.1784v3 (2016).
- [GGHV17] J. A. Guccione, J. J. Guccione, R. Horruitiner, C. Valqui, *Some algorithms related to the Jacobian Conjecture*, arXiv:1708.07936 (2017).
- [GGHV22] J. A. Guccione, J. J. Guccione, R. Horruitiner, C. Valqui, *Increasing the degree of a possible counterexample to the Jacobian Conjecture from 100 to 108*, arXiv:2204.14178 (2022).
- [LT] N. Lauritzen, J. F. Thomsen, *Two properties of endomorphisms of Weyl algebras*, arXiv:1508.02499 (2015).
- [Moh83] T. T. Moh, *On the Jacobian conjecture and the configurations of roots*, J. reine angew. Math. 340 (1983).
- [T05] Y. Tsuchimoto, *Endomorphisms of Weyl algebra and p-curvatures*, Osaka J. Math. 42 (2005), 435–452.
- [Zh26] A. Zheglov, *The Conjecture of Dixmier for the first Weyl algebra is true*, arXiv:2410.06959v5 (January 2026).
