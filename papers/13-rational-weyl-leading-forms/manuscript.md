# Leading forms of polynomial Weyl operators with rational partners

Daniil Kiselev · Working manuscript for specialist review · 5 December 2026, revised 6 December 2026

**Abstract.** We characterize the binary forms occurring as highest Bernstein symbols of polynomial operators that have a unit-commutator partner in the Weyl division ring. Multiplicity of the projective roots gives both the obstruction and an explicit realization for each admissible form. The reduction of a position with a rational partner to a rectangular monomial normal form is due to Joseph (1975); see the prior-work section, which also says what is and is not new here.

## Statement and conventions

Write D for differentiation in x, so [D,x]=1. Give x and D degree one. The Bernstein symbol replaces the highest-degree terms by a commuting form in x and ξ. A rational partner belongs to the division ring of fractions of the first complex Weyl algebra.


Over C a nonzero binary homogeneous form F of positive degree d is the highest Bernstein symbol of **some** polynomial Weyl position P admitting a rational division-ring mate exactly when F has **one projective root, or two projective roots of unequal multiplicities**. With three or more different roots, or two equally weighted roots, every polynomial position with that top is excluded, regardless of lower coefficients. The existence direction chooses lower coefficients; it does not imply solvability of each position with an allowed top. This is a classification of possible leading symbols, not a classification of rational Weyl pairs.

## Centralizer cancellation for arbitrary multiplicities

Factor F=cF₀ᵍ, absorbing the constant into F₀ after extending constants, where g is the gcd of the root multiplicities and F₀ has degree h=d/g. Complete the rational Weyl division ring for minus Bernstein degree. The nonzero leading symbols in this completion are homogeneous rational functions; each can be lifted by taking a quotient of homogeneous polynomial representatives in normal order. A Cauchy sequence with nonzero limit has a fixed leading symbol after finitely many terms. The symbol-product and leading Poisson-bracket rules extend by continuity (a commutator loses at least two total degrees).

There is a formal root R with Rᵍ=P, leading symbol F₀. Start with any lift of F₀. If its gth power differs from P by a term with degree n<d, correct the root at degree n−(g−1)h by lifting the leading discrepancy divided by g·(F₀)^(g−1). The g single-insertion terms give exactly this correction in the power, and terms with two or more insertions have smaller degree. Continued corrections converge. The root is invertible in the completed division field, commutes with P, and is used only to test necessity.

Suppose [Q,P]=1 and let e be its Bernstein degree. In linear coordinates set t=ξ/x, F=xᵈf(t), with deg f=d and no root at projective infinity. If e>2−d and q=xᵉu(t) is the current leading symbol of Q, then euf′−dfu′=0, so uᵈ/fᵉ is constant. Root valuations give h|e, and q is a scalar multiple of F₀^(e/h). Subtract that multiple of R^(e/h), which commutes with P. Each subtraction strictly decreases the integer degree, retains the exact commutator and retains rational homogeneous leading symbols even though this work is in the completion. A unit commutator forces the process to end at e=2−d.

## The critical homogeneous equation

With the sign of u chosen to absorb the Poisson bracket convention, (2−d)uf′−dfu′=1. Set G=−dfu. Then

    G′ − (2/d)(f′/f)G = 1.

A finite pole of G of order k≥1 would leave leading multiplier −k−2r/d, with r the root multiplicity of f there (zero off its roots). Thus G is polynomial. At every root of f it must vanish. If its degree n≥2, the highest possible term in the left side has multiplier n−2 because deg f=d, forcing n=2. Hence f has at most two distinct roots. At a root of multiplicity r=d/2 even a polynomial solution is impossible: at that root the constant coefficient on the left is (1−2r/d)G′=0. This establishes necessity and includes proper powers of the symbol.

## Realizations

Make a linear symplectic change so F=c xʳξˢ with r+s=d, taking s=0 in the single-root case. Set P=c xʳDˢ and E=xD. Since [E,P]=(r−s)P, the rational operator EP⁻¹/(r−s) satisfies [EP⁻¹/(r−s),P]=1 whenever r≠s. Undo the linear change to realize the original symbol. For rational division mates this proves the leading condition is sharp. For polynomial mates it is only a necessary condition.

The squarefree all-chart family is a consequence with an additional formal-solvability statement. The proof for a specific earlier cubic symbol already used homogeneous rational centralizer cancellation. External priority of the classification has not been established.

The allowed unequal-root top can lose its mate after adding lower terms. For P=x⁴D+xD, the original differential order is one, and its inverse has residue 1/(x⁴+x), with a simple pole at zero of nonzero residue. Hence P has no rational mate. With the same Bernstein top, x⁴D has the explicit mate above. An independent reader checked the completion and root-count proof.


## Prior work and what is new

**What is not new.** Write $A_1$ for the first Weyl algebra over $\mathbb C$ and $\mathrm{Frac}(A_1)$ for its division ring. Joseph proved that every nilpotent or semisimple element of $A_1$ can be carried by an automorphism of $A_1$ into a rectangular type $(k,n)$, that is, into the span of $x^iD^j$ with $i\le k$, $j\le n$ with the corner $x^kD^n$ occupied, where $k>n$ unless the element is strictly semisimple (A. Joseph, *The Weyl algebra: semisimple and nilpotent elements*, [Amer. J. Math. 97 (1975), 597--615](https://doi.org/10.2307/2373768), Lemma 4.1). Han, Pan and Chen restate this as their Theorem 2.10 and prove in Proposition 2.11 that the pair $(k,n)$ is unique and that two normal forms of the same orbit with the same $(k,n)$ differ by an inverse rescaling of the two axes and translations ([arXiv:2407.11291](https://arxiv.org/abs/2407.11291), pp. 14--15). A position $P$ has a unit-commutator partner in $\mathrm{Frac}(A_1)$ exactly when some noncentral polynomial is killed by a power of $\operatorname{ad}P$ (a denominator argument, written out in the project's internal file `research/astra-dec05/referee/RECTANGLE_DIVISION.md`; its hypothesis is the nilpotence in the sense of Dixmier and Joseph). Hence the *rectangle reduction* for positions with rational partners, and the uniqueness of its corner, belong to Joseph and to Han, Pan and Chen. Dixmier (*Sur les algèbres de Weyl*, Bull. Soc. Math. France 96 (1968), 209--242, Lemma 7.3, Proposition 7.4) already lists the nonmonomial face shapes when the positive weight degree exceeds the sum of the weights, and Goodearl (Rocky Mountain J. Math. 13 (1983), 573--618, Proposition 5.7) clears a commuting fraction by a polynomial in the commuting position. The Euler operator realization in the section "Realizations", $[xD,x^rD^s]=(r-s)x^rD^s$, is classical. The paper of Han and Tan (Comm. Algebra 52 (2024), 2033--2051, [arXiv:2210.00257](https://arxiv.org/abs/2210.00257)) develops Newton polygons for elements of $A_1$; we read only its abstract and did not find a rectangular normal form or a mate criterion stated there.

**What we have not found in the literature.** Joseph's normal form moves $P$ by arbitrary automorphisms, which are not filtered for the Bernstein degree used here. We do not derive the classification of leading symbols from it, and we have not found a statement of the following in the sources above: a binary form $F$ is the highest Bernstein symbol of a polynomial position with a rational partner exactly when it has one projective root or two projective roots of unequal multiplicities, with the proof by completed roots, centralizer cancellation and the critical homogeneous equation, and the example $x^4D+xD$ against $x^4D$ showing that the top does not decide existence of a mate. These are "we have not found" statements, not a claim of priority; a specialist may know a route from Joseph's lemma to them. We did not have access to Joseph's article itself, only its publisher record and the restatements of Han, Pan and Chen; the citation in their bibliography gives the year as 1973, while the journal volume is 1975.

## Status and scope

The statements above are hand proofs over $\mathbb C$ in the first Weyl algebra (the Bernstein filtration with $x$ and $D$ in degree one); the existence direction concerns rational partners in the division ring, and for polynomial partners the leading condition is necessary only. They are not Lean-checked. Two exact computations support the argument and do not replace it: the critical equation $d\,fG'-2f'G=d\,f$ was solved exactly for all multiplicity patterns of degree at most nine at random rational roots (221 cases; solvable exactly for one root or two roots of unequal multiplicity), and the commutator $[xD,x^rD^s]=(r-s)x^rD^s$ and the logarithmic primitive in the example were checked symbolically ([replay](checks/check_leading_forms.py)). Review so far is internal: AI research agents only (an independent reader checked the completion and root-count proof, and a second agent reran the exact checks above); no outside specialist has reviewed the paper. Historical priority is open for everything beyond the rectangle reduction named above. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## Related work

The internal audit (`research/astra-dec05/weighted-division-referee.md`) also treats positive weights. The squarefree all-chart family and the earlier cubic symbol are internal precedents of the same cancellation argument. Han, Pan and Chen also study polynomial unit partners; a specialist comparison with the rational-partner literature remains open.
