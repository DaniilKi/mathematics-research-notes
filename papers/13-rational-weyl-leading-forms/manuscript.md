# Leading forms of polynomial Weyl operators with rational partners

Daniil Kiselev · Working manuscript for specialist review · 5 December 2026

**Abstract.** We characterize the binary forms occurring as highest Bernstein symbols of polynomial operators that have a unit-commutator partner in the Weyl division ring. Multiplicity of the projective roots gives both the obstruction and an explicit realization for each admissible form.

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


## Proof record and related work

The internal audit also treats positive weights. [Han, Pan and Chen](https://arxiv.org/abs/2407.11291) study normal forms and polynomial unit partners. A specialist comparison with the rational-partner literature remains open.
