# Two quadratic positions in a polynomial symplectic map

Daniil Kiselev · Working manuscript for specialist review · 5 December 2026

**Abstract.** A complex polynomial symplectic map of affine four-space is invertible if its two position functions have total degree at most two. Its two momentum functions may have arbitrary degrees. A midpoint identity for the position map and a pair of commuting Hamiltonian derivations give a proof.

## A polynomial symplectic frame

Use the standard Poisson bracket on complex affine four-space. A symplectic frame consists of four polynomials with the canonical brackets. The Jacobian is everywhere invertible, so the target functions are algebraically independent and the physical function field is a finite separable extension of the field they generate.

## Why a quadratic Hamiltonian acts locally nilpotently

Fix a position U and its Hamiltonian derivation D, choosing the sign so that D acts on the target field as differentiation in the conjugate momentum V. Quadratic degree makes the space of affine linear functions invariant under D. If an eigenvector w has eigenvalue c ≠ 0, take its field norm N down to the target. The logarithmic derivative of N is [E:F]c, by differentiating the product of the conjugates in a normal closure. But a nonzero rational function of V over the other three target coordinates has logarithmic derivative vanishing at infinity. Thus all eigenvalues on affine linear functions are zero. Nilpotence on this finite-dimensional space and the Leibniz rule imply local nilpotence on the polynomial ring.

## Theorem and proof


Let F=(U₁,U₂,V₁,V₂) be a complex polynomial symplectic frame on affine four-space in canonical target order. If both Uᵢ have total physical degree at most two, then F is a polynomial automorphism. There is no degree restriction on either Vᵢ, no position-field hypothesis, and no condition on common factors in the leading forms.

**Midpoint and relative constants.** Put P=(U₁,U₂). The affine fibre square P(x)=P(y) in two copies of physical space has a polynomial isomorphism to the kernel bundle of dP over affine four-space. In fact use the invertible linear coordinates m=(x+y)/2, h=x−y. The defining equations are exactly dP(m)h=0 by the quadratic identity. Since P has rank two everywhere by the frame brackets, this kernel is a rank-two vector bundle. Its total space is integral. With E the physical function field and K=C(U₁,U₂), E ⊗_K E is consequently a domain by localization of the fibre-square ring. Hence K is relatively algebraically closed in E: any proper finite subextension L gives zero divisors in L ⊗_K L by separability, and that tensor injects into E ⊗_K E by flatness over fields. The bundle argument itself applies to any everywhere submersive quadratic polynomial tuple, including rectangular tuples without a symplectic structure.

**Why this gives the full degree.** The commuting Hamiltonian derivations Dᵢ={Uᵢ,−} are locally nilpotent on the physical polynomial ring. Indeed their restrictions to affine linear functions are endomorphisms and any nonzero eigenvalue would give the forbidden constant logarithmic derivative in the target field after taking a field norm, as shown above. They are nilpotent on affine linear functions and locally nilpotent on products. Choose the signs of the conjugate coordinates so DᵢVⱼ is the Kronecker delta. Write B for the common kernel in the physical polynomial ring. Successive finite Taylor expansion along the two slices gives the ring B[V₁,V₂]; the second derivation and its slice preserve the first kernel, and the two variables are algebraically independent over B by repeated differentiation. Thus Frac(B) has transcendence degree two and contains K. It is algebraic over K, hence equals K by the midpoint argument. Adjoining V₁,V₂ gives equality of the full physical and target fields. The birational étale map is an open immersion by Zariski's main theorem. Its image misses no divisor because the pullback of an omitted prime equation would be a nonconstant unit on affine space. Across a remaining codimension-two complement the inverse coordinate functions extend by target normality, proving the asserted automorphism.

## Example with higher-degree momenta

For an exact control take U=x+p², W=y+q², A=p+4U³W², B=q+2U⁴W with {p,x}={q,y}=1. Symbolic expansion gave degrees (2,2,10,10), the two midpoint identities, brackets {A,U}={B,W}=1 and all four cross or within-position/within-momentum brackets zero. The ten-degree momenta can be undone by subtracting the displayed polynomials in the positions, after which x and y are recovered. This checks the distinction from a degree-two bound on every output. The general proof above does not rely on this example.

## Related work and scope

Classical injectivity arguments treat quadratic polynomial maps; see [de Bondt and collaborators](https://arxiv.org/abs/1203.3609). Here the degree restriction concerns only the commuting positions. The research proof also records a conditional application to index-three Weyl frames. The symplectic theorem stands independently of that transfer.

## Status and scope

The theorem is a hand proof over $\mathbb C$ using a midpoint identity for the position map and two commuting locally nilpotent Hamiltonian derivations. The symbolic expansion of the example with degrees $(2,2,10,10)$ is an exact computation that illustrates but is not used in the proof. Nothing is Lean-checked. Injectivity and invertibility questions for polynomial maps of low degree have a large literature, which we have not surveyed (the paper cites de Bondt and collaborators for quadratic maps); a specialist may recognise the statement as known or as a consequence of known results, so historical priority is open. The review so far is internal: AI research agents only; no outside specialist has reviewed this paper. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.
