# A Green differential criterion for rational partners of second-order operators

Daniil Kiselev · Unnumbered manuscript for mathematical and priority review

**Abstract.** Under a nondegeneracy hypothesis on an algebraic solution of the symmetric-square equation, the rational unit-commutator problem for a second-order differential operator reduces to exactness of one differential on an algebraic curve. For the family $aD^2+a'D/2$ this gives an explicit classification. An elliptic example has zero residue at every place while its differential has no rational primitive.

## The generic spectral criterion

Let \(K\) be a field of characteristic zero, \(F=K(z)(x)\), and \(D=\partial_x\), with \(z\) transcendental. Take \(P=aD^2+bD+c\) over \(K(x)\), \(a\ne0\). A division mate means an arbitrary fraction \(Q\) in \(\mathrm{Frac}(K(x)[D])\) satisfying \([Q,P]=1\). Put

    p=b/a,    V=(z-c)/a+p'/2+p²/4,    H(u)=u'''−4Vu'−2V'u.

Primes differentiate in \(x\). Suppose that \(G\ne0\) is algebraic over \(F\), \(H(G)=0\), and

    Δ = (G')²−2GG''+4VG² ≠ 0.

Then **\(P\) has a division mate if and only if \((G/a)\,dx\) has a rational primitive on the coefficient curve \(F(G)\)**. The statement uses the generic spectral parameter. Exactness after any further finite algebraic extension is equivalent by normalized field trace. An elliptic polynomial example below passes every local residue of this differential at every nonsingular spectral value and fails the exactness test.

The scalar homogeneous equation and its first integral occur in Batchenko–Gesztesy, p. 6, equations (2.14)–(2.15), for their stationary KdV polynomial. Their analytic diagonal Green function is identified on p. 2, equation (1.4). Here \(V\) can depend affinely on \(z\) with a variable coefficient, and the algebraic \(G\) is an explicit hypothesis. The earlier workspace criterion tests rational solvability of the inhomogeneous third-order equation. The reduction to the exactness of one algebraic differential is the contribution here. Historical priority for this reduction has not been established. [Batchenko–Gesztesy](https://arxiv.org/pdf/math/0312200#page=6) · Earlier scalar criterion

## Why arbitrary Ore denominators are covered

Write \(\mathcal D=K(x)[D]\). If \([Q,P]=1\), the right ideal \(I=\{h\in\mathcal D:Qh\in\mathcal D\}\) contains a nonzero right denominator \(d\). The quotient \(M=\mathcal D/I\) is finite dimensional as a right \(K(x)\)-space by right-coefficient division modulo \(d\mathcal D\). The identity \(QPh=PQh+h\) shows that left multiplication by \(P\) descends to a horizontal endomorphism of \(M\), with connection \(\nabla m=-mD\). Horizontality makes the derivative of its matrix a commutator, so traces of its powers are constants. Its characteristic polynomial \(f\) lies in \(K[z]\). Cayley–Hamilton at the class of 1 yields \(f(P)\in I\), hence \(T=Qf(P)\in\mathcal D\) and \([T,P]=f(P)\ne0\). Take \(f=1\) if \(M=0\). Denominator lemma

For the companion jets \(Y=(y,y')^t\) of \(Py=zy\), write \(Y'=A Y\). On this fibre, \((P-z)(-T/f(z))y=y\). Reduce the jets of this particular solution modulo left multiples of \(P-z\). Their two rows form a rational matrix \(B\) satisfying \(B'=[A,B]+\partial_z A\). Indeed its first row differentiates to the second, and the second acquires the forcing \(y/a\). This construction evaluates a differential operator with a scalar spectral denominator.

Conversely take a rational \(B\) solving the compatibility equation. For a monic irreducible denominator \(q\in K(x)[z]\) at maximal pole order \(j>0\) among the entries, \(B'\) has a pole of order \(j+1\) there unless \(q\mid q'\). The right side has pole order at most \(j\), since \(A\) is polynomial in \(z\). Monicity gives \(q'=0\). Thus some \(f(z)\in K[z]\setminus\{0\}\) clears all denominators in \(z\). The negative first row of \(fB\) gives \(U(z)\in\mathcal D[z]\) of differential order at most one. Its second jet and the forcing equation give \((P-z)U(z)\equiv-f(z)\) modulo left multiples of \(P-z\). Right evaluation \(T=\sum_i U_iP^i\), for \(U=\sum_i U_i z^i\), kills every such multiple and sends \((P-z)U(z)\) to \([P,T]\). Thus \(T f(P)^{-1}\) is a mate. This proves both directions on the generic fibre. Generic eigenspace proof

## Reduction to a primitive

Changing the second jet to \(y'+py/2\) changes the companion to \(A_0-(p/2)I\), where \(A_0\) has rows \((0,1),(V,0)\). The gauge is independent of \(z\), and subtracting this scalar matrix leaves the compatibility equation unchanged. Use \(A_0\) henceforth. The identity \(\Delta'=-2G H(G)=0\) permits adjoining \(\sqrt\Delta\) as an \(x\)-constant. On the finite field \(L=F(G,\sqrt\Delta)\) put

    w=G/√Δ,    r±=(G'±√Δ)/(2G),    ρ±=∂z r±.

The derivations extend uniquely and commute. Direct substitution gives \(r_\pm'+r_\pm^2=V\), \(r_++r_-=w'/w\), and \(r_+-r_-=1/w\). Differentiating each Riccati equation in \(z\), with \(\partial_z V=1/a\), gives

    (wρ₊)' = w/a−ρ₊,             (wρ₋)' = w/a+ρ₋.

The columns \((1,r_\pm)^t\) of \(C\) transform the \(x\)-connection into \(\operatorname{diag}(r_+,r_-)\). For any compatible \(B\), the diagonal entries \(h_\pm\) of \(C^{-1}BC-C^{-1}\partial_z C\) satisfy \(h_\pm'=\rho_\pm\). Thus \(h_++w\rho_+\) is a primitive of \(w/a\). Multiply by \(\sqrt\Delta\) and take normalized trace to \(F(G)\).

Conversely, for \(J'=w/a\) take \(h_+=J-w\rho_+\), \(h_-=-J+w\rho_-\). Their derivatives are \(\rho_+,\rho_-\). With the off-diagonal entries zero this gives a compatible matrix in the diagonal basis. In the original basis it is

    B = C diag(h₊,h₋) C⁻¹ + (∂z C) C⁻¹.

Its entrywise normalized trace from \(L\) to \(F\) is compatible, because the equation is affine over \(F\) and trace commutes with differentiation. The preceding denominator proof now gives the mate.

Even if \(\Delta=0\), necessity alone follows from the earlier scalar equation \(H(u)=2/a\) and the identity

    (Gu''−G'u'+G''u−4VGu)' = G H(u)+u H(G).

The sufficient condition proved above requires two distinct Riccati branches.

## Explicit classification and an all-place false positive

For any nonzero \(a\in K(x)\), let \(P_a=aD^2+a'D/2\). On \(y^2=a(x)\) this is \((yD)^2\). Here \(G=y\) satisfies \(H(G)=0\) with \(\Delta=4z\). The exact criterion is

    Pₐ has a division mate  ⇔  dx/y is exact  ⇔  a=4F/(F')² for some nonconstant F∈K(x).

To see the last equivalence, specialize a generic primitive at any constant \(z\in K\) avoiding its finitely many bad denominators. The differential is independent of \(z\). In a quadratic field project a primitive to its odd part, \(t=yR(x)\). If \(y\in K(x)\), write a primitive in the same form directly. Then \(F=t^2=aR^2\) and \(F'=2R\). Conversely, set \(t=yF'/2\) and differentiate \(t^2=F\) to obtain \(t'=1/y\). For \(\ell=yD\), \([\ell,t]=1\), so the descended explicit mate is

    Q=−(tℓ/2)Pₐ⁻¹ = −(aF'D/4)Pₐ⁻¹.

For squarefree polynomial \(a\), exactly degrees zero and one admit a mate. They have rational primitives \(x/y\) and \(2y/a'\), respectively, on the coefficient curve. In degree two \(dx/y\) has simple poles with opposite nonzero residues at the two geometric points over infinity. In degree \(d\ge3\), \(dx/y\) is a nonzero regular differential on the smooth projective model. At a finite branch use \(y\) as local parameter. At infinity for \(d=2g+1\) its order is \(2g-2\), and for \(d=2g+2\) it is \(g-1\). A pole of a rational primitive would give a pole of its derivative. A globally regular function on this projective curve is constant. Thus no primitive exists, including over a finite cover.

In particular, take \(a=x^3-x\). Every geometric place has residue zero for \((G/a)dx=dx/y\), simultaneously over the spectral field and at every numerical \(z\). The normalized form differs by \(1/(2\sqrt z)\) and is defined for every \(z\ne0\). The genus-one class is nonzero, and \(P_a\) has no division mate. All genera \(g\ge1\) occur by choosing \(d=2g+1\). This tests the local residues of a specified diagonal Green differential. The cyclic commutator class of the full rational pencil resolvent is a separate invariant.

## Controls and scope

* For \(a=x\), take \(F=4x\). Direct multiplication gives \([-xD,P_a]=P_a\), providing an actual mate with denominator \(P_a\). For \(a=x^2-1\), the two logarithmic residues at infinity demonstrate a detected failure.
* The monic Darboux example \(P=D^2-2/x^2\) also satisfies the sufficient criterion. Put \(z=k^2\). Its normalized Green function is \(w=(1-1/(k^2x^2))/(2k)\), with primitive \(J=(x+1/(k^2x))/(2k)\). The resulting matrix \(B\) is rational already in \(x,z\). Independently \(S=D-1/x\) satisfies \(PS=SD^2\), so \(S(-xD^{-1}/2)S^{-1}\) is an explicit mate.
* The algebraic Green hypothesis has content. For \(P=D^2+x\), \([D,P]=1\), yet with \(V=z-x\) there is no nonzero algebraic \(G\) satisfying \(H(G)=0\). Over algebraically closed spectral constants the third-order linear equation is ordinary at every finite \(x\), so every algebraic branch there is an ordinary power series. This follows by subtracting its ordinary solution with matching coefficients through order two. A first negative, fractional or higher unmatched exponent could not cancel the third derivative. Consequently the connected algebraic function field generated by a branch is unramified away from infinity. Riemann–Hurwitz forces degree one, since for degree \(n\) infinity contributes at most \(n-1\), giving \(2g-2\le -n-1\). Thus \(G\) would be polynomial in \(x\), but the leading term of \(4xG'+2G\) has multiplier \(4\deg G+2\).

The exact checker verifies the arbitrary-\(a\) Green identities, the elliptic and logarithmic local orders, both positive operator identities, and the Darboux primitive and flat matrix. The curve argument and the arbitrary-denominator descent above are proofs independent of the checker. [Replay](checks/check_quartic_pencil_green.py)

## Status and scope

The criterion, the classification for $aD^2+a'D/2$ and the arbitrary-denominator descent are hand proofs over a field of characteristic zero under the stated nondegeneracy hypothesis on an algebraic solution of the symmetric-square equation; the curve argument for the counterexample class is also a hand proof. The exact checker verifies the Green identities, local orders, the two operator identities and the Darboux example in exact arithmetic, and does not prove the general statements. Nothing is Lean-checked. The scalar equation and its first integral appear in Batchenko and Gesztesy for their stationary KdV setting, and related denominator-clearing arguments for commuting fractions are in Goodearl (1983); the combination here, in the Weyl division ring setting, has not been found in the literature by us, which is not a claim of priority, and priority is open. The review so far is internal: AI research agents only; no outside specialist has reviewed this paper. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.
