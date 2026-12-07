---
title: "The marked characteristic-three Abel problem for gcd-four order pairs: the degree bound $d\\le 2f+2$ for separable ratios, the conditional bound $d\\le 2f+1$, and the $p$-curvature of generalised Airy equations"
author: "Daniil Kiselev"
date: "6 December 2026 (revised)"
---

## Abstract

Let $\mathbb F=\overline{\mathbb F}_3$. A *marked solution* is a quintuple of polynomials $(A,H,B,N,U)$ over $\mathbb F$ with $A\mid U$, $U-1=z^2B^4N$, $NU=A^4+z^5AH^3$ and $B^3\mid AH'-A'H$. In the project files it arises as the characteristic-three shadow of the Abel equation that Valqui, Guccione and Guccione attach to a hypothetical counterexample to the Jacobian conjecture with gcd of the plane degrees equal to sixteen; that passage is not re-derived here, and the definition above is taken as the starting point. Write the ratio $H/A=F/D$ in lowest terms and put $f=\deg F$, $d=\deg D$. **We prove, for every marked solution whose ratio $F/D$ is not a cube (the separable case), that $d\le 2f+2$, and that $d\le 2f+1$ unless $(f,d)=(2,6)$ and the solution lies in one explicit residual family $\mathcal R$ (the solution set of an overdetermined polynomial system, which may well be empty).** The proof is written out in full in this paper, by hand except for two small cases that are decided by exact Gröbner-basis computations over $\mathbb F_3$. **The bound $d\le 2f+1$ for all marked solutions is obtained only under two statements that are quoted from the research files of this project and not proved here:** that $\mathcal R$ is empty (Statement Q), and a statement on ratios that are cubes (Fact IV). We do not know whether $d=2f+1$ occurs, and no marked solution of any size is known to us. A second, independent section proves that the characteristic polynomial of the $p$-curvature of the generalised Airy equation $D^r y=a^n y$ is exactly $W^r-F^n$ with $F=a^p$, for every prime $p\nmid r+n$, and, for all $r,n$ including $p\mid r+n$, confines the monomials of that polynomial to an explicit finite set (which is in general not exhausted). Thirty-two explicit polynomial identities and integer computations from the proofs are checked in Lean 4 (listed in Section 11); the theorems themselves are not formalised.

## 1. Introduction

Let $P,Q$ be polynomials in two variables over a field of characteristic zero with Jacobian determinant $1$. If $(P,Q)$ is a counterexample to the Jacobian conjecture, then $\gcd(\deg P,\deg Q)\ge16$; this is Heitmann's theorem [6, Theorem 2.23] and is re-proved in [3, Corollary 6.6]. Valqui, Guccione and Guccione showed that a counterexample with gcd exactly $16$ exists if and only if a certain Abel differential equation of the second kind has a polynomial solution [1, Theorem 2]. In the project files the same Abel equation also arises from Weyl-algebra endomorphisms with leading operator orders $4a,4b$, $\gcd=4$ (the "gcd-four order family"); that connection is not used or checked here.

This paper is about one necessary condition of that Abel problem in characteristic three. We state it as a problem about polynomials and do not use Weyl algebras at all. The passage from the Abel equation of [1] to Definition 1.1 is not re-derived here: the paper treats Definition 1.1 as the definition, and none of its results is a statement about characteristic zero.

**Definition 1.1 (marked solution).** Let $\mathbb F=\overline{\mathbb F}_3$. A *marked solution* is $(A,H,B,N,U)\in \mathbb F[z]^5$ with $B\ne0$ and

* (M0) $A(0)\ne0$ and $\deg H\le\deg A-2$;
* (M1) $A\mid U$;
* (M2) $U-1=z^2B^4N$;
* (M3) $NU=A^4+z^5AH^3$;
* (M4) $B^3\mid AH'-A'H$.

The point $z=0$ is the *mark*: by (M2) the order of $U-1$ at $0$ is $2\bmod 4$. Put $K=\gcd(A,H)$ (monic), $A=KD$, $H=KF$. The fraction $F/D=H/A$ is in lowest terms; we call it the *primitive ratio*. Write
$$d=\deg D,\qquad f=\deg F,\qquad b=\deg B,\qquad k=\deg K .$$
By (M0), $f\le d-2$. The ratio is *separable* if $DF'-D'F\ne0$ and *inseparable* otherwise.

*The case $H=0$.* Definition 1.1 does not exclude $H=0$, but no marked solution has $H=0$: then $NU=A^4$ and $A\mid U$, and since $N$ is coprime to $U$ (by (M2)) it is a constant $c$; so $A^4-c=c^2z^2B^4$, i.e. $(A^2-czB^2)(A^2+czB^2)=c$, which forces $zB^2$ to be constant, hence $B=0$. So $F\ne0$ and $f\ge0$ throughout.

No marked solution is known to us. The Valqui–Guccione–Guccione equation has no known polynomial solution in characteristic zero either, and nothing in this paper bears on that. The meaning of the numbers: $D,F$ carry the "ratio", $B$ is the polynomial whose cube divides the Wronskian of $D,F$, and $K$ is the part of $A$ and $H$ that cancels in the ratio.

**Main results.**

> **Theorem A (separable ratios).** Every marked solution over $\overline{\mathbb F}_3$ with separable primitive ratio satisfies $d\le 2f+2$. If $d=2f+2$, then $f=2$, $d=6$, and every normalisation of the solution (Lemma 2.2) belongs to the residual family $\mathcal R$ of Section 7 ($\deg B=2$, $\deg K\in\{1,2\}$, an explicit normal form subject to an overdetermined system of equations). In particular $d\le 2f+1$ whenever $f\ne2$.

> **Theorem A′ (all ratios, conditional).** If Statement Q of Section 7 ($\mathcal R$ is empty) and Fact IV of Section 8 hold, then every marked solution over $\overline{\mathbb F}_3$ satisfies $d\le 2f+1$; for inseparable ratios even $d\le 2f$.

*What is proved and what is assumed, in one sentence.* Theorem A is proved in this paper (hand proofs in Sections 2–8, plus the exact computations of Section 7 for $(f,d)=(0,2)$ and $(1,4)$); Theorem A′ rests in addition on Statement Q and Fact IV, two statements with written proofs or certificates in an unpublished project file, which this paper quotes and does not prove, and which it could not confirm by an independent computation.

The chain of the proof of Theorem A is: the second Wronskian and a differential identity for an auxiliary polynomial $Y$ (Section 3); linear dependence of $D$, $F$, $BE$ over the field of cubes, which gives $d\le 2f+2$ and a normal form on the boundary $d=2f+2$ (Section 4); the zero-residue projection that excludes the boundary for $f\ge5$ (Theorem B, Section 5); the cube projection and a contact argument for the last profile $(f,d)=(4,10)$ (Theorem C, Section 6); and the three small boundary profiles (Section 7). The strategy of Sections 3–6 is taken from the project file cited in Section 8; the proofs were rebuilt for this paper and are complete here. Theorem D (Section 10) is independent of the rest.

## 2. Elementary structure and normalisation

Throughout Sections 2–8, $\mathbb F=\overline{\mathbb F}_3$ and $(A,H,B,N,U)$ is a marked solution. (Lemma 2.1 only uses that the field is perfect of characteristic three, and Lemma 2.3 holds over such a field for every solution with $A$ and $B$ monic; Lemma 2.2, which produces that normalisation, extracts roots and uses that the field is algebraically closed.) A *cube* is the cube of a polynomial; since $\mathbb F$ is perfect, the cubes are exactly the elements of $\mathbb F[z^3]$, and every polynomial $X$ has a unique decomposition $X=X_0+zX_1+z^2X_2$ with cubes $X_0,X_1,X_2$ (its *components*; $z^iX_i$ is the part of $X$ in *exponent class $i$* modulo three). The derivative of a cube is zero, $X'=X_1+2zX_2$, and $X''=2X_2$.

**Lemma 2.1 (basic structure).**

1. $\gcd(U,zBN)=1$. In particular $A$, $K$, $D$ are coprime to $zBN$.
2. $S:=D^3+z^5F^3$ is squarefree of degree $3d$, $S(0)\neq0$, and $N\mid S$. With $T:=S/N$ we have $U=K^4DT$.
3. Put $n=k+d+b$. Then $\deg U=2n+1$, $\deg N=2k+2d-2b-1$ and $\deg T=d+2b+1-2k\ge0$.
4. $B^3\mid DF'-D'F$. If the ratio is separable then $3b\le d+f-1$.
5. If the ratio is inseparable then $F,D$ are scalar multiples of cubes; so $3\mid d$ and $3\mid f$.

*Proof.* (1) A common prime factor of $U$ and $z^2B^4N=U-1$ would divide $1$. (2) $S'=2z^4F^3$. A common root of $S$ and $S'$ is a root of $F$ (as $S(0)=D(0)^3\ne0$ by (1)), hence of $D^3=S-z^5F^3$, contradicting $\gcd(D,F)=1$. By (M3), $NU=K^4D\,S$. Since $N$ is coprime to $U$ and to $A=KD$, $N\mid S$, and $U=K^4DS/N$. (3) $\deg(z^5AH^3)=5+(k+d)+3(k+f)\le 4(k+d)-1$ since $f\le d-2$, so $\deg N+\deg U=4(k+d)$. By (M2), $\deg U=\deg N+2+4b$; solve. (4) $AH'-A'H=K^2(DF'-D'F)$ because the terms in $K'$ cancel, and $B$ is coprime to $K$. A nonzero polynomial of degree $\le d+f-1$ divisible by $B^3$ gives the inequality. (5) $(F/D)'=0$ in characteristic $3$ means $F/D\in \mathbb F(z^3)=\mathbb F(z)^3$ as $\mathbb F$ is perfect; lowest terms are unique. $\square$

**Lemma 2.2 (normalisation).** For $\lambda,\beta\in \mathbb F^\times$ choose $\alpha,\eta\in \mathbb F^\times$ with $\alpha^4=\lambda^2\beta^{-4}$ and $\alpha\eta^3=\lambda^7\beta^{-4}$. Then
$$\tilde A=\alpha A(\lambda z),\ \tilde H=\eta H(\lambda z),\ \tilde B=\beta B(\lambda z),\ \tilde N=\lambda^2\beta^{-4}N(\lambda z),\ \tilde U=U(\lambda z)$$
is a marked solution with the same $f,d,b,k$. Hence we may assume $A$ and $B$ monic, and then $K,D$ monic and $S$ monic, $s:=\operatorname{lc}N=\operatorname{lc}U=\pm1$ and $\operatorname{lc}T=s$.

*Proof.* $\tilde U-1=\lambda^2z^2B(\lambda z)^4N(\lambda z)=z^2\tilde B^4\tilde N$. Next, $\tilde N\tilde U=\lambda^2\beta^{-4}\bigl(A^4+(\lambda z)^5AH^3\bigr)(\lambda z)=\tilde A^4+z^5\tilde A\tilde H^3$ by the two choices. Divisibilities (M1), (M4) are preserved ($\tilde A\tilde H'-\tilde A'\tilde H=\alpha\eta\lambda(AH'-A'H)(\lambda z)$). The leading coefficient of $\tilde B$ is $\beta\lambda^b\operatorname{lc}B$, that of $\tilde A$ satisfies $\operatorname{lc}(\tilde A)^4=\lambda^{2+4\deg A+4b}\operatorname{lc}(A)^4\operatorname{lc}(B)^4$. Choose $\lambda$ with $\lambda^{2+4\deg A+4b}=(\operatorname{lc}A\operatorname{lc}B)^{-4}$ and then $\beta=(\lambda^{b}\operatorname{lc}B)^{-1}$, which makes $\tilde B$ monic; then $\operatorname{lc}(\tilde A)$ is a fourth root of unity and a change of $\alpha$ by a fourth root of unity (with $\eta$ adjusted) makes it $1$. Finally $\operatorname{lc}N\operatorname{lc}U=1$ and $\operatorname{lc}U=\operatorname{lc}N\operatorname{lc}(B)^4$ give $(\operatorname{lc}N)^2=1$. $\square$

From now on solutions are normalised in this way. A further dilation $z\mapsto\lambda z$ with arbitrary $\lambda$ still gives a marked solution but destroys the normalisation; we never use one.

**Lemma 2.3 (the polynomials $V$ and $E$).** Put $V=sK^2T$, so $V$ is monic of degree $2b+1+d$, and $E=V-zB^2D$. Then

1. $T=DE^2+2zB^2D^2E-z^7B^4F^3$ and $K^2T=sV$;
2. $K^2DE\equiv s\pmod{zB^2}$; in particular $E\ne0$ and $\gcd(E,zB)=1$;
3. $E$ is a polynomial of degree $u:=2b+6+3f-2d\ge0$.

*Proof.* (1) Multiply $z^2B^4N=K^4DT-1$ by $T$ and use $NT=S$: $z^2B^4S=K^4DT^2-T=DV^2-T$, since $V^2=K^4T^2$. Expanding $V=zB^2D+E$ gives the formula. (2) $K^2DV=sK^4DT=sU\equiv s\pmod{z^2B^4}$, and $K^2DV=zB^2K^2D^2+K^2DE$. (3) In $\mathbb F((1/z))$ put $\Omega_0=zB^2D\sqrt{1+x}$, $x=z^5F^3/D^3$ (degree $\le-1$), $\sqrt{1+x}=\sum\binom{1/2}{m}x^m$ with coefficients in $\mathbb Z_{(3)}$. Then $D\Omega_0^2=z^2B^4S$ and $D(V^2-\Omega_0^2)=T$, so $\deg(V-\Omega_0)=\deg T-d-\deg(V+\Omega_0)=-d-2k<0$ (both $V$ and $\Omega_0$ are monic of degree $2b+1+d$, so $V+\Omega_0$ has leading coefficient $2\ne0$). The term $m=1$ of $\Omega_0-zB^2D$ is $2\,zB^2D\,x$ ($\tfrac12\equiv2$) of degree $u$, and the next terms are smaller by $3d-5-3f\ge1$. Thus $\deg E=u$ if $u\ge0$ and $E=0$ otherwise; (2) forbids $E=0$. $\square$

*The system in the variables $(D,F,B,E,K,s)$.* By Lemma 2.3 every normalised marked solution gives monic $D,B,K$, a sign $s=\pm1$ and polynomials $F,E$ with $\deg E=u$ such that
$$K^2\bigl(DE^2+2zB^2D^2E-z^7B^4F^3\bigr)=s\,(zB^2D+E),\qquad D(0)E(0)\ne0,\tag{2.1}$$
together with $B^3\mid DF'-D'F$. All exclusions below are derived from (2.1) and this divisibility.

## 3. The second Wronskian, the polynomial $Y$ and the Laurent inequality

**Notation.** For a normalised marked solution put
$$P=BE,\quad p=\deg P=b+u,\quad W_0=DF'-D'F,\quad W_1=DP'-D'P,\quad \mathcal H=2D^2E-z^6B^2F^3 ,$$
so that $T=DE^2+zB^2\mathcal H$ by Lemma 2.3(1). Let $\eta=\deg\mathcal H$, $\omega=\deg W_1$, and
$$\ell=k+u-b,\qquad \nu=3k+4u-3-5b-d .$$
Since $u=2b+6+3f-2d$, one has $\nu=3\,(k+b+4f+7-3d)$; in particular $3\mid\nu$.

**Lemma 3.1 (second Wronskian).** $(B\mathcal H)'=2DW_1$ and $W_1\ne0$. Consequently $\omega\le b+\eta-1-d$.

*Proof.* $B\mathcal H=2D^2P-(z^2BF)^3$ and the derivative of a cube is zero, so $(B\mathcal H)'=2(2DD'P+D^2P')=2D(DP'-D'P)$, using $4=1$ and $2=-1$ in $\mathbb F$. Suppose $W_1=0$. Then $(P/D)'=0$, so $P/D$ is the cube of a rational function. At a root of $B$ the polynomials $D$ and $E$ do not vanish (Lemma 2.1(1), Lemma 2.3(2)), so every root of $B$ has multiplicity divisible by three: $B$ is a cube. Then $E/D$ is a cube, hence so are $D^2E=D^3(E/D)$, $DE^2$ and $\mathcal H=2D^2E-(z^2F)^3B^2$. Now $\mathcal H(0)=2D(0)^2E(0)\ne0$, so $\mathcal H\neq0$, and the two terms of $T=DE^2+zB^2\mathcal H$ lie in exponent classes $0$ and $1$; hence $\deg T\ge\max(d+2u,\,1+2b+\eta)$. Modulo $T$ we have $z^5F^3\equiv-D^3$ (as $T\mid S$) and $zB^2D\equiv-E$ (as $T\mid V$), so $\mathcal H\equiv 2D^2E+zB^2D^3=D^2(E+V)\equiv D^2E$. Thus $T$ divides the cube $\mathcal H-D^2E$, which is nonzero because its value at $0$ is $D(0)^2E(0)$. As $T$ is squarefree (it divides $S$), $T^3\mid \mathcal H-D^2E$, so $3\deg T\le\max(\eta,2d+u)$. But $3\deg T>\eta$ and $3\deg T\ge 3d+6u>2d+u$. Contradiction. The degree bound follows from $\deg(B\mathcal H)'\le b+\eta-1$. $\square$

Separability is not used in Lemma 3.1.

**Lemma 3.2 (the polynomial $Y$).** $Y:=KE\,(K^2DE-s)/B$ is a polynomial, and
$$zV\,Y'=E\,Y-s\,z^2K\,W_1 .\tag{3.1}$$

*Proof.* $K^2DE-s$ is divisible by $zB^2$ (Lemma 2.3(2)), so $Y$ is a polynomial. Put $X=YV+zBK^3D^2E^2$. Using $BY=KE(K^2DE-s)$ and $K^2T=sV$ one finds
$$BX=KE\bigl(K^2T-sV\bigr)+z^7B^4K^3EF^3=z^7B^4K^3EF^3,$$
that is $X=zE\,(z^2BKF)^3$. So $X/(zE)$ is a cube and $zE\,X'=(E+zE')\,X$. Expand both sides. First, with $V'=B^2D+2zBB'D+zB^2D'+E'$,
$$zE\,YV'-(E+zE')\,YV=Y\bigl(2z^2BB'DE+z^2B^2(D'E-DE')-E^2\bigr)=-Y\bigl(E^2+z^2BW_1\bigr),$$
because $B(D'E-DE')=DB'E-W_1$, so that the first two terms add up to $3z^2BB'DE-z^2BW_1$, and $3=0$. Secondly,
$$zE\,(zBK^3D^2E^2)'-(E+zE')\,zBK^3D^2E^2=z^2K^3DE^2\,(B'DE+2BD'E+BDE')=z^2K^3DE^2\,W_1 ,$$
again because $3=0$ (the term with $K'$ carries the factor $3$, and $2BD'E=-BD'E$). Adding, and using $K^3DE^2-BY=sKE$,
$$0=zE\,X'-(E+zE')X=E\,\bigl(zVY'-EY\bigr)+z^2W_1\,(K^3DE^2-BY)=E\,\bigl(zVY'-EY+s\,z^2KW_1\bigr).$$
Divide by $E\ne0$. $\square$

**Proposition 3.3 (the regime $d\ge 2f+2$).** Let the ratio be separable and $d\ge 2f+2$. Then

1. $\ell=k+u-b\ge1$;
2. $\eta=d+2u-1-2b$, $\ b+\eta\equiv2\pmod 3$ and $\omega=2u-b-2$; in particular $2u\ge b+2$;
3. (Laurent inequality) $\nu\ge0$, that is $3k+4u\ge5b+d+3$, equivalently $3d\le k+b+4f+7$.

*Proof.* *Part (1).* Suppose $k+u\le b$. Then $\deg T=d+2b+1-2k>d+2u=\deg(DE^2)$, so $\deg(zB^2\mathcal H)=\deg T$, i.e. $\eta=d-2k$, and $\omega\le b-1-2k$ by Lemma 3.1. In (3.1), $\deg(EY)=3k+3u+d-b$ (note $\deg(K^2DE-s)=2k+d+u$ as $d\ge2$) and $\deg(z^2KW_1)\le b+1-k$. If $3k+3u+d-b>b+1-k$, then $Y'\ne0$ and $\deg Y'=3k+3u+d-b-(2+2b+d)=3\ell-2<0$, which is absurd. Otherwise $d\le 2b+1-4k-3u\le 2b+1$, and with $3b\le d+f-1$ (Lemma 2.1(4)) this gives $3d\le 2d+2f+1$, i.e. $d\le2f+1$. Contradiction.

*Part (2).* By (1), $\deg T=d+2b+1-2k<d+2u$, so the leading terms of $DE^2$ and $zB^2\mathcal H$ cancel: $1+2b+\eta=d+2u$. Then $b+\eta=d+2u-1-b\equiv d+2(2b-2d)-1-b\equiv 2\pmod3$. A polynomial whose degree is not divisible by three loses exactly one degree under differentiation, so $\deg(B\mathcal H)'=b+\eta-1$ and Lemma 3.1 gives $\omega=b+\eta-1-d=2u-b-2$.

*Part (3).* Put $\Psi=KE$. From (3.1) and $BY=\Psi(K^2DE-s)$,
$$Y'=z\Bigl(\frac{\Psi}{zB}\Bigr)^{3}-\Delta,\qquad \Delta:=\frac{1}{zV}\Bigl(\frac{sKE^2}{B}+s\,z^2KW_1+\frac{\Psi^3E}{zB^3}\Bigr),$$
an identity in $\mathbb F((1/z))$ (multiply by $z^2VB^3$ to check it). The three terms in the bracket have degrees $k+2u-b$, $\ 2+k+\omega=k+2u-b$ and $3k+4u-1-3b$; the third exceeds the others by $2\ell-1>0$. So the Laurent series $\Delta$ has exact degree $3k+4u-1-3b-(2+2b+d)=\nu$. Suppose $\nu<0$. The coefficient of $z^\nu$ in the polynomial $Y'$ is zero, so the coefficient of $z^{\nu}$ in $z(\Psi/(zB))^3$ is nonzero. But that series only has exponents $\equiv1\pmod 3$, while $\nu\equiv0$. Contradiction. $\square$

## 4. Dependence over the cubes, the bound $d\le 2f+2$ and the boundary normal form

In this section the ratio is separable, so $W_0\ne0$, and the solution is normalised.

**Lemma 4.1 (dependence).** $D\cdot\operatorname{Wr}(D,F,P)=W_0W_1'-W_0'W_1$, where $\operatorname{Wr}$ is the $3\times3$ Wronskian determinant. If $d\ge 2f+2$ and $4d>7f+8$ (that is: $d\ge2f+3$, or $d=2f+2$ and $f\ge1$), then $P=cF+c'D$ with $c,c'\in\mathbb F(z^3)$.

*Proof.* $\operatorname{Wr}(gx_1,gx_2,gx_3)=g^3\operatorname{Wr}(x_1,x_2,x_3)$, so $\operatorname{Wr}(D,F,P)=D^3\operatorname{Wr}(1,F/D,P/D)=D^3\operatorname{Wr}\bigl(W_0/D^2,W_1/D^2\bigr)=D^{-1}(W_0W_1'-W_0'W_1)$. Write $W_0=B^3\Omega$ with a polynomial $\Omega$ (Lemma 2.1(4)); as $(B^3)'=0$, $W_0W_1'-W_0'W_1=B^3(\Omega W_1'-\Omega'W_1)$. Suppose this is nonzero. Since $D$ is coprime to $B$, $D$ divides $\Omega W_1'-\Omega'W_1$, whose degree is at most $(d+f-1-3b)+\omega-1$. With $\omega=2u-b-2$ (Proposition 3.3) this gives $0\le f-4b+2u-4=7f+8-4d$, against the hypothesis. So $W_0W_1'=W_0'W_1$, i.e. $(W_1/W_0)'=0$ and $W_1=cW_0$ with $c\in\mathbb F(z^3)$. Then $(P/D)'=W_1/D^2=(cF/D)'$, so $(P-cF)/D=c'\in\mathbb F(z^3)$. $\square$

**Lemma 4.2 (the multiplier $L$).** Assume $P=cF+c'D$ with $c,c'\in\mathbb F(z^3)$. Then there is a unique monic squarefree polynomial $L$ such that $LD$, $LF$, $LP$ have no component in exponent class two. Put $l=\deg L$ (not to be confused with $\ell=k+u-b$ of Section 3) and write $LD=A_0+zA_1$, $LP=J_0+zJ_1$ with cubes $A_0,A_1,J_0,J_1$. Then:

1. $W_0=L\,w_0^3$ and $W_1=L\,w_1^3$ with polynomials $w_0,w_1\ne0$, and $B\mid w_0$. Hence $3b+l\le d+f-1$, $\ l\le\omega$ and $l\equiv\omega\pmod3$.
2. $A_0J_1-A_1J_0=L^2W_1$ and $A_0P-J_0D=zLW_1$.
3. Each of $d+l$, $f+l$, $p+l$ is $0$ or $1$ modulo $3$.
4. The class-two part of $L^3B^2T$ is $z^2L^2W_1\,(J_1-B^3A_0)$.

*Proof.* $\mathbb F(z)$ is a three-dimensional vector space over $\mathbb F(z^3)$ with basis $1,z,z^2$; let $\tau$ be the coordinate of $z^2$. For $\lambda\in\mathbb F(z)$ the form $x\mapsto\tau(\lambda x)$ is $\mathbb F(z^3)$-linear, and $\lambda\mapsto\tau(\lambda\,\cdot)$ is linear and injective (if $\lambda\ne0$ then $\tau(\lambda\cdot z^2/\lambda)=1$), hence a bijection onto the dual space. The elements $D,F$ are independent over $\mathbb F(z^3)$ because $W_0\ne0$; their span $\Pi$ is a plane, it contains $P$, and it is the kernel of a linear form that is unique up to a factor in $\mathbb F(z^3)^\times$. So there is $\lambda\ne0$, unique up to a nonzero rational cube, such that $\lambda D,\lambda F,\lambda P$ have no $z^2$-coordinate. Every nonzero rational function is, in a unique way, a rational cube times a monic polynomial whose roots have multiplicity $1$ or $2$ (constants are cubes in $\mathbb F$); let $L$ be that polynomial for $\lambda$. If $X=X_0+zX_1$ with cubes $X_0,X_1$ vanishes to order $\ge2$ at $\rho$, then $X'=X_1$ vanishes at $\rho$, so $(z-\rho)^3\mid X_1$, then $(z-\rho)^3\mid X_0$: the order is $\ge3$. If $L$ had a double root $\rho$, this applied to $LD$ and $LF$ would give $D(\rho)=F(\rho)=0$. So $L$ is squarefree.

*Part (1).* For $X=X_0+zX_1$, $Y=Y_0+zY_1$ one has $XY'-X'Y=X_0Y_1-X_1Y_0$, a cube. Applied to $LD$, $LF$ this shows that $L^2W_0=(LD)(LF)'-(LD)'(LF)$ is a nonzero cube $c_0^3$. As $L$ is squarefree, $L\mid c_0$, so $L^3\mid L^2W_0$ and $W_0=L\,(c_0/L)^3$. The same for $W_1\ne0$ (Lemma 3.1) with $LD$, $LP$. If $\rho$ is a root of $B$ of multiplicity $e$ then $3e\le\operatorname{ord}_\rho(Lw_0^3)\le1+3\operatorname{ord}_\rho w_0$, so $B\mid w_0$; compare degrees. *Part (2).* The first identity is the computation in (1) for $LD$, $LP$; the second follows from $A_0(J_0+zJ_1)-J_0(A_0+zA_1)=z(A_0J_1-A_1J_0)$ after dividing by $L$. *Part (3).* A polynomial $X_0+zX_1$ has degree $\equiv0$ or $1$. *Part (4).* By Lemma 2.3(1), $B^2T=DP^2+2zB^3D^2P-z^7B^6F^3$, hence
$$L^3B^2T=(LD)(LP)^2+2zB^3(LD)^2(LP)-z\,(z^2LB^2F)^3 .$$
The last term lies in class one. Expanding the first two with $LD=A_0+zA_1$, $LP=J_0+zJ_1$, the class-two part is $z^2\bigl(A_0J_1^2+2A_1J_0J_1+2B^3A_0^2J_1+4B^3A_0A_1J_0\bigr)=z^2(A_0J_1-A_1J_0)(J_1-B^3A_0)$ in characteristic three. Use (2). $\square$

**Lemma 4.3.** Let $d\ge 2f+2$ and $4d>7f+8$, and let $L$ be as in Lemma 4.2. Then $d+l\equiv1\pmod 3$, so $\deg A_1=d+l-1$ and $\deg J_1=p+l-1$, and $A_0\ne0$. If moreover $d=2f+2$, then $f\not\equiv0\pmod3$.

*Proof.* Suppose $d+l\equiv0$. Then $\deg A_0=d+l$, while $\deg J_1\le p+l-1<3b+d+l$ because $3b+d-(b+u-1)=3d-3f-5>0$. So the class-two part of $L^3B^2T$ in Lemma 4.2(4) is nonzero of degree $2+2l+\omega+3b+d+l$, which is at most $\deg(L^3B^2T)=3l+4b+d+1-2k$. Hence $2k+\omega\le b-1$, and with $\omega=2u-b-2$ this reads $2(k+u-b)\le1$, contradicting $\ell\ge1$. So $d+l\equiv1$ by Lemma 4.2(3). Since $p=3b+6+3f-2d\equiv d\pmod 3$, also $p+l\equiv1$; this gives the two degrees. If $A_0=0$, then $LD=zA_1$ forces $L(0)=0$ (as $D(0)\ne0$), and $-J_0D=zLW_1$ shows $z^2\mid J_0$, hence $z^3\mid J_0$ ($J_0$ is a cube, and $J_0\neq0$ because $W_1\ne0$). Then $d+3\le\deg(zLW_1)=1+l+\omega\le 7f+10-3d$ (by $3b+l\le d+f-1$ and $\omega=3b+10+6f-4d$), i.e. $4d\le7f+7$: impossible. Finally, if $d=2f+2$ then $f+l\equiv(d+l)+(f-d)\equiv1-f-2=-f-1\pmod 3$, which is $2$ when $f\equiv0$, against Lemma 4.2(3). $\square$

**Theorem 4.4 (separable bound).** Every marked solution with separable ratio satisfies $d\le 2f+2$.

*Proof.* Suppose $d\ge2f+3$. Then $4d>7f+8$, so Proposition 3.3 and Lemmas 4.1–4.3 apply. Put
$$\sigma_0=d+f-1-3b-l\ \ (\ge0),\qquad \nu=3k+4u-3-5b-d\ \ (\ge0)$$
(Lemma 4.2(1) and Proposition 3.3(3)). By Lemma 4.2(2), $A_0P-J_0D=zLW_1$, and $\deg(zLW_1)=1+l+\omega=7f+10-3d-\sigma_0\le f+1<d$.

*$J_0\ne0$.* Otherwise $A_0P=zLW_1$ and $\deg A_0=1+l+\omega-p=l+5+3f-2d$. From $l\le\omega$ and $l+\omega=7f+9-3d-\sigma_0$ we get $2l\le 7f+9-3d\le f$, so $\deg A_0\le f/2+5+3f-2d<0$, while $A_0\ne0$.

*The leading terms cancel.* As $\deg(J_0D)\ge d>\deg(zLW_1)$, the leading terms of $A_0P$ and $J_0D$ cancel: $\deg A_0=d-p+\deg J_0$.

*$B^3A_0$ dominates $J_1$.* Indeed $3b+\deg A_0-\deg J_1\ge 3b+d-p-(p+l-1)=4d-7f-10+\sigma_0>0$. So $J_1-B^3A_0$ has degree $3b+d-p+\deg J_0$, and by Lemma 4.2(4) the class-two part of $L^3B^2T$ is nonzero of degree $2+2l+\omega+3b+d-p+\deg J_0$. Comparing with $\deg(L^3B^2T)=3l+4b+d+1-2k$:
$$\gamma:=l+2b+u-1-2k-\omega-\deg J_0\ \ge0 .$$

*The slack identity.* Substituting $u=2b+6+3f-2d$ and $\omega=2u-b-2$ one checks the identity of integers
$$2\nu+3\gamma+3\sigma_0+3\deg J_0=18f+24-9d .\tag{4.1}$$
The left side is $\ge0$ and the right side is $\le-3$. Contradiction. $\square$

**Definition 4.5 (ordinary normal form).** Let $d=2f+2$ with $f\not\equiv0\pmod 3$, put $v=f-b$, and let $\sigma=1$ if $f\equiv1$ and $\sigma=0$ if $f\equiv2\pmod 3$. Put
$$l=3v+1-\sigma,\qquad m=\frac{2f+2-\sigma}{3},\qquad r=\frac{f-6v+1+\sigma}{3}.$$
A normalised marked solution with $d=2f+2$ is in *ordinary normal form* if $v\ge0$, $r\ge0$ and there are a monic squarefree polynomial $L$ of degree $l$, polynomials $a\neq0$ of degree $v$, $j$ of degree $m$, $R\ne0$ of degree $r$ and a constant $t\ne0$ such that, with $h=aj-LR$,
$$LD=a^3+zh^3,\qquad LBE=t^3(1+zj^3),$$
and moreover $k\ge f+v-1$. In that case $LBE$ is squarefree and prime to $z$ (its derivative is $t^3j^3$, and it equals $t^3$ where $j=0$ and at $z=0$): $L$, $B$, $E$ have simple roots, pairwise distinct and nonzero. Also $\deg h=m+v$, because $\deg(LD)=l+d=1+3(m+v)>3v$.

**Theorem 4.6 (boundary normal form).** Let the ratio be separable and $d=2f+2$, with $f\ge1$. Then $f\not\equiv0\pmod3$, $v:=f-b$ satisfies $k\ge f+v-1$, and the multiplier $L$ of Lemma 4.2 exists. If $f\ge3$, one of the following holds.

*(Ordinary case.)* The solution is in ordinary normal form, with the multiplier $L$ of Lemma 4.2.

*(Exceptional case, $f\in\{4,5\}$ only.)* $v=1$, $l=f-1$, $L(0)\ne0$, $BE$ is a scalar multiple of $zL^2$, and $LD=a_0^3+zh^3$ with a constant $a_0\ne0$.

*Proof.* Here $4d=8f+8>7f+8$, so Proposition 3.3 and Lemmas 4.1–4.3 apply; $f\not\equiv0$ is Lemma 4.3. On the boundary, $u=f-2v+2$, $\omega=f-3v+2$, $p=2f-3v+2$, $\nu=3(k-f-v+1)$ and $\sigma_0:=d+f-1-3b-l=3v+1-l$. So $k\ge f+v-1$ is the Laurent inequality. Moreover $l\equiv1-d\equiv f-1\pmod 3$ by Lemma 4.3, and $\deg(zLW_1)=1+l+\omega=f+4-\sigma_0$.

Let $f\ge3$. *Case $J_0\ne0$.* Now $\deg(zLW_1)\le f+4<2f+2=d$, so as in the proof of Theorem 4.4 the leading terms of $A_0P$ and $J_0D$ cancel, $\deg A_0=d-p+\deg J_0$, and $B^3A_0$ dominates $J_1$ because $4d-7f-10=f-2>0$. Hence $\gamma\ge0$ and (4.1) holds, now with right side $6$:
$$2\nu+3\gamma+3\sigma_0+3\deg J_0=6 .$$
$\deg J_0$ is divisible by three, so $J_0=t^3$ is a nonzero constant. Then $\deg A_0=d-p=3v$, so $A_0=a^3$ with $\deg a=v\ge0$; $\deg J_1=p+l-1$ and $\deg A_1=d+l-1$, so $J_1=(tj)^3$ and $A_1=h^3$. Since $\sigma_0\le2$ (by the last display) and $\sigma_0=3v+1-l\equiv 2-f\pmod3$, we get $\sigma_0=\sigma$ (the number of Definition 4.5), so $l=3v+1-\sigma$, $\deg j=(p+l-1)/3=m$. By Lemma 4.2(1), $W_1=Lw_1^3$ with $\deg w_1=(\omega-l)/3=r$, and Lemma 4.2(2) reads $t^3(a^3j^3-h^3)=L^3w_1^3$, i.e. $t(aj-h)=Lw_1$. Put $R=w_1/t\neq0$. This is the ordinary normal form; the requirements $v\ge0$ and $r\ge0$ of Definition 4.5 hold because $v=\deg a$ and $r=\deg w_1$.

*Case $J_0=0$.* Then $A_0P=zLW_1$, so $\deg A_0=1+l+\omega-p=l+1-f\ge0$. From $l\le\omega$ and $l+\omega=f+3-\sigma_0$ we get $2l\le f+3$; with $l\ge f-1$ this forces $f\le5$, hence $f\in\{4,5\}$ and $l=f-1$ (for $f=4$: $l=3$; for $f=5$: $l=4$), and $A_0=a_0^3$ is a nonzero constant. Then $l\le\omega\le f+3-l=4$ and $\omega\equiv l\pmod 3$ give $\omega=l$, i.e. $v=1$, and $W_1$ is a scalar multiple of $L$; so $P=zLW_1/a_0^3$ is a scalar multiple of $zL^2$. Finally $A_0(0)=L(0)D(0)$ gives $L(0)\neq0$, and $\deg A_1=d+l-1$ gives $LD=a_0^3+zh^3$. $\square$

*Remark 4.7.* For $f=3$ Theorems 4.4 and 4.6 give $d\le7$: the value $d=8=2f+2$ is excluded because $3\mid f$.

## 5. The boundary $d=2f+2$: the zero-residue projection

For a polynomial $X$ write $\pi(X)$ for the cube root of its component $X_0$. Then $\pi$ is additive, $\pi(cX)=c^{1/3}\pi(X)$ for constants $c$, $\pi(Y^3X)=Y\pi(X)$, and $\deg\pi(X)\le\lfloor\deg X/3\rfloor$ when $\pi(X)\ne0$.

**Theorem B (zero-residue projection).** Let a normalised marked solution with separable ratio and $d=2f+2$, $f\ge1$, be in ordinary normal form (Definition 4.5). Put $G=LB$, $C=(1+zj^3)/G$, $Q=-R/t$ and
$$\Theta=C^2-z^2GQ^3,\qquad \Upsilon=t^3-z\,(Ba+tj)^3 .$$
Then $\Theta\ne0$, $\deg\Theta\le 2+\sigma-4v$, $K$ is squarefree and coprime to $G$, and $K$ divides both $\Upsilon$ and $\Theta$. Consequently
$$f+v-1\ \le\ k\ \le\ 2+\sigma-4v .$$
In particular there is no solution in ordinary normal form for $f\ge5$, and for $f=4$ the ordinary normal form forces $v=0$, $\sigma=1$, $k=3$, $b=4$, $l=0$.

*Proof.* Since $L,B,E$ are pairwise coprime, $G\mid 1+zj^3$, $C$ is a polynomial and $E=t^3C$.

*Step 1: the class-zero part of $L^3B^2T$.* As in Lemma 4.2(4),
$$L^3B^2T=(LD)(LBE)^2+2zB^3(LD)^2(LBE)-z\,(z^2LB^2F)^3 ,$$
and the last term lies in class one. Substituting the normal form and expanding, the class-zero part of the first two terms is
$$t^6a^3+z^3t^3h^3\bigl(t^3j^6+2B^3(2a^3j^3+h^3)\bigr)=\bigl(t^2a+z\,t\,h\,(tj^2+BLR)\bigr)^3$$
(in characteristic three; one uses $aj-h=LR$). Put $c=j^2-GQ$; then $tj^2+BLR=tc$, so $\pi(L^3B^2T)=t^2(a+zhc)$. Since $\deg(L^3B^2T)=3l+4b+d+1-2k$ by Lemma 2.1(3),
$$a+zhc\ne0\ \Longrightarrow\ \deg(a+zhc)\le\tfrac13\,(3l+4b+d+1-2k).\tag{5.1}$$

*Step 2: $\deg c\le m$.* If $\deg c\ge m+1$ then $\deg(zhc)\ge 2+2m+v>v=\deg a$, so $3(2+2m+v)\le 3l+4b+d+1-2k$ by (5.1). But with $d=2f+2$, $b=f-v$, $l=3v+1-\sigma$, $3m=2f+2-\sigma$ one computes
$$3(2+2m+v)-(3l+4b+d+1-2k)=2k-2f-2v+\sigma+4\ \ge\ 2+\sigma>0,$$
using $k\ge f+v-1$. Contradiction.

*Step 3: the polynomials $\Xi$, $\Theta$.* Put $\Xi=C-zjQ$. Then $G\Xi=GC-zjGQ=1+zjc$, so $\deg\Xi\le 1+2m-\deg G=1+r$ (as $\deg G=l+b=f+2v+1-\sigma$ and $2m-\deg G=r$). Next,
$$C\,\Theta=\Xi^3-z^2Q^3 ,$$
because $\Xi^3-z^2Q^3=C^3-z^3j^3Q^3-z^2Q^3=C^3-z^2Q^3(1+zj^3)=C^3-z^2Q^3GC$. The two terms on the right lie in exponent classes $0$ and $2$ and $Q\neq0$, so $C\Theta\ne0$ and $\deg(C\Theta)\le3(1+r)$. Hence $\deg\Theta\le 3(1+r)-(1+3m-\deg G)=2+\sigma-4v$.

*Step 4: $K\mid\Theta$.* Let $g_1=Ba+tj$, $g_2=Bh$ and $M=LBV$ with $V=zB^2D+E$. By the normal form
$$M=zB^3(LD)+LBE=t^3+zg_1^3+z^2g_2^3,\quad M'=g_1^3-zg_2^3,\quad M+zM'=t^3-zg_1^3=\Upsilon,\quad g_2^3M-M'^2=(tg_2-g_1^2)^3 .$$
Let $\kappa$ be a root of $K$. Then $K^2\mid V$ (as $V=sK^2T$), so $M(\kappa)=M'(\kappa)=0$. The third and fourth identities give $t^3=\kappa g_1(\kappa)^3$ and $tg_2(\kappa)=g_1(\kappa)^2$; as $t\ne0$ and $\kappa\ne0$ (Lemma 2.1(1)), $g_1(\kappa)\ne0$, so $g_2(\kappa)\ne0$. Now $M''=-g_2^3$, so $\operatorname{ord}_\kappa M=2$ exactly. As $V$ has a root of order $\ge2\operatorname{ord}_\kappa K$ at $\kappa$ and $M=LBV$: $\operatorname{ord}_\kappa K=1$ and $LB(\kappa)\ne0$. So $K$ is squarefree and coprime to $G$, and $K$ divides $\Upsilon$. From $LD=a^3+zh^3$, $h=aj-LR$ and $GC=1+zj^3$ one gets $D=a^3BC-zL^2R^3=a^3BC+zt^3L^2Q^3$, and then, with $x=a/t$,
$$V/t^3=C\bigl(1+z(Bx)^3\bigr)+z^2G^2Q^3=-C\,\Upsilon/t^3-G\,\Theta,$$
using $GC=1+zj^3$ and $3=0$. Since $K^2\mid V$ and $K\mid\Upsilon$ we get $K\mid G\Theta$, so $K\mid\Theta$.

*Conclusion.* $\Theta\ne0$, so $f+v-1\le k\le\deg\Theta\le2+\sigma-4v$. Thus $f+5v\le3+\sigma\le4$. For $f\ge5$ this is impossible. For $f=4$ it forces $v=0$ (then $\sigma=1$, as $4\equiv1$) and $k=3$. Then $b=4$, $l=3v+1-\sigma=0$. $\square$

**Lemma 5.1 (the exceptional case).** In the exceptional case of Theorem 4.6, $B=zG_1^2$, $E=eH_1^2$ and $L=G_1H_1$ with coprime monic $G_1,H_1$ and a constant $e\ne0$; in particular $b$ is odd. Hence the exceptional case does not occur for $f=5$, and for $f=4$ one has $b=3$, $\deg G_1=1$, $\deg H_1=2$.

*Proof.* $E(0)\ne0$ and $\gcd(B,E)=1$ (Lemma 2.3(2)). As $BE$ is a scalar multiple of $zL^2$ with $L$ squarefree and $L(0)\ne0$: $\operatorname{ord}_0B=1$, and each root of $L$ is a root of exactly one of $B$, $E$, with multiplicity two. So $B=zG_1^2$, $E=eH_1^2$, $L=G_1H_1$ and $b=1+2\deg G_1$. For $f=5$, $b=f-v=4$ is even. For $f=4$, $b=3$ and $l=3$. $\square$

## 6. The last quartic profile $(f,d)=(4,10)$

**Theorem C.** There is no marked solution with separable ratio and $(f,d)=(4,10)$.

*Proof.* By Theorem 4.6 the solution (normalised) is in the ordinary or in the exceptional case.

*Ordinary case.* By Theorem B, $v=0$, $\sigma=1$, $l=0$ ($L=1$), $b=4$, $k=3$, $\deg a=0$, and
$$D=a^3+zh^3,\qquad BE=t^3(1+zj^3),$$
with $a,t\in \mathbb F^\times$, $B,K$ monic of degrees $4$ and $3$. Lemma 2.3(2) gives $K^2DE=s+zB^2Q_0$ for a polynomial $Q_0$. Multiplying by $BK$:
$$K^3\,D\,(BE)-sBK=zB^3KQ_0 .$$
Apply $\pi$. For the left side, $K^3$ factors out as $K$. In $D\cdot BE=t^3(a^3+zh^3)(1+zj^3)=t^3\bigl(a^3+z(a^3j^3+h^3)+z^2h^3j^3\bigr)$ the class-zero part is $(at)^3$, so $\pi(K^3D\,BE)=atK$. Write $s=\gamma_0^3$ (in fact $\gamma_0=s$); then $\pi(sBK)=\gamma_0\pi(BK)$. For the right side, $\pi(zB^3X)=B\pi(zX)$ and $\pi(zX)=z\,X_2^{1/3}$ is divisible by $z$, so $\pi(zB^3KQ_0)\equiv0\pmod{zB}$. Therefore
$$atK\equiv\gamma_0\,\pi(BK)\pmod{zB}.$$
Now $\deg(BK)=7$, so $\deg\pi(BK)\le2$, while $atK$ is a nonzero multiple of a monic cubic. The difference has degree exactly $3<5=\deg(zB)$ and is nonzero, so it cannot be divisible by $zB$. Contradiction. (This uses neither squarefreeness of $B$ nor any restriction on the field of definition of the coefficients.)

More generally, in the two-component form $D=a^3+zh^3$, $BE=t^3(1+zj^3)$ with constants $a,t$ and monic $B,K$ of degrees $b,k$, the same argument excludes $b/2<k\le b$: then $\deg\pi(BK)\le (b+k)/3<k$ and the discrepancy has degree $k<\deg(zB)$.

*Exceptional case.* By Lemma 5.1, $b=3$, $B=zG_1^2$, $L=G_1H_1$, $E=eH_1^2$ with $G_1=z-\rho$, $H_1=z^2+\beta z+\delta$, and $LD=\alpha+zh^3$ with $\alpha=a_0^3\ne0$. Here $\rho\ne0$, $\delta\ne0$ ($L(0)\ne0$) and $H_1(\rho)\ne0$ ($L$ is squarefree). The Laurent inequality gives $k\ge f+v-1=4$.

*Step (i).* *$K$ is a scalar multiple of $\Sigma^2$ with $\Sigma=H_1+r\,zG_1$, $r\ne0$.* Multiply $V=zB^2D+E=z^3G_1^4D+eH_1^2$ by $H_1$ and use $G_1H_1D=\alpha+zh^3$:
$$H_1V=z^3G_1^3(\alpha+zh^3)+eH_1^3=\Sigma_1^3+z\,\Omega^3,\qquad \Sigma_1=e^{1/3}H_1+a_0zG_1,\quad \Omega=zG_1h .$$
Here $\Sigma_1\neq0$ ($\Sigma_1(0)=e^{1/3}\delta$), $\deg\Sigma_1\le2$, and $\Sigma:=e^{-1/3}\Sigma_1=H_1+rzG_1$ with $r=a_0e^{-1/3}\ne0$. Differentiating, $(H_1V)'=\Omega^3$. At a root $\kappa$ of $K$ the polynomial $V$, hence $H_1V$, has a root of order $\ge2$, so $\Omega(\kappa)=0=\Sigma_1(\kappa)$. Let $g=\gcd(\Sigma_1,\Omega)$, $\Sigma_1=g\Sigma_2$, $\Omega=g\Omega_2$, and let $\mu$ be the order of $g$ at $\kappa$. Then $H_1V=g^3(\Sigma_2^3+z\Omega_2^3)$ and the second factor is squarefree (its derivative is $\Omega_2^3$, and $\gcd(\Sigma_2,\Omega_2)=1$). So $2\operatorname{ord}_\kappa K\le\operatorname{ord}_\kappa V\le3\mu+1$, i.e. $\operatorname{ord}_\kappa K\le\lfloor(3\mu+1)/2\rfloor\le2\mu$, with equality only if $\mu=1$. Thus $4\le k\le2\deg g\le2\deg\Sigma_1\le4$. Hence equality everywhere: $\deg\Sigma=2$, $\Sigma$ has two simple roots, each is a double root of $K$, and $K=\kappa_0\Sigma^2$ for a constant $\kappa_0$.

*Step (ii).* *Contact at $z=\rho$ and at the mark.* Put $N_0=\alpha+zh^3$, so $H_1D=N_0/G_1$. Because $h^3$ is a cube, in the variable $G_1$ one has $h^3=h(\rho)^3+O(G_1^3)$ and $z=\rho+G_1$, so $N_0=(\alpha+\rho h(\rho)^3)+h(\rho)^3G_1+O(G_1^3)$. As $G_1\mid N_0$: $\alpha+\rho h(\rho)^3=0$ and $H_1D=h(\rho)^3+O(G_1^2)$, with $h(\rho)^3=-\alpha/\rho\ne0$. The congruence $K^2DE\equiv s\pmod{zB^2}$ with $zB^2=z^3G_1^4$ and $K^2DE=\kappa_0^2e\,\Sigma^4H_1\cdot(H_1D)$ shows that $\Sigma^4H_1\cdot(H_1D)$ is constant modulo $G_1^2$ and modulo $z^3$. Modulo $G_1^2$: since $H_1D$ has zero derivative and nonzero value at $\rho$, $(\Sigma^4H_1)'(\rho)=0$. Now $(\Sigma^4H_1)'=\Sigma^3(\Sigma'H_1+\Sigma H_1')$, $\Sigma(\rho)=H_1(\rho)$ and $\Sigma'(\rho)=H_1'(\rho)+r\rho$, so $H_1(\rho)^4\bigl(2H_1'(\rho)+r\rho\bigr)=0$, hence $r\rho=H_1'(\rho)=2\rho+\beta$. Then $\Sigma=(\beta/\rho)z^2+\rho z+\delta$. Modulo $z^3$: $\Sigma^3\equiv\Sigma(0)^3$ and $N_0\equiv\alpha(1+yz)$ with $y=h(0)^3/\alpha$, so $H_1\Sigma\,(1+yz)\equiv\kappa_1(z-\rho)\pmod{z^3}$ for a constant $\kappa_1$. Writing $H_1\Sigma=C_0+C_1z+C_2z^2+\cdots$ this means $C_0=-\kappa_1\rho$, $C_1+yC_0=\kappa_1$, $C_2+yC_1=0$; eliminating $\kappa_1$ and $y$: $\rho C_0C_2=C_1(C_0+\rho C_1)$. With $C_0=\delta^2$, $C_1=\delta(\rho+\beta)$, $C_2=\delta\beta/\rho+\beta\rho+\delta$ one finds
$$\rho C_0C_2-C_1(C_0+\rho C_1)=-\rho\,\delta^2(\rho^2+\rho\beta+\beta^2)=-\rho\,\delta^2(\beta-\rho)^2 .$$
So $\beta=\rho$ and $r=(2\rho+\beta)/\rho=0$, contradicting $r\ne0$. $\square$

**Exact computer checks of Theorem C (ordinary and exceptional case), independent of the hand proof.** They are in `checks/` of the first version of this paper, driver `check_410_closure.py` (final line `PASS`).

1. *Gröbner basis over $\mathbb F_3[\text{unknowns}]$* (CoCoA-5.4; a unit ideal over $\mathbb F_3$ means no solution over any extension). The ordinary chart is encoded with $B=z^4+b_3z^3+\dots+b_0$, $K$ monic of degree $3$ (and, as an extra, $4$), the cubes $j_i^3$, $R_i^3$, $t^3$, $a^3$ as independent unknowns (exact, as Frobenius is bijective on $\overline{\mathbb F}_3$), the conditions $B\mid1+zj^3$, $D$ monic of degree $10$, and the congruence $K^3D(BE)\equiv sBK\pmod{zB^3}$; $18$ unknowns, $18$ equations, result **unit ideal** for $\deg K=3$ and for $\deg K=4$. It does not use the projection $\pi$. The exceptional chart is encoded with $G_1=z-1$ (a dilated model; the encoding keeps the constant of the mark congruence and the constant $r$ as free unknowns, so the relations it uses are invariant under dilation together with rescaling of $D$, $E$, $K$; the hand proof above does not depend on this model), $K\propto\Sigma^2$, and the congruence modulo $z^3G_1^4$; $10$ unknowns, result **unit ideal**. A control with the mark weakened to modulus $z^2G_1^4$ returns **not the unit ideal**, so the pipeline does see solutions when they exist. These CoCoA runs were made by the author of the first version; they were not repeated in the revision (no external solver was run in the revision).
2. *Exhaustive search over $\mathbb F_3$* (`check_410_enumeration.py`, python-flint; rerun in the revision): for the $24$ monic squarefree quartics $B$ with $B(0)\ne0$ whose forced $j$ has degree $3$, all $27$ quadratics $R$, $2$ values of $t$, $27$ cubics $K$ and $2$ signs $s$: $968$ tuples satisfy the congruence modulo $zB^2$ (a control), and **none** modulo $zB^3$ nor the full congruence $K^2DE\equiv s\pmod{zB^2}$. This is a search over $\mathbb F_3$ only.

Both checks run inside the normal form of Theorem 4.6.

## 7. The three small boundary profiles $(f,d)=(0,2),(1,4),(2,6)$

Theorem 4.4 leaves the boundary $d=2f+2$. For $f\ge3$ it is treated in Sections 4–6. For $f\le2$ the normal form theorem does not apply as stated, and we argue directly. In this section the solution is normalised and the ratio is separable.

**Proposition 7.1 ($(f,d)=(0,2)$).** There is no marked solution with separable ratio, $f=0$ and $d=2$.

*Proof.* Here $W_0=-D'F$ is nonzero of degree at most $1$, and $B^3\mid W_0$, so $B=1$, $u=2b+6+3f-2d=2$ and $\deg T=d+2b+1-2k=3-2k$, so $k\in\{0,1\}$. The system (2.1) with $D=z^2+d_1z+d_0$, $E=e_2z^2+e_1z+e_0$, $F=\varphi$, $K$ monic of degree $k$ and the open condition $d_0e_0\varphi\ne0$ (one Rabinowitsch variable) was given to a Gröbner basis computation over $\mathbb F_3$: for each of the four pairs $(k,s)$ the reduced basis is $\{1\}$ (`small_boundary.py f0d2`; $7$ or $8$ unknowns). A unit ideal over $\mathbb F_3$ has no zero over $\overline{\mathbb F}_3$. $\square$

**Proposition 7.2 ($(f,d)=(1,4)$).** There is no marked solution with separable ratio, $f=1$ and $d=4$.

*Proof.* $4d=16>7f+8$, so Proposition 3.3 and Lemmas 4.1–4.3 apply. From $3b+l\le d+f-1=4$ we get $b\le1$; put $v=1-b$. Then $u=3-2v$, $p=4-3v$, $\omega=3-3v$, and $l\equiv1-d\equiv0\pmod 3$ with $l\le\omega$ and $3b+l\le4$ forces $l=0$: $L=1$, so $D=A_0+zA_1$ and $P=J_0+zJ_1$ with cubes $A_i,J_i$, $\deg A_1=3$, $\deg J_1=p-1$.

*$b=0$.* Then $B=1$, $P=E$ is linear with $E(0)\neq0$, $W_1$ is a nonzero constant, and the Laurent inequality of Proposition 3.3, here $\nu=3(k+b-1)\ge0$, gives $k\ge1$. $J_0=E(0)\ne0$, so in $A_0P-J_0D=zW_1$ the degree-four terms must cancel: $\deg A_0=3$. By Lemma 4.2(4) the class-two part of $T$ is $z^2W_1(J_1-A_0)$, of degree $5$. But $\deg T=d+2b+1-2k=5-2k\le3$. Contradiction.

*$b=1$.* Then $\deg J_1=3$ and $\omega=3$. If $\deg A_0=3$, the class-two part of $B^2T$, namely $z^2W_1(J_1-B^3A_0)$, has degree $2+3+6=11>\deg(B^2T)=9-2k$. So $A_0=\alpha$ is a constant and $D=z^4+\varepsilon z+\alpha$. In $\alpha P-J_0D=zW_1$ the right side has degree $4$, so $\deg J_0<3$: $J_0=p_0$ is a constant (possibly zero) and $P=BE=p_4z^4+p_1z+p_0$. Finally $\deg T=7-2k\ge0$ gives $k\le3$. The system (2.1) with these shapes ($D=z^4+\varepsilon z+\alpha$, $B=z+\beta$, $E=(p_4z^4+p_1z+p_0)/B$ with zero remainder, $F=f_1z+f_0$, $K$ monic of degree $k\le3$, and $\alpha f_1E(0)\ne0$) was given to a Gröbner basis computation over $\mathbb F_3$: for each of the eight pairs $(k,s)$ the reduced basis is $\{1\}$ (`small_boundary.py f1d4`; $9$ to $12$ unknowns). $\square$

*Remark (how far these two computations were repeated).* For Proposition 7.1 the referee of this revision obtained the unit ideal again with two encodings that do not use (2.1) (directly from Definition 1.1 for $k=0$, and through $U=K^4DT$, $(U-1)T=z^2S$ for $k=0,1$), and a control with the mark equations dropped that is not the unit ideal for $k=0$. For Proposition 7.2 a second encoding through $T$, with the equation $(K^4DT-1)T=z^2B^4S$ and without $V$ and $E$ (`small_boundary_f1d4_alt.py`), gives the unit ideal for $k=0$ and both signs; for $k\ge1$ it did not terminate within three minutes, so the cases $k=1,2,3$ of Proposition 7.2 rest on one computation.

**Proposition 7.3 ($(f,d)=(2,6)$: reduction to one residual family).** Let a normalised marked solution have separable ratio, $f=2$ and $d=6$. Then $b=2$, $k\in\{1,2\}$, and the solution is in ordinary normal form (Definition 4.5) with $(v,\sigma,l,m,r)=(0,0,1,2,1)$: there are $\lambda\in\mathbb F^\times$, constants $a,t\ne0$, a quadratic $j$ and a linear $R\neq0$ with
$$L=z-\lambda,\qquad LD=a^3+z\,(aj-LR)^3,\qquad LBE=t^3(1+zj^3).$$
Moreover $K$ is squarefree and coprime to $zLB$, it divides $\Theta$ and $\Upsilon$ of Theorem B, and
$$a\,t\,K=s\,\pi(L^2BK),\qquad t^3\,L\,K^2\,R^3\equiv s\,B'\pmod B .\tag{7.1}$$
In particular $at=s$ if $k=2$.

*Proof.* $4d=24>7f+8=22$, so Proposition 3.3, Lemmas 4.1–4.3 and the first part of Theorem 4.6 apply. From $3b+l\le d+f-1=7$ we get $b\le2$; put $v=2-b$. Then $u=4-2v$, $p=6-3v$, $\omega=4-3v\ge0$, so $v\in\{0,1\}$, and $k\ge v+1$. Further $l\equiv1\pmod 3$ with $l\le\omega$ and $3b+l\le7$, hence $l=1$ in both cases (for $v=1$ because $\omega=1$, for $v=0$ because $3b=6$); write $L=z-\lambda$. Also $\deg A_1=6$ and $\deg J_1=p$.

*$v=1$ ($b=1$, $u=2$, $p=3$, $\omega=1$, $k\ge2$).* $W_1$ is a nonzero scalar multiple of $L$ and $\deg(zLW_1)=3$. If $J_0\ne0$, the leading terms of $A_0P$ and $J_0D$ in $A_0P-J_0D=zLW_1$ cancel, so $\deg A_0=3+\deg J_0\ge3$ and $\deg(B^3A_0)\ge6>3=\deg J_1$; then the class-two part of $L^3B^2T$ (Lemma 4.2(4)) has degree $2+2+1+3+\deg A_0\ge11$, but $\deg(L^3B^2T)=14-2k\le10$. So $J_0=0$ and $A_0P=zLW_1$: $A_0=a_0^3$ is a nonzero constant and $BE$ is a scalar multiple of $zL^2$. As $E(0)\ne0$, $\gcd(B,E)=1$ and $\deg B=1$: $B=z$, $\lambda\ne0$ and $E=eL^2$. Now argue as in the exceptional case of Theorem C with $G_1=1$, $H_1=L$: $LV=z^3(a_0^3+zh^3)+eL^3=\Sigma_1^3+z\Omega^3$ with $\Sigma_1=e^{1/3}L+a_0z$ of degree at most $1$ and $\Sigma_1(0)\neq0$, and $2\le k\le2\deg\Sigma_1\le2$. So $K=(z-\kappa)^2$ where $\kappa$ is the root of $\Sigma=L+rz$, $r=a_0e^{-1/3}\neq0$, i.e. $(1+r)\kappa=\lambda$. The congruence $K^2DE\equiv s\pmod{z^3}$ reads, with $(z-\kappa)^4\equiv-\kappa^3(z-\kappa)$ and $LD\equiv a_0^3(1+yz)\pmod{z^3}$:
$$(z-\kappa)(z-\lambda)(1+yz)\equiv\text{const}\pmod{z^3},$$
that is $\kappa\lambda y=\kappa+\lambda$ and $(\kappa+\lambda)y=1$. Hence $(\kappa+\lambda)^2=\kappa\lambda$, i.e. $(\kappa-\lambda)^2=0$ in characteristic three. Then $r=0$. Contradiction.

*$v=0$ ($b=2$, $u=4$, $p=6$, $\omega=4$, $k\ge1$).* Here $\deg J_1=6$. If $\deg A_0\ge3$ then $\deg(J_1-B^3A_0)=6+\deg A_0\ge9$ and the class-two part of $L^3B^2T$ has degree $\ge2+2+4+9=17>\deg(L^3B^2T)=18-2k$. So $A_0=a^3$ is a nonzero constant (Lemma 4.3). In $a^3P-J_0D=zLW_1$ the right side has degree $6=\deg P$, so $\deg J_0<3$. If $J_0=0$ then $BE=P$ is a scalar multiple of $zLW_1=zL^2w_1^3$ with $w_1$ linear; as $E(0)\ne0$ and $\gcd(B,E)=1$, $B$ would be the full power of $z$ in $zL^2w_1^3$ times full powers of other linear factors, of total degree $2$; the multiplicities available are $1$ (for $z$), $2$ and $3$ (or their sums if roots coincide), and none of the possible choices gives degree $2$ with $z\mid B$. So $J_0=t^3\ne0$, $J_1=(tj)^3$ with $\deg j=2$, $A_1=h^3$, and as in the proof of Theorem 4.6, $t(aj-h)=Lw_1$; with $R=w_1/t$ this is the ordinary normal form with $(v,\sigma,l,m,r)=(0,0,1,2,1)$. Theorem B (valid for $f\ge1$) gives $1\le k\le2$, $K$ squarefree and coprime to $G=LB$, $K\mid\Theta$, $K\mid\Upsilon$; and $K(0)\neq0$ by Lemma 2.1(1).

*The relations (7.1).* By Lemma 2.3(2), $K^2DE=s+zB^2Q_0$. Multiply by $L^2BK$: $K^3(LD)(LBE)-sL^2BK=zL^2B^3KQ_0$. The class-zero part of $(LD)(LBE)=t^3(a^3+zh^3)(1+zj^3)$ is $(at)^3$, so applying $\pi$ as in the proof of Theorem C, $atK-s\pi(L^2BK)$ is divisible by $zB$. Its degree is at most $2<3$, so it is zero. For the second relation evaluate $K^2DE=s$ at a root $\beta$ of $B$: by $D=a^3BC-zL^2R^3$ (proof of Theorem B), $D(\beta)=-\beta L(\beta)^2R(\beta)^3$; differentiating $GC=1+zj^3$ gives $L(\beta)B'(\beta)C(\beta)=j(\beta)^3=-1/\beta$; and $E=t^3C$. Hence $t^3K(\beta)^2L(\beta)R(\beta)^3=sB'(\beta)$. As $B$ has simple roots (Definition 4.5), this is the congruence modulo $B$. $\square$

**The residual family.** Let $\mathcal R$ be the set of normalised marked solutions with separable ratio, $(f,d,b)=(2,6,2)$ and $k\in\{1,2\}$ described in Proposition 7.3. In coordinates it is a system in the unknowns $\lambda$, the two coefficients of $B$, the cubes $a^3,t^3$, the $k$ coefficients of $K$ (the polynomials $j$ and $R$ are determined by $L$, $B$: $j$ by $G\mid1+zj^3$ and $R$ by $\deg(j^2+GR/t)\le2$, which is Step 2 of Theorem B), with the equations: $D$ monic; $K^2DE\equiv s\pmod{zB^2}$; $K^2\mid zB^2D+E$; $K\mid\Theta$; and (7.1).

**Statement Q (quoted, not proved here).** $\mathcal R$ is empty.

*Source and status of Statement Q.* It is a special case of the statement "every marked solution has $f\ge3$" of the project file `GCD_FOUR_ABEL.md` (section "Quadratic primitive numerators are excluded in every crossing degree"), whose proof there ends in Gröbner basis certificates computed with CoCoA. Those certificates were not rerun for the first version of this paper and were not rerun for this revision. For this revision the system of $\mathcal R$ was given to the Gröbner basis routine of SymPy over $\mathbb F_3$ in three encodings (`small_boundary.py f2d6`, `small_boundary_f2d6.py`, `small_boundary_f2d6_eval.py`; $10$ to $14$ unknowns); no run terminated within its time limit (between three and fourteen minutes per case). So Statement Q is neither confirmed nor contradicted by an independent exact computation in this revision. A dedicated Gröbner basis system should decide it quickly; the files are ready to run.

*Evidence (not a proof).* An exhaustive search finds no point of $\mathcal R$ whose coordinates $\lambda$, $B$, $a^3$, $t^3$, $K$ all lie in $\mathbb F_3$, $\mathbb F_9$ or $\mathbb F_{27}$ (`residual_family_small_fields.py`). As a control, over $\mathbb F_9$ there are $560$ triples $(LB,t^3,K)$ that satisfy all conditions except the two relations (7.1) coming from the mark. A point of $\mathcal R$ over $\overline{\mathbb F}_3$ could have coordinates in a larger field, so this proves nothing.

*Remark 7.4 (the system for $\mathcal R$ in closed form).* Write $j^3=J(z^3)$, $Q^3=Q_c(z^3)$ with $Q=-R/t$, $h^3=H(z^3)$, so that $H(w)=a^3J(w)+t^3(w-\lambda^3)Q_c(w)$, and let $B^{F}$ be $B$ with its coefficients cubed. Then $M:=LBV=t^3+z\bigl(a^3B^F(z^3)+t^3J(z^3)\bigr)+z^2B^F(z^3)H(z^3)$, and at a root $\kappa$ of $K$ the conditions $M(\kappa)=M'(\kappa)=0$ read
$$t^3=\kappa^2B(\kappa)^3H(\kappa^3),\qquad \kappa\,\bigl(a^3B(\kappa)^3+t^3J(\kappa^3)\bigr)=t^3 .$$
Together with $D$ monic and (7.1) these are $4+3k$ scalar equations for the $5+k$ unknowns $\lambda,b_1,b_0,a^3,t^3$ and the roots of $K$ (the condition $K\mid\Theta$ follows from them, as in Step 4 of Theorem B). The system is overdetermined by $2k-1$ equations, but we did not find a contradiction by hand.

## 8. Proof of Theorem A, and the inseparable case

**Proof of Theorem A.** Let the ratio be separable. By Theorem 4.4, $d\le2f+2$. Suppose $d=2f+2$ and normalise (Lemma 2.2).

* $f=0$ and $f=1$ are impossible by Propositions 7.1 and 7.2.
* $f=2$: the solution lies in $\mathcal R$ by Proposition 7.3.
* $f=3$ is impossible by Theorem 4.6 ($f\not\equiv0\pmod 3$).
* $f=4$ is impossible by Theorem C.
* $f\ge5$: by Theorem 4.6 the solution is in ordinary normal form, or $f=5$ and it is in the exceptional case. The first is impossible by Theorem B, the second by Lemma 5.1. $\square$

**Fact IV (inseparable ratios; quoted, not proved here).** If the ratio is inseparable then $f\ge6$ and $d\le 2f+3$. Let $o$ be the number of distinct roots of $D$ of odd multiplicity. If $19d>36f+54$ then $3d+o\le 6f+9$.

*Source.* `GCD_FOUR_ABEL.md`, sections "The marked sign and denominator sites give slope two on both branches" and "Odd denominator multiplicities exclude the inseparable endpoint". *Status.* Hand proofs in an unpublished project file, with a symbolic verifier (`check_abel_denominator_polar.py`) that checks the stated identities and degree comparisons. In this revision we read the statements and the final steps of the two sections and compared them with Fact IV as stated here; we did not re-derive the chain that leads to them. The clause $f\ge6$ is not used in the deduction of Theorem A′ below, but it belongs to the quotation: the file's proof of the strip bound is written under it ("Here $f\ge6$"), and the file obtains it in the section "Every inseparable primitive ratio needs numerator degree at least six" from its exclusions of constant, linear and inseparable cubic numerators, which use computer certificates that were not rerun.

**Proof of Theorem A′ from Fact IV and Statement Q.** For separable ratios this is Theorem A together with Statement Q. Let the ratio be inseparable. By Lemma 2.1(5), $3\mid d$ and $3\mid f$. By Fact IV, $d\le 2f+3$. If $d=2f+3$ then $19d=38f+57>36f+54$, so $3d+o\le6f+9=3d$, i.e. $o=0$: every root of $D$ has even multiplicity and $d$ is even. But $2f+3$ is odd. So $d\le 2f+2$. Since $3\mid f$ we have $2f+1\equiv1$ and $2f+2\equiv2$ modulo $3$, whereas $3\mid d$. Hence $d\le 2f$. $\square$

*Remark 8.1 (further statements of the project file, not used).* The file states more: every marked solution has $f\ge3$ (hand reductions and CoCoA certificates; Propositions 7.1–7.3 recover from it exactly what Theorem A needs, except Statement Q), and on the inseparable branch $f\ge6$ and $d\le2f-3$ (the last case $(f,d)=(6,12)$ ends in a computer elimination that leaves ten Frobenius orbits, each of which fails a Pell test; certificates `verify_cert.py` and `final_check.py` of an earlier independent check pass). Of this, only $f\ge6$ on the inseparable branch enters this paper, as part of Fact IV; nothing was re-examined here.

*Remark 8.2 (attainment).* Theorem A is an upper bound. The next possible separable boundary is $d=2f+1$, and nothing in this paper or in the project files decides whether any marked solution exists at all. In particular we do not know whether the bound is attained, or whether the set of marked solutions is empty.

*Remark 8.3 (the Wronskian condition is essential).* Over $\mathbb F_3$ the quintuple $A=z^5+1$, $H=1$, $B=z^2$, $N=2z^5+1$, $U=2z^{15}+z^{10}+1$ satisfies (M0)–(M3): with $y=z^5$, $U=2(y+1)(y^2+y+2)$, $U-1=y^2(2y+1)$ and $NU=y^4+y^3+y^2+2y+1=(y+1)^4+y(y+1)$. Its ratio $1/(z^5+1)$ is separable with $(f,d)=(0,5)$, so $d>2f+2$. It is not a marked solution, because $AH'-A'H=z^4$ is not divisible by $B^3=z^6$. So Theorem A fails without (M4). *Provenance.* This example was found by a referee agent by exhaustive search over $\mathbb F_3$ and checked by hand by that agent; on 7 December 2026 a second agent checked it again, by hand and with its own exact computation over $\mathbb F_3$.

## 9. Characteristic zero: status remarks (not theorems)

Nothing above transfers to characteristic zero. For orientation we record the status of the neighbouring characteristic-zero system (the normalised Abel equation for $\gcd$-four order pairs, in odd Abel degree $n$), as it stands in the project files. These are *remarks* of exact-computation and hand-proof status, not results of this paper, and none of them was re-examined in this revision.

* Degree eight (orders $(88,60)$): finiteness (length at most $2249$ per sign after normalisation) and then emptiness are recorded in `OCTIC_ABEL_FINITENESS.md`.
* Degree nine (orders $(100,68)$): excluded on both leading signs; the certificate is a weight-$62$ Macaulay matrix at the prime $37$ of size $106{,}478\times90{,}192$ of full column rank $90{,}192$ with pivot product $2$ (`NONIC_LEADING_COEFFICIENTS.md`, "The unrestricted nonic is excluded").
* Degree ten (orders $(112,76)$): the file records an exclusion by a weight-$76$ rank certificate at the prime $37$ (selected $48{,}500$ rows, pivot product $24$), and says itself that independent reproduction "remains desirable". An earlier milestone only had finiteness after scaling (length at most $249{,}528$ per sign). **We make no claim about degree ten.**
* Degree eleven (orders $(124,84)$): open.

## 10. The $p$-curvature of generalised Airy equations

This section is independent of Sections 1–9. In it $p$ is any prime and the letters $F$, $W$, $D$, $M$ have the meaning given here, not that of the earlier sections.

Let $k$ be a field of characteristic $p>0$, $\mathcal W=k[a]\langle D\rangle$ the first Weyl algebra ($Da-aD=1$), $r,n\ge1$ integers, $\mathcal P=D^r-a^n$ and $M=\mathcal W/\mathcal W\mathcal P$, the left module of the scalar equation $D^ry=a^ny$. As $\mathcal P$ is monic in $D$, $M$ is free over $k[a]$ on $e_j=D^j$, $0\le j<r$. The element $D^p$ is central in $\mathcal W$ (because $[D^p,a]=pD^{p-1}=0$), so left multiplication by $D^p$ is a $\mathcal W$-linear, in particular $k[a]$-linear, endomorphism $\psi$ of $M$: the $p$-curvature of the equation. Let $\Psi\in M_r(k[a])$ be its matrix and $\chi(W)=\det(W-\Psi)\in k[a][W]$. Put $F=a^p$.

**Theorem D.** If $p\nmid r+n$ then $\chi(W)=W^r-F^n$.

**Theorem D′ (any $r,n$).** Let $m'$ be the largest divisor of $r+n$ prime to $p$. Then $\chi\in k[F][W]$, every monomial $F^iW^j$ of $\chi$ satisfies
$$ri+nj\le rn\qquad\text{and}\qquad m'\mid i-j+r ,$$
and the part of $\chi$ on the line $ri+nj=rn$ is exactly $W^r-F^n$.

Theorem D is the case $m'=r+n$ of Theorem D′ (see the end of the proof). For coprime $r,n$ the plane curve $W^r=F^n$ is parametrised bijectively by $F=\tau^r$, $W=\tau^n$ and has one point at infinity. At a point with $WF\ne0$ it is smooth because $p$ cannot divide both $r$ and $n$. At the origin the partial derivatives $rW^{r-1}$ and $-nF^{n-1}$ both vanish when $r,n\ge2$, and the local semigroup is $\langle r,n\rangle$; so for $r,n\ge2$ the curve is cuspidal. For $r=2$, $n=2m+1$ this is the cusp of $y''=a^{2m+1}y$ at every prime $p\nmid 2m+3$; for $m=0$ ($r=2,n=1$) it is the smooth parabola $W^2=F$.

*Proof of Theorems D and D′.* Let $\Gamma$ be the matrix of $D$ on $M$: $De_j=e_{j+1}$ for $j<r-1$ and $De_{r-1}=a^ne_0$.

*Step 1: the coefficients of $\chi$ lie in $k[a^p]$.* $\psi$ commutes with $D$; writing $D(fe_j)=f'e_j+fDe_j$ this says $\Psi'=\Psi\Gamma-\Gamma\Psi$. With $X=\operatorname{adj}(W-\Psi)$, a polynomial in $\Psi$ (Cayley–Hamilton), $\chi'=-\operatorname{tr}(X\Psi')=-\operatorname{tr}(X\Psi\Gamma)+\operatorname{tr}(X\Gamma\Psi)=-\operatorname{tr}(\Psi X\Gamma)+\operatorname{tr}(\Psi X\Gamma)=0$. A polynomial with zero derivative in characteristic $p$ is a polynomial in $a^p$. (The commutation $\Psi'=[\Psi,\Gamma]$ is the horizontality of the $p$-curvature, Katz [4, Proposition 5.2]; the consequence that the characteristic polynomial has coefficients in $k[a^p]$ is classical and is recalled, for instance, in [7, Section 3]. The three lines above prove it.)

*Step 2: degree bounds.* Give $a^\alpha D^\beta$ the weight $r\alpha+n\beta$. Claim: for $m\ge0$, in $M$ we have $D^m=\sum_{i<r}c_{m,i}(a)e_i$ with $\deg c_{m,i}\le n(m-i)/r$, and the coefficient of $a^{n(m-i)/r}$ in $c_{m,i}$ is $1$ if $m\equiv i\pmod r$ and $0$ otherwise. For $m<r$ this is clear. For $m\ge r$, $D^m=D^{m-r}(\mathcal P+a^n)\equiv D^{m-r}a^n=\sum_s\binom{m-r}{s}(a^n)^{(s)}D^{m-r-s}$; the term $s=0$ is $a^nD^{m-r}$ and the term with $s\ge1$ is $a^{n-s}D^{m-r-s}$ times an integer. By induction the $s$-th term contributes degree at most $n-s+n(m-r-s-i)/r=n(m-i)/r-s(r+n)/r<n(m-i)/r$ when $s\ge1$; the $s=0$ term gives the bound with the stated top coefficient. Now $\psi(e_j)=D^{p+j}\cdot1$, so $\deg\Psi_{ij}\le n(p+j-i)/r$. The coefficient of $W^{r-b}$ in $\chi$ is $(-1)^b$ times the sum of the principal $b\times b$ minors, each a sum of products $\prod\Psi_{\sigma(i),i}$ of degree at most $\sum n(p+i-\sigma(i))/r=npb/r$. By Step 1 it equals $\gamma_b(F)$ with $\deg\gamma_b\le nb/r$. So $\chi$ is supported on monomials $F^iW^j$ with $ri+nj\le rn$.

*Step 3: the top part.* The monomials on the line $ri+nj=rn$ come from the top coefficients only; these form the matrix of multiplication by $\xi^p$ on $k[a][\xi]/(\xi^r-a^n)$ in the basis $\xi^j$ (by the second part of the claim in Step 2). Its characteristic polynomial is $\prod_i(W-\xi_i^p)$ over the roots $\xi_i$ of $\xi^r-a^n$ in an algebraic closure of $k(a)$ (with multiplicity). In characteristic $p$, $\prod_i(X^p-\xi_i^p)=\bigl(\prod_i(X-\xi_i)\bigr)^p=(X^r-a^n)^p=X^{rp}-a^{np}$; with $W=X^p$ this is $W^r-a^{np}$. So the monomials of $\chi$ on that line are exactly $W^r-F^n$.

*Step 4: the congruence.* As $p\nmid m'$ there is a primitive $m'$-th root of unity $\zeta$ in $\bar k$; $\zeta^p$ is again primitive, and $\zeta^{r+n}=1$. The map $a\mapsto\zeta a$, $D\mapsto\zeta^{-1}D$ is an automorphism $\theta$ of $\mathcal W\otimes\bar k$ and $\theta(\mathcal P)=\zeta^{-r}\mathcal P$. It induces a bijection $\theta_M$ of $M\otimes\bar k$ with $\theta_M(e_j)=\zeta^{-j}e_j$ and $\theta_M(xm)=\theta(x)\theta_M(m)$; moreover $\psi\theta_M=\zeta^{p}\theta_M\psi$. In matrix terms $\Psi_{ij}(\zeta a)=\zeta^{i-j-p}\Psi_{ij}(a)$, i.e. $\Psi(\zeta a)=\zeta^{-p}\Lambda\Psi(a)\Lambda^{-1}$ with $\Lambda=\operatorname{diag}(\zeta^i)$. Hence $\chi(\zeta a,W)=\zeta^{-pr}\chi(a,\zeta^pW)$. A monomial $F^iW^j$ of $\chi$ therefore satisfies $\zeta^{p(i-j+r)}=1$, so $m'\mid i-j+r$. This proves Theorem D′.

*Step 5: the case $p\nmid r+n$.* Then $m'=r+n$. In the triangle $ri+nj\le rn$, $i,j\ge0$ one has $-r\le i-j\le n$, and the values $-r$ and $n$ are attained only at $(i,j)=(0,r)$ and $(n,0)$ (for $i-j=-r$ the inequality gives $(r+n)i\le0$; for $i-j=n$ it gives $(r+n)j\le0$). So $\chi=W^r+cF^n$, and by Step 3, $c=-1$. $\square$

*What the computer adds.* Two independent exact computations. (i) `check_airy_pcurvature.py` (first version of this paper; rerun) computes $\Psi$ by direct application of $D$ and the characteristic polynomial by the Berkowitz algorithm for $p\in\{3,5,7\}$, $1\le r\le4$, $1\le n\le6$: in the $55$ cases with $p\nmid r+n$ the result is $W^r-a^{np}$. (ii) `check_airy_independent.py` (new; pure integer arithmetic modulo $p$, the recursion of Step 2 and the Leibniz expansion of the determinant, no computer-algebra library) covers $p\in\{2,3,5,7,11\}$, $1\le r\le5$, $1\le n\le8$, that is $200$ cases: Theorem D in the $150$ cases with $p\nmid r+n$, and in all $200$ cases the support statement and the top line of Theorem D′ and the degree bound of Step 2. For $p\mid r+n$ the polynomial is in general different from $W^r-F^n$, for example $W^2-F-1$ at $(p,r,n)=(3,2,1)$ (the Airy equation modulo $3$: the curve is smooth), $W^3-2W-F^2+1$ at $(5,3,2)$, and $W^4+W^2-F^2$ at $(3,4,2)$ (here $m'=2$, and all exponents satisfy $2\mid i-j+4$). So the hypothesis $p\nmid r+n$ of Theorem D is needed.

*Scope and prior work.* Theorem D is about the connection of $D^ry=a^ny$ in characteristic $p$. It does not produce a global polynomial Weyl pair with that spectral curve. For $r=2$ and $n=1$ the statement $\chi=W^2-a^p$ for $p\ne3$ is the $p$-curvature of the Airy equation. In Katz's terminology [12, (4.2.2), p. 53] the operator $D^r-a^n$ is an Airy operator of bidegree $(r,n)$; that paper computes the differential Galois groups of such equations in characteristic zero and asks in its introduction (p. 15) whether their size can be seen from the $p$-curvatures of the reductions, without computing them. Characteristic polynomials of $p$-curvatures are computed algorithmically in [7] and [8], and [7, Theorem 3.11] contains a closed formula for operators of Euler type; $p$-supports and arithmetic of such equations are studied in [9], [10], [11]. We have not found the statement of Theorem D or D′ for general $(r,n)$ in these papers or elsewhere, and we claim no priority; the sources not consulted are listed under "Status and scope".

## 11. Machine checks

**Lean 4 (Mathlib).** Two files accompany the paper, `lean/AbelChar3Identities.lean` and `lean/AbelChar3Arith.lean`. They contain no `sorry`, no `native_decide` and no new axioms; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

*Trust boundary.* Lean checks the algebraic identities of the proofs as identities in an arbitrary commutative ring (of characteristic three where needed: the hypothesis is `[CharP R 3]`), with the letters as arbitrary ring elements and, where derivatives occur, with the derivatives as free letters expanded by the Leibniz rule. It also checks one statement about `Polynomial.derivative` and the integer arithmetic at the end of the degree arguments. Not formalised: the definition of a marked solution, degrees and divisibility of polynomials, the splitting of a polynomial into exponent classes modulo three, the multiplier $L$, and every step that passes from polynomials to degrees. So the Lean files certify the computations inside the proofs, not the theorems.

| Lean declaration | Statement in the paper |
|---|---|
| `lemma_2_3_1` | Lemma 2.3(1): $DV^2-z^2B^4S=DE^2+2zB^2D^2E-z^7B^4F^3$ |
| `second_wronskian` | Lemma 3.1: $(2D^2BE)'=2DW_1$ in characteristic three |
| `Y_identity` | Lemma 3.2: $zEX'-(E+zE')X=E\,(zVY'-EY+sz^2KW_1)$ |
| `laurent_form` | Proposition 3.3: the Laurent form of (3.1) |
| `determinant_identity`, `class_two_projection` | Lemma 4.2(2) and 4.2(4) |
| `slack_identity`, `no_slack_beyond_boundary`, `boundary_slack` | identity (4.1) and the arithmetic of Theorems 4.4 and 4.6 |
| `thmB_step1_split`, `thmB_step1_cube` | Theorem B, Step 1: the class-zero part of $L^3B^2T$ is a cube |
| `thmB_step2_degree` | Theorem B, Step 2: the degree count |
| `thmB_step3_GW`, `thmB_step3_CTheta` | Theorem B, Step 3: $G\Xi=1+zjc$ and $C\Theta=\Xi^3-z^2Q^3$ |
| `thmB_step4_M`, `deriv_M`, `thmB_step4_Upsilon`, `thmB_step4_cube`, `thmB_step4_D`, `thmB_step4_V` | Theorem B, Step 4: the four identities for $M$, the formula for $D$, and $V/t^3=-C\Upsilon/t^3-G\Theta$ |
| `thmB_arithmetic` | Theorem B, conclusion: $(f,v,\sigma,k)=(4,0,1,3)$ |
| `thmC_projection` | Theorem C and (7.1): the class-zero part of $(a^3+zh^3)\,t^3(1+zj^3)$ is $(at)^3$ |
| `thmC_exc_S_general`, `thmC_exc_HS_general`, `thmC_exc_eliminant_general` | Theorem C, exceptional case: $\Sigma$, the coefficients $C_0,C_1,C_2$ and the eliminant, for a general root $\rho$ |
| `thmC_exc_S`, `thmC_exc_HS`, `thmC_exc_eliminant` | the same in the model $\rho=1$ of the first version |
| `prop73_expansion`, `prop73_contact` | Proposition 7.3, case $b=1$ |
| `derivative_cube` | the derivative of a cube vanishes in characteristic three |
| `thmD_lattice` | Theorem D, Step 5: the two lattice points |

**Exact computations (Python).** All are exact; each script prints its parameters and a final `PASS` or `FAIL`. The driver is `checks/run_all.sh`.

| Script | Field | What it checks |
|---|---|---|
| `check_chain_identities.py` | $\mathbb F_3$, symbolic (SymPy, differential polynomials) | the identities of Sections 3–4, including the differential identity (3.1), and the integer inequalities of Sections 4–5 for $f\le60$ |
| `check_thmBC_numeric.py` | $\mathbb F_3$ (python-flint) | every identity of Lemma 4.2, Theorems B, C and the relations (7.1) on $4000$ random instances of the normal form |
| `check_exceptional_general_root.py` | $\mathbb F_3$, symbolic | the exceptional case of Theorem C and the case $b=1$ of Proposition 7.3 with a general root |
| `small_boundary.py f0d2`, `f1d4` | Gröbner bases over $\mathbb F_3$ (SymPy) | Propositions 7.1 and 7.2: $4+8$ unit ideals |
| `small_boundary_f1d4_alt.py` | Gröbner bases over $\mathbb F_3$ (SymPy) | second encoding of Proposition 7.2, case $k=0$ only: $2$ unit ideals |
| `residual_family_small_fields.py` | $\mathbb F_3,\mathbb F_9,\mathbb F_{27}$ (python-flint) | evidence only: no point of $\mathcal R$ with coordinates in these fields |
| `check_boundary_identities.py`, `check_410_enumeration.py` (first version, rerun) | $\mathbb F_3$ | identities of Theorems B, C; exhaustive search of the ordinary $(4,10)$ chart over $\mathbb F_3$ |
| `check_airy_pcurvature.py` (first version, rerun), `check_airy_independent.py` | $\mathbb F_p$, $p\le 11$ | Theorems D, D′ |
| `small_boundary_f2d6.py`, `small_boundary_f2d6_eval.py` | Gröbner bases over $\mathbb F_3$ (SymPy) | the residual family $\mathcal R$: **not finished** (no result) |

Not rerun in this revision: the CoCoA unit-ideal certificates of the first version for the $(4,10)$ charts (`check_410_closure.py`); Theorem C does not depend on them.

## Status and scope

*What is proved.* Theorem A, Theorems 4.4 and 4.6, Theorems B and C, Propositions 7.1–7.3 and Theorems D, D′ have complete proofs in this paper. The proofs are by hand, except that Propositions 7.1 and 7.2 end in exact Gröbner basis computations over $\mathbb F_3$ ($12$ unit ideals). *What is conditional.* Theorem A′ depends on two statements that are quoted from an unpublished project file and not proved here: Statement Q (the residual family $\mathcal R$ at $(f,d)=(2,6)$ is empty; in the file this rests on Gröbner basis certificates that have not been rerun) and Fact IV (inseparable ratios; in the file: hand proofs written for $f\ge6$, together with the file's statement that an inseparable ratio has $f\ge6$, which rests on computer certificates that have not been rerun). Neither is a named open problem; each is a statement with a written proof that no one outside the project has checked, and that this paper does not reproduce. *History of the argument.* The first version of this paper quoted four facts from the project file. In this revision the proofs of two of them (the separable bound $d\le2f+2$ and the boundary normal form) were written out in full and stated for $f\ge3$ (the new case $f=3$ is excluded outright, because $3\mid f$ is impossible on the boundary), the third (small numerators) was reduced to Statement Q, and the fourth is Fact IV. The strategy of Sections 3–4 (second Wronskian, the polynomial $Y$ and the Laurent inequality, dependence over the cubes, the multiplier $L$, the slack identity) is that of the project file; the proofs here were rebuilt from the definitions, and they differ in detail from the file.

*Lean.* The polynomial identities and integer computations listed in Section 11 ($32$ declarations, from Sections 2–7 and Theorem D) are checked in Lean 4 with Mathlib; some identities of the proofs are not among them (Lemma 4.1, the cube identity for $X$ in Lemma 3.2, the identities of the exceptional case of Theorem C other than the three listed, the second relation (7.1)). The theorems themselves are not formalised. *Exact computations.* Listed in Section 11. Computations over $\mathbb F_3$ with all unknowns in $\mathbb F_3$ (the exhaustive search) prove nothing for larger fields and are labelled as such; unit ideals over $\mathbb F_3$ exclude solutions over $\overline{\mathbb F}_3$. *Review.* The first version was written by one AI agent. This revision was made by a second AI agent that rebuilt every proof of the first version, found the defects listed below, and wrote Sections 3, 4 and 7. A third AI agent, working from the text alone, then refereed Sections 3, 4, 7, 8 and Lemma 5.1 line by line (and rebuilt Theorems B and C); it found no error, two slips in Proposition 7.3 that are corrected here, and confirmed Proposition 7.1 by two different encodings. The Gröbner computation of Proposition 7.2 has been run by one agent only, and only its case $k=0$ has been confirmed by a second encoding. On 6 December 2026 a second fresh AI referee read Lemma 5.1, Theorem B, the exceptional case of Theorem C, Theorem D′, Lemma 2.2 and the status logic from the text alone, with its own exact checks, and found no mathematical error; its wording corrections are applied. No outside specialist has reviewed this paper.

*Corrections to the first version.* (1) The exceptional case of Theorem C used a dilation that is incompatible with the normalisation, and a sentence ("$K$ is coprime to $L$ by Step 4") that does not apply there and is not needed; the argument is now given with a general root and without that sentence. (2) The proof of Theorem A cited Theorem B for all $f\ge5$, but the exceptional case at $f=5$ is excluded by the parity argument (now Lemma 5.1). (3) The case $H=0$ was not excluded. (4) Lemma 2.2 needs an algebraically closed field. (5) Reference [3] was attributed to the wrong author, and the gcd bound was described as a statement about counterexamples "of minimal degree"; it holds for every counterexample. None of these changes a statement of the first version.

*Sources.* Opened and compared with the text: [1] (Theorem 2), [3] (Corollary 6.6, Theorem 8.12), [4] (Proposition 5.2), [2], [5] (abstracts and the passages cited), [7] (Section 3), [8], [11] (abstract and theorem list), [6] (abstract, Theorem 2.23 on p. 69, and the corrigendum, which concerns Theorem 2.5 only and states that the rest of the article is unaffected), [12] (introduction and Section 4.2; searched for "p-curvature"). [9] and [10] were only searched for the Airy equation. Not opened: van der Put's paper on reduction modulo $p$ of differential equations, the book of van der Put and Singer, and Katz's book on exponential sums and differential equations, where a statement like Theorem D for $(r,n)=(2,1)$ may well appear. *Prior work.* The Abel reduction is due to Valqui, Guccione and Guccione [1]; plane degree exclusions are in [2], [3], [5]. We have not found a characteristic-three version of that reduction, nor the bound $d\le2f+1$, nor a marked solution, in the literature; our search covered the project's local library and a web search, and we claim no priority. For Section 10 see the end of that section. *Characteristic zero.* Nothing here transfers to characteristic zero; Section 9 is a list of status remarks. *AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

1. C. Valqui, J. A. Guccione and J. J. Guccione, *A differential equation for polynomials related to the Jacobian conjecture*, Pro Mathematica 27 (2013), no. 53–54, 83–98; arXiv:[1310.8249](https://arxiv.org/abs/1310.8249) (v3, 2014).
2. J. A. Guccione, J. J. Guccione, R. Horruitiner and C. Valqui, *Some algorithms related to the Jacobian Conjecture*, preprint, arXiv:[1708.07936](https://arxiv.org/abs/1708.07936) (2017).
3. J. A. Guccione, J. J. Guccione and C. Valqui, *On the shape of possible counterexamples to the Jacobian Conjecture*, J. Algebra 471 (2017), 13–74; arXiv:[1401.1784](https://arxiv.org/abs/1401.1784) (v3, 2016).
4. N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of Turrittin*, Publ. Math. IHÉS 39 (1970), 175–232.
5. J. A. Guccione, J. J. Guccione, R. Horruitiner and C. Valqui, *Increasing the degree of a possible counterexample to the Jacobian Conjecture from 100 to 108*, preprint, arXiv:[2204.14178](https://arxiv.org/abs/2204.14178) (2022).
6. R. C. Heitmann, *On the Jacobian conjecture*, J. Pure Appl. Algebra 64 (1990), 35–72; Corrigendum, J. Pure Appl. Algebra 90 (1993), 199–200.
7. A. Bostan, X. Caruso and É. Schost, *A fast algorithm for computing the characteristic polynomial of the p-curvature*, Proc. ISSAC 2014; arXiv:[1405.5341](https://arxiv.org/abs/1405.5341).
8. A. Bostan, X. Caruso and É. Schost, *Computation of the similarity class of the p-curvature*, Proc. ISSAC 2016; arXiv:[1605.06126](https://arxiv.org/abs/1605.06126).
9. M. Kontsevich, *Holonomic D-modules and positive characteristic*, arXiv:[1010.2908](https://arxiv.org/abs/1010.2908).
10. T. Bitoun, *On the p-supports of a holonomic D-module*, arXiv:[1012.4081](https://arxiv.org/abs/1012.4081).
11. M. Kontsevich and A. Odesskii, *Explicit formulas for arithmetic support of differential and difference operators*, arXiv:[2505.12480](https://arxiv.org/abs/2505.12480) (2025).
12. N. M. Katz, *On the calculation of some differential Galois groups*, Invent. Math. 87 (1987), 13–61.
13. Project files (not published separately): `conjecture-E/agent3/GCD_FOUR_ABEL.md` (sections cited in Sections 7 and 8), and for Section 9 the files named there.
