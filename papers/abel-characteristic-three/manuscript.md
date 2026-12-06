---
title: "The marked characteristic-three Abel problem for gcd-four order pairs: the degree bound $d\\le 2f+1$, and the $p$-curvature of generalised Airy equations"
author: "Daniil Kiselev"
date: "6 December 2026"
---

## Abstract

Let $k=\overline{\mathbb F}_3$. A *marked solution* is a quintuple of polynomials $(A,H,B,N,U)$ over $k$ with $A\mid U$, $U-1=z^2B^4N$, $NU=A^4+z^5AH^3$ and $B^3\mid AH'-A'H$. It is the characteristic-three shadow of the Abel equation that Valqui, Guccione and Guccione attach to a hypothetical counterexample to the Jacobian conjecture with gcd of the plane degrees equal to sixteen. Write the ratio $H/A=F/D$ in lowest terms and put $f=\deg F$, $d=\deg D$. We prove that $d\le 2f+1$ for every marked solution, **granting four groups of inequalities that are proved by hand and by computer in the research files of this project and are only quoted here** (Section 3). What the paper proves in full is the last part of the chain: the zero-residue projection that excludes $d=2f+2$ for $f\ge5$, and the cube-projection argument that excludes the last case $(f,d)=(4,10)$. The latter is also checked by exact computer elimination over $\overline{\mathbb F}_3$. We do not know whether $d=2f+1$ occurs, and no marked solution of any size is known to us. A second, independent section proves that the characteristic polynomial of the $p$-curvature of the generalised Airy equation $D^r y=a^n y$ is exactly $W^r-F^n$ with $F=a^p$, for every prime $p\nmid r+n$; for coprime $r,n>1$ this is a cuspidal curve.

## 1. Introduction

Let $P,Q$ be polynomials in two variables with Jacobian determinant $1$. If $(P,Q)$ is a counterexample to the Jacobian conjecture of minimal total degree, then $\gcd(\deg P,\deg Q)\ge16$ (Heitmann's theorem; see the account in [3]). Valqui, Guccione and Guccione showed that the existence of such a counterexample with gcd exactly $16$ depends only on the existence of solutions of a certain Abel differential equation of the second kind with polynomial data [1]. In the project files the same Abel equation also arises from Weyl-algebra endomorphisms with leading operator orders $4a,4b$, $\gcd=4$ (the "gcd-four order family"); that connection is not used or checked here.

This paper is about one necessary condition of that Abel problem in characteristic three. We state it as a problem about polynomials and do not use Weyl algebras at all.

**Definition 1.1 (marked solution).** Let $k=\overline{\mathbb F}_3$. A *marked solution* is $(A,H,B,N,U)\in k[z]^5$ with $B\ne0$ and

* (M0) $A(0)\ne0$ and $\deg H\le\deg A-2$;
* (M1) $A\mid U$;
* (M2) $U-1=z^2B^4N$;
* (M3) $NU=A^4+z^5AH^3$;
* (M4) $B^3\mid AH'-A'H$.

The point $z=0$ is the *mark*: by (M2) the order of $U-1$ at $0$ is $2\bmod 4$. Put $K=\gcd(A,H)$ (monic), $A=KD$, $H=KF$. The fraction $F/D=H/A$ is in lowest terms; we call it the *primitive ratio*. Write $d=\deg D$, $f=\deg F$, $b=\deg B$, $k_0=\deg K$ (we write $k$ for the field and $\deg K$ for the degree). By (M0), $f\le d-2$. The ratio is *separable* if $DF'-D'F\ne0$ and *inseparable* otherwise.

No marked solution is known to us. The Valqui–Guccione–Guccione equation has no known polynomial solution in characteristic zero either, and nothing in this paper bears on that. The meaning of the numbers: $D,F$ carry the "ratio", $B$ is the polynomial whose cube divides the Wronskian of $D,F$, and $K$ is the part of $A$ and $H$ that cancels in the ratio.

**Main result.**

> **Theorem A.** Every marked solution over $\overline{\mathbb F}_3$ satisfies $d\le 2f+1$.

The proof is assembled in Section 3 from four groups of facts (I–IV) that we quote from the project files, and from Theorems B and C, which are proved in Sections 4 and 5. Facts I–IV are by far the longer part of the work. Their proofs are long chains of degree comparisons and cube-projection identities with symbolic verifiers, plus a few CoCoA certificates; we re-ran the verifiers but did not re-derive the chains (Section 6 states exactly what was and was not rebuilt). So Theorem A is **conditional on Facts I–IV**. Theorems B, C and D are unconditional except for the quoted normal form (Fact III) on which B and C rest.

## 2. Elementary structure and normalisation

Throughout, $k$ is a perfect field of characteristic $3$ unless said otherwise, and $(A,H,B,N,U)$ is a marked solution.

**Lemma 2.1 (basic structure).**

1. $\gcd(U,zBN)=1$. In particular $A$, $K$, $D$ are coprime to $zBN$.
2. $S:=D^3+z^5F^3$ is squarefree of degree $3d$, $S(0)\neq0$, and $N\mid S$. With $T:=S/N$ we have $U=K^4DT$.
3. Put $h=\deg K$, $n=h+d+b$. Then $\deg U=2n+1$, $\deg N=2h+2d-2b-1$ and $\deg T=d+2b+1-2h\ge0$.
4. $B^3\mid DF'-D'F$. If the ratio is separable then $3b\le d+f-1$.
5. If the ratio is inseparable then $F,D$ are scalar multiples of cubes; so $3\mid d$ and $3\mid f$.

*Proof.* (1) A common prime factor of $U$ and $z^2B^4N=U-1$ would divide $1$. (2) $S'=2z^4F^3$. A common root of $S$ and $S'$ is a root of $F$ (as $S(0)=D(0)^3\ne0$ by (1)), hence of $D^3=S-z^5F^3$, contradicting $\gcd(D,F)=1$. By (M3), $NU=K^4D\,S$. Since $N$ is coprime to $U$ and to $A=KD$, $N\mid S$, and $U=K^4DS/N$. (3) $\deg(z^5AH^3)=5+(h+d)+3(h+f)\le 4(h+d)-1$ since $f\le d-2$, so $\deg N+\deg U=4(h+d)$. By (M2), $\deg U=\deg N+2+4b$; solve. (4) $AH'-A'H=K^2(DF'-D'F)$ because the terms in $K'$ cancel, and $B$ is coprime to $K$. A nonzero polynomial of degree $\le d+f-1$ divisible by $B^3$ gives the inequality. (5) $(F/D)'=0$ in characteristic $3$ means $F/D\in k(z^3)=k(z)^3$ as $k$ is perfect; lowest terms are unique. $\square$

**Lemma 2.2 (normalisation).** For $\lambda,\beta\in k^\times$ choose $\alpha,\eta\in k^\times$ with $\alpha^4=\lambda^2\beta^{-4}$ and $\alpha\eta^3=\lambda^7\beta^{-4}$. Then
$$\tilde A=\alpha A(\lambda z),\ \tilde H=\eta H(\lambda z),\ \tilde B=\beta B(\lambda z),\ \tilde N=\lambda^2\beta^{-4}N(\lambda z),\ \tilde U=U(\lambda z)$$
is a marked solution with the same $f,d,b,\deg K$. Hence we may assume $A$ and $B$ monic, and then $K,D$ monic and $S$ monic, $s:=\operatorname{lc}N=\operatorname{lc}U=\pm1$ and $\operatorname{lc}T=s$.

*Proof.* $\tilde U-1=\lambda^2z^2B(\lambda z)^4N(\lambda z)=z^2\tilde B^4\tilde N$. Next, $\tilde N\tilde U=\lambda^2\beta^{-4}\bigl(A^4+(\lambda z)^5AH^3\bigr)(\lambda z)=\tilde A^4+z^5\tilde A\tilde H^3$ by the two choices. Divisibilities (M1), (M4) are preserved ($\tilde A\tilde H'-\tilde A'\tilde H=\alpha\eta\lambda(AH'-A'H)(\lambda z)$). The leading coefficient of $\tilde B$ is $\beta\lambda^b\operatorname{lc}B$, that of $\tilde A$ satisfies $\operatorname{lc}(\tilde A)^4=\lambda^{2+4\deg A+4b}\operatorname{lc}(A)^4\operatorname{lc}(B)^4$. Choose $\beta$ to make $\tilde B$ monic and then $\lambda$ with $\lambda^{2+4\deg A+4b}=(\operatorname{lc}A\operatorname{lc}B)^{-4}$; then $\operatorname{lc}(\tilde A)$ is a fourth root of unity and a change of $\alpha$ by a fourth root of unity makes it $1$. Finally $\operatorname{lc}N\operatorname{lc}U=1$ and $\operatorname{lc}U=\operatorname{lc}N\operatorname{lc}(B)^4$ give $(\operatorname{lc}N)^2=1$. $\square$

From now on solutions are normalised in this way.

**Lemma 2.3 (the polynomials $V$ and $E$).** Put $V=sK^2T$, so $V$ is monic of degree $2b+1+d$, and $E=V-zB^2D$. Then

1. $T=DE^2+2zB^2D^2E-z^7B^4F^3$ and $K^2T=sV$;
2. $K^2DE\equiv s\pmod{zB^2}$; in particular $E\ne0$ and $\gcd(E,zB)=1$;
3. $E$ is a polynomial of degree $u:=2b+6+3f-2d\ge0$.

*Proof.* (1) Multiply $z^2B^4N=K^4DT-1$ by $T$ and use $NT=S$: $z^2B^4S=K^4DT^2-T=DV^2-T$, since $V^2=K^4T^2$. Expanding $V=zB^2D+E$ gives the formula. (2) $K^2DV=sK^4DT=sU\equiv s\pmod{z^2B^4}$, and $K^2DV=zB^2K^2D^2+K^2DE$. (3) In $k((1/z))$ put $W_0=zB^2D\sqrt{1+x}$, $x=z^5F^3/D^3$ (degree $\le-1$), $\sqrt{1+x}=\sum\binom{1/2}{m}x^m$ with coefficients in $\mathbb Z_{(3)}$. Then $DW_0^2=z^2B^4S$ and $D(V^2-W_0^2)=T$, so $\deg(V-W_0)=\deg T-d-\deg(V+W_0)=-d-2h<0$. The term $m=1$ of $W_0-zB^2D$ is $2\,zB^2D\,x$ ($\tfrac12\equiv2$) of degree $u$, and the next terms are smaller by $3d-5-3f\ge1$. Thus $\deg E=u$ if $u\ge0$ and $E=0$ otherwise; (2) forbids $E=0$. $\square$

The *first Wronskian bound* of Lemma 2.1(4) and $u\ge 0$ are the only degree facts of this section that we use below, together with the Laurent inequality $3\deg K+4u\ge 5b+d+3$ (Fact III).

## 3. The theorem and its proof from the quoted facts

Below, "the file" is `conjecture-E/agent3/GCD_FOUR_ABEL.md` of the project repository; sections are cited by title. All are over $\overline{\mathbb F}_3$.

**Fact I (small numerators).** Every marked solution has $f\ge3$. If $f=3$ then $d\le7$.
*Source.* "The numerator of a separable ratio cannot be constant, in any degree" and "A uniform denominator bound ... and the complete constant-numerator exclusion"; "A linear primitive numerator is impossible in every allocation"; "Quadratic primitive numerators are excluded in every crossing degree"; "Every cubic primitive numerator has denominator degree at most seven". *Status.* Hand reductions plus CoCoA unit-ideal certificates. We re-ran the linear-numerator certificate (14 unit ideals) and the constant-numerator certificate (3 unit ideals): all `unit true`. The quadratic and cubic certificates were not re-run.

**Fact II (separable bound).** If the ratio is separable then $d\le 2f+2$.
*Source.* "Every separable denominator has degree at most twice the numerator degree plus two"; "Both cube components force $d$ at most twice $f$ plus two"; "Dependence beyond four $d$ equals seven $f$ plus eight and the cubic degree-eight exclusion". *Status.* Hand proof, depending on the Wronskian dependence theorem and the Laurent inequality, with the symbolic verifier `check_abel_denominator_polar.py` (re-run: all assertions pass).

**Fact III (boundary normal form).** Stated in Section 4.

**Fact IV (inseparable ratios).** If the ratio is inseparable then $f\ge6$ and $d\le 2f+3$. Let $o$ be the number of distinct roots of $D$ of odd multiplicity. If $19d>36f+54$ then $3d+o\le 6f+9$.
*Source.* "Every inseparable primitive ratio needs numerator degree at least six"; "The marked sign and denominator sites give slope two on both branches"; "Odd denominator multiplicities exclude the inseparable endpoint". *Status.* Hand proofs, verifier `check_abel_denominator_polar.py` (re-run).

**Proof of Theorem A from Facts I–IV and Theorems B, C.**

*Inseparable ratio.* By Lemma 2.1(5), $3\mid d$ and $3\mid f$. By Fact IV, $d\le 2f+3$. If $d=2f+3$ then $19d=38f+57>36f+54$, so $3d+o\le6f+9=3d$, i.e. $o=0$: every root of $D$ has even multiplicity and $d$ is even. But $2f+3$ is odd. So $d\le 2f+2$. Since $3\mid f$ we have $2f+1\equiv1$ and $2f+2\equiv2$ modulo $3$, whereas $3\mid d$. Hence $d\le 2f$.

*Separable ratio.* By Fact I, $f\ge3$ and for $f=3$ we get $d\le7=2f+1$. Let $f\ge4$. By Fact II, $d\le 2f+2$. The value $d=2f+2$ is excluded for $f\ge5$ by Theorem B and for $f=4$ by Theorem C. $\square$

*Remark 3.1 (strict inseparable bound).* The file proves more on the inseparable branch: $d\le 2f-3$ ("The strict bound on inseparable ternary primitive ratios"), by excluding the last equality case $(f,d)=(6,12)$ at trace degree $55$ and $53$. The case $53$ ends in a computer elimination that leaves ten Frobenius orbits, each of which fails a Pell test. We re-ran the orbit-square test (`check_abel_trace53_orbit_squares.py`: three orbits give a square remainder of degree $24$, seven give a squarefree remainder of degree $32$) and the independent certificates `verify_cert.py` and `final_check.py` of the earlier Claude referee work (`claude/side/s1-abel53`, `claude/RESULTS.md` entries 13 and 63), both `PASS`. This is not needed for Theorem A.

*Remark 3.2 (attainment).* Theorem A is an upper bound. The next possible separable boundary is $d=2f+1$, and the project files do not decide whether any marked solution exists. In particular we do not know whether the bound is attained, or whether the set of marked solutions is empty. For separable ratios the file also excludes $d=2f+2$ for every $3\le f\le 11$ with ratio defined over $\mathbb F_3$ by an exhaustive census; that census is subsumed by Theorems B and C.

## 4. The boundary $d=2f+2$

Assume the ratio is separable, $f\ge4$, $d=2f+2$, and the solution is normalised. Then $u=2b+6+3f-2d=2b-f+2$. Put $v=f-b$; then $u=f-2v+2$ and the Laurent inequality of Fact III below reads $\deg K\ge f+v-1$. Let $\sigma=1$ if $f\equiv1\pmod 3$ and $\sigma=0$ if $f\equiv2\pmod3$.

For a polynomial $X$ over the perfect field $k$ there is a unique decomposition $X=X_0^3+zX_1^3+z^2X_2^3$. Write $\pi(X)=X_0$. Then $\pi$ is additive, $\pi(cX)=c^{1/3}\pi(X)$, $\pi(Y^3X)=Y\pi(X)$, and $\deg\pi(X)\le\lfloor\deg X/3\rfloor$ when $\pi(X)\ne0$.

**Fact III (boundary normal form).** Let $f\ge4$, $d=2f+2$, separable, normalised. Then $f\not\equiv0\pmod3$, $\deg K\ge f+v-1$ ($v=f-b\ge0$), and one of the following holds.

*(Ordinary case.)* There are a monic squarefree $L$ of degree $l=3v+1-\sigma$, coprime to $zBE$, polynomials $a$ of degree $v$ ($a\neq0$), $j$ of degree $m=(2f+2-\sigma)/3$, $R\ne0$ of degree $r=(f-6v+1+\sigma)/3$, and a constant $t\ne0$ such that, with $h=aj-LR$,
$$LD=a^3+zh^3,\qquad LBE=t^3(1+zj^3).$$
Moreover $L$, $B$, $E$ have simple roots, pairwise distinct.

*(Exceptional case, $f\in\{4,5\}$ only.)* $v=1$, $l=f-1$, and $BE$ is a scalar multiple of $zL^2$ with $L$ monic squarefree and $L(0)\ne0$. Here $LD=a_0^3+zh^3$ with $a_0\ne0$ constant.

*Source.* "The equality case has a constant coefficient in one cube component" (paragraph in the file near line 6646); "Reconstructing the denominator and numerator at $d=2f+2$"; "The square factor and the mark give a finite reconstruction on the equality boundary"; "Small-degree extension of the boundary charts" (inside "Two congruences recover the denominator ..."); the Laurent inequality is "The first Laurent remainder excludes denominator degrees nine and ten ...". *Status.* Hand proofs, which depend on the dependence theorem for $D,F,BE$ over the cubes, the second Wronskian $W_1=D(BE)'-D'(BE)=LR^3$ and the Laurent inequality; verified symbolically by `check_abel_denominator_polar.py`. We did not re-derive this normal form.

*Consequence in the exceptional case.* Since $E(0)\ne0$ and $\gcd(B,E)=1$, $z\,\|\,BE\propto zL^2$ forces $\operatorname{ord}_0B=1$; each root of $L$ divides $B$ or $E$ with multiplicity two. So $B=zG^2$, $E\propto H^2$, $L=GH$ with $G,H$ coprime monic, and $b=1+2\deg G$ is odd. At $f=5$, $b=f-v=4$ is even, which is impossible: **the exceptional case occurs only for $f=4$**, with $b=3$, $\deg G=1$, $\deg H=2$.

**Theorem B (zero-residue projection).** In the ordinary case of Fact III one has $f+v-1\le\deg K\le 2+\sigma-4v$. Consequently there is no marked solution with $d=2f+2$ in the ordinary case for $f\ge5$, and for $f=4$ the ordinary case forces $v=0$, $\sigma=1$, $\deg K=3$, $b=4$, $l=0$.

*Proof.* Write $G=LB$ and $C=(1+zj^3)/G$. Since $L,B,E$ are pairwise coprime, $G\mid 1+zj^3$, $C$ is a polynomial and $E=t^3C$. All steps below are polynomial identities in characteristic three; each was also verified symbolically (`checks/check_boundary_identities.py`).

*Step 1: the class-zero part of $L^3B^2T$.* By Lemma 2.3(1),
$$B^2T=D(BE)^2+2zB^3D^2(BE)-z^7B^6F^3 .$$
Multiply by $L^3$: $L^3B^2T=(LD)(LBE)^2+2zB^3(LD)^2(LBE)-z\,(z^2LB^2F)^3$. The last term has only exponents $\equiv1\pmod 3$. Substituting the normal form, the exponent-zero part of the first two terms is the cube of
$$t^2a+zth\bigl(tj^2+BLR\bigr)$$
(expand $(a^3+zh^3)(1+zj^3)^2$ and $2zB^3t^3(a^3+zh^3)^2(1+zj^3)$ and keep exponents divisible by three; one uses $2aj+h=-LR$, $2^{1/3}=2$ and $-2=1$ in $\mathbb F_3$). Put $S=-R/t$ and $c=j^2-GS$; then $tj^2+BLR=tc$ and the displayed cube root is $t^2(a+zhc)$. The polynomial $L^3B^2T$ has degree $3l+4b+d+1-2k_0$ with $k_0=\deg K$ (Lemma 2.1(3)), so
$$\deg(a+zhc)\le\tfrac13\,(3l+4b+d+1-2k_0).\tag{4.1}$$

*Step 2: $\deg c\le m$.* Here $\deg h=m+v$: indeed $(m+v)-(l+r)=(f-2+\sigma)/3>0$. If $\deg c\ge m+1$ then $\deg(zhc)\ge 2+2m+v>\deg a$, so $3(2+2m+v)\le 3l+4b+d+1-2k_0$ by (4.1). But with $d=2f+2$ one computes
$$3(2+2m+v)-(3l+4b+d+1-2k_0)=2k_0-2f-2v+\sigma+4\ \ge\ 2+\sigma>0,$$
using $k_0\ge f+v-1$. Contradiction. Hence $\deg c\le m<\deg G$ ($\deg G=l+b=f+2v+1-\sigma$), so $c$ is the remainder and $S$ the quotient of $j^2$ modulo $G$.

*Step 3: the polynomials $W$, $\Theta$.* Put $W=C-zjS$. Then $GW=GC-zjGS=1+zjc$, so $\deg W\le 1+2m-\deg G=1+r$ (as $2m-\deg G=r$). Put $\Theta=C^2-z^2GS^3$. Then
$$C\,\Theta=W^3-z^2S^3 .$$
Indeed $W^3-z^2S^3=C^3-z^2S^3(1+zj^3)=C^3-z^2S^3GC$. The two terms on the right have exponent classes $0$ and $2$ modulo three and $S\neq0$ (as $R\ne0$), so $C\Theta\ne0$. Hence $\deg\Theta\le 3(1+r)-\deg C=3(1+r)-(1+3m-\deg G)=2+\sigma-4v$.

*Step 4: $K\mid\Theta$.* Let $p=Ba+tj$, $q=Bh$ and $M=LBV$ with $V=zB^2D+E$ (Lemma 2.3). By the normal form
$$M=zB^3(LD)+LBE=t^3+zp^3+z^2q^3,\quad M'=p^3-zq^3,\quad M+zM'=t^3-zp^3,\quad q^3M-M'^2=(tq-p^2)^3 .$$
Let $\kappa$ be a root of $K$. Then $K^2\mid V$ (as $V=sK^2T$), so $M(\kappa)=M'(\kappa)=0$. The third and fourth identities give $t^3=\kappa p(\kappa)^3$ and $tq(\kappa)=p(\kappa)^2$; as $t\ne0$ and $\kappa\ne0$ (Lemma 2.1(1)), $p(\kappa)\ne0$, so $q(\kappa)\ne0$. Now $M''=-q^3$, so $\operatorname{ord}_\kappa M=2$ exactly. As $V$ has a root of order $\ge2\operatorname{ord}_\kappa K$ at $\kappa$ and $M=LBV$: $\operatorname{ord}_\kappa K=1$ and $LB(\kappa)\ne0$. So $K$ is squarefree and coprime to $G$, and $K$ divides $\Upsilon:=M+zM'=t^3-zp^3$ ($\Upsilon$ is squarefree: $\Upsilon'=-p^3$ and $\Upsilon=t^3\ne0$ where $p=0$). Substituting $D=a^3BC-zL^2R^3=a^3BC+zt^3L^2S^3$ one finds, with $x=a/t$,
$$V/t^3=C\bigl(1+z(Bx)^3\bigr)+z^2G^2S^3=-C\,\Upsilon/t^3-G\,\Theta,$$
using $GC=1+zj^3$ and $3=0$. Since $K^2\mid V$ and $K\mid\Upsilon$ we get $K\mid G\Theta$, so $K\mid\Theta$.

*Conclusion.* $\Theta\ne0$, so $f+v-1\le k_0\le\deg\Theta\le2+\sigma-4v$. Thus $f+5v\le3+\sigma\le4$. For $f\ge5$ this is impossible. For $f=4$ it forces $v=0$ (then $\sigma=1$, as $4\equiv1$) and $k_0=3$. Then $b=4$, $l=3v+1-\sigma=0$. $\square$

## 5. The last quartic profile $(f,d)=(4,10)$

**Theorem C.** There is no marked solution with $(f,d)=(4,10)$ over $\overline{\mathbb F}_3$, in the ordinary or the exceptional case of Fact III.

*Ordinary case.* By Theorem B, $v=0$, $\sigma=1$, $l=0$ ($L=1$), $b=4$, $\deg K=3$, $\deg a=0$, and
$$D=a^3+zh^3,\qquad BE=t^3(1+zj^3),$$
with $a,t\in k^\times$, $B,K$ monic of degrees $4$ and $3$. Lemma 2.3(2) gives $K^2DE=s+zB^2Q_0$ for a polynomial $Q_0$. Multiplying by $BK$:
$$K^3\,D\,(BE)-sBK=zB^3KQ_0 .$$
Apply $\pi$. For the left side, $K^3$ factors out as $K$. In $D\cdot BE=t^3(a^3+zh^3)(1+zj^3)=t^3\bigl(a^3+z(a^3j^3+h^3)+z^2h^3j^3\bigr)$ the only summand with exponents divisible by three is $(at)^3$, so $\pi(K^3D\,BE)=atK$. Write $s=\gamma^3$; then $\pi(sBK)=\gamma\pi(BK)$. For the right side, $\pi(zB^3X)=B\pi(zX)$ and $\pi(zX)=zX_2$ is divisible by $z$, so $\pi(zB^3KQ_0)\equiv0\pmod{zB}$. Therefore
$$atK\equiv\gamma\,\pi(BK)\pmod{zB}.$$
Now $\deg(BK)=7$, so $\deg\pi(BK)\le2$, while $atK$ is a nonzero multiple of a monic cubic. The difference has degree exactly $3<4=\deg B$ and is nonzero, so it cannot be divisible by $B$. Contradiction. (This uses neither squarefreeness of $B$ nor any restriction on the field of definition of the coefficients.)

More generally, in the two-component form $D=a^3+zh^3$, $BE=t^3(1+zj^3)$ with constants $a,t$ and monic $B,K$ of degrees $b,\deg K$, the same argument excludes $b/2<\deg K\le b$: the discrepancy has degree $\deg K<\deg(zB)$.

*Exceptional case.* By the consequence of Fact III, $f=4$, $b=3$, $B=zG^2$, $L=GH$, $E=eH^2$ with $e\ne0$ constant, $\deg G=1$, $\deg H=2$, and $LD=a_0^3+zh^3$. The roots of $H$ are distinct from $0$ and from the root of $G$ (pairwise coprimality of $L,B,E$; $B(0)=0$ is allowed here). Dilating (Lemma 2.2) we put the root of $G$ at $1$: $G=z-1$, $H=z^2+\beta z+c$, $c\ne0$. Put $a_0^3=:\alpha$.

(i) *$K\propto S^2$ with $S=H+rzG$, $r\ne0$.* Multiply $V=zB^2D+E$ by $H$ and use $HD=(\alpha+zh^3)/G$: $HV=z^3G^3(\alpha+zh^3)+eH^3=\bigl(zGa_0+e^{1/3}H\bigr)^3+z(zGh)^3$. Write this as $S_1^3+zW^3$ with $S_1=e^{1/3}H+a_0zG$ and $W=zGh$; $S:=S_1/e^{1/3}=H+rzG$ with $r=a_0e^{-1/3}\ne0$. Differentiating $HV=S_1^3+zW^3$ gives $(HV)'=W^3$. $K$ is coprime to $L$ (Theorem B, Step 4 applies verbatim), so at a root $\kappa$ of $K$ we have $V(\kappa)=V'(\kappa)=0$, hence $W(\kappa)=0=S_1(\kappa)$. If $g=\gcd(S_1,W)$ has order $\nu$ at $\kappa$, then $S_1^3+zW^3=g^3(S_2^3+zW_2^3)$ with the second factor squarefree (its derivative is $W_2^3$ and $\gcd(S_2,W_2)=1$), so $\operatorname{ord}_\kappa V\le3\nu+1$ and $2\operatorname{ord}_\kappa K\le3\nu+1$, i.e. $\operatorname{ord}_\kappa K\le2\nu$. Thus $\deg K\le2\deg\gcd(S_1,W)\le2\deg S\le4$. The Laurent inequality gives $\deg K\ge f+v-1=4$. Hence equality: $\deg S=2$ with two simple roots and $K=\kappa_0S^2$ for a constant $\kappa_0$.

(ii) *Contact at $z=1$ and at the mark.* Put $N_0=\alpha+zh^3$, so $HD=N_0/G$. Because $h^3$ has only exponents divisible by three, in the variable $G$ one has $h^3=h(1)^3+O(G^3)$ and $z=1+G$, so $N_0=(\alpha+h(1)^3)+h(1)^3G+O(G^3)$. As $G\mid N_0$, $HD=h(1)^3+O(G^2)$. The congruence $K^2DE\equiv s\pmod{zB^2}$ with $zB^2=z^3G^4$ and $K^2DE=\kappa_0^2eS^4H\cdot(HD)$ gives, modulo $G^4$, that $S^4H\cdot(HD)$ is constant. Since $HD$ has zero derivative at $1$, so has $S^4H$: $(S^4H)'(1)=S(1)^3\bigl[(S'H+SH')\bigr](1)=H(1)^4\bigl(2H'(1)+r\bigr)=0$, hence $r=H'(1)=\beta+2$. Then $S=\beta z^2+z+c$. Modulo $z^3$: $S^3\equiv S(0)^3$, $N_0\equiv\alpha+zh(0)^3$, so $HS\,(1+yz)\propto(z-1)\pmod{z^3}$ with $y=h(0)^3/\alpha$. Writing $HS=C_0+C_1z+C_2z^2+\cdots$ this means $C_2+yC_1=0$ and $C_1+yC_0=-C_0$; eliminating $y$: $C_0C_2=C_1(C_0+C_1)$. With $C_0=c^2$, $C_1=c(\beta+1)$, $C_2=c(\beta+1)+\beta$ the difference $C_0C_2-C_1(C_0+C_1)$ equals $-c^2(\beta^2+\beta+1)=-c^2(\beta-1)^2$. So $\beta=1$ and $r=\beta+2=0$, contradicting $r\ne0$. $\square$

**Exact computer checks of Theorem C.** Independently of the hand proof we ran the following (all in `checks/`, driver `check_410_closure.py`, final line `PASS`; about $20$ s).

1. *Symbolic identities* (`check_boundary_identities.py`): every polynomial identity and degree comparison used in Sections 4 and 5, with independent symbols over $\mathrm{GF}(3)$.
2. *Gröbner basis over $\mathbb F_3[\text{unknowns}]$* (CoCoA-5.4; a unit ideal over $\mathbb F_3$ means no solution over any extension). The ordinary chart is encoded with $B=z^4+b_3z^3+\dots+b_0$, $K$ monic of degree $3$ (and, as an extra, $4$), the cubes $J_i=j_i^3$, $\rho_i=R_i^3$, $\tau=t^3$, $A_3=a^3$ as independent unknowns (exact, as Frobenius is bijective on $\overline{\mathbb F}_3$), the conditions $B\mid1+zj^3$, $A_3J_3=1$ ($D$ monic of degree $10$), and the congruence $K^3D(BE)\equiv sBK\pmod{zB^3}$ with $BE=t^3(1+zj^3)$ computed by exact polynomial division; $18$ unknowns, $18$ equations, result **unit ideal** for $\deg K=3$ and for $\deg K=4$. This is an elimination over $\overline{\mathbb F}_3$ of the whole ordinary chart; it does not use the projection $\pi$. The exceptional chart is encoded with $H=z^2+\beta z+c$, $G=z-1$, $K\propto S^2$, $LD=N_0$ with $D$ computed by division, and the congruence modulo $z^3G^4$; $10$ unknowns, result **unit ideal**. A control with the mark weakened to modulus $z^2G^4$ returns **not the unit ideal** ($38$ Gröbner basis elements), so the pipeline does see solutions when they exist.
3. *Exhaustive search over $\mathbb F_3$* (`check_410_enumeration.py`): for the $24$ monic squarefree quartics $B$ with $B(0)\ne0$ whose forced $j$ has degree $3$, all $27$ quadratics $R$, $2$ values of $t$, $27$ cubics $K$ and $2$ signs $s$: $968$ tuples satisfy the congruence modulo $zB^2$ (a control), and **none** modulo $zB^3$ nor the full congruence $K^2DE\equiv s\pmod{zB^2}$.

Let us be exact about scope. Check 2 and Check 3 run inside the normal form of Fact III. The unconditional content of Theorem C is therefore "Fact III implies emptiness of $(4,10)$", and what the computer adds is an independent proof of that implication that does not rely on the projection argument.

## 6. Status of the proof of Theorem A

*What was rebuilt in this paper.* Lemmas 2.1–2.3 (our own proofs); the assembly in Section 3; Theorem B and Theorem C with all identities (Sections 4, 5); the exceptional-case parity consequence; the numerical checks above.

*What is quoted.* Facts I, II, IV and the normal form Fact III. Each is a hand proof in the project file with a symbolic verifier or a CoCoA certificate, reviewed so far only by the AI agents of the project. In particular the inequalities $d\le2f+2$ (separable), $d\le 2f+3$ and $3d+o\le 6f+9$ (inseparable), the dependence theorem, the Laurent inequality $3\deg K+4u\ge5b+d+3$ and the descriptions of the multipliers $L$ and the cube components are *not* re-derived here. We re-ran the verifiers named in each fact (all pass) but a verifier that checks stated identities and degree comparisons is not a re-derivation of the chain that leads to them. We also did not re-derive the passage from the Abel equation to Definition 1.1; the paper treats Definition 1.1 as the definition.

## 7. Characteristic zero: status remarks (not theorems)

Nothing above transfers to characteristic zero. For orientation we record the status of the neighbouring characteristic-zero system (the normalised Abel equation for $\gcd$-four order pairs, in odd Abel degree $n$), as it stands in the project files. These are *remarks* of exact-computation and hand-proof status, not results of this paper.

* Degree eight (orders $(88,60)$): finiteness (length at most $2249$ per sign after normalisation) and then emptiness are recorded in `OCTIC_ABEL_FINITENESS.md`.
* Degree nine (orders $(100,68)$): excluded on both leading signs; the certificate is a weight-$62$ Macaulay matrix at the prime $37$ of size $106{,}478\times90{,}192$ of full column rank $90{,}192$ with pivot product $2$ (`NONIC_LEADING_COEFFICIENTS.md`, "The unrestricted nonic is excluded").
* Degree ten (orders $(112,76)$): the file records an exclusion by a weight-$76$ rank certificate at the prime $37$ (selected $48{,}500$ rows, pivot product $24$), and says itself that independent reproduction "remains desirable". An earlier milestone only had finiteness after scaling (length at most $249{,}528$ per sign). **We make no claim about degree ten.** The phrase "exclusions through degree ten" should therefore not be quoted as established; what is recorded with an exact certificate is degrees eight and nine, and degree ten rests on an unreproduced rank computation.
* Degree eleven (orders $(124,84)$): open. There are partial results (a conjugate-prime valuation at $41$ and a reduction to an upper bound for normalised input height; no-lift results in characteristic five).

## 8. The $p$-curvature of generalised Airy equations

This section is independent of Sections 1–7.

Let $k$ be a field of characteristic $p>0$, $\mathcal W=k[a]\langle D\rangle$ the first Weyl algebra ($Da-aD=1$), $r,n\ge1$ integers, $\mathcal P=D^r-a^n$ and $M=\mathcal W/\mathcal W\mathcal P$, the left module of the scalar equation $D^ry=a^ny$. As $\mathcal P$ is monic in $D$, $M$ is free over $k[a]$ on $e_j=D^j$, $0\le j<r$. The element $D^p$ is central in $\mathcal W$ (because $[D^p,a]=pD^{p-1}=0$), so left multiplication by $D^p$ is a $\mathcal W$-linear, in particular $k[a]$-linear, endomorphism $\psi$ of $M$: the $p$-curvature of the equation. Let $\Psi\in M_r(k[a])$ be its matrix and $\chi(W)=\det(W-\Psi)\in k[a][W]$.

**Theorem D.** If $p\nmid r+n$ then $\chi(W)=W^r-F^n$ with $F=a^p$.

For coprime $r,n$ the plane curve $W^r=F^n$ is parametrised bijectively by $F=\tau^r$, $W=\tau^n$ and has one point at infinity. At a point with $WF\ne0$ it is smooth because $p$ cannot divide both $r$ and $n$. At the origin the partial derivatives $rW^{r-1}$ and $-nF^{n-1}$ both vanish when $r,n\ge2$, and the local semigroup is $\langle r,n\rangle$; so for $r,n\ge2$ the curve is cuspidal. For $r=2$, $n=2m+1$ this is the cusp of $y''=a^{2m+1}y$ at every prime $p\nmid 2m+3$; for $m=0$ ($r=2,n=1$) it is the smooth parabola $W^2=F$.

*Proof.* Let $\Gamma$ be the matrix of $D$ on $M$: $De_j=e_{j+1}$ for $j<r-1$ and $De_{r-1}=a^ne_0$.

*Step 1: the coefficients of $\chi$ lie in $k[a^p]$.* $\psi$ commutes with $D$; writing $D(fe_j)=f'e_j+fDe_j$ this says $\Psi'=\Psi\Gamma-\Gamma\Psi$. With $X=\operatorname{adj}(W-\Psi)$, a polynomial in $\Psi$ (Cayley–Hamilton), $\chi'=-\operatorname{tr}(X\Psi')=-\operatorname{tr}(X\Psi\Gamma)+\operatorname{tr}(X\Gamma\Psi)=-\operatorname{tr}(\Psi X\Gamma)+\operatorname{tr}(\Psi X\Gamma)=0$. A polynomial with zero derivative in characteristic $p$ is a polynomial in $a^p$ (this is the classical statement about the $p$-curvature, due to Katz [4]).

*Step 2: degree bounds.* Give $a^\alpha D^\beta$ the weight $r\alpha+n\beta$. Claim: for $m\ge0$, in $M$ we have $D^m=\sum_{i<r}c_{m,i}(a)e_i$ with $\deg c_{m,i}\le n(m-i)/r$, and the coefficient of $a^{n(m-i)/r}$ in $c_{m,i}$ is $1$ if $m\equiv i\pmod r$ and $0$ otherwise. For $m<r$ this is clear. For $m\ge r$, $D^m=D^{m-r}(\mathcal P+a^n)\equiv D^{m-r}a^n=\sum_s\binom{m-r}{s}(a^n)^{(s)}D^{m-r-s}$; the term $s=0$ is $a^nD^{m-r}$ and the term with $s\ge1$ is $a^{n-s}D^{m-r-s}$ times an integer. By induction the $s$-th term contributes degree at most $n-s+n(m-r-s-i)/r=n(m-i)/r-s(r+n)/r<n(m-i)/r$ when $s\ge1$; the $s=0$ term gives the bound with the stated top coefficient. Now $\psi(e_j)=D^{p+j}\cdot1$, so $\deg\Psi_{ij}\le n(p+j-i)/r$. The coefficient of $W^{r-b}$ in $\chi$ is $(-1)^b$ times the sum of the principal $b\times b$ minors, each a sum of products $\prod\Psi_{\sigma(i),i}$ of degree at most $\sum n(p+i-\sigma(i))/r=npb/r$. By Step 1 it equals $\gamma_b(F)$ with $\deg\gamma_b\le nb/r$. So $\chi$ is supported on monomials $F^iW^j$ with $ri+nj\le rn$.

*Step 3: the top part.* The monomials on the line $ri+nj=rn$ come from the top coefficients only; these form the matrix of multiplication by $\xi^p$ on $k[a][\xi]/(\xi^r-a^n)$ in the basis $\xi^j$ (by the second part of the claim in Step 2). Its characteristic polynomial is $\prod_i(W-\xi_i^p)$ over the roots $\xi_i$ of $\xi^r-a^n$ in an algebraic closure of $k(a)$ (with multiplicity). In characteristic $p$, $\prod_i(X^p-\xi_i^p)=\bigl(\prod_i(X-\xi_i)\bigr)^p=(X^r-a^n)^p=X^{rp}-a^{np}$; with $W=X^p$ this is $W^r-a^{np}$. So the monomials of $\chi$ on that line are exactly $W^r-F^n$.

*Step 4: nothing lies strictly below the line.* Because $p\nmid r+n$ there is a primitive $(r+n)$-th root of unity $\zeta$ in $\bar k$, and $\zeta^p$ is again primitive. The map $a\mapsto\zeta a$, $D\mapsto\zeta^{-1}D$ is an automorphism $\theta$ of $\mathcal W\otimes\bar k$ and $\theta(\mathcal P)=\zeta^{-r}\mathcal P$ since $\zeta^{r+n}=1$. It induces a bijection $\theta_M$ of $M\otimes\bar k$ with $\theta_M(e_j)=\zeta^{-j}e_j$ and $\theta_M(xm)=\theta(x)\theta_M(m)$; moreover $\psi\theta_M=\zeta^{p}\theta_M\psi$. In matrix terms $\Psi_{ij}(\zeta a)=\zeta^{i-j-p}\Psi_{ij}(a)$, i.e. $\Psi(\zeta a)=\zeta^{-p}\Lambda\Psi(a)\Lambda^{-1}$ with $\Lambda=\operatorname{diag}(\zeta^i)$. Hence $\chi(\zeta a,W)=\zeta^{-pr}\chi(a,\zeta^pW)$. A monomial $F^iW^j$ of $\chi$ satisfies $\zeta^{p(i-j+r)}=1$, so $(r+n)\mid(i-j+r)$. In the triangle $ri+nj\le rn$, $i,j\ge0$ one has $-r\le i-j\le n$, and the values $-r$ and $n$ are attained only at $(i,j)=(0,r)$ and $(n,0)$ (for $i-j=-r$ the inequality gives $(r+n)i\le0$; for $i-j=n$ it gives $(r+n)j\le0$). So $\chi=W^r+cF^n$, and by Step 3, $c=-1$. $\square$

*What the computer adds.* `checks/check_airy_pcurvature.py` computes $\Psi$ by direct application of $D$ and the characteristic polynomial by the Berkowitz algorithm for all $p\in\{3,5,7\}$, $1\le r\le4$, $1\le n\le6$. For the $55$ cases with $p\nmid r+n$ the result is $W^r-a^{np}$ in each case (`PASS`). For $p\mid r+n$ the theorem does not apply, and the computation shows genuinely different polynomials, for example $W^2-F-1$ at $(p,r,n)=(3,2,1)$ (the Airy equation modulo $3$: the curve is smooth), $W^3-2W-F^2+1$ at $(5,3,2)$, and $W^4+W^2-F^2$ at $(3,4,2)$. So the hypothesis $p\nmid r+n$ is needed.

*Scope.* Theorem D is about the energy connection of $D^ry=a^ny$ in characteristic $p$. It does not produce a global polynomial Weyl pair with that spectral curve. For $r=2$ and $n=1$ the statement $\chi=W^2-a^p$ for $p\ne3$ is the p-curvature of the Airy equation; the general $(r,n)$ statement we have not found in the literature, and we claim no priority.

## Status and scope

*Hand proofs.* Lemmas 2.1–2.3, Theorems B, C (as implications from Fact III) and D are hand proofs written and checked step by step in this paper. Theorem A is a hand proof *conditional on Facts I, II, III, IV*, each of which is a hand proof in the project file with a symbolic verifier, and in the case of Fact I a CoCoA unit-ideal certificate; they are quoted, not re-derived. *Exact computations.* The exact computations of Section 5 (symbolic identities, Gröbner bases over $\mathbb F_3$, exhaustive search over $\mathbb F_3$) and of Section 8 (characteristic polynomials of $D^p$) are exact; they support Theorems C and D, and the Gröbner bases decide the ordinary and exceptional charts of the $(4,10)$ case over $\overline{\mathbb F}_3$. The computations on small fields do not prove anything for all fields. *Lean.* Nothing in this paper is Lean-checked. *Review.* The review so far is internal: AI research agents, including a second independent agent (Claude) that re-derived Sections 4, 5 and 8 from the file and re-ran the verifiers. No outside specialist has reviewed this paper, and the underlying Facts I–IV have been reviewed only by project agents. *Prior work.* The Abel reduction is due to Valqui, Guccione and Guccione [1]; plane degree exclusions that feed the Weyl-algebra side are in [2] and [5]. We have not found a characteristic-three version of that reduction, nor the bound $d\le2f+1$, nor a marked solution, in the literature; our search covered the project's local library and some web search, so we claim no priority. For Section 8 we have not found Theorem D for general $(r,n)$; the coefficients-in-$k[a^p]$ step is classical [4]. *Characteristic zero.* Nothing here transfers to characteristic zero; Section 7 is a list of status remarks. *AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

1. C. Valqui, J. A. Guccione and J. J. Guccione, *A differential equation for polynomials related to the Jacobian conjecture*, arXiv:[1310.8249](https://arxiv.org/abs/1310.8249) (v3, 2014).
2. J. A. Guccione, J. J. Guccione, R. Horruitiner and C. Valqui, *Some algorithms related to the Jacobian Conjecture*, arXiv:[1708.07936](https://arxiv.org/abs/1708.07936) (2017).
3. A. Bodin, *On the shape of possible counterexamples to the Jacobian conjecture*, arXiv:[1401.1784](https://arxiv.org/abs/1401.1784) (2016); an elementary account of the bound $\gcd\ge16$.
4. N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of Turrittin*, Publ. Math. IHÉS 39 (1970), 175–232.
5. J. A. Guccione, J. J. Guccione, R. Horruitiner and C. Valqui, *Increasing the degree of a possible counterexample to the Jacobian Conjecture from 100 to 108*, arXiv:[2204.14178](https://arxiv.org/abs/2204.14178) (2022).
6. Project files (not published separately): `conjecture-E/agent3/GCD_FOUR_ABEL.md` (sections cited above), `research/abel.md`, `claude/RESULTS.md` entries 13, 14, 63, 64; verifiers `check_abel_denominator_polar.py`, `check_abel_boundary_zero_projection.py`, `check_abel_trace53_orbit_squares.py`.
