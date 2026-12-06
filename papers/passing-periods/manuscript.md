---
title: "Passing every period test is not evidence of a partner: an order-15 differential operator"
author: "Daniil Kiselev"
date: "6 December 2026"
---

## Abstract

For a differential operator $P$ in the first Weyl algebra, a commutator-one partner $Q$ ($[P,Q]=1$) forces a sequence of necessary conditions: for every $k\ge1$ the residue of the fractional power $P^{k/n}$ ($n=\operatorname{ord}P$) must be an exact differential. Each condition is cheap to state and, for a polynomial $P$ that one is free to design, cheap to satisfy: the $k$-th condition can be met by adding to $P$ one term of order $14-k$ without disturbing the earlier ones. We write down an explicit order-15 operator $P^*$ with polynomial coefficients in $\mathbb Q[u]$, invariant under $(u,D)\mapsto(-u,-D)$, whose leading coefficient is $u^3(u^2-1)^{21}$, that has the same two critical faces at $u=\pm1$ as a reference operator coming from an irregular cubic, and for which the first fourteen residue tests hold, in exact arithmetic. A scalar edit of $P^*$ gives an operator $P^{**}$ that passes the tests $k=1,\dots,19$ and fails $k=20$. Yet no differential operator with coefficients in any finite extension of $\mathbb Q((u))$ is a partner of $P^*$ or $P^{**}$. The reason is not hidden in the tests: it is a twisted trace, which is constant on the whole symmetric class, together with a principal-part argument at the light point $u=0$. We also give the general countercontrol, the homogeneous operator $u^3D^{15}$: it passes every residue test, has a partner in the division ring of pseudodifferential operators, and has no finite differential partner. We report, with the verification level each has, the longer ladders (24, 35 and 55 tests) and a lattice-geometry bound on order gcds that appear in the project files, none of which we rebuild.

## 1. Setting, tests and what is imported

Throughout $k$ is a field of characteristic zero ($k=\mathbb Q$ unless said otherwise). $A=k[u]\langle D\rangle$ is the first Weyl algebra with $[D,u]=1$; operators are written with coefficients on the left, $P=\sum a_j(u)D^j$. A *partner* (or mate) of $P$ is an operator $Q$ with $[P,Q]=1$; the sign convention is immaterial. We call $\sigma$ the automorphism $u\mapsto-u$, $D\mapsto-D$ of $A$ (it respects $[D,u]=1$) and say $P$ is *reflection invariant* if $\sigma(P)=P$, that is, each $a_j$ has parity $(-1)^j$. Put $L=u^2-1$, $E=uD$, and $(E)_j=E(E-1)\cdots(E-j+1)$, so that $u^mD^j=u^{m-j}(E)_j$.

**The tests.** Let $P$ have order $n=15$ and leading coefficient $h=u^3L^{21}$. Choose a formal $\alpha$ with $\alpha^{15}=h$; then $\alpha^5=\pm uL^7$ lies in $k(u)$ (replace $k$ by a quadratic extension if the sign matters), $F=k(u)(\alpha)$ has degree $5$ over $k(u)$, and $\ell=\alpha'/\alpha=h'/(15h)\in k(u)$. In the ring $\Psi(F)$ of formal pseudodifferential operators $\sum_{i\le m}f_iD^i$ with $f_i\in F$ there is a unique $W=P^{1/15}$ with $W^{15}=P$ and leading term $\alpha D$. Induction on the recursion for the coefficients shows $\operatorname{res}(W^k)=\alpha^kS_k$ with $S_k\in k(u)$, where $\operatorname{res}$ is the coefficient of $D^{-1}$. We call the *$k$-th test* the statement that the differential $\alpha^kS_k\,du$ is exact in $F$.

**Lemma 1.** The $k$-th test holds if and only if there is $R\in k(u)$ with $R'+k\ell R=S_k$.

*Proof.* $F=\bigoplus_{e=0}^{4}\alpha^ek(u)$ and $d(\alpha^eR_e)=\alpha^e(R_e'+e\ell R_e)\,du$ preserves the components. Write $k=e+5q$, $e\in\{0,\dots,4\}$; then $\alpha^kS_k=\alpha^e(\alpha^5)^qS_k$, and $((\alpha^5)^qR)'=(\alpha^5)^q(R'+5q\ell R)$. Putting $R_e=(\alpha^5)^qR$ gives the claim. $\square$

**Proposition 2 (necessity).** If $Q\in\Psi(F)$ satisfies $[Q,P]=1$, then every test $k\ge1$ holds.

*Proof.* $W^k$ commutes with $P=W^{15}$, so $[Q,P]W^k=[QW^k,P]$, i.e. $W^k=[QW^k,P]$. The residue of a commutator of formal pseudodifferential operators is a total derivative (Adler [1], Gelfand–Dickey [2]). Hence $\operatorname{res}W^k$ is exact in $F$. $\square$

The converse is also true in the project's formal-mate criterion: a bounded-above pseudodifferential partner exists if and only if *all* tests $k\ge1$ hold (`research/astra-dec05/formal-mate-residue-criterion.md`; we have read its argument and do not repeat it). Note that tests $k\equiv0\pmod{15}$ hold automatically ($W^{15m}=P^m$ is differential, residue zero). So "fourteen tests" are the first fourteen of infinitely many, and the first fifteen with a free parameter in the construction below.

**What is imported and not rebuilt.** The operators below come from an explicit irregular cubic, $H=y(y-2)(y-3)$ with target coordinate $u=(27H-20)/(14\sqrt7)$, whose two finite branch values are $u=\pm1$. $D$ is a normalized twisted target derivative with $[D,u]=1$. $c=-27/5488$ is the common nonzero value of the scalar leading term of $L^3D^2$ at the two marks, which the project derives from a discriminant identity (`ORDINARY_TARGET_CORNERS.md`, `ORDER15_QUANTUM_PERIOD.md`). We use the cubic only through the following local hypothesis, which we take from those files and do not re-derive.

> **(H)** At each mark $e=\pm1$ there is a local source uniformizer $s$ with $\operatorname{ord}_s(u-e)=2$; the twisted derivative $D$ lowers the $s$-adic valuation of any Laurent series by at most $3$; and $K=L^3D^2-c$ raises it by at least $1$.

An operator is *physically regular* at a mark if it maps $k[[s]]$ into $k[[s]]$. For a term $a(u)D^j$ the *critical weight* at a mark $e$ is $\tfrac32j-\operatorname{ord}_{u=e}a$; the *critical face* is the sum of the terms of maximal weight, read through leading Taylor coefficients at $e$ as a polynomial in $z\leftrightarrow D$. Hypothesis (H) is used only for regularity and for the identification of the faces (Theorem A(b)); every other statement below is pure algebra over $\mathbb Q(u)$.

## 2. The operators

Put $K=L^3D^2-c$ and
$$P_0=u^3K^6\bigl(K-\tfrac c2\bigr)D,\qquad h=\operatorname{lc}(P_0)=u^3L^{21}.$$
This is the reference position of `ORDER15_QUANTUM_PERIOD.md`. It is reflection invariant ($u^3$ and $D$ are odd, $K$ is even), and under (H) it is physically regular: each factor $K$ raises valuation by at least one and $D$ lowers it by at most three, a net gain of at least $4$.

*First repair.* $P_1=P_0+\lambda u^3LK^6D$ with $\lambda=168/25$. (Its added term has order $13$, top coefficient $\lambda u^3L^{19}$, and is regular by (H): $L$ gains $2$, $K^6$ gains $6$, $D$ loses $3$.) We recompute that $S_1(P_0)=\dfrac{196u^6-336u^4-(28+25c)u^2+168}{50u^2L^3}$, which for $c=-27/5488$ is $\bigl(\tfrac{98}{25}u^6-\tfrac{168}{25}u^4-\tfrac{152989}{274400}u^2+\tfrac{84}{25}\bigr)/(u^2L^3)$ and agrees with the closed form in the project's file; that $S_1(P_0)$ is not exact; and that $S_1(P_\lambda)-S_1(P_0)=\lambda/(15L^2)$ exactly, with $P_\lambda$ passing test 1 precisely for $\lambda=168/25$ (`checks/verify_p0.py`).

*Templates.* For $k=2,\dots,14$ put $j=14-k$ and let $T_k$ be the operator
$$T_k=(L^2D)^{j}\ (k\ne5,10),\qquad T_5=L\,D\,K^4\ (\text{order }9),\qquad T_{10}=K^2\ (\text{order }4).$$
Each has order $j$ and top coefficient $\tau_k=L^{2j}$, $L^{13}$, $L^{6}$ respectively. By (H) each $T_k$ is physically regular: $L^2D$ gains $4-3=1$, $LDK^4$ gains $2-3+4$, $K^2$ gains $2$.

*The operator $P^*$.* $P^*=P_1+\sum_{k=2}^{14}c_k(u)\,T_k$, where $c_k\in\mathbb Q[u]$ has parity $(-1)^j$ and is divisible by $u^{\max(0,j-11)}$ (so that each added monomial $u^mD^i$ has $i-m\le 11$). The thirteen polynomials $c_k$ are found by exact linear algebra (Section 3) and are listed in `checks/pstar_repairs.txt`; $c_2,c_3,c_4$ are
$$c_2=\tfrac{9712919875}{169337728}u^2,\quad c_3=-\tfrac{39257981512625}{84753532864}u,\quad c_4=\tfrac{106124566167743816209}{31012088161600000},$$
and all $c_k$ have degree at most $3$. $P^*$ has order $15$, polynomial coefficients of degree at most $50$ with rational coefficients of at most $91$ digits (file `checks/pstar.json`; rebuilt by `checks/build_pstar.py` in about thirty seconds).

*The operator $P^{**}$.* $P^{**}=P^*+b$ with $b\in\mathbb Q[u]$ even of degree $70$, chosen in Section 5 (file `checks/pstar2.json`; coefficients of up to $841$ digits).

## 3. Theorem A: the first fourteen tests, in exact arithmetic

**Lemma 3 (triangularity).** Let $P'=P+B$ with $B$ of order $j\le13$ and top coefficient $b$, and put $k_0=14-j$. Then $S_k(P')=S_k(P)$ for all $k<k_0$, and
$$S_{k_0}(P')=S_{k_0}(P)+\frac{k_0}{15}\,\frac{b}{h}.$$

*Proof.* The roots satisfy $W'=W+\frac{b}{15\alpha^{14}}D^{j-14}+(\text{terms of order}<j-14)$, because $W^{15}$ has the term $15\alpha^{14}$ times the correction at order $j$. Hence $W'^k-W^k=k\alpha^{k-1}D^{k-1}\cdot\frac{b}{15\alpha^{14}}D^{j-14}+(\text{order}<k+j-15)$. Its order is $k+j-15=k-k_0-1$, which is $<-1$ for $k<k_0$ and equals $-1$ for $k=k_0$, where the coefficient is $\frac{k_0}{15}b\alpha^{k_0-15}=\frac{k_0}{15}\frac bh\alpha^{k_0}$. $\square$

So adding a free polynomial multiple of an order-$(14-k)$ operator moves test $k$ by an arbitrary multiple of $b/h$ and leaves tests $1,\dots,k-1$ alone. This is the sense in which each of the first fourteen tests "consumes one fresh coefficient".

*Construction.* At step $k=2,\dots,14$ compute $S_k$ of the current operator and solve, for unknown $c_k$ (parity and divisibility as above) and unknown rational $R$ with poles at $0,\pm1$ only, the identity $R'+k\ell R=S_k+\tfrac k{15}c_k\tau_k/h$. Both unknowns enter linearly. The script runs over $\mathbb Q$ with FLINT rational polynomials, increases the degree bound of the polynomial part of $R$ until the system is consistent, and asserts after each step that (i) the earlier residues $S_{k'}$, $k'<k$, are literally unchanged and (ii) $S_k$ changed by exactly the amount of Lemma 3.

**Theorem A (exact computation).** Let $P^*$ and $P^{**}$ be as above ($k=\mathbb Q$).

(a) $P^*$ and $P^{**}$ have order $15$, leading coefficient $h=u^3L^{21}$, coefficients in $\mathbb Q[u]$, and are reflection invariant.

(b) Assume (H). Then $P^*$ and $P^{**}$ are physically regular at $u=\pm1$, and $P^*-P_0$, $P^{**}-P_0$ have all terms of critical weight $\le\tfrac12<\tfrac32$ at $u=1$ (and, by invariance, at $u=-1$). The critical weights of $P_0$ and $P^*$ agree on the face (maximal weight $\tfrac32$, attained exactly for $j=1,3,\dots,15$), and the face symbol equals $z(8z^2-c)^6(8z^2-\tfrac32c)$ for both. So $P^*$ and $P^{**}$ realize the same two critical faces as $P_0$.

(c) For $P^*$ the tests $k=1,\dots,14$ hold, and test $15$ holds trivially. For each $k$ the script outputs an explicit $R_k\in\mathbb Q(u)$ and checks $R_k'+k\ell R_k=S_k$ as an identity of rational functions. The tests $k=16,17$ for $P^*$ fail: no $R$ exists.

(d) For $P^{**}$ the tests $k=1,\dots,19$ hold (with explicit $R_k$), and $k=20,21,22$ fail.

*Method and certificates.* $S_k$ is computed from the formal $15$-th root as a table $W^k=\sum_dw_{k,d}D^{k-d}$ built level by level in the deficit $d$; the identity $W^{15}=P$ is asserted at every deficit $0,\dots,18$. "Fail" means the linear system for $R$ has no solution, and the ansatz is complete: a rational solution can only have poles at $0,\pm1$ (elsewhere $R'+k\ell R=S_k$ is regular, so $R$ is). At a point where $\ell\sim\nu/(u-e)$, with $\nu=\frac15$ at $0$ and $\nu=\frac75$ at $\pm1$, a pole of order $a$ of $R$ has leading term $(-a+k\nu)(u-e)^{-a-1}$, so $a\le\max(b-1,k\nu)$ where $b$ is the pole order of $S_k$ there. At infinity $\ell\sim3/u$, a polynomial part $u^n$ contributes $(n+3k)u^{n-1}$ with $n+3k\ne0$, so its degree is at most $\deg_\infty S_k+1$. The ansatz sizes used (pole orders $b+1$ at $0$ and $b+2$ at $\pm1$ with $b$ the pole order of $S_k$, polynomial part to degree $60$) dominate these bounds for every $k\le22$ computed.

*Independent replay.* `checks/verify_series.py` shares no code with the main calculation except the stored coefficients of $P^*$. It works with truncated Taylor series at $u=3$ modulo $2^{61}-1$, recomputes the $15$-th power from scratch at each level, and compares the first four Taylor coefficients of $S_k$ with the exact rational functions: they agree for $k=1,\dots,16$ for $P^*$ and $k=1,\dots,19$ for $P^{**}$. This replay proves nothing about exactness by itself; it guards against a coding error in the main root computation.

The following table records, for $P^*$, the shape of $S_k$ (denominator $u^AL^B$, numerator degree) and the template used.

| $k$ | template | $\deg c_k$ | $S_k$: $(A,B)$, num. degree |
|---|---|---|---|
| 1 | $\lambda u^3LK^6D$ | – | $(2,3)$, 6 |
| 2 | $(L^2D)^{12}$ | 2 | $(1,4)$, 14 |
| 3 | $(L^2D)^{11}$ | 1 | $(4,6)$, 20 |
| 5 | $LDK^4$ | 3 | $(6,9)$, 34 |
| 8 | $(L^2D)^{6}$ | 0 | $(7,13)$, 48 |
| 10 | $K^2$ | 2 | $(9,16)$, 54 |
| 14 | $1$ | 2 | $(13,22)$, 82 |
| 16 | – | – | $(15,25)$, 88, not exact |

($S_k$ for the other $k$ in `checks/logs/verify_periods.log`.) The table shows only what the construction needed; the numerators have no special form.

## 4. Theorem B: no finite differential partner

Two local invariants, neither of which is touched by the repairs, exclude partners.

**The twisted trace.** Let $A_{\rm reg}=k[[u]]\langle D\rangle$ (finite order, power-series coefficients) and extend $\sigma$ to it. Define
$$T\Bigl(\sum_ja_j(u)D^j\Bigr)=\sum_j\Bigl(-\tfrac12\Bigr)^ja_j^{(j)}(0).$$

**Lemma 4.** $T(1)=1$ and $T(AB)=T(B\,\sigma(A))$ for all $A,B\in A_{\rm reg}$.

*Proof.* For fixed $A,B$ of orders $m,n$ both sides depend only on the Taylor jets of order $\le m+n$ of the coefficients, so we may assume polynomial coefficients. Let $G$ be the set of $A$ for which the identity holds for all $B$. $G$ is closed under sums and scalars, and under products: $T(A_1A_2B)=T(A_2B\,\sigma(A_1))=T(B\,\sigma(A_1)\sigma(A_2))$. It remains to check the generators $u$ and $D$ on $B=aD^j$, $a\in k[u]$. First, $T(uB)=(-\frac12)^j(ua)^{(j)}(0)=(-\frac12)^jja^{(j-1)}(0)$. Next $Bu=a(uD^j+jD^{j-1})$ gives $T(Bu)=(-\frac12)^jja^{(j-1)}(0)+j(-\frac12)^{j-1}a^{(j-1)}(0)=\tfrac12j(-\tfrac12)^{j-1}a^{(j-1)}(0)$, so $T(B\sigma(u))=-T(Bu)=j(-\tfrac12)^ja^{(j-1)}(0)=T(uB)$. Finally $T(DB)=(-\frac12)^{j+1}a^{(j+1)}(0)+(-\frac12)^ja^{(j+1)}(0)=\tfrac12(-\tfrac12)^ja^{(j+1)}(0)$ and $T(BD)=(-\frac12)^{j+1}a^{(j+1)}(0)$, so $T(B\sigma(D))=-T(BD)=T(DB)$. $\square$

Twisted traces of this kind on the Weyl algebra, for the reflection automorphism, are known: the reflection-twisted trace is, up to normalization, evaluation of the Weyl symbol at the origin; see Feigin–Felder–Shoikhet [3] and the supertrace of Pinczon–Ushirobira [4]; we have not checked that their normalizations agree with ours and we prove Lemma 4 directly. The project's own earlier use is in `ORDER15_QUANTUM_PERIOD.md` and `FIXED_ORDER15_TIME.md`.

**Theorem 5.** If $P\in A_{\rm reg}$ is reflection invariant, then $T([P,Q])=0$ for every $Q\in A_{\rm reg}$. Hence $P$ has no partner in $A_{\rm reg}$.

*Proof.* By Lemma 4 with $A=P$: $T(PQ)=T(Q\sigma(P))=T(QP)$. But $T(1)=1$. $\square$

**Principal parts at the light point.** Let $P\in k[u]\langle D\rangle$ The *shift* of a monomial $u^mD^j$ is $m-j$. Suppose the smallest shift occurring in $P$ is $-s<0$. Write the sum of the monomials of shift $-s$ as $u^{-s}F(E)$ with $F(E)=\sum p_{mj}(E)_j$, the *indicial polynomial*.

**Lemma 6.** Assume $F(-m)\ne0$ for all integers $m\ge1$. If $Q\in k((u))\langle D\rangle$ and $[Q,P]=\pm1$, then the coefficients of $Q$ are in $k[[u]]$.

*Proof.* Put $\mathcal O=k[[u]]$, $M=k((u))/\mathcal O$. $P$ preserves $\mathcal O$, so it acts on $M$. For $f\in\mathcal O$ let $A(f)=Qf\bmod\mathcal O$. Since $Q$ has finite order and bounded pole orders, $V=A(\mathcal O)$ is finite dimensional. From $[Q,P]f=\pm f\in\mathcal O$ we get $A(Pf)=P_MA(f)$, so $V$ is $P_M$-invariant. If $0\ne g\in M$ has pole order $m\ge1$, then $P_Mg$ has pole order exactly $m+s$: the lowest-shift part sends $u^{-m}\mapsto F(-m)u^{-m-s}$, and every other monomial has shift $>-s$, so raises the pole order by less than $s$. Hence the orbit of $g$ has unbounded pole orders and spans an infinite-dimensional space, so $M$ has no nonzero finite-dimensional $P_M$-invariant subspace. Thus $V=0$: $Q(u^i)\in\mathcal O$ for all $i\ge0$, and triangularity ($Q=\sum q_sD^s$, $s=0,1,\dots$) shows $q_s\in\mathcal O$. $\square$

**Theorem B.** Let $P\in k[u]\langle D\rangle$ be reflection invariant with lowest shift $-s$, $s>0$, and indicial polynomial $F$ with $F(-m)\ne0$ for all $m\ge1$. Then $P$ has no partner $Q\in E\langle D\rangle$ for any finite extension $E$ of $k((u))$ (with $D$ extended uniquely). In particular $P$ has no partner with coefficients in $k[u]$, $k(u)$ or $k((u))$, and none in any $K[u]$, $K$ an extension field of $k$ (apply the theorem with $k$ replaced by $K$).

*Proof.* Let $e=[E:k((u))]$ and let $\operatorname{Tr}/e$ be the normalized trace, applied to the coefficients of $Q$. The derivation $d/du$ commutes with the trace and the coefficients of $P$ lie in $k((u))$, so $Q'=\frac1e\operatorname{Tr}(Q)\in k((u))\langle D\rangle$ satisfies $[Q',P]=\pm1$. By Lemma 6, $Q'\in A_{\rm reg}$, contradicting Theorem 5. $\square$

**Corollary C (exact computation plus Theorem B).** $P^*$ and $P^{**}$ have no differential partner in $E\langle D\rangle$ for any finite extension $E/k((u))$, any field $k\supseteq\mathbb Q$.

*Proof.* Both are reflection invariant (Theorem A(a)). The script `checks/verify_local.py` finds the lowest shift $-12$ and the indicial polynomial $F=-(E)_{15}=-E(E-1)\cdots(E-14)$ for each; its roots are $0,\dots,14$, so $F(-m)\ne0$ for $m\ge1$. (The terms added by the repairs $c_kT_k$, $\lambda u^3LK^6D$ and $b$ all have shift $>-12$ by the divisibility condition on $c_k$, so the lowest-shift part is that of $-u^3D^{15}$.) $\square$

*Controls* (`checks/verify_trace.py`): (i) Lemma 4 holds on 300 random pairs of operators of order $\le5$ and degree $\le7$; (ii) $T([P^*,Q])=0$ for 60 random polynomial $Q$; (iii) for the non-invariant operator $P^*+u$ the trace is nonzero on some commutator; (iv) the hypothesis on the lowest shift cannot be dropped: $P=u^3D$ is reflection invariant but has lowest shift $+2$, and has the meromorphic partner $-1/(2u^2)$, $[u^3D,-\frac1{2u^2}]=1$.

**A bounded-order statement for flat germs.** The project's construction (`ORDER15_JOINT_JETS.md`) produces, for every $N\ge14$, an operator that passes the first fourteen tests and agrees with the cube $S^3$, $S=L^7D^4(uD)$, to order $u^N$ at $u=0$, without being reflection invariant. We did not rebuild it. What does not depend on the construction is the following, which is why such operators still have no low-order partner.

**Proposition 7.** Let $S$ be reflection invariant of order $5$ (so $S^3$ is), $P$ of order $\le15$ with all coefficients of $P-S^3$ divisible by $u^N$, and $Q\in A_{\rm reg}$ of order $n<N-15$. Then $T([P,Q])=0$; so $[P,Q]\ne1$.

*Proof.* Write $B=P-S^3$. In $T(BQ)$ and $T(QB)$ the coefficient of $D^j$, $j\le15+n$, involves derivatives of the coefficients of $B$ of total order at most $15+n<N$, which vanish at $0$. And $T([S^3,Q])=0$ by Theorem 5. $\square$

(Check: `checks/verify_flat_trace.py`, with $S=L^7D^4(uD)$, random flat perturbations at $N=n+16$ and random $Q$: exactly zero in all trials; the control $N=3$ gives nonzero values.)

## 5. Beyond fourteen: the scalar kernel, and period 20

Test $15$ is automatic. Test $16$ has no fresh coefficient, and for $P^*$ it fails (Theorem A(c)). Two facts allow a further stretch with a single scalar edit.

First, adding $b\in k[u]$ (order $0$) changes $S_{14}$ by $\frac{14}{15}b/h$ and leaves $S_k$, $k<14$, unchanged (Lemma 3). So if $b=\frac{15}{14}h(R'+14\ell R)$ with $R\in k(u)$, test $14$ still holds. Take $R$ even with poles at $0$ of order $\le2$ and at $\pm1$ of order $\le20$, so that $b$ is an even polynomial.

Second, for $k\le28$ the residue $S_k$ is an *affine* function of $b$: one insertion of $b$ costs $15$ units of order in the root and two cost $30>k+1$. The script confirms this on a pair of basis elements for $k=16,\dots,19$. So the conditions "test $k$ holds", $k=16,\dots,19$, are linear in the coefficients of $R$ and in the auxiliary unknowns $R_{16},\dots,R_{19}$, and we solve them over $\mathbb Q$ (basis of $37$ choices of $R$, $289$ unknowns, $508$ equations). A solution exists, giving $b$ of degree $70$ (`checks/extend_scalar.py`, `logs/extend_scalar.log`). The resulting $P^{**}=P^*+b$ passes $1,\dots,19$ and fails $20,21,22$ (Theorem A(d)).

This matches the picture in the project files: the scalar kernel reaches the "non-resonant" characters ($k=16,\dots,19$ and $21,\dots,24$ in the source), while $k=20$ carries a heavy-point invariant that survives every scalar edit (`HEAVY25_VALUE.md`). Our $P^{**}$ was not pushed beyond $19$; in particular we have not rebuilt the project's claim of $24$.

## 6. Why a list of tests cannot detect this, and what can

*Each test is one linear equation in one fresh unknown.* By Lemma 3, to pass test $k$ one only needs a term of order $14-k$ whose top coefficient is a free polynomial. All that is required of it is that $\frac k{15}\frac bh$ cancels an obstruction that is a finite-dimensional class. For the first fourteen tests there are fourteen such rows (orders $13,\dots,0$), and each is consumed by one test: the table of Section 3 shows the repair polynomials $c_k$ of degree at most $3$ suffice. After the rows are used up (test $16$) the same trick fails, and one must reopen earlier rows, which is a nonlinear problem in general; the scalar kernel of Section 5 is the one case where it stays linear. So passing a list of $N$ tests is a statement about how much freedom the designer of $P$ spent, not about $P$.

*The tests see only a window of the formal-partner problem.* By Proposition 2 and the formal criterion, all tests together say that a *formal* partner exists, of negative order, in a completion. A finite list sees finitely many conditions. The homogeneous example below passes all of them.

*What escapes the list.* The trace $T$ is a single linear functional that vanishes on every commutator $[P,Q]$ for the whole symmetric class: no choice of symmetric lower coefficients changes this, so it cannot be consumed by tuning. The principal-part argument depends only on the lowest-shift part at the light point, which none of the repairs touches. These invariants are structural (a symmetry and a local indicial condition), not residues of a root.

*A limit.* Neither argument detects partners in general: $u^3D$ is reflection invariant and has a partner, and the mechanism needs a symmetry and a negative lowest shift. The point is narrower: the two kinds of evidence are independent.

## 7. The countercontrol: every test passes, no finite partner

**Theorem 8.** Let $P=u^3D^{15}$ over $k=\mathbb Q$ and $h=u^3$.

(a) For every $k\ge1$, $\operatorname{res}(W^k)=\alpha^kS_k$ with $S_k=c_ku^{-1-k}$, and the test holds, with $R_k=-\frac{5c_k}{4k}u^{-k}$. (For $15\mid k$, $c_k=0$, since $W^k$ is then a differential operator; the script also finds $c_k=0$ for every even $k\le16$, which we do not need.)

(b) With $E=uD$, $[E,P]=-12P$, so $[P,\tfrac1{12}EP^{-1}]=1$ in the division ring of formal pseudodifferential operators with coefficients in $k(u)$.

(c) $P$ has no partner in $E'\langle D\rangle$ for any finite extension $E'$ of $k((u))$.

*Proof.* (a) Grade the algebra of pseudodifferential operators with Puiseux coefficients $u^{r}$ by the shift $u^rD^i\mapsto r-i$. $P$ is homogeneous of shift $-12$, so by uniqueness of the root with leading term $\alpha D$, $\alpha=u^{1/5}$, $W$ is homogeneous of shift $-\frac45$, and $W^k$ of shift $-\frac{4k}{5}$. A term $u^rD^{-1}$ in $W^k$ has $r+1=-\frac{4k}5$, so $\operatorname{res}(W^k)=\gamma_ku^{-1-4k/5}=\alpha^k\gamma_ku^{-1-k}$. Then $R=\rho u^{-k}$ solves $R'+k\ell R=S_k$ with $\ell=\frac1{5u}$ if $\rho(-k+\frac k5)=c_k$, i.e. $\rho=-\frac{5c_k}{4k}$. (b) $[uD,u^3D^{15}]=(3-15)u^3D^{15}$, and $P$ commutes with $P^{-1}$. (c) $P$ is reflection invariant ($u^3$ and $D^{15}$ are both odd), has lowest shift $-12$ and $F=(E)_{15}$, with $F(-m)\ne0$ for $m\ge1$; apply Theorem B. $\square$

`checks/verify_toy.py` recomputes $S_k$ for $k=1,\dots,17$ with the root machinery used for $P^*$, checks that each is $c_ku^{-1-k}$ (zero for even $k$ and $k=15$), and checks $R_k$. So tests $1,\dots,17$ hold, and $[E,P]=-12P$.

*Consequence.* A polynomial passing *every* test (a formal partner of negative order exists, and a partner exists in the division ring) can nevertheless have no finite partner, even over finite algebraic extensions, with arbitrary poles allowed. The project's fixed order-15 "angular Fourier row" (`FIXED_ORDER15_TIME.md`) is a more elaborate example of this kind, which has also the two critical faces; we rebuilt the mechanism on the homogeneous toy, not on that row. The project's order-eight "outside time" family (`OUTSIDE_TIME.md`) shows the opposite phenomenon at a fixed order: for every even order $j\ge6$ there are operators passing the first $j-2$ tests and failing test $j-1$, so no fixed list detects all examples. We reran its script and did not rebuild it.

## 8. Longer ladders and other exclusions (reported, not rebuilt)

The following statements are in the project files. We state the level of verification they have there and what we did.

| Claim | Source | Level in the source | What we did |
|---|---|---|---|
| 14 tests on a physically regular position preserving both faces and prescribed jets of the cube at $u=0$ to any finite order $N\ge14$ |   ORDER15 JOINT JETS, ORDER15 ASYMMETRIC PERIODS   | hand proof with finite controls | Built our own operator $P^*$ (no cube jet); reran their controls (pass) |
| Period 16 repairable by a quartic edit; degree four optimal |   ASYMMETRIC PERIOD16 REVIEW   | independent review | not rebuilt; we reach $16$–$19$ by a different scalar edit |
| 24 tests, 18 independent scalar controls |   JOINT24 REVIEW   | independent audit | reran `check_joint24_review.py` (pass) |
| 25 tests, two order-one edits; heavy invariant at 20, 25 survives scalar edits |   HEAVY25 VALUE, FLAT HEAVY 25   | exact computation | not rebuilt |
| 35 tests on a finite physical order-15 polynomial |   ORDER15 FINITE 35   | existence by interpolation, coefficients not expanded, no prime verified on the whole chart; review pending | reran `order15_finite_35.py` (pass) |
| 55 tests with a positive-order scalar refit |   POSITIVE ORDER 55   | partly expanded | reran `positive_order_55_readback.py` (pass) |
| No rational division mate in the flat-heavy 285/288/291-term family: companion rank 321 versus augmented rank 322 at two primes; derivative degree at least 33 needed to pass all periods while a rational division mate needs at most 31; so none at any degree in that family (reflected protected chart, frozen upper rows) |   ORDER15 COMPANION BOUND, ORDER15 FLAT COMPANION, BOUNDED DERIVATIVE TAIL   | modular and exact; independent audits of scalar family and reflected seed; derivative tail pending; a formal partner remains open | reran `check_order15_flat_companion.py` and `check_order15_companion_rows.py`: ranks $(321,322)$ at $1009$ and $1013$ |
| On the explicit irregular cubic, a nondividing unit pair has differential-order gcd above $42$ (earlier bound: at least $15$, superseded) |   ORDINARY CUBIC CHILD, CURRENT   | hand argument using Guccione–Guccione–Valqui [5] with exact replays of 90 local configurations; awaits independent review | reran `check_ordinary_cubic_child.py` (90 rows in both enumerations, three loss-one triples, one larger loss) |

The role of these in the lasting statement: the project's "extra" exclusions (rank computation, corner geometry) are different in kind from the trace and principal-part exclusions of Section 4, and each one needs its own independent review. Section 4 alone suffices for the claim of this paper about $P^*$ and $P^{**}$, because it is a short hand proof with an exact computation of its inputs. The bound "gcd above 42" and the rank computation concern the corresponding questions for operators that are *not* reflection invariant (the cube-jet operators), where the trace argument gives only Proposition 7.

## 9. Exact checks

All scripts are in `checks/`, use exact arithmetic (python-flint rational polynomials, or Taylor series modulo a Mersenne prime in the one independent replay), print their parameters and a final `PASS`, and exit non-zero on failure. `run_all.sh` rebuilds everything in a few minutes; `run_all.sh extend` adds the scalar edit (about eight minutes).

* `build_pstar.py`: constructs $P^*$ and asserts Lemma 3 at each step.
* `verify_periods.py [file] [K]`: order, leading coefficient, polynomiality, reflection parity, $W^{15}=P$ at every deficit, and tests $1,\dots,K$ with the rational primitives.
* `verify_local.py`: lowest shift, indicial polynomial, weights of $P-P_0$, faces.
* `verify_trace.py`, `verify_flat_trace.py`: Lemma 4, Theorem 5 and Proposition 7 on random data; controls.
* `verify_toy.py`, `verify_p0.py`: Theorem 8; the first-period repair.
* `verify_series.py`: independent mod-$p$ Taylor replay of $S_k$.
* `extend_scalar.py`: the scalar edit of Section 5.
* `replays/`: outputs of reruns of the project's own scripts (read-only; each exited $0$).

## Status and scope

*Hand proofs.* Lemma 1, Proposition 2 (relying on the classical fact that the residue of a commutator is a total derivative), Lemma 3, Lemma 4, Theorem 5, Lemma 6, Theorem B, Proposition 7 and Theorem 8 are hand proofs; every use of them to a particular operator rests on the exact computations below.

*Exact computations.* Theorem A (c), (d) and Corollary C are exact rational computations over $\mathbb Q$ on two specific operators, with a certificate (the rational primitive) for every test that holds, and a complete finite ansatz for every failure. They are not asserted for any other operator. The operators have coefficients of up to $91$ and $841$ digits; they are stored, not printed.

*Imported and not re-derived.* Hypothesis (H) and the constant $c=-27/5488$ come from the project's analysis of the irregular cubic; Theorem A(b) is conditional on (H) and on the project's definition of the critical face. The formal-mate criterion (converse of Proposition 2) is quoted from the project. Section 8 is a report. We did not rebuild the cube-jet construction, the 24/35/55 ladders, the rank computations or the order-gcd bound. None of these is a theorem of this paper.

*Not claimed.* We do not claim that $P^*$ or $P^{**}$ is the operator of the project's construction; it is a different operator with the same faces and no cube jet at $u=0$. We make no statement about the Dixmier conjecture and no claim about partners that are not differential operators of finite order (a division-ring partner of $P^*$ is not excluded). $P^*$ fails test $16$, so it is excluded also by the tests; the demonstration that the tests are not the right instrument rests on Theorem 8 and on the contrast of the two arguments, not on $P^*$ alone.

*Review.* All of this is internal. The checks and this text were written by one Claude agent; the project files they rely on were written by OpenAI Codex agents; no second agent has yet rebuilt this paper from the files alone, and no outside specialist has reviewed it.

*Prior work.* The fractional-power residue criterion is the classical formal inverse of Gelfand–Dickey and Adler's trace calculus; twisted traces on the Weyl algebra are in [3], [4]. We have not found in the literature the specific point that finite lists of such tests can be passed by design with a coefficient-by-coefficient triangular repair (Lemma 3) while a reflection-invariance and a light-point obstruction persist; word it as "we have not found it", not as new.

*AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

1. M. Adler, *On a trace functional for formal pseudo-differential operators and the symplectic structure of the Korteweg–de Vries type equations*, Invent. Math. 50 (1979), 219–248.
2. I. M. Gelfand, L. A. Dickey, *Fractional powers of operators and Hamiltonian systems*, Funct. Anal. Appl. 10 (1976), 259–273.
3. B. Feigin, G. Felder, B. Shoikhet, *Hochschild cohomology of the Weyl algebra and traces in deformation quantization*, Duke Math. J. 127 (2005), 487–517, arXiv:[math/0311303](https://arxiv.org/abs/math/0311303).
4. G. Pinczon, R. Ushirobira, *Supertrace and superquadratic Lie structure on the Weyl algebra, and applications to formal inverse Weyl transform*, arXiv:[math/0507092](https://arxiv.org/abs/math/0507092).
5. J. A. Guccione, J. J. Guccione, C. Valqui, *On the shape of possible counterexamples to the Jacobian Conjecture*, arXiv:[1401.1784](https://arxiv.org/abs/1401.1784) (v3, 2016).
