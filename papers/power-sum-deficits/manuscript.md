---
title: "Deficits of consecutive power-sum fibres"
author: "Daniil Kiselev"
date: "6 December 2026"
---

**Abstract.** Fix $n,m\ge1$ and an algebraically closed field $K$ of characteristic $0$. The map $\pi$ sending an unordered $n$-tuple to its power sums $p_m,\dots,p_{m+n-1}$ is finite and flat of degree $N=\binom{m+n-1}{n}$. A point of a fibre with exactly $k$ zero entries has local multiplicity $L_k=\binom{m+k-1}{k}$. Hence the number $b_0(y)$ of points of the fibre over $y$ with no zero entry (the preimages in the symmetric torus) satisfies $N-b_0(y)=\sum_{k\ge1}b_k(y)L_k$, where $b_k$ counts points with $k$ zeros. We prove: two distinct points of one fibre with $k$ and $l$ zeros satisfy $k+l\le n-1$; among fibres all of whose points have at most $s$ zeros, the greatest common divisor of the attained deficits $N-b_0$ is exactly $\gcd(L_1,\dots,L_s)=m/\gcd(m,\operatorname{lcm}(1,\dots,s))$; the residues of the deficit modulo $G_h$, $h=\lfloor(n-1)/2\rfloor$, are exactly $\{0\}\cup\{L_k \bmod G_h: h<k\le n\}$ (for $n=6$, $m=12$ the deficits are exactly $0,3,4$ modulo $6$ although the overall gcd is $1$); and for $m=2$ the deficit set is $\{0,2,3,\dots,n+1\}$, every partition of $n+1$ occurring as the list of local multiplicities. The multiplicity formula rests on the regular-sequence property of consecutive power sums of Conca, Krattenthaler and Watanabe.

# 1. The problem

Let $K$ be algebraically closed of characteristic $0$ and $n,m\ge1$. Write $\mathrm{Sym}^n=K^n/S_n$, with coordinates the elementary symmetric functions $e_1,\dots,e_n$, and
$$\pi_{n,m}:\mathrm{Sym}^n\to K^n,\qquad \{x_1,\dots,x_n\}\mapsto(p_m,p_{m+1},\dots,p_{m+n-1}),\quad p_j=\sum x_i^j .$$
The fibre over $y$ is a finite set of multisets (we call them *points*). A point has *depth* $k$ if exactly $k$ of its entries are $0$. Let $b_k(y)$ be the number of points of depth $k$ in the fibre over $y$. The points of depth $0$ are the preimages of $y$ in the symmetric torus $(K^\times)^n/S_n$; this is the number one wants to know when the power-sum map is restricted to the torus. Its *deficit* from the generic count is
$$D(y)=N-b_0(y),\qquad N=\binom{m+n-1}{n}.$$
This note determines which numbers $D(y)$ can occur, in arithmetic terms. For the case $m=1$ every fibre is a single point (Newton's identities), $N=1$ and $D\in\{0,1\}$; the interesting cases are $m\ge2$.

# 2. Multiplicities

Put $L_k=\binom{m+k-1}{k}$. The degree of a (weighted-homogeneous) finite map is the product of the weights of the target over those of the source: the $e_i$ have weights $1,\dots,n$, the $p_{m+j-1}$ have weights $m+j-1$, so the degree is $\prod_{j=1}^n\frac{m+j-1}{j}=N$.

**Theorem 1.** *(a) $\pi_{n,m}$ is finite and flat of degree $N$: $K[e_1,\dots,e_n]$ is a free $K[y_1,\dots,y_n]$-module of rank $N$, so every fibre has length $N$. (b) At a point $P$ of depth $k$ the local ring of the fibre is $K[u_1,\dots,u_k]/(S_m,\dots,S_{m+k-1})$, where $S_j=p_j$ expressed in the elementary functions $u_i$ of the $k$ small roots; its length is $L_k$ (and it is $K$ if $k=0$). In particular a point with no zero entry is a reduced point, even if nonzero entries repeat.*

*Proof.* (a) Common zeros of $p_m,\dots,p_{m+n-1}$: if $x\ne0$ has distinct nonzero values $z_1,\dots,z_q$ with multiplicities $c_i\ge1$, then $\sum_ic_iz_i^j=0$ for $j=m,\dots,m+q-1$ ($q\le n$) is a Vandermonde system in $(c_iz_i^m)$ and forces $c_iz_i^m=0$, impossible in characteristic $0$. So the origin is the only common zero, the $p_j$ form a homogeneous system of parameters of the polynomial ring $K[e]$, hence a regular sequence (the ring is Cohen–Macaulay), and $K[e]$ is free over $K[p_m,\dots,p_{m+n-1}]$. This is Conca–Krattenthaler–Watanabe [2, Proposition 2.9]; the rank is read off from the Hilbert series $\prod(1-t^{m+j-1})/\prod(1-t^j)$ at $t=1$ ([2], proof of Lemma 2.8).

(b) Write $P=a_0b_0$ with $a_0=t^k$ and $b_0$ monic of degree $r=n-k$, $b_0(0)\ne0$. Multiplication of monic polynomials $(a,b)\mapsto ab$ has differential $(\delta a,\delta b)\mapsto\delta a\,b_0+a_0\,\delta b$ ($\deg\delta a<k$, $\deg\delta b<r$); it is injective because $a_0\mid\delta a\,b_0$ and $\gcd(a_0,b_0)=1$ give $a_0\mid\delta a$, so $\delta a=0=\delta b$; the dimensions agree. So the coefficients $u=(u_1,\dots,u_k)$ of $a$ and $v$ of $b$ are formal coordinates at $P$. Power sums add: $p_j=S_j(u)+p_j(b)$, and $p_j(P)=p_j(b_0)$ because zeros do not contribute. The fibre equations are $S_j(u)+p_j(b)-p_j(b_0)=0$, $j=m,\dots,m+n-1$.

*High equations.* Take the $r$ equations $j=m+k,\dots,m+n-1=:d,\dots,d+r-1$ with $d=m+k$. For distinct roots $z_i$ of $b$, $\partial(p_j)/\partial z_i=jz_i^{j-1}$, so the Jacobian determinant is $\prod_{j=d}^{d+r-1}j\cdot(\prod z_i)^{d-1}\cdot\mathrm{Vandermonde}$, while the Jacobian of $e(z)$ is the Vandermonde (up to sign). Hence in the coefficients of $b$ the determinant is $\pm\prod_j j\cdot e_r(b)^{d-1}$, a polynomial identity valid also for repeated roots, and non-zero at $b_0$. So these equations can be solved formally: $b-b_0=\Psi(S_{m+k}(u),\dots,S_{m+n-1}(u))$ with $\Psi$ a formal series, $\Psi(0)=0$.

*Low equations.* Substituting, the remaining $k$ equations read $S_j(u)+h_j=0$, $j=m,\dots,m+k-1$, where $h_j$ lies in the ideal generated by $S_{m+k},\dots,S_{m+n-1}$ in $K[[u]]$. Let $J=(S_m,\dots,S_{m+k-1})$ and $\mathfrak m=(u)$. Newton's recurrence $S_j=\sum_{i=1}^k(-1)^{i-1}e_iS_{j-i}$ ($j>k$) shows by induction that $S_j\in\mathfrak mJ$ for all $j\ge m+k$ (each term has a factor $e_i\in\mathfrak m$ and a lower power sum, which is in $J$ or in $\mathfrak mJ$). Hence $h_j\in\mathfrak mJ$. The ideal $I'=(S_j+h_j)_j$ satisfies $I'\subseteq J$ and $J=I'+\mathfrak mJ$, so $I'=J$ by Nakayama. The local fibre ring is therefore $K[[u]]/J$. By the Vandermonde argument of (a) (applied to $k$ variables) $S_m,\dots,S_{m+k-1}$ have only the origin as common zero, so they are a homogeneous regular sequence in $K[u_1,\dots,u_k]$ (weights $1,\dots,k$), $J$ contains a power of $\mathfrak m$, and $K[[u]]/J=K[u]/J$ has Hilbert series $\prod_{i=1}^k\frac{1-t^{m+i-1}}{1-t^i}$, of value $\prod_{i=1}^k\frac{m+i-1}{i}=L_k$ at $t=1$. $\square$

Part (a) is the cited theorem. Part (b) refines it to every stratum; the homogeneous case $k=n$ is again [2]. See §7 for priority. Part (b) was confirmed by exact Gröbner-basis computation (§6).

**Theorem 2 (deficit identity).** $D(y)=\sum_{k=1}^{n}b_k(y)L_k$.

*Proof.* The fibre has length $N=\sum_{k\ge0}b_kL_k$ by Theorem 1(a), and $L_0=1$. $\square$

# 3. Two distinct points of one fibre

**Proposition 3.** *If two distinct points of the same fibre have depths $k$ and $l$, then $k+l\le n-1$. More precisely, if the first has $t$ distinct nonzero entries, then $l\le t-1$.*

*Proof.* Let $x_1,\dots,x_q$ be the distinct nonzero values occurring in either point whose multiplicities $c_i,c_i'$ differ, $\delta_i=c_i-c_i'\ne0$. Equal moments give $\sum_i\delta_ix_i^j=0$ for $j=m,\dots,m+n-1$ (zeros do not contribute since $m\ge1$). If $q\le n$, the first $q$ equations form an invertible Vandermonde system in $(\delta_ix_i^m)$, so all $\delta_i=0$, a contradiction (equal nonzero parts and equal length $n$ would give the same multiset). So $q\ge n+1$. But $q\le(n-k)+(n-l)$, so $k+l\le n-1$. For the refinement, $n+1\le q\le t+(n-l)$. $\square$

*Example of equality.* $n=5$, $m=2$: for $F=(x^2-1)^3$ in §5, the fibre has two points of depth $2$, $2+2=n-1$.

**Proposition 4 (capacity).** *For $1\le a\le n-1$, $\sum_{k\ge a}b_k(y)L_{k-a}\le L_{n-a}$.* Deleting $a$ zeros from every point of depth $\ge a$ is injective into the fibre of $\pi_{n-a,m}$ over the first $n-a$ coordinates of $y$ (re-add the zeros), and a point of depth $k$ lands on a point of depth $k-a$ of local length $L_{k-a}$ by Theorem 1, in a fibre of total length $L_{n-a}$. (Hand proof; used only as a constraint, §5.)

# 4. The greatest common divisor of attained deficits

**Theorem 5.** *Let $1\le s\le n$ and let $\mathcal D_s$ be the set of deficits $D(y)$ over all $y$ whose fibre has only points of depth $\le s$. Then $L_1,\dots,L_s\in\mathcal D_s$, every element of $\mathcal D_s$ is a non-negative integer combination of $L_1,\dots,L_s$, and*
$$\gcd\,(\mathcal D_s\setminus\{0\})=G_s:=\gcd(L_1,\dots,L_s)=\frac{m}{\gcd\big(m,\operatorname{lcm}(1,\dots,s)\big)}.$$
*In particular $b_0(y)\equiv N\pmod{G_s}$ for such $y$, and no larger modulus works for the class. The smallest positive deficit that occurs for $n\ge2$ is $L_1=m$.*

*Proof.* *Combination:* Theorem 2. *Every $L_k$ ($1\le k\le s\le n$) occurs alone.* Take $r=n-k$ and the multiset consisting of $k$ zeros and $r$ ones, with target $y=(r,\dots,r)$. If $r\ge1$ (i.e. $k\le n-1$), any other point $Q$ of the fibre with a zero has at most $n-1$ distinct nonzero values, and together with the value $1$ of the first point at most $n$; the argument of Proposition 3 gives $Q=P$. So the fibre contains exactly one point of positive depth and $D=L_k$. If $k=n$, $y=0$, the fibre is the origin (Theorem 1(a)) and $D=N=L_n$. This proves the divisibility statement and that $\gcd=G_s$ once $G_s$ is computed.

*Arithmetic.* Vandermonde's identity gives $L_k=\sum_{j=1}^k\binom{k-1}{j-1}\binom mj$, a unitriangular integral transformation of $\big(\binom m1,\dots,\binom ms\big)$, so $G_s=\gcd\big(\binom mj\big)_{1\le j\le s}$ (with $\binom mj=0$ for $j>m$; the term $j=1$ is $m$, so only primes $p\mid m$ can divide $G_s$). Fix $p\mid m$, $a=v_p(m)$, $b=\min(a,\lfloor\log_ps\rfloor)$. From $j\binom mj=m\binom{m-1}{j-1}$, $v_p\binom mj\ge a-v_p(j)\ge a-b$ for $j\le s$. For $j=p^b\le s$ (and $p^b\le p^a\le m$): $\binom{m-1}{j-1}=\prod_{i=1}^{j-1}\frac{m-i}{i}$ and $v_p(m-i)=v_p(i)$ for $1\le i<p^b\le p^a$, so $\binom{m-1}{j-1}$ is a $p$-adic unit and $v_p\binom m{p^b}=a-b$. Hence $v_p(G_s)=a-b=v_p\big(m/\gcd(m,\operatorname{lcm}(1..s))\big)$. $\square$

*Check.* $m=2$: $G_1=2$, $G_s=1$ for $s\ge2$. $m=12$: $G_1=12$, $G_2=6$, $G_3=2$, $G_s=1$ for $s\ge4$; the formula was also checked exactly for $m\le400$, $s\le120$.

# 5. Residues and the case $n=6$, $m=12$

**Theorem 6.** *Let $n\ge3$, $h=\lfloor(n-1)/2\rfloor$. The set of residues modulo $G_h$ of the deficits $D(y)$ over all $y$ is*
$$\{0\}\cup\{L_k \bmod G_h:\ h<k\le n\},$$
*and over all non-zero targets $y\neq0$ it is $\{0\}\cup\{L_k \bmod G_h: h<k\le n-1\}$.*

*Proof.* By Proposition 3, at most one point of a fibre has depth $>h$, since $2(h+1)\ge n>n-1$. All points of depth $\le h$ contribute multiples of $G_h$ to $D=\sum b_kL_k$. So $D\equiv0$ or $D\equiv L_k$ with $h<k\le n$. Every such residue occurs, by the witnesses of Theorem 5 (target $(n-k,\dots,n-k)$, depth $k$; $r=0$ is the zero target, excluded for $y\ne0$; $D=0$ occurs for $k=0$). $\square$

**Example ($n=6$, $m=12$).** $N=12376$, $(L_0,\dots,L_6)=(1,12,78,364,1365,4368,12376)$, $\gcd(L_1,\dots,L_6)=1$, so $b_0$ is unconstrained modulo any integer $>1$ by Theorem 5 with $s=6$. But $h=2$, $G_2=\gcd(12,78)=6$, and $L_3,L_4,L_5,L_6\equiv4,3,0,4\pmod6$. By Theorem 6 the deficits are **exactly $0,3,4$ modulo $6$** (also for non-zero targets), and the retained counts $b_0=N-D$ are exactly $4,1,0$ modulo $6$. The three residues $4,3,0$ are realised by the constant targets $(3,\dots,3)$, $(2,\dots,2)$, $(1,\dots,1)$ ($k=3,4,5$, $D=364,1365,4368$).

*What is not determined.* Which sums $\sum b_kL_k$ actually occur for $m\ge3$, i.e. the complete list of simultaneous depth profiles $(b_1,\dots,b_n)$, is open here. Theorem 2, Proposition 3 and Proposition 4 are necessary conditions only. For $m=2$ the answer is complete (next section).

# 6. The case $m=2$ and exact checks

**Theorem 7.** *Let $m=2$, so $N=n+1$ and $L_k=k+1$. Every partition of $n+1$ occurs as the list of local multiplicities of a fibre (with repetition); the point of multiplicity $d$ has depth $d-1$. Consequently $\mathcal D=\{0,2,3,\dots,n+1\}$, and $b_0$ ranges over $n+1-\mathcal D$.*

*Proof.* Fix $(p_2,\dots,p_{N})$ and treat $x=p_1$ as unknown. Define $E_j(x)=[t^j]\exp\big(xt+\sum_{i=2}^{N}(-1)^{i-1}p_it^i/i\big)$; by Newton's identities $E_j$ is the $j$-th elementary symmetric function of any collection with first $N$ power sums $(x,p_2,\dots,p_N)$, and $E_j'=E_{j-1}$. The fibre of $\pi_{n,2}$ over $(p_2,\dots,p_{n+1})$ is $\{x: E_{n+1}(x)=0\}$ (the multiset has $e_j=E_j(x)$, $j\le n$), and scheme-theoretically $K[e]/(p_2-\cdot,\dots,p_{n+1}-\cdot)\cong K[x]/(F)$ with $F=N!E_N$ monic of degree $N$: Newton's identities are triangular, so $e_2,\dots,e_n$ are polynomials in $e_1=x$ and the last equation is $E_N(x)=0$. At a root of multiplicity $d$ we have $E_N=\dots=E_{N-d+1}=0\ne E_{N-d}$ (derivatives), so $e_n=\dots=e_{n-d+2}=0\ne e_{n-d+1}$: the point has depth $d-1$ and local length $d=L_{d-1}$, in agreement with Theorem 1(b). Conversely the coefficient of $x^{N-j}$ in $F$ is $N!E_j(0)/(N-j)!$ and $E_j(0)=(-1)^{j-1}p_j/j+(\text{polynomial in }p_2,\dots,p_{j-1})$ for $j\ge2$; this is a triangular bijection between $(p_2,\dots,p_N)$ and the coefficients $c_2,\dots,c_N$ of a monic polynomial with $c_1=0$. For a partition $(d_i)$ of $N$ choose distinct $a_i$ with $\sum d_ia_i=0$ and $F=\prod(x-a_i)^{d_i}$. The deficit is $\sum_{d_i\ge2}d_i$, which takes every value in $\{0,2,\dots,n+1\}$ and not $1$. $\square$

*Example.* $n=5$, $F=(x^2-1)^3$ gives target $(p_2,\dots,p_6)=(\tfrac15,0,-\tfrac1{75},0,\tfrac2{375})$ with two points of depth $2$ and no retained point: $D=6=N$ for a non-zero target.

**Exact checks** (all over $\mathbb Q$, scripts in `checks/`, each ending `PASS`).

1. `fibre_exact.py`: for twelve pairs $(n,m)$ up to $(5,2)$ and $(4,3)$, and every target $y$ equal to the moment vector of an integer multiset with entries in a small box, a Gröbner basis (grevlex, saturation by $e_r$ in each depth stratum) computes $\dim_{\mathbb Q}\mathbb Q[e]/I$ ($=N$ in all cases) and the number $c_k$ of points of each depth; the identity $N=\sum_kc_kL_k$ holds in every case, which tests Theorem 1(b) and Theorem 2 including repeated non-zero roots. Attained deficits: for example $n=3,m=3$: $\{0,3,6,10\}$; $n=4,m=2$: $\{0,2,3,4,5\}$; $n=2,m=6$: $\{0,6,21\}=\{0,m,L_2\}$.
2. `arithmetic_and_profiles.py`: Vandermonde form of $L_k$; $\gcd(L_1,\dots,L_s)=m/\gcd(m,\operatorname{lcm}(1..s))$ for $m\le400$, $s\le120$; the $n=6$, $m=12$ numbers; Theorem 6 against an exhaustive search over all families of points with pairwise $k_i+k_j\le n-1$ for $3\le n\le9$, $m\le30$; the $m=2$ construction for all partitions of $N\le9$ (target reconstructed from $F$, fibre read off, moments recomputed); Proposition 3 on the 598 pairs of distinct points occurring in the exact $m=2$ fibres (an integer-box search for further collisions found none, since fibre points are usually irrational).

# 7. Status and scope, prior work

**Status.** All statements are over an algebraically closed field of characteristic $0$ and for the symmetric quotient (unordered tuples), with consecutive exponents $m,\dots,m+n-1$ and $m\ge1$. Theorems 1 to 7 and Propositions 3, 4 are hand proofs. They were confirmed by exact computation in finitely many cases (§6): the computations support, but do not prove, the general statements. Theorem 1(a) is the cited theorem of [2]; in (b) the argument is ours. The review so far is internal (AI research agents: an earlier internal referee checked the multiplicity formula, and a second agent rebuilt the proofs and wrote independent checks); no outside specialist has reviewed it. The statements of Theorems 5 to 7 were first recorded in the project's internal notes; here the proofs are rebuilt and checked afresh.

**Prior work.** Conca, Krattenthaler and Watanabe [2] prove that any $n$ consecutive power sums in $n$ variables form a regular sequence (Proposition 2.9), via two proofs (Newton's relations, and the Vandermonde determinant as above), and use the Hilbert series to show that $n!$ divides the product of the degrees (Lemma 2.8); this gives Theorem 1(a) and the length $L_n$ at the origin. Melánová, Sturmfels and Winter [3] study fibres and images of power-sum maps, deviations from the Bézout bound and generic recovery; Dvornicich and Zannier [1] (known to us only through secondary descriptions) show in characteristic $0$ that suitable coprime power sums generate the symmetric field, a statement about generic recovery, which is a different question from ours. We have not found the multiplicity $L_k=\binom{m+k-1}{k}$ at a point of depth $k$ (all strata, repeated non-zero roots), the deficit identity, the sharp gcd $G_s$, the residue theorem or the $m=2$ classification in the literature; the search was limited (the project library, [2], [3] and a few web searches), so this is "not found", not a priority claim.

*AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author, who is responsible for the content.

# References

1. R. Dvornicich and U. Zannier, Newton functions generating symmetric fields and irreducibility of Schur polynomials, *Adv. Math.* (2009), doi:10.1016/j.aim.2009.06.021 (bibliographic record seen; text not opened; its theorem is quoted here only through a secondary description).
2. A. Conca, C. Krattenthaler and J. Watanabe, Regular sequences of symmetric polynomials, *Rend. Sem. Mat. Univ. Padova* 121 (2009), 179–199, arXiv:0801.2662.
3. H. Melánová, B. Sturmfels and R. Winter, Recovery from power sums, arXiv:2106.13981.
