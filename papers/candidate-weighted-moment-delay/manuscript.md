# Hiding mixed polynomial moments with coefficient degree N+2

Working manuscript for specialist review · 5 December 2026

**Abstract.** For each positive integer $N$ we construct, by algebraic existence, an independent pair of three-shift marked Laurent polynomials for which every mixed moment of positive total order at most $N$ vanishes and a later moment survives. The maximum degree of their polynomial coefficients is at most $N+2$. Their function field has no nonconstant rational function of the base coordinate alone. Within this family degree $N+2$ is necessary for $1\le N\le8$. For arbitrary $N$ an effective lower bound follows from the polynomial moment Bautin index. The unrestricted minimum remains open.

## The degree being minimized

Write $K=b(1-b)$ and define $\tau(H)=\int_0^1[x^{-1}]H(b,x)\,db$. A marked three-shift input has the form $A(b)x+C(b)+B(b)/x$ with $K\mid A$. Degree means the largest degree in $b$ of any displayed coefficient. We require $\tau(P^iQ^j)=0$ for all $1\le i+j\le N$, with a nonzero moment later. Earlier two-sheet constructions gave $D\le4N+4$ with a rational-marker exclusion. The present construction changes the pair and its scalar moment problem.

**Theorem.** Choose $0\ne T=KW$ with $W\in\mathbb C[b]$, put $z=Kx$, and take
$$E=T+T/z,\qquad F=T+z,\qquad P=E+F,\qquad Q=2E+F.$$
Both displayed generators have all three shifts. The maximum coefficient degree is $m=\deg T$, since their coefficients are constant multiples of $K,T,W$. The first nonzero mixed order is exactly the first nonzero index of
$$\mu_j=\int_0^1 T(b)^j/K(b)\,db,\qquad j\ge1.$$
Every nonzero profile has such an index. For every $N$ a profile over the algebraic numbers with $m\le N+2$ hides through order $N$.

**Proof of the reduction.** Products of order $k$ in $E,F$ are sums of terms $T^j z^h$, $0\le j\le k$. A term with $j=0$ cannot have a negative shift. Extraction at $x^{-1}$ therefore gives a linear combination of $\mu_1,\ldots,\mu_k$ after integration. Conversely $[z^{-1}]EF^{k-1}=T^k$, so $\tau(EF^{k-1})=\mu_k$. The invertible linear change to $P,Q$ preserves vanishing in each total order. For $\deg W\le N$ the first $N$ moments are homogeneous forms of positive degree in $N+1$ coefficients. Over the algebraic closure of the rationals they have a common nonzero zero by the height theorem. This is existence over a specified field. No particular profile is selected by counting equations.

## Why a later measurement must survive

For a regular value $t$ near infinity expand
$$H(t)=\int_0^1\frac{T(b)}{K(b)(T(b)-t)}\,db=-\sum_{j\ge1}\mu_j t^{-j}.$$
We prove that analytic continuation to a sector near zero has a nonzero logarithmic term. The integrand is proper in $b$ and regular at 0 and 1 for generic $t$. At each simple root $u$ of $T(u)=t$ its residue is $c_u=t/[u(1-u)T'(u)]$. Consequently $H$ is the sum of $c_u(\log(1-u)-\log(-u))$, using the branches obtained by integrating along the interval near infinity. Continue the algebraic roots and logarithms along a path avoiding zero and the finite critical values. Branch choices change logarithms by constants and leave the leading logarithmic coefficient below unchanged.

If $T$ has zero order $a$ at 0, its $a$ nearby roots scale as $t^{1/a}$. Their residues tend to $1/a$ each. Together they contribute $-(1/a)\log t+O(1)$. At 1, with zero order $c$, the $c$ nearby residues tend to $-1/c$ each and the contribution is $-(1/c)\log t+O(1)$. At any other zero of multiplicity $d$, the residues are $O(t^{1/d})$ and both logarithms stay bounded on a fixed sector. These are all roots. The two endpoint contributions have the same sign and cannot cancel. Thus the germ at infinity is nonzero. This argument handles complex coefficients and repeated roots. For real $T$, already $\mu_2>0$.

## Why the construction has two genuine sheets

For a generic pencil $\lambda E+\nu F$ its level $h$ gives a quadratic equation in $z$ with discriminant
$$[h-(\lambda+\nu)T]^2-4\lambda\nu T.$$
For generic parameters this has two distinct finite roots as a polynomial in $T$, avoiding the critical values of $T(b)$. Thus there are $2m$ simple branch points in $b$, no ramification at infinity and genus $m-1$.

There is also no rational marker, meaning $\mathbb C(E,F)\cap\mathbb C(b)=\mathbb C$. Indeed $(E-T)(F-T)=T$ and $z=F-T$, so $E,F$ are independent by transcendence degree. The other root of this quadratic in $T$ is $T'=E+F+1-T=T+z+1+T/z$. Substitution $T\mapsto T',\ z\mapsto F-T'$ defines a nontrivial involution of $\mathbb C(T,z)$ fixing $E,F$, as interchanging the two roots twice fixes $T,z$. Every element of $\mathbb C(T,z)$ lying in $\mathbb C(b)$ lies in $\mathbb C(T)$: it is algebraic over $\mathbb C(T)$ and this base is relatively algebraically closed in its purely transcendental extension. If a nonconstant $f(T)$ were fixed, $f(T')=f(T)$ would make $T'$ algebraic over $\mathbb C(T)$, although it varies nontrivially with $z$.

Nor can two independent affine directions be separated using the same scale, in the sense $V(b)L(zg(b))$ with a fixed Laurent polynomial for each direction. A direction $\lambda E+\nu F+d$ with $\lambda\nu\ne0$ has outer coefficient product $\lambda\nu T$. A nonzero middle coefficient would require this product proportional to $((\lambda+\nu)T+d)^2$, impossible as an identity in $T$. The sole remaining mixed direction has $\lambda+\nu=d=0$ and requires $g^2$ proportional to $1/T$. The pure directions $E+c,F+d$ respectively require $g$ proportional to $(T+c)/T$ and $1/(T+d)$. No two of these three choices agree up to a constant: their squared orders at $b=\infty$ are respectively $m,0,2m$ in the order mixed, pure $E$, pure $F$. These arguments allow complex affine shifts.

## How much degree is necessary?

In this family the minimum degree is exactly $N+2$ for $N=1,\ldots,8$. For example, in the centered coordinate $X=2b-1$ use $W=X$ for one hidden order. For two orders take $W=X+c(X^2-1/3)$ with $c^2=-63/20$. Its mean vanishes. The mean of $(1-X^2)W^2$ is $2/15+(8/189)c^2=0$. Both give profiles $T=KW$ of the claimed degrees.

Here is the finite certificate for the lower bounds. At cap $m$ impose $\mu_1=0$. After centering and ignoring nonzero constant factors, a basis for $W$ is $X^j-\langle X^j\rangle$, $1\le j\le m-2$, where brackets denote normalized integration over $[-1,1]$. The remaining forms are
$$\langle(1-X^2)^{k-1}W^k\rangle,\quad 2\le k\le m-1.$$
At $m=2$ the first equation alone forces zero. For caps three through eight, the graded quotient by these forms vanishes in the degrees listed below modulo 101. All integration denominators are units there. The degree-piece Macaulay matrix consequently has full row span also over the rationals, excluding every nonzero complex common zero.

| Profile cap $m$ | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| First zero graded piece | 2 | 4 | 7 | 11 | 16 | 22 |

The [replay](checks/weighted_moment_control.py) multiplies a surviving graded basis by each variable, imposes commutation of all one-step multiplications and inserts the new moment equation at its degree. These relations generate the graded quotient by induction, implementing degree-wise elimination without building the full dense Macaulay matrix. At cap eight the same degree-22 exclusion passes modulo 71.

At cap nine, normalize a hypothetical algebraic solution at a place above 71 so its coefficients are integral and at least one is a unit. Such a solution exists if the rational projective equations have a complex point. The eighth integrand has degree at most 70. In 71 times its normalized mean only its degree-70 coefficient survives modulo 71. That coefficient is a nonzero sign times the eighth power of the leading degree-seven coefficient of $W$. Hence the reduced profile drops to cap eight. The first seven forms have unit denominators and still vanish there, contrary to the cap-eight certificate modulo 71. Centering constants have unit denominators as well. Thus cap nine cannot hide eight orders. Applying each cap exclusion together with the projective construction proves the claimed minima. A finite certificate concerns this specific family.

**All-order comparison.** Batenkov and Binyamini, Theorem 1, equation (5), bound the number of initial tests needed for moments $\int P^j q$ by $2+\deg q+3(\deg P-1)^2$. Here $P=T$, $q=W$ and the zeroth such test equals $\mu_1$. Since eventual detection is proved above, hiding through $N$ requires $N<m+3(m-1)^2$. This leaves a square-root lower bound versus a linear upper bound in this family beyond the certified range. The previous three-shift cutoff gives a weaker cube-root-order necessary degree across the full class, by using $r\le2D$ in its cubic bound. The all-order minimum for the new profiles and the unrestricted minimum are separate open problems. A concrete next decision is whether any cap-ten profile kills the first nine weighted moments.

[Original Bautin-index theorem](https://arxiv.org/abs/1504.02208) · Cached primary paper, p. 2 · Comparison with the unweighted scalar problem. Independent review and historical priority remain open.

## Status and scope

The construction of the displayed pair for every $N$ is an algebraic existence argument (hand proof). The statement that degree $N+2$ is necessary for $1\le N\le8$ holds inside the displayed family only; it rests on exact finite certificates (graded-quotient eliminations computed modulo $71$ and $101$ and the cap-nine reduction argument), so it is computer-assisted and specific to the family. For arbitrary $N$ only the effective lower bound from the polynomial moment Bautin index is proved; the unrestricted minimum is open. Earlier bounds recorded in the project's files (about $4N+4$ from two-sheet constructions, and a weaker necessary degree from the three-shift cutoff) are sufficient or necessary conditions, not sharp ones; only the weighted family here is shown sharp, and only for $N\le8$. Nothing is Lean-checked. Batenkov and Binyamini's Bautin-index theorem is the imported result; we have made no systematic search for earlier constructions of this kind, so historical priority is open. The review so far is internal: AI research agents only; no outside specialist has reviewed this paper. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.
