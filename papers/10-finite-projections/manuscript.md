# Finite projections of commutators in the first Weyl algebra

**Daniil Kiselev · Manuscript for review · 6 December 2026 (revised)**

**Abstract.** Let $A$ be the polynomial Weyl algebra in one variable over a field of characteristic zero. We compute the image of $Q\mapsto[Q,P]$ after projection to finitely many weights for two classes of positions $P$. For multiplication by a polynomial $f$, the result depends only on the gcd of the positive exponents of $f$. For $P=f(x)+g(D)$ of coprime degrees at least two, every finite projection of every element of $A$ occurs. Nevertheless $1$ is outside the unprojected image. For these mixed positions, solutions on expanding central windows must have unbounded order and width.

## 1. A commutator with a disappearing error

Use $[U,V]=UV-VU$ and $Dx-xD=1$. For $P=x^2+D^3$ and $Q=-3D^2/2-xD^3-2x^3/3$, normal ordering gives $[Q,P]=1+3D^5$ (this identity is checked in Lean 4, Section 8, in every ring with $Dx-xD=1$). The term $D^5$ lowers monomial degree by five. An observer testing only shifts from $-2$ to $2$ sees precisely the identity. Is there a finite collection of shifts large enough to detect the impossibility of an exact unit commutator for this $P$?

Let $A_w$ be the span of $x^aD^b$ with $a-b=w$. For finite $W\subset\mathbb Z$ let $\pi_W$ retain these components and set $I_W(P)=\pi_W([A,P])$. This grading refines the usual polynomial differential-operator presentation of the Weyl algebra [1] (Dixmier, pp. 209–210: generators with $[p,q]=1$, the monomials $p^iq^j$ form a basis, and the algebra is the algebra of differential operators with polynomial coefficients).

**Theorem 1.** For nonconstant $f\in K[x]$, let $s$ be the gcd of its positive exponents. Then $I_W(f)=I_W(x^s)$ for every finite $W$. For $s=1$ this is the entire space $\pi_W A$.

**Theorem 2.** Let $\deg f=n\ge2$, $\deg g=m\ge2$ and $\gcd(m,n)=1$. For $P=f(x)+g(D)$, one has $I_W(P)=\pi_W A$ for every finite $W$, but $1\notin[A,P]$.

The quantifiers allow a different finite operator for each window. The target rows retain all polynomial coefficients on those rows.

## 2. Functionals on shifts

The weight $i$ part acts on $x^z$ with output coefficient $q_i(z)$ at $x^{z+i}$. For $i\ge0$ every polynomial is allowed. For $i=-l<0$ the allowed coefficients are the multiples of $(z)_l=z(z-1)\cdots(z-l+1)$. These assertions follow by expanding in falling factorials. Evaluation on all sufficiently large integers identifies polynomial coefficients in characteristic zero.

Extend each linear functional on the allowed rows to the ambient polynomial spaces. Encode the resulting functionals by $A_w(t)=\sum_{r\ge0}\lambda_w(z^r)t^r/r!$ and put
$$
A=\sum_{w\in W}X^{-w}A_w(t),\qquad y=e^t,\qquad Y=Xy.
$$
Here $A$ in a displayed dual calculation denotes the encoding, rather than the algebra. A functional vanishes on all allowed inputs exactly when its encoding lies in $XK[X,Y]$. Indeed its coefficient of $X^{-i}$ must vanish for $i\ge0$. For $i=-l<0$ it solves $(\partial_t)_l A_i=0$, whose solutions are spanned by $1,y,\ldots,y^{l-1}$. These yield precisely $X^ly^r=X^{l-r}Y^r$, $0\le r<l$. We apply this characterization also to the functional pulled back under the commutator.

## 3. Polynomial positions

For the monomial $x^j$, the action coefficient contributed by $q_i$ is $q_i(z+j)-q_i(z)$. Passing to the dual multiplies the encoding by $Y^j-X^j$. Thus the annihilator condition for $I_W(f)$ is
$$
(f(Y)-f(X))A\in XK[X,Y].
$$
After substituting $Y=Xy$, the multiplier is a polynomial in $X$ over $K[y]$. Division over $K(y)$, after clearing a power of $X$, recovers $A$ as a finite Laurent polynomial in $X$ with rational coefficients in $y$: the division was exact over $K((t))$, and $K(y)$ embeds there. The common reduced denominator of the coefficients divides the content of $f(Xy)-f(X)$, namely $y^s-1$. This follows by reducing modulo each denominator factor, or by Gauss's lemma. Regularity at $t=0$ removes the simple factor $y-1$.

Return to $X,Y$. We may write $A=N/D_s$ with $D_s=(Y^s-X^s)/(Y-X)$ and $N\in K[X,X^{-1},Y]$. Both $D_s$ and $f(Y)-f(X)$ have order zero at $X=0$ with $Y$ held fixed. The annihilator condition therefore forces $N\in XK[X,Y]$. Conversely this form implies the condition because $Y^s-X^s$ divides $f(Y)-f(X)$. Always retain the prescribed finite row support. The annihilator depends only on $s$. The full algebraic dual separates subspaces, proving the equality in Theorem 1. Finally $[x^iD^{j+1}/(j+1),x]=x^iD^j$, which proves surjectivity for $s=1$.

### A finite diagonal test

For comparison there is a finite decision procedure for the diagonal alone, valid for every fixed polynomial differential position. If $p_j(z)$ is its shift $j$ coefficient, define for each positive step present on either side
$$
G_j(z)=\gcd\big((z+1)\cdots(z+j)p_j(z),p_{-j}(z+j)\big).
$$
The diagonal is the sum of differences $u_j(z)-u_j(z-j)$, with $u_j$ ranging independently over $G_jK[z]$. Indeed the two contributions to the current are $q_{-j}(z+j)p_j(z)$ and $-p_{-j}(z+j)q_j(z)$. Negative input rows contain the prescribed falling-factorial factor, and Bézout's identity realizes every multiple of the gcd.

An annihilating functional encoded by $F(t)$ therefore satisfies $G_j(\partial_t)B_j=0$ for $B_j=(1-e^{-jt})F$. Pick any available $d$. Solve the finite linear conditions $B_d(0)=0$ and $(1-e^{-dt})B_j=(1-e^{-jt})B_d$ in the solution spaces of the constant-coefficient equations. After splitting the polynomials, bases are $t^k e^{\rho t}$ for each root $\rho$ with $k$ smaller than its multiplicity. The functions of distinct exponents and indicated polynomial degrees are linearly independent, so coefficient comparison suffices. The functional has value $B_d'(0)/d$ on one. A unit diagonal is attainable exactly when this value vanishes for every solution. A finite witness over a splitting field descends by ordinary linear algebra. If no positive step is present, the diagonal image is zero.

For $P=f(x)$, $(1-y^j)F$ is a polynomial in $y=e^{-t}$ spanned by $y,\ldots,y^j$ for each occurring exponent $j$. Hence the reduced denominator divides $1-y^s$, the function is bounded at infinity, vanishes at $y=0$, and is regular at $y=1$. Conversely these conditions suffice. Writing $F=B(y)/(1-y^s)$ gives $\deg B\le s$ and $B(0)=B(1)=0$, so the diagonal image has codimension $s-1$.

## 4. Mixed positions

In the encoding, differentiate with respect to $X$ holding $Y$ fixed and conversely. For $P=f(x)+g(D)$ the pulled-back functional is
$$
G=(f(Y)-f(X))A+g(\partial_Y)A-Xg(-\partial_X)(A/X).
$$
To verify the derivative terms, apply a monomial $D^b$ to a shift coefficient: its action on $x^z$ is $(z)_b$. The two terms in the commutator dual are obtained by differentiating $b$ times on the $Y$ side and by transposing $D^b$ on the $X$ side. Equivalently, on a row $X^{-w}F(y)$ they contribute at power $X^{-w-b}$ the coefficients $F^{(b)}(y)$ and $(y\partial_y+w+b)_bF(y)$, respectively. The annihilator condition is $G\in XK[X,Y]$.

At fixed $y$, compare powers of $X$ from highest downward. The highest shift of $P$ is $n$ and its action on a dual coefficient is multiplication by $c(y^n-1)$, with $c$ the leading coefficient of $f$. All lower shifts use coefficients already determined in descending order. Hence all the finitely many $A_w$ are rational in $y$, with possible finite poles only at $n$th roots of unity. Differentiation in the $D$ terms introduces no poles at zero. The point $y=1$ is regular from the formal-series definition.

At another $n$th root $\lambda$, suppose a coefficient has maximal pole order $M>0$. The order-$m$ term of $g$ differentiates it with principal coefficient proportional to $1-y^m$, nonzero at $\lambda$. It produces a pole of order $M+m$ in a unique radial degree for that input coefficient. All remaining terms differentiate at most $m-1$ times. This contradicts polynomiality of $G$. Thus every $A_w$ is polynomial in $y$ and $A\in K[X,X^{-1},Y]$.

If its least $X$-exponent at fixed $Y$ were $r\le0$, the order-$m$ adjoint term would give exponent $r-m$ with nonzero factor $(r-1)\cdots(r-m)$. All other terms have larger $X$-order. This contradicts $G\in XK[X,Y]$. Hence $A$ itself annihilates every allowed target. Separation by the dual proves the finite surjectivity in Theorem 2.

## 5. The global obstruction

Give $x,D$ weights $m,n$, respectively. The top commutative symbol of $P$ is $p=cx^n+b\xi^m$. If a positive-weight operator $Q$ had scalar commutator, its top symbol $q$ of weight $v$ would satisfy $\{q,p\}=0$: a nonzero first Poisson term would have positive weight $v+mn-m-n$. Contracting $dq\wedge dp=0$ with the weighted Euler field gives $mn\,p\,dq=vq\,dp$. Consequently $q^{mn}/p^v$ is constant. Since $p$ is squarefree, valuation at any prime factor forces $mn\mid v$ and $q$ is a scalar multiple of $p^{v/(mn)}$. Subtracting the corresponding power of $P$ decreases the weight without changing the commutator. Descent ends at a scalar, proving the global assertion.

Both width and differential order must escape on increasing symmetric windows. Bounded width would eventually include the entire bracket. If order were bounded by $r$, introduce formal unknowns $a_j(x)$ for $\sum_{j=0}^r a_jD^j$. Every finite subsystem of the coefficient equations for a unit bracket is solvable. A linear functional on the span of the finitely supported equation rows can therefore assign the prescribed right sides consistently. Extending it to the full space of finitely supported vectors gives a formal solution. Its coefficients are polynomial: descending in $j$, the coefficient of order $j+m-1$ determines $-mb\,a_j'$ from already polynomial terms. Characteristic zero gives a polynomial primitive. This would produce an excluded polynomial solution.

## 6. Two boundary cases

Theorem 1 permits genuinely gapped support. For example, the powers $6,10,15$ have gcd one although no pair is coprime. Every finite projection is surjective for $x^6+x^{10}+x^{15}$. For $s>1$ the unit is already excluded on the diagonal: the dual encoding $X^{s-1}/D_s$ has weight zero and evaluates to $1/s$ on the constant target.

For a mixed position, primitive shift support alone is insufficient. Let $\gamma(x)=-x,\gamma(D)=-D$. The Weyl supertrace [2] (Pinczon and Ushirobira, Proposition 1.9: evaluation at $0$ of the Moyal symbol is a supertrace, $\mathrm{Str}([F,G])=0$ for the superbracket $F\star G-(-1)^{fg}G\star F$) is, in normal coordinates, zero on $x^iD^j$ for $i\ne j$ and takes value $j!(-1/2)^j$ for $i=j$. It satisfies $\lambda(AB)=\lambda(B\gamma(A))$, as one checks on each generator by the recurrence $2\lambda(x^jD^j)=-j\lambda(x^{j-1}D^{j-1})$. (The recurrence follows from the stated property in one line: $\lambda(x\cdot x^{j-1}D^j)=\lambda(x^{j-1}D^j\cdot(-x))=-\lambda(x^jD^j)-j\lambda(x^{j-1}D^{j-1})$, using $D^jx=xD^j+jD^{j-1}$. The relation $\lambda(AB)=\lambda(B\gamma(A))$ is Proposition 1.9 of [2], since $\gamma$ acts on the Moyal-degree-$f$ component by $(-1)^f$, and $\mathrm{Str}(AB)\ne0$ forces the $\mathbb Z/2$-degrees (parities) of $A$ and $B$ to agree, in which case $(-1)^{fg}=(-1)^f$.) Thus, if $PC=C\gamma(P)$, then $L(A)=\lambda(AC)$ annihilates all $[Q,P]$. Indeed both $\lambda(QPC)$ and $\lambda(PQC)$ equal $\lambda(QC\gamma(P))$.

Take $U=x^2+c$ with $c\ne0$, $C=D+U$, and $P=C(D-U)=D^2-2x-U^2$. Then $\gamma(P)=(D-U)C$, as required. The three identities $P=(D+U)(D-U)$, $\gamma(P)=(D-U)(D+U)$ and $PC=C\gamma(P)$, as well as $[-D/2,P]=1+2x(x^2+c)$ (so the diagonal agrees with the unit while the weight-one row $2cx$ does not), are checked in Lean 4 (Section 8). Here $L(1)=c$, and $L$ sees only the rows of weights $-2,0,1$. These three rows cannot simultaneously agree with the unit. The diagonal alone does agree, using $Q=-D/2$. Thus the passage from one row to several can detect a genuine obstruction even when the position has primitive support.

## 7. Exact order for the position $x^2+x^3$

**Proposition.** For output weights $[-h,u]$ with $h,u$ nonnegative integers, the least differential order matching the unit is $2h+3$.

Write $Sg(z)=g(z+1)$, $a=1+S$, $b=1+S+S^2$, $\Delta=S-1$ and $L=h+1$. On input $x^n$ let $q_k(n)$ be the action coefficient of $Q$ at shift $i=k-L-2$. For output weight $w=k-L$, the bracket row is $\Delta(aq_k+bq_{k-1})$. The rows through weight zero therefore require $2s_k+3s_{k-1}=\mathbf1_{k=L}$ for the slopes in the following general solution ($0\le k\le L$):
$$
q_k=(-1)^k a^{L-k}b^k U+s_k z+c_k,\qquad
s_0=\cdots=s_{L-1}=0,\quad s_L=1/2 .
$$
Indeed $a$ is invertible on polynomials and preserves degree, since $a=2+\Delta$ and $\Delta$ lowers degree. Start with $U=a^{-L}q_0$ and solve successively. The arbitrary constants do not affect any row. Conversely every choice in the display solves the row equations.

An action at negative shift $i$ is a polynomial Weyl action precisely when $q_k(0),\ldots,q_k(-i-1)$ vanish. Choose constants to set $q_k(0)=0$. The remaining conditions are $\Delta q_k(n)=0$ for $0\le n\le L-k$. Put $v=\Delta U$, and define a linear functional on polynomials in $s$ of degree at most $2L$ by $\Lambda(s^n)=v(n)$. For $k<L$ the conditions say it annihilates
$$
(1+s)^{L-k}(1+s+s^2)^k s^n,\qquad 0\le n\le L-k.
$$
These span **all** multiples of $1+s$ of degree at most $2L$. The $k=0$ terms span the $L+1$ dimensional space divisible by $(1+s)^L$; the $n=0$ terms for $k=1,\ldots,L-1$ successively add a vector of each missing exact vanishing order at $-1$, reaching dimension $2L$. The remaining condition at $k=L,n=0$ is $(-1)^L\Lambda((1+s+s^2)^L)+1/2=0$. It forces $\Lambda$ to be evaluation at $-1$ times $C=(-1)^{L+1}/2$. In particular $v(n)=C(-1)^n$ for $0\le n\le2L$.

The $2L$-th forward difference of these values is $C(-2)^{2L}\ne0$, so $v$ has degree at least $2L$. The weight $i=-L-2$ coefficient $q_0=a^L U+c_0$ then has degree at least $2L+1$, giving the differential-order lower bound. Conversely interpolate $v$ on those $2L+1$ sites at degree $2L$, take any polynomial antidifference $U$, and choose the constants as above. Every negative-shift divisibility requirement through weight zero holds. For $k>L$ solve $a q_k=-bq_{k-1}+\mathrm{constant}$ successively up to output $u$. At $k=L+1$ only $q_k(0)=0$ is required; later shifts are nonnegative. This continuation adds no degree. Expanding each action polynomial in falling factorials gives a finite polynomial operator of the claimed order. Set all unused shifts to zero.

Finally a genuine unit commutator with $f$ would force a first-order mate with polynomial coefficient $1/f'$, by its highest derivative term. Thus the finite windows cannot settle polynomial existence for this fixed input as their lower endpoints tend to minus infinity. The same argument does not give sharp orders for exceptional Fourier stencils.

*Checks.* The upper bound $2h+3$ is attained by explicit operators for $h=0,1,2$ and $u=1$, whose commutator with $x^2+x^3$ has been verified in Lean 4 (Section 8). The exact minimum order $2h+3$ for $h=0,\dots,5$ (and several values of the free constants) is reproduced by an independent exact solver that does not use the encoding of the proof (`checks/check10_row_solver.py`: unknown polynomial coefficients of the rows, exact linear algebra over $\mathbb Q$). The solver also reproduces the image-dimension statements of Theorem 1 for eight pairs $(f,W)$. These are finite checks and do not replace the general proofs.

## 8. Lean 4 checks

Lean 4 with Mathlib; compiled with the kernel; each declaration depends only on `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`. File `lean/Note10.lean`, built on `lean/WeylNF.lean`. All statements are made in an arbitrary $\mathbb Q$-algebra $R$ with elements $x,D$ such that $Dx=xD+1$; the first Weyl algebra over $\mathbb Q$ is one such ring. Normal-ordered products are computed by a program whose correctness (`eval_mul`) is proved in the same generality. A window statement reads "$[Q,P]=1+E$ with $E$ a sum of terms $x^aD^b$ whose weight $a-b$ lies outside the window"; that this means the weight-window components of $[Q,P]$ equal $1$ uses the standard fact that the monomials $x^aD^b$ form a basis.

| Statement here | Lean declaration | What is modelled |
|---|---|---|
| Section 1, $[Q,P]=1+3D^5$ for $P=x^2+D^3$, $Q=-\frac32D^2-xD^3-\frac23x^3$ | `sec1_unit_commutator` | exact identity |
| Section 6, $P=(D+U)(D-U)=D^2-2x-U^2$, $U=x^2+c$ | `pu_P` | identity, all $c\in\mathbb Q$ |
| Section 6, $\gamma(P)=(D-U)(D+U)=D^2+2x-U^2$ | `pu_gammaP` | identity |
| Section 6, intertwining $PC=C\gamma(P)$, $C=D+U$ | `pu_intertwine` | identity |
| Section 6, $[-D/2,P]=1+2xU$ | `pu_unit_diagonal` | identity |
| Section 7, upper bound for $x^2+x^3$ in the window $[-h,1]$, $h=0,1,2$, orders $3,5,7$ (read off from the displayed operators; the Lean statement is the window identity, with no order claim) | `sec7_h0`, `sec7_h1`, `sec7_h2` | explicit operators with rational coefficients, checked by kernel `decide` on normal forms |

Not formalised: the supertrace $\lambda$ and its trace property (Section 6, taken from [2]), Theorems 1 and 2 (dual encoding), the global obstruction (Section 5), the lower bound $2h+3$ and the cases $h\ge3$ (Section 7: exact solver only).

## References

[1] J. Dixmier, “Sur les algèbres de Weyl,” *Bulletin de la Société Mathématique de France* 96 (1968), 209–242. [Original article](https://doi.org/10.24033/bsmf.1667). Opened (local library); used only for the presentation on pp. 209–210.

[2] G. Pinczon and R. Ushirobira, “Supertrace and superquadratic Lie structure on the Weyl algebra, with applications to formal inverse Weyl transform,” Proposition 1.9. [Preprint](https://arxiv.org/abs/math/0507092). Opened in this revision: Proposition 1.9 (p. 8) states that $\mathrm{Str}(F)=F(0)$ on the Moyal algebra $W$ is a supertrace, homogeneous and killing the superbracket.

[3] V. V. Bavula, V. Levandovskyy, A remark on the Dixmier conjecture, [arXiv:1812.00042](https://arxiv.org/abs/1812.00042). Theorem 1.1 (p. 2, opened): if $[P,Q]=1$ in $A_1$ and each of $P,Q$ has at most two nonzero homogeneous components for the grading $\deg X=1$, $\deg Y=-1$, then $P=\tau(Y)$, $Q=\tau(X)$ for an automorphism $\tau$.

[4] J. Guccione, J. Guccione, C. Valqui, The Dixmier conjecture and the shape of possible counterexamples, [arXiv:1111.6100](https://arxiv.org/abs/1111.6100). Abstract and introduction opened: the gcd of the total degrees of a counterexample to the Dixmier conjecture is at least 16; the body was not read. Both are context for the question whether $1\in[A,P]$, i.e. whether $P$ has a mate; neither result is used in the proofs here.

## Status and scope

The statements are hand proofs in the first polynomial Weyl algebra over a field of characteristic zero, for the two classes of positions named in the abstract; the sharp-order and width statements hold for the displayed positions only. Lean-checked (Section 8): the opening commutator $[Q,P]=1+3D^5$, the identities of the Pinczon–Ushirobira-type position in Section 6, and explicit upper-bound operators for $x^2+x^3$ with $h\le2$; these are identities in any ring with $Dx-xD=1$. Exact computations in `checks/`: the original replays (displayed examples, coupled band, diagonal current) and an independent row-model solver that reproduces the exact minimum orders $2h+3$ for $h\le5$ and the image-dimension statements of Theorem 1 for eight pairs; these do not prove the general statements. The proofs of Theorems 1 and 2, of the global obstruction and of the lower bound in Section 7 are hand proofs, rebuilt in a second pass (see the review sentence below) but not machine-checked. The supertrace property is imported from Pinczon and Ushirobira [2] (Proposition 1.9, opened). Related work: Dixmier's presentation of the Weyl algebra, the Pinczon–Ushirobira supertrace, and work on Weyl pairs with $[P,Q]=1$ (Bavula–Levandovskyy, Theorem 1.1 opened; Guccione–Guccione–Valqui, abstract and introduction opened); we have not made a systematic search of the literature on finite projections of commutators and have not found these statements there, so historical priority is open. The review so far is internal: AI research agents only (a second agent rebuilt the identities in Lean and the exact minima by a different solver); a separate referee agent recompiled the Lean files, reproduced the exact orders and the supertrace identities independently, and checked the citation of Proposition 1.9 against the source; in a second pass an agent that had not written them rebuilt the hand proofs of Sections 3 to 7 step by step (the dual encoding and the Gauss-lemma step, the diagonal current, the pole argument of Theorem 2, the weighted symbol descent and the compactness argument of Section 5, the supertrace recurrence, and the row equations of Section 7) and found no gap; the only inputs taken from the literature are the properties of the Weyl supertrace in Section 6; no outside specialist has reviewed this paper. The work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.
