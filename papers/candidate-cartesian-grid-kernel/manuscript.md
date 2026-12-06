# The first invisible interaction on a Cartesian grid

Working manuscript for specialist review · 5 December 2026

**Abstract.** A polynomial and all its pairwise mixed derivatives vanish on a finite Cartesian grid of real points. At what total degree can it first depend on more than one variable in a way that cannot be written as a sum of univariate functions? If the shortest axis has $s\ge2$ points, the sharp answer is $2s$ when at least two axes tie for shortest and $2s+1$ otherwise. We give the dimension and a basis of the new interactions at that degree. The underlying result computes the rank in every degree, for any uniform selection of mixed derivatives that differentiate each variable at most once. The calculation uses only axis cardinalities and incidence matrices of subsets. Over arbitrary characteristic-zero fields, one permutation per axis determines all these ranks. On complex square grids the smallest possible interaction degree is $n+2$, attained on roots of unity.

## 1. What becomes invisible first?

Let $X=\prod_{i=1}^k X_i$, where $k\ge2$ and $X_i\subset\mathbb R$ has $n_i\ge2$ distinct points. For $F\in\mathbb R[x_1,\ldots,x_k]$ of total degree at most $d$, measure its value and all $\partial_i\partial_j F$ ($i<j$) at every node. Write $K_d$ for the measurement kernel, and $U_d$ for its subspace of additive polynomials $\sum_i f_i(x_i)$. An interaction is an element of $K_d/U_d$. Complex coefficients on a real grid give the same dimensions by scalar extension.

**Theorem 1.** Put $s=\min_i n_i$, let $m$ count the axes of size $s$, and let $b$ count those of size $s+1$. The first degree $T$ at which an interaction occurs and the number of independent interactions there are

| Shortest axes | $T$ | $\dim(K_T/U_T)$ |
|---|---:|---:|
| $m\ge2$ | $2s$ | $\binom m2(s-1)$ |
| $m=1$ | $2s+1$ | $(k-1)+b(s-1)$ |

For $d<T$, the kernel dimension is $\sum_i\max(0,d-n_i+1)$. This formula holds for the additive part at every degree: an additive polynomial vanishing on the grid is uniquely a sum of univariate multiples of $A_i(x_i)=\prod_{a\in X_i}(x_i-a)$. Indeed its individual summands are constant on their respective node sets; those constants sum to zero and may be subtracted.

For example, a $3\times3$ grid first hides two independent interactions at degree six. A $3\times4$ grid first hides three at degree seven. On a $3\times100$ grid just one first appears at degree seven. Thus the axis immediately longer than the shortest one changes the multiplicity even when it leaves the threshold fixed.

## 2. A basis adapted to values, derivatives and degree

On one real axis of size $n$, abbreviate its nodal polynomial by $A$. On the real vector space of functions on the nodes use the positive inner product
$$\langle f,g\rangle=\sum_{a\in X_i}f(a)g(a)/A'(a)^2.$$
Take the monic orthogonal polynomials $q_0,\ldots,q_{n-1}$ for this inner product; polynomial evaluation is injective below degree $n$. For $0\le h<n$ the vectors $A'(a)u(a)$ with $\deg u\le h$ are the orthogonal complement of the evaluations of polynomials of degree at most $n-2-h$. Indeed their inner product with such a polynomial $v$ is $\sum_a u(a)v(a)/A'(a)=0$ by the leading-coefficient identity for Lagrange interpolation. The complementary dimensions add to $n$; a negative degree bound denotes the zero space.

Use $L_0=1$. For $1\le r<n$ let $L_r$ be the primitive of $q_{r-1}$ with constant term zero. For $1\le r\le n$ let $H_r=A u_r$, where $u_r$ is the unique polynomial of degree less than $n$ interpolating $q_{r-1}(a)/A'(a)$. The complement identity gives $\deg u_r=n-r$: the corresponding vector belongs to the complement at $h=n-r$, and cannot belong at $h-1$ since its squared norm is positive. For $r=n$ the interpolant is a nonzero constant. We have
$$\deg L_r=r,\qquad \deg H_r=2n-r,\qquad H_r|_X=0,\qquad H'_r|_X=q_{r-1}|_X.$$
At all labels admitting both choices, $L'_r$ and $H'_r$ agree on the nodes. The lows, the highs and the tail polynomials $A^2x^j$ ($j\ge0$) have exactly one member of each degree. They therefore form a degree-adapted basis. Every tail has zero value and first derivative on the axis. This use of positivity is the only place the rank calculation needs real nodes.

## 3. Rank for every squarefree derivative pattern

For $J\subseteq\{1,\ldots,k\}$ put $\partial_J=\prod_{i\in J}\partial_i$, including the identity for $J=\varnothing$. Fix any family $\mathcal M$ of such subsets, measuring the same family at each node. A finite *lower set* $S$ of exponent vectors contains every nonnegative vector coordinatewise below one of its elements. Let $P_S$ be the span of its monomials. Total degree at most $d$ corresponds to $S=\{v:\sum_i v_i\le d\}$.

**Theorem 2 (degree-filtered rank).** For each vector $r$ with $0\le r_i\le n_i$, put $I=\{i:r_i>0\}$ and $M=\{i:r_i=n_i\}$. Form a zero-one matrix as follows.

- Rows are $J\in\mathcal M$ with $M\subseteq J\subseteq I$.
- Columns are subsets $B$ with $M\subseteq B\subseteq I$, subject to $v(B)\in S$, where $v_i(B)=2n_i-r_i$ for $i\in B$ and $v_i(B)=r_i$ otherwise.
- Entry $(J,B)$ equals one if $B\subseteq J$ and zero otherwise.

The rank of the measurement map on $P_S$ is the sum of the real ranks of these matrices over $r$. Empty blocks contribute zero. The kernel dimension is $|S|$ minus this sum. In particular the ranks are identical on *every* real Cartesian grid with the given axis sizes, for every lower set, without a generic-spacing assumption.

**Proof.** Tensor the univariate bases from Section 2. Each product has one leading exponent vector, with every other exponent coordinatewise below it. Thus precisely the products whose degree vectors are in $S$ form a basis of $P_S$. Any product with a tail factor is invisible for every allowed derivative. For the other products, $B$ specifies the coordinates carrying a high rather than a low. Label zero admits only a low and label $n_i$ only a high. A measurement at $J$ is zero unless every high is differentiated and no constant is differentiated. When it survives, the output is the tensor of the $q_{r_i-1}$ evaluations on $J$ and the $L_{r_i}$ evaluations off $J$, independently of $B$. For each fixed $J$, these tensors as $r$ varies are a basis of all data on the grid: in each coordinate the chosen evaluated polynomials have successive degrees from zero to $n_i-1$. Distinct labels therefore give independent blocks, with exactly the stated incidence entries. This proves the formula.

## 4. The first layer and its generators

Return to values and all two-element $J$. In a fixed block let $R=\sum_i r_i$. Choosing a high at coordinate $i$ raises the cost from $R$ by $2(n_i-r_i)$. The value measurement forces the all-low coefficient to vanish whenever that column exists. A column with one high at $i$ then enters the row for each active pair $i,j$; its coefficient can cancel only with the single high at $j$ or the double high at $i,j$. If such a single column exists, any mandatory high is at $i$, so these pair rows indeed exist.

For fixed $i,j\in I$ write $w=\sum_{h\ne i,j} r_h$. The larger cost of the two single-high columns, when admissible, is
$$n_i+n_j+|(n_i-r_i)-(n_j-r_j)|+w.$$
The double-high cost is $n_i+n_j+(n_i-r_i)+(n_j-r_j)+w$. Every pair sum $n_i+n_j$ is at least $T$. For $d<T$ neither cancellation is possible; there are no affordable double highs or higher highs. Blocks with at most one active coordinate give only additive polynomials. A tail factor costs at least $2s$, and involving another variable with it costs at least $2s+1$. This proves the subthreshold assertion.

At $d=T$, any cancellation needs $w=0$ and $n_i+n_j=T$. A double-high column at that degree requires both coordinates to be mandatory; it is then alone and detected by its pair row. Three highs cost at least $3s>T$. The remaining possibility is two single highs with equal positive deficits $n_i-r_i=n_j-r_j=h$, where $1\le h\le\min(n_i,n_j)-1=s-1$. Both labels are positive, both columns are admissible, and their difference spans the kernel of the pair row. An explicit generator is
$$H_{i,n_i-h}L_{j,n_j-h}-L_{i,n_i-h}H_{j,n_j-h},$$
where subscripts specify the axis and label. Different pairs or deficits give distinct blocks. The only additional mixed basis elements come from a tail when the minimum is unique: $A_i^2 L_{j,1}$ for the shortest axis $i$ and each $j\ne i$. These are distinct tensor-basis columns. Counting eligible pairs and tails proves Theorem 1, including independence and exhaustiveness modulo the additive kernel.

## 5. A finite classification over arbitrary characteristic-zero fields

**Theorem 3 (one permutation per axis).** Let the distinct nodes belong to any field of characteristic zero. On an axis of size $n$, compute the remainders of $A'(x)x^h$ modulo $A(x)$ in order $h=0,\ldots,n-1$. Reduce each remainder by earlier reduced columns whenever its leading degree is already a pivot. Write $p(h)$ for the surviving leading degree. In Theorem 2 replace the high degree $2n-r$ by $n+p^{-1}(r-1)$ on that axis. The resulting formula computes every rank on every finite lower set.

**Proof.** Multiplication by $A'$ is invertible modulo $A$, since the nodes are distinct. The reduced columns are therefore nonzero with distinct leading degrees and $p$ is a permutation. The column with pivot $r-1$ is represented by a polynomial $q_{r-1}$ of degree $r-1$ and equals $A'u$ modulo $A$, with $u$ monic of degree $h=p^{-1}(r-1)$. Earlier column operations involve smaller $h$ and preserve its leading term. Take $H_r=Au$, and for $r<n$ take $L_r$ to be the zero-constant primitive of $q_{r-1}$. Their derivatives agree on the nodes. The lows have degrees zero through $n-1$, and the highs have degrees $n$ through $2n-1$ in some order. The tensor proof of Theorem 2 now applies verbatim. Thus equal axis permutations suffice for identical ranks, simultaneously for all measurement families and lower sets.

On real axes Section 2 gives $p(h)=n-1-h$: for each $h$ it constructs a degree-$h$ multiplier whose output has degree $n-1-h$, with the earlier pivots strictly higher. This same pivot order holds on a nonempty Zariski-open set of complex configurations. Indeed it is specified by the nonvanishing of the successive leading minors of the coefficient matrix, taking the rows in descending degree. The minors are polynomials in the nodes, by monic remainder division, and they are nonzero on every distinct real configuration.

## 6. A complex grid where the threshold changes

Real spacing can vary arbitrarily in Theorems 1 and 2. Allowing nonreal nodes is different. Take the full set of $n$th roots of unity on each of two axes, $n\ge3$. Then $xy(x^n-y^n)$ vanishes on the grid, and its mixed derivative $(n+1)(x^n-y^n)$ vanishes there as well. The first interaction degree is exactly $n+2$. Indeed a vanishing polynomial of degree at most $n+1$ has the form $(x^n-1)U+(y^n-1)V$ with $U,V$ affine, by successive monic division and the tensor Lagrange remainder. Its mixed derivative on the grid is $nx^{n-1}U_y+ny^{n-1}V_x$. Varying the two nodes separately forces both constants to vanish. The polynomial is additive. The lower bound $n+2$ holds for every complex square grid: the same division proof uses the two nodal polynomials $A,B$, and $A'(x)U_y+B'(y)V_x=0$ forces both constants to vanish. Neither derivative can be constant on its $n$ distinct nodes because it is nonconstant of degree $n-1$. Thus roots of unity attain the smallest possible threshold over all such grids. Here $p(h)$ is $h-1$ modulo $n$, since $A'=nx^{n-1}$ in the quotient by $x^n-1$. The real square-grid threshold $2n$ and the complex example therefore differ by an arbitrarily large amount.

**Corollary (classification of the earliest failure).** For $n\ge3$, a complex $n\times n$ grid first hides an interaction in degree $n+2$ if and only if **each axis is the vertex set of a regular $n$-gon**. The two polygons may be translated, rotated and scaled independently. At that degree the interaction space modulo additive polynomials is one-dimensional.

**Proof.** Write $F=A(x)U+B(y)V$ by monic division, with $U,V$ of total degree at most two. These multipliers are unique: the difference of two representations has $B$ dividing the difference of the two $U$ multipliers, which have degree less than $n$. The mixed derivative condition on the grid is
$$A'(x)(a+bx+cy)+B'(y)(d+ex+fy)=0,$$
where the affine expressions are $U_y,V_x$. Take a difference in each variable and divide by the two nonzero node differences. The result is $c$ times a secant slope of $A'$ plus $e$ times a secant slope of $B'$, for every independent choice of secants. Each derivative has at least two different secant slopes on its nodes: agreement with an affine function at $n$ points would force a polynomial of degree $n-1\ge2$ to be affine. Hence $c=e=0$. The two remaining terms are constants of opposite sign. If the constant is zero, both affine multipliers vanish identically and $F$ is additive.

For a nonzero constant $C$, we need $A'(x)(a+bx)=C$ at every root of $A$. Necessarily $b\ne0$. Comparing leading coefficients in the divisibility by the monic $A$ gives the polynomial identity $(x+a/b)A'-nA=C/b$. Expanding about $-a/b$ leaves only the terms of degrees zero and $n$ in $A$. Its distinct roots thus form a translated, scaled regular polygon. The same argument applies to $B$. Conversely independent affine changes of the two coordinates preserve all vanishing conditions, degree and additivity, so the roots-of-unity witness applies to both polygons. Finally the map from the kernel to $C$ is linear with precisely the additive kernel just identified. A nonzero witness gives dimension one in the quotient.

## 7. Previous work and verification

Crainic and Crainic, *Birkhoff interpolation with rectangular sets of nodes and with few derivatives*, Section 5.1, exclude mixed derivatives in their regular bivariate schemes with at most three conditions. This includes the value-plus-mixed pattern studied in Theorem 1. Their regularity classification supplies an antecedent for failure of unique interpolation. Here the unknown is the first degree with a non-additive kernel and, more generally, the rank on each lower space even when the scheme is singular. Nicolae Crainic's 2004 rectangular-derivative classification (Theorem 1.1) assumes a Cartesian set of derivative indices; the indices $(0,0),(1,1)$ do not have this property. The related rectangular-node and Pólya papers give further comparisons.

De Boor and Ron, *The least solution for the polynomial interpolation problem*, develop minimal-degree interpolation spaces for general functionals. Li, Jiang and Li, *Computing the minimal monomial basis for multivariate Birkhoff interpolation* (2026 preprint), give a general constructive algorithm. Theorem 2 instead reduces this specific uniform problem on real product grids to subset incidence matrices before supplying any coordinates. The Lagrange coefficient identity in Section 2 is classical; see also Schauz, *Quantitative Combinatorial Nullstellensatz*. The starting square-grid rigidity argument is recorded in the project's Euler-row calculation. The works examined do not establish historical priority for the present statements. A comparison with the full Lorentz monograph and independent specialist review remain outstanding.

Primary sources and scope of the comparison · [Exact rational-rank checker](checks/check_grid_kernel.py). The checker compares the block prediction with the raw matrix of differentiated monomials on equally and unequally spaced integer grids. It separately checks the predicted first-layer dimension. The proofs above are mathematical arguments; these finite replays check the implementation and examples.

Direct checks cover 426 total-degree comparisons on real grids, 108 further comparisons on weighted or nonconvex lower sets, and 80 exact quotient-ring comparisons on complex roots of unity.

### Primary references

- [Crainic and Crainic, Birkhoff interpolation with rectangular sets of nodes and with few derivatives](https://webspace.science.uu.nl/~crain101/mici.pdf)
- [Crainic, UR Birkhoff interpolation with rectangular sets of derivatives](https://www.dml.cz/bitstream/handle/10338.dmlcz/119486/CommentatMathUnivCarolRetro_45-2004-4_2.pdf)
- [Crainic and Crainic, Uniform Birkhoff interpolation with rectangular sets of nodes](https://arxiv.org/pdf/math/0302192)
- [Crainic, Multivariate Birkhoff-Lagrange interpolation schemes and Cartesian sets of nodes](https://www.maths.tcd.ie/EMIS/journals/AMUC/_vol-73/_no_2/_crainic/crainicrea.pdf)
- [Crainic and Crainic, Pólya conditions for multivariate Birkhoff interpolation](https://emis.de/ft/28321)
- [de Boor and Ron, The least solution for the polynomial interpolation problem](https://ftp.cs.wisc.edu/debooron/leastsol.pdf)
- [Schauz, Quantitative Combinatorial Nullstellensatz](https://arxiv.org/pdf/1212.5694)
- [R. A. Lorentz, Multivariate Birkhoff Interpolation](https://link.springer.com/book/10.1007/BFb0088788)
- [Li, Jiang and Li, Computing the minimal monomial basis for multivariate Birkhoff interpolation](https://arxiv.org/pdf/2606.24054)
