# A twisted unit pair of $Y$-degrees $(2,3)$ in the two-chart quantum Weyl ring, and the sharp degree three

**Daniil Kiselev**

**Abstract.** Let $A_q=K\langle u,v\mid vu-q\,uv=1\rangle$ be the quantum Weyl algebra, $q\in K\setminus\{0,1\}$, and let $R_q\subset A_q$ be the "two-chart" subring of elements that stay in $A_q$ after the $q$-shear $\sigma$ (defined below). We give an explicit two-parameter family of pairs $P,Q\in R_q$ with $QP-qPQ=1$ and exact $Y$-degrees $(2,3)$, where $Y=uv-1/(1-q)$. The family is valid for every $q\neq0,1$: at every root of unity and at every $q$ of infinite order. We prove that three is optimal: no nonscalar pair in $R_q$ has both $Y$-degrees at most $2$. At a primitive $n$-th root of unity with $n\ge4$ this is below the degree $n$ that had been suggested as a lower bound (by an unrefereed internal lemma, not by the literature as far as we found). It also shows that $R_q$ contains a nonscalar twisted pair at generic $q$. The ordinary commutator $[Q,P]=1$ is excluded in this setting, and the family has a pole at $q=1$, so nothing is said about the Dixmier conjecture.

## 1. Setting

Throughout, $K$ is a field and $q\in K\setminus\{0,1\}$. Put $\varepsilon=1-q$ and $\theta=1/\varepsilon$.

* $A_q=K\langle u,v\mid vu-q\,uv=1\rangle$ has the $K$-basis $u^iv^j$ ($i,j\ge0$). This is the quantized Weyl algebra of Backelin, with $\partial x-t\,x\partial=1$, $x=u$, $\partial=v$, $t=q$ [Bac, §1.2]. The Bernstein filtration ($\deg u=\deg v=1$) has associated graded ring $K\langle u,v\mid vu=q\,uv\rangle$, a domain since $q\ne0$. Hence the units of $A_q$ are the nonzero scalars.
* $Y:=uv-\theta\in A_q$. One checks $Yu=q\,uY$: $Yu=u(vu)-\theta u=q\,u(uv)+(1-\theta)u$ and $1-\theta=-q\theta$.
* $D_q=K[u,u^{-1}][Y;\tau]$ is the skew polynomial ring with $Yf(u)=f(qu)Y$, so every element is uniquely $\sum_j f_j(u)Y^j$ with $f_j\in K[u^{\pm1}]$ (left-normal form). The $Y$-degree of an element is the largest $j$ with $f_j\ne0$. Writing $u^lg(Y)$ for a monomial of *level* $l$, every element is $\sum_l u^l g_l(Y)$ with $g_l\in K[Y]$.
* Set $G_k(Y)=\prod_{i=0}^{k-1}(Y+\theta q^i)$ (monic, $G_k(0)=\theta^kq^{k(k-1)/2}\ne0$, so $G_k$ is coprime to $Y$). Roots may repeat when $q$ is a root of unity.
* $\pi:D_q\to K[u^{\pm1}]$, $\sum f_jY^j\mapsto f_0$, is a ring homomorphism onto a commutative ring ($YD_q=D_qY$ is a two-sided ideal, because $Yu^{\pm1}=q^{\pm1}u^{\pm1}Y$).
* $\sigma:D_q\to D_q$ is the endomorphism with $\sigma(u)=u$, $\sigma(Y)=(1-\varepsilon u^{-1})Y$. It is well defined because $\sigma(Y)u=q\,u\,\sigma(Y)$. Explicitly
$$\sigma(u^lY^j)=u^l\prod_{i=0}^{j-1}\bigl(1-\varepsilon q^{-i}u^{-1}\bigr)\,Y^j .$$

**Lemma 1 (membership).** The map $A_q\to D_q$, $u\mapsto u$, $v\mapsto u^{-1}(Y+\theta)$ is an injective ring homomorphism, and a Laurent element $L=\sum_lu^lg_l(Y)$ of $D_q$ lies in $A_q$ if and only if $G_k\mid g_{-k}$ for every $k\ge1$.

*Proof.* The relation holds: $vu-q\,uv=u^{-1}(quY+\theta u)-q(Y+\theta)=\theta(1-q)=1$. By induction $v^j=c_ju^{-j}G_j(Y)$ with $c_j=q^{-j(j-1)/2}\ne0$: indeed $G_{j-1}(Y)u^{-1}=u^{-1}G_{j-1}(q^{-1}Y)=q^{-(j-1)}u^{-1}\prod_{i=1}^{j-1}(Y+\theta q^i)$, and multiplying by $(Y+\theta)$ gives $q^{-(j-1)}G_j$. Hence $u^iv^j=c_ju^{i-j}G_j(Y)$. For fixed level $l$ the elements $G_j$ with $j\ge\max(0,-l)$ have distinct degrees, so these images are linearly independent (injectivity), and their span is $K[Y]$ for $l\ge0$ and $G_{-l}K[Y]$ for $l<0$ (because $G_j\in G_kK[Y]$ for $j\ge k$, and $G_j=G_k\cdot$monic of degree $j-k$). $\square$

Define
$$R_q=\{L\in A_q:\ \sigma(L)\in A_q\}.$$
This is a subring of $A_q$ (a $q$-analogue of the "exceptional ring" of the project this note belongs to, which is defined by the same two-chart condition in the Weyl algebra). A *twisted pair* is $(P,Q)\in R_q^2$ with $QP-q\,PQ=1$; this is the relation that $(u,v)$ satisfies. It is *scalar* if $P,Q\in K$. Scalar pairs $(\alpha,\theta/\alpha)$ exist for every $q$, since $\theta/\alpha\cdot\alpha\,(1-q)=1$.

Note that $v\notin R_q$: $\sigma(v)$ has level $-2$ part $-\varepsilon Y$, which is not divisible by $G_2$.

## 2. The family

**Theorem 1.** Let $\beta\in K^\times$, $t\in K$ and set
$$P=u+\beta(tu-q^{-1})Y+\beta uY^2,$$
$$Q=v+\bigl(-\theta-qt+q^2u/\beta\bigr)Y+\bigl(-(1+q)+q^2tu\bigr)Y^2+q^2uY^3 .$$
Then for every $q\in K\setminus\{0,1\}$:

1. $P,Q\in R_q$, with exact $Y$-degrees $2$ and $3$;
2. $QP-q\,PQ=1$;
3. $\pi(P)=u$ and $\pi(Q)=\theta u^{-1}$.

**Proof.** (3) is immediate from $v=u^{-1}(Y+\theta)$.

(1), membership. $P$ and $Q$ are polynomials in $u,v$ (note $Y=uv-\theta$), so they lie in $A_q$. In $D_q$, $Q$ has a single negative level, $-1$, with coefficient $Y+\theta=G_1$. Applying $\sigma$ and collecting levels (an exact computation) gives these negative levels:
$$\sigma P:\ \text{level }-1:\ \ \beta\varepsilon^2q^{-1}\,Y(Y+\theta);$$
$$\sigma Q:\ \text{level }-2:\ \ -\varepsilon^3q^{-1}\,Y(Y+\theta)(Y+q\theta),\qquad
\text{level }-1:\ \ (Y+\theta)\,h(Y),$$
with $h$ an explicit quadratic in $Y$ over $\mathbb Z[q^{\pm1},\theta,t]$ (printed by `checks/levels.py`). All divisibilities required by Lemma 1 hold, so $P,Q,\sigma P,\sigma Q\in A_q$. The degrees are visible from the formulas ($\beta\ne0$, $q^2\ne0$).

(2). Replace $q^2/\beta$ by an indeterminate $d$ in $Q$ and expand in $D_q$ with $Y^jf=\tau^j(f)Y^j$. Exact symbolic computation over $\mathbb Q(q,\beta,t,d)$ (`checks/dcoef.py`) shows that the coefficients of $Y^0,Y^1,Y^4,Y^5,\dots$ of $QP-qPQ-1$ vanish identically, and with $\Delta=q^2-\beta d$
$$[Y^2]=\frac{(q-1)\,u\,\Delta\,(q^2tu-q-1)}{q},\qquad [Y^3]=q(q^2-1)\,u^2\,\Delta .$$
At $d=q^2/\beta$, $\Delta=0$. The identity involves only $q^{\pm1},\theta,\beta^{\pm1},t$, so it holds in every specialisation with $q\ne0,1$, $\beta\ne0$. The same identity was also verified by direct multiplication in the Poincaré–Birkhoff–Witt basis (see §5). $\square$

The proof of (1) and (2) is an exact symbolic computation, not a hand derivation; the hand-checkable part is Lemma 1, which reduces (1) to finitely many divisibilities.

**Remarks.** (a) *Ordinary commutators are excluded.* Applying the ring homomorphism $\pi$ to $[Q,P]=1$ gives $0=1$ in a commutative ring. So nothing like Theorem 1 exists for the classical relation inside $D_q$. (b) *No classical limit.* The family has a pole at $q=1$ through $\theta=1/(1-q)$; we did not look for a rescaling that removes it, and nothing here concerns the Dixmier conjecture. (c) *Properness.* The homomorphism $A_q\to A_q$, $u\mapsto P$, $v\mapsto Q$, has image in $R_q$, which does not contain $v$; so its image is proper. Proper endomorphisms of $A_q$ are already known [Bac, Prop. 2.1(i)]. What is new here is only that they can be taken to land in $R_q$ with these small degrees. We do not use or claim injectivity.

## 3. Three is optimal

**Lemma 2.** Let $L\in R_q$ have a nonzero coefficient at some negative level, and let $-k$ ($k\ge1$) be its lowest level. Then the $Y$-degree of $L$ is at least $2k+1\ge3$. Consequently every element of $R_q$ with $Y$-degree at most $2$ lies in $K[u][Y]$.

*Proof.* Write $L=\sum c_{l,j}u^lY^j$. By Lemma 1 $G_k\mid g_{-k}\neq 0$, so $g_{-k}$ has a monomial $Y^j$ with $j\ge k$; the corresponding term lies at level $-k$. In $\sigma(u^lY^j)$ the lowest level is $l-j$, with coefficient $e_jY^j$, $e_j=\prod_{i<j}(-\varepsilon q^{-i})\ne0$. Let $m_0=\min\{l-j:c_{l,j}\ne0\}\le-k-j\le-2k$. Only terms with $l-j=m_0$ contribute at level $m_0$ of $\sigma L$, and they carry distinct powers of $Y$; so the level-$m_0$ coefficient $p(Y)=\sum c_{m_0+j,j}e_jY^j$ is nonzero. No term has $j=0$, since the level $m_0<-k$ of $L$ is empty. So $Y\mid p$. By Lemma 1, $G_{-m_0}\mid p$, and $G_{-m_0}$ is coprime to $Y$, so $YG_{-m_0}\mid p$ and $\deg p\ge1-m_0\ge2k+1$. But $\deg p\le$ the $Y$-degree of $L$. $\square$

**Theorem 2.** Let $q\in K\setminus\{0,1\}$ (any order, any characteristic) and let $(P,Q)$ be a twisted pair with both $Y$-degrees at most $2$. Then $P,Q$ are scalars. Hence every nonscalar twisted pair has $\max(\deg_YP,\deg_YQ)\ge3$, and the family of Theorem 1 attains $3$.

*Proof.* By Lemma 2, $P,Q\in K[u][Y]$, so $\pi(P),\pi(Q)\in K[u]$. Applying $\pi$ to $QP-qPQ=1$ gives $\pi(Q)\pi(P)=\theta$, so both are nonzero constants: $\pi(P)=\alpha$, $\pi(Q)=\theta/\alpha$. Put $Z=PQ-\theta$. Then $\pi(Z)=0$. Since $QP=1+qPQ$ we have $PQP=P(1+qPQ)$, so $ZP-qPZ=P+qP^2Q-\theta P-qP^2Q+q\theta P=P(1-\theta\varepsilon)=0$. If $Z\ne0$, write $Z=\sum_{j\ge a}z_jY^j$ with $a\ge1$, $z_a\ne0$, and $P=\alpha+\sum_{i\ge1}p_iY^i$. The coefficient of $Y^a$ in $ZP$ is $z_a\tau^a(\alpha)=\alpha z_a$, and in $PZ$ it is $\alpha z_a$. So $\alpha(1-q)z_a=0$, a contradiction. Hence $PQ=\theta$, and $QP=1+q\theta=\theta$. So $P$ is a unit of $A_q$ with inverse $\theta^{-1}Q\in A_q$, hence a scalar; so is $Q$. $\square$

## 4. Relation to the degree-$n$ statement and to the literature

**What was proposed, and where.** At a primitive $n$-th root of unity, with $P=u$ fixed, a mate $Q_n=v-\theta Y+(-1)^nu^{n-1}Y^{n+1}$ of $Y$-degree $n+1$ exists in $R_q$ (earlier project work, hand proof, refereed internally); computations suggested that $n+1$ is minimal when $P=u$ ($n=2,\dots,7$, scripted, unrefereed). A general statement "every nonscalar twisted pair in $R_q$ at order $n$ has $Y$-degree at least $n$" was formulated as an open lemma in an unrefereed internal note; a variant with a precise form appears there as a question. We have not found this statement, or any degree bound for twisted pairs, in the literature. The nearest published material is Backelin's proposal [Bac] to study quantized Weyl algebras at roots of unity and let the root tend to $1$, where endomorphisms are measured by Bernstein degree and a degree bound $\le N$ is *assumed* of a given endomorphism (§4.2); this is a different filtration and a different logic.

**What Theorem 1 contradicts.** The internal statement above, for every order $n\ge4$: the pair of Theorem 1 has $Y$-degrees $(2,3)$ at every root of unity, so $3<n$ for $n\ge4$. (For $n=2,3$ it is not contradicted, and $3\ge n$ is consistent with it.) The earlier computer search at $n=4$ had left exactly the shapes with a fixed coordinate of $Y$-degree 2 and mate of $Y$-degree 3 undecided (timeout).

**What Theorem 1 does not contradict.** (i) The $n+1$ bound for $P=u$ (here $\pi(P)=u$ but $P\ne u$). (ii) The refereed facts that $u$ has no mate in $R_q$ at $q$ not a root of unity, and that no twisted pair with both $Y$-degrees equal to $1$ exists in $R_q$ (both consistent with Theorem 2). (iii) The theorem of Kitchin and Launois [KL, Thm. 1.2], that every monomorphism of a quantum generalized Weyl algebra over a Laurent polynomial base ring, with $q$ not a root of unity, is an automorphism: $A_q$ is a quantum generalized Weyl algebra over the *polynomial* ring $K[h]$, $h=uv$, which they note is excluded because of Backelin's examples [KL, Introduction]. (iv) The Dixmier conjecture for $A_1$.

**What it does show.** The earlier question whether the two-chart ring $R_q$ contains a nonscalar twisted pair at generic $q$ has the answer yes, with degrees $(2,3)$. The expected obstruction "degree at least the order of $q$" does not exist in this form. Whether any pair in $R_q$ is a limit of classical unit pairs of the exceptional ring is untouched.

## 5. Computations

All scripts print their parameters and a final `PASS`/`FAIL`, use exact arithmetic, and exit non-zero on failure (folder `checks/`).

* `check_pair.py`. Own implementation of $A_q$ in the PBW basis (rule $vu=quv+1$) over $\mathbb Q(\zeta_n)$, $n=2,3,4,5,6,7,8,10,12$, and over $\mathbb Q$ with $q=2$ and $q=-3/7$; four parameter pairs $(\beta,t)=(1,0),(2,3),(-3/5,7/2),(5,-1)$ each. Checks $QP-qPQ=1$ by multiplying in the PBW basis; independently in the normal form $\sum u^lg_l(Y)$; the exact $Y$-degrees; the criterion of Lemma 1 for $P,Q,\sigma P,\sigma Q$; and that $v\in A_q$ but $\sigma(v)\notin A_q$. Result: `PASS` in all $9\cdot4+2\cdot4=44$ cases.
* `check_generic.py`. The same identity and the same four membership tests over $\mathbb Q(q,\beta,t)$, plus negative controls: a perturbed $Q$ fails the identity; a wrong constant in a level $-1$ coefficient and $\sigma(v)$ fail the criterion. `PASS`. Since $G_k$ is monic with coefficients in $\mathbb Z[q,\theta]$, division by $G_k$ introduces no denominators, so divisibility specialises to every $q\ne0,1$, $\beta\ne0$.
* `dcoef.py`. The two surviving coefficients in the proof of Theorem 1. `PASS`.
* `levels.py`. Prints the negative levels of $\sigma P$, $\sigma Q$, $Q$.

## Status and scope

*Hand proofs:* Lemma 1, Lemma 2, Theorem 2, the remarks in §2, and the reduction of Theorem 1(1) to finitely many divisibilities. *Exact computations:* the identity $QP-qPQ=1$ and the divisibilities of $\sigma P,\sigma Q$, symbolically over $\mathbb Q(q,\beta,t)$ (hence for every $q\ne0,1$, every field, every characteristic where the displayed coefficients make sense: all denominators are powers of $q$, $1-q$, $\beta$, and the identity is over $\mathbb Z$) and by direct multiplication at the listed roots of unity. We state the general-$n$ claim as a consequence of the generic symbolic identity, not as a finite check; the finite checks at $n=2,\dots,12$ are corroboration. *Nothing is Lean-checked.* *Review:* internal only, by AI research agents (the family and its first proof were found by OpenAI Codex; the proofs and checks in this note were rebuilt by one Claude agent from the problem statement and the original files; no second independent agent has refereed this note); no outside specialist has reviewed this. *Prior work:* proper endomorphisms of $A_q$ [Bac]; automorphism/endomorphism results at non-roots of unity over Laurent bases [KL]; we have not found a published degree bound for twisted pairs in $R_q$, nor a published two-chart ring of this kind, but our literature search was limited (local library, one web search). The parametrisation claimed exhaustive in a smallest window at order four, and the injectivity of $u\mapsto P$, $v\mapsto Q$, are in the internal source but not reproved here.

**AI assistance.** The research was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

* [Bac] E. Backelin, *Endomorphisms of quantized Weyl algebras*, Lett. Math. Phys. 97 (2011), arXiv:[1007.2628](https://arxiv.org/abs/1007.2628), Prop. 2.1 and §4.2.
* [KL] A. P. Kitchin, S. Launois, *Endomorphisms of quantum generalized Weyl algebras*, arXiv:[1311.3907](https://arxiv.org/abs/1311.3907), Theorem 1.2.
* [SV] S. Suárez-Álvarez, Q. Vivas, *Automorphisms and isomorphism of quantum generalized Weyl algebras*, arXiv:[1206.4417](https://arxiv.org/abs/1206.4417) (automorphism groups including roots of unity; background only).
