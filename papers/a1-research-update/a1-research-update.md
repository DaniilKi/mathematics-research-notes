---
title: "Two tests for generation in the first Weyl algebra"
author: "Daniil Kiselev"
date: "13 December 2026"
---

**Status.** The first Dixmier conjecture remains open in this work. We give a test for any supplied pair and a conditional description of failure.

# The short argument

Let $A=A_1(k)$ over a field of characteristic zero, with $[D,x]=1$. A pair $P,Q$ satisfying $[Q,P]=1$ defines an endomorphism. Write $B=k\langle P,Q\rangle$, use total Bernstein degree, and set $r=\deg P$. The bounded adjoint criterion reduces generation to two equalities

$$
A=B\quad\Longleftrightarrow\quad
(\mathrm{ad}\,P)^{r+1}(x)=(\mathrm{ad}\,P)^{r+1}(D)=0 .
$$

Here $\mathrm{ad}\,P$ sends $a$ to $Pa-aP$. Lean verifies this equivalence internally. The two vanishings still need proof for every unit pair. A finite search alone cannot supply that proof without an independent degree bound.

## Why the exponent suffices

Write $\delta=\mathrm{ad}\,P$. For any nonzero $T$ of degree $m$ killed by some power of $\delta$, let $j$ be the last index with $\delta^jT\ne0$. Then $j\le rm$. To see this, assume $j,m>0$. Heights add under products by the iterated Leibniz rule, since the algebra is a domain in characteristic zero. Consider the elements

$$
P^a T^b \delta^{j-i}T,\qquad a,b\ge0,\quad 0\le i<j.
$$

Their heights $bj+i$ determine $b,i$. At fixed height the last nonzero derivatives have distinct degrees as $a$ varies, since Bernstein degrees add under multiplication. Applying the largest height in any finite relation proves independence. For $ra+mb\le n$ these elements have degree at most $n+C$ for a fixed $C$. Counting lattice points gives $jn^2/(2rm)+O(n)$ independent elements in a space of dimension $n^2/2+O(n)$. Thus $j\le rm$.

For a unit pair, $\ker\delta=k[P]$ by the [centralizer theorem](https://arxiv.org/abs/0912.5202). Inside $B$, $\delta$ differentiates normal polynomials in $Q$ with a minus sign. If $\delta T\in B$, integrate it there and subtract the primitive from $T$. The difference belongs to $k[P]$. Induction now gives $T\in B$ exactly when $\delta^{rm+1}T=0$. Apply this with $m=1$. The [earlier note](https://github.com/DaniilKi/a1-generation-test) discusses Bavula's criterion and single-vanishing variants. No priority claim is made here.

# What a failure would leave behind

Now work over $\mathbb C$. This section summarizes conditional hand arguments. It assumes the mixed polynomial frame, stabilization and rank results described below. Take ambient coordinates $X,D$ with $[D,X]=1$ making $P$ of order $r$ in $D$ with nonzero constant leading coefficient. Write $q=\deg Q$.

Filter the ambient algebra by $J_n=B A_{\le n}$. The successive quotients measure what the next degree adds after allowing arbitrary left multiplication by $B$. The proposed stabilization result gives stabilization by right multiplication by $X$ from $n=r+q-1$, improved to $r+q-1-\lfloor q/r\rfloor$ when $2\le r\le q$. Stabilization allows a persistent nonzero quotient. Vanishing would give finite generation and hence generation under the finite-extension theorem.

In the mixed polynomial frame put $u=L_P$, $t=R_X$. For nonzero $y$ take the column determinant $D_y$ of $y,Qy,\ldots,Q^{r-1}y$. Let $N$ be the division index and $w_Q$ the stable rank over $\mathbb C[Q]$. Here $N$ is the dimension of the ambient division ring over the image division ring. The proposed determinant identity is

$$
b(y)=(\deg_t D_y,\deg_u \mathrm{lc}_t D_y),\qquad
b(Qy)-b(y)=(N,w_Q).
$$

Take the leading coefficient in $t$ **first**. On these inputs a proper image requires $w_Q\ge2$. An upper bound of one on the second increment for even one nonzero $y$ per pair would settle this route. R836 supplies another proof of the determinant calculation in characteristic zero. Earlier structural inputs still matter.

# What the second differentiation tests

Right multiplication supplies $\delta=-R_D$, commuting with the left action of $B$ and satisfying $[\delta,t]=1$. For a finite presentation over $B[t]$ with generators $e_j$ and relations $\sum_j h_{ij}e_j=0$, differentiation forces one common solution

$$
\sum_j h_{ij}(c)v_j=-\sum_j h'_{ij}(c)e_j\quad\text{for every }i .
$$

Assume the module is torsion-free over $\mathbb C[t]$ and every closed fibre is nonzero with only scalar endomorphisms. Take $c$ transcendental over a finitely generated field of presentation coefficients. The following hand argument shows this one system suffices. Descend the solution to the generic field and clear denominators. At a denominator root the numerator tuple defines a fibre endomorphism. Subtract its scalar multiple of the generator tuple and divide by the linear factor. Torsion-freeness permits cancellation. Repeating gives a global solution, and the product rule descends through all relations.

For actual ambient operators the derivative already exists. A contradiction requires a further estimate showing that positive stable rank would prevent this same solution. A synthetic family has such a gap, with minimum nonzero image weight $6g(g-1)+1+2g$ for $g\ge2$. Its filtration has not been transferred to arbitrary reconstruction modules. The repeated-root test also changes its polynomial $f_a$ with the energy $a$. It does not put infinitely many roots in one fixed determinant.

# Status and scope

The internal audit (R837) inventoried 1,182 historical Lean paths. Of 498 selected historical modules, 478 used source-matched caches and 20 were rebuilt. Five new modules brought the audit to 503. It inspected 31,630 theorem declarations, including generated declarations, with no unexpected axiom dependencies. The master import closure includes 116 historical modules. This is a dependency audit with selective rebuilding.

The audit covers the wider project. This update does not distribute the full Lean development. The bounded adjoint equivalence is unconditional in the stated setting. The reverse shifted-commutator route still takes a reconstruction frame, estimates and a finite-generation implication as hypotheses. The deformation proof has Lean components and internal hand reviews. Neither a complete formalization of the geometric inputs nor outside specialist verification is claimed.

The strongest consequence if the missing estimate holds would be unrestricted generation. The present result isolates what would need proving, independently of how many cases have been checked. The public [December 9 update](https://github.com/DaniilKi/mathematics-research-notes/tree/5983f4e8be8810bdfb1cee05be6da2451304f141/papers/a1-research-update) and [one-derivation paper](https://github.com/DaniilKi/a1-generation-test) provide earlier context. The author directed AI research agents from OpenAI and Anthropic. Review has been internal.
