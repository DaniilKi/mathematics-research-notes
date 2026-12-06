"""Compute sigma(P), sigma(Q) in the normal form sum u^l Y^j and rewrite the negative levels as v^k h_k(Y)
(using u^-k G_k(Y) = q^{k(k-1)/2} v^k, Lemma 1), giving explicit words W_P, W_Q in u, v, Y with no u^-1.
Prints the words (for the Lean file) and checks the rewriting by re-expanding in the normal form (own multiplication)."""
import sympy as sp
q, b, t, Y = sp.symbols('q beta t Y')
eps = 1 - q; th = 1 / eps
def addto(r, k, v):
    r[k] = sp.cancel(r.get(k, 0) + v)
    if r[k] == 0: del r[k]
def nmul(A, B):
    r = {}
    for (a, i), c in A.items():
        for (c2, j), e in B.items(): addto(r, (a + c2, i + j), c * e * q ** (i * c2))
    return r
def sigma(A):
    r = {}
    for (l, j), c in A.items():
        pol = {0: sp.Integer(1)}
        for i in range(j):
            new = {}
            for k, v in pol.items():
                addto(new, k, v); addto(new, k + 1, -v * eps * q ** (-i))
            pol = new
        for k, v in pol.items(): addto(r, (l - k, j), c * v)
    return r
def G(k): return sp.prod([Y + th * q ** i for i in range(k)])
P = {(1, 0): 1, (1, 1): b * t, (0, 1): -b / q, (1, 2): b}
Q = {(-1, 0): th, (-1, 1): 1, (0, 1): -th - q * t, (1, 1): q ** 2 / b, (0, 2): -(1 + q), (1, 2): q ** 2 * t, (1, 3): q ** 2}
def words(A):
    """return (nonneg part dict {(l,j):c}, neg part dict {(k,j): c} meaning c * v^k * Y^j)"""
    lev = {}
    for (l, j), c in A.items(): lev.setdefault(l, 0); lev[l] += c * Y ** j
    pos = {}; neg = {}
    for l, f in lev.items():
        if l >= 0:
            for (j,), c in sp.Poly(sp.cancel(f), Y).terms(): pos[(l, j)] = sp.cancel(c)
        else:
            k = -l
            h, rem = sp.div(sp.Poly(sp.expand(sp.cancel(f)), Y, domain=sp.QQ.frac_field(q, b, t)), sp.Poly(sp.expand(G(k)), Y, domain=sp.QQ.frac_field(q, b, t)))
            assert rem.is_zero
            ck = q ** sp.Rational(k * (k - 1), 2)       # u^-k G_k = q^{k(k-1)/2} v^k
            for (j,), c in h.terms(): neg[(k, j)] = sp.cancel(c * ck)
    return pos, neg
def show(name, pos, neg):
    print(name, "positive part:")
    for k in sorted(pos): print("   u^%d Y^%d :" % k, sp.factor(pos[k]))
    print(name, "negative part (coefficient of v^k Y^j):")
    for k in sorted(neg): print("   v^%d Y^%d :" % k, sp.factor(neg[k]))
def check(pos, neg, target):
    V = {(-1, 0): th, (-1, 1): sp.Integer(1)}
    vp = [{(0, 0): sp.Integer(1)}]
    for _ in range(3): vp.append(nmul(vp[-1], V))
    tot = dict(pos)
    for (k, j), c in neg.items():
        term = nmul(vp[k], {(0, j): sp.Integer(1)})
        for kk, vv in term.items(): addto(tot, kk, c * vv)
    diff = dict(tot)
    for kk, vv in target.items(): addto(diff, kk, -vv)
    return diff == {}
for name, X in (("sigma P", P), ("sigma Q", Q)):
    S = sigma(X)
    pos, neg = words(S)
    show(name, pos, neg)
    print("  rewriting check (sum equals sigma):", check(pos, neg, S))
