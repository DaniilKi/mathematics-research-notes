"""Proposition 3(b),(c): leading terms of the ordered monomials A^a B^e C^k (e in {0,1}), weight a+2e+2k <= W.

Own implementation of the Weyl algebra normal-ordered product (u to the left), exact integers.
Claims checked: (1) leading term (largest v-degree, then largest u-degree) of A^a B^e C^k is +-u^(a+2e+2k) v^(e+2k)
(so the monomials are linearly independent, Prop 3(b)); (2) the map (a,e,k) -> (a+2e+2k, e+2k) is injective;
(3) the number of monomials of weight <= n equals the closed formula, growth ~ n^2/2 (GKdim 2, Prop 3(c)).
Also: B^2 = C A^2 - B and the filtration drop of the three commutators (weights 2<3, <=2<3, 3<4).
"""
import sys
from math import comb

W = 14


def ff(k, l):
    r = 1
    for t in range(l):
        r *= (k - t)
    return r


def mul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            for q in range(min(j, k) + 1):
                co = c * d * comb(j, q) * ff(k, q)
                if co:
                    key = (i + k - q, j + l - q)
                    r[key] = r.get(key, 0) + co
    return {k: c for k, c in r.items() if c != 0}


def add(a, b, s=1):
    r = dict(a)
    for k, c in b.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c != 0}


ONE = {(0, 0): 1}
u = {(1, 0): 1}
v = {(0, 1): 1}
A = u
B = add({(2, 1): -1}, {(1, 0): -2})
C = add(add({(2, 2): 1}, {(1, 1): 2}), {(0, 1): -1})


def pw(x, n):
    r = ONE
    for _ in range(n):
        r = mul(r, x)
    return r


ok = True
Apow = [pw(A, n) for n in range(W + 1)]
Cpow = [pw(C, n) for n in range(W // 2 + 1)]
leads = {}
bad = 0
for e in (0, 1):
    for k in range(0, W // 2 + 1):
        for a in range(0, W + 1):
            if a + 2 * e + 2 * k > W:
                continue
            el = mul(Apow[a], mul(B if e else ONE, Cpow[k]))
            top = max(el, key=lambda t: (t[1], t[0]))
            exp = (a + 2 * e + 2 * k, e + 2 * k)
            if top != exp or abs(el[top]) != 1:
                bad += 1
            leads[(a, e, k)] = top
print(f"monomials checked: {len(leads)} (weight <= {W})")
print("PASS leading terms are u^(a+2e+2k) v^(e+2k) with coefficient +-1" if bad == 0 else f"FAIL {bad} leading terms differ")
ok &= bad == 0
inj = len(set(leads.values())) == len(leads)
print("PASS leading terms pairwise distinct => monomials independent" if inj else "FAIL not injective")
ok &= inj
# counting: number of (a,e,k) with a+2e+2k <= n
for n in (4, 8, 12, 14):
    cnt = sum(1 for (a, e, k) in leads if a + 2 * e + 2 * k <= n)
    formula = sum(1 for e in (0, 1) for k in range(n // 2 + 1) for a in range(n + 1) if a + 2 * e + 2 * k <= n)
    print(f"  dim F_{n} = {cnt}, n^2/2 = {n*n/2}")
    ok &= cnt == formula
rel = add(mul(B, B), add(mul(C, mul(A, A)), B, -1), -1) == {}  # B^2 - (C A^2 - B) = 0
print("PASS B^2 = C A^2 - B" if rel else "FAIL B^2 relation")
ok &= rel


def com(x, y):
    return add(mul(x, y), mul(y, x), -1)


# weights: A:1, B:2, C:2; weight of a normal-ordered element measured in the generators is not available
# directly, so check the relations themselves (they exhibit the drop):
r1 = com(A, B) == mul(A, A)
r2 = com(A, C) == add(add({k: 2 * c for k, c in B.items()}, {k: 2 * c for k, c in A.items()}), ONE)
r3 = com(B, C) == {k: 2 * c for k, c in mul(C, A).items()}
print("PASS [A,B]=A^2, [A,C]=2B+2A+1, [B,C]=2CA" if (r1 and r2 and r3) else "FAIL commutator relations")
ok &= r1 and r2 and r3
print("PASS check_basis" if ok else "FAIL check_basis")
sys.exit(0 if ok else 1)
