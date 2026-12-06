"""Remark 6.1 (referee finding 6): X^i G^j has leading term c u^(2i+3j) v^(i+2j) in A_1,
so the X^i G^j are independent and S = <X,G> is the Ore extension with the single relation
[G,X]=X^2-4.  Exact arithmetic: A_1 elements are dicts {(a,b): coeff} for u^a v^b (normal order),
v^b u^c = sum_k binom(b,k) c!/(c-k)! u^(c-k) v^(b-k)."""
from fractions import Fraction
from math import comb, factorial
N = 8
def mul(P, Q):
    R = {}
    for (a, b), c1 in P.items():
        for (c, d), c2 in Q.items():
            for k in range(min(b, c) + 1):
                co = c1 * c2 * comb(b, k) * (factorial(c) // factorial(c - k))
                key = (a + c - k, b - k + d)
                R[key] = R.get(key, 0) + co
    return {k: v for k, v in R.items() if v != 0}
def add(P, Q, s=1):
    R = dict(P)
    for k, v in Q.items():
        R[k] = R.get(k, 0) + s * v
    return {k: v for k, v in R.items() if v != 0}
one = {(0, 0): 1}
X = {(2, 1): 4, (1, 0): 6, (0, 0): -2}
A = {(1, 0): 1}
Cc = {(2, 2): 1, (1, 1): 2, (0, 1): -1}
CX = add(mul(Cc, X), mul(X, Cc), -1)
G = {k: Fraction(v, 2) for k, v in CX.items()}
rel = add(mul(G, X), mul(X, G), -1)
assert rel == add(mul(X, X), {(0, 0): 4}, -1), "relation [G,X]=X^2-4 fails"
def power(P, n):
    R = one
    for _ in range(n):
        R = mul(R, P)
    return R
seen = {}
for i in range(N):
    for j in range(N):
        W = mul(power(X, i), power(G, j))
        top = max(W, key=lambda k: (k[1], k[0]))
        assert top == (2 * i + 3 * j, i + 2 * j), (i, j, top)
        assert top not in seen
        seen[top] = (i, j)
print("parameters: i,j <", N, "; relation [G,X]=X^2-4 verified; leading terms distinct and equal (2i+3j, i+2j)")
print("PASS check_ore")
