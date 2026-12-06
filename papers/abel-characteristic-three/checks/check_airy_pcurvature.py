"""Exact check: characteristic polynomial of D^p on A/A(D^r - a^n) in characteristic p.

Module M = A/A P, A = F_p[a]<D>, [D,a]=1, P = D^r - a^n, free over F_p[a] on 1, D, ..., D^(r-1).
D acts by D*(f D^j) = f' D^j + f D^(j+1), with f D^r = f a^n.  We compute the matrix of D^p
(entries in F_p[a]) and its characteristic polynomial in W, and compare with W^r - a^(n p).
Prints parameters, PASS/FAIL, exits non-zero on failure.  Also lists cases with p | r+n.
"""
import sys, itertools
from sympy import symbols, Poly, GF, Matrix, eye, zeros, expand, diff

a, W = symbols('a W')

def charpoly_dp(p, r, n):
    dom = GF(p)
    def P(e): return Poly(e, a, domain=dom)
    an = P(a**n)
    # element: list of r Poly's (coefficients of D^0..D^(r-1))
    def apply_D(vec):
        out = [P(0) for _ in range(r)]
        for j, f in enumerate(vec):
            out[j] = out[j] + f.diff(a)
            if j + 1 < r:
                out[j+1] = out[j+1] + f
            else:
                out[0] = out[0] + f * an
        return out
    cols = []
    for j in range(r):
        vec = [P(0) for _ in range(r)]
        vec[j] = P(1)
        for _ in range(p):
            vec = apply_D(vec)
        cols.append(vec)
    M = Matrix(r, r, lambda i, j: cols[j][i].as_expr())
    cp = (W*eye(r) - M).det(method='berkowitz')
    cp = Poly(expand(cp), W, a, modulus=p)
    return cp

fails = []
print("PARAMETERS: p in {3,5,7}; r in 1..4; n in 1..6; target W^r - a^(n p)")
count = 0
cases_bad = []
for p in (3, 5, 7):
    for r in range(1, 5):
        for n in range(1, 7):
            cp = charpoly_dp(p, r, n)
            target = Poly(W**r - a**(n*p), W, a, modulus=p)
            ok = (cp - target).is_zero
            if (r + n) % p != 0:
                count += 1
                if not ok:
                    fails.append((p, r, n))
            else:
                cases_bad.append((p, r, n, cp.as_expr()))
print("cases with p not dividing r+n checked:", count, "failures:", fails)
print("cases with p | r+n (not covered by the theorem), characteristic polynomial found:")
for p, r, n, e in cases_bad[:12]:
    print("  p=%d r=%d n=%d : %s" % (p, r, n, e))
if fails:
    print("FAIL"); sys.exit(1)
print("PASS")
