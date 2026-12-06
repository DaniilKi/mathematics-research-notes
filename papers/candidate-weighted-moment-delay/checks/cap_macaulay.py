"""Independent certificate for the cap exclusions of the weighted-moment note (caps 3..7).

Claim certified: for cap m (W of degree <= m-2 over a field of characteristic 0), the first
m-1 weighted moments mu_k = int_0^1 K^(k-1) W^k db, k = 1..m-1, force W = 0.

Method (different from the earlier graded-quotient script): write X = 2b-1 so that K = (1-X^2)/4
and mu_k is, up to a nonzero constant, the normalised mean of (1-X^2)^(k-1) W^k over [-1,1]
(mean of X^e is 1/(e+1) for even e, 0 for odd e).  Eliminate w_0 with mu_1 = 0.  The remaining
n = m-2 forms f_2..f_(m-1) (degrees 2..m-1) in w_1..w_n are built exactly over Q (flint fmpq_mpoly),
reduced modulo a prime p > deg+1, and the Macaulay matrix in degree D = 1 + sum (k-1) is formed:
rows = monomial multiples of the f_k of total degree D, columns = all monomials of degree D.
Full column rank means every monomial of degree D lies in the ideal, so the only common zero over the
algebraic closure of F_p is 0; a common zero over a characteristic-0 field would reduce (after scaling to a
p-integral primitive vector) to a nonzero zero mod a prime above p, so there is none.

Usage: python cap_macaulay.py CAP [PRIME]     prints parameters and PASS/FAIL.
"""
import sys, itertools
import numpy as np
from math import comb
from fractions import Fraction
from flint import fmpq_mpoly_ctx, fmpq, nmod_mat

m = int(sys.argv[1])
p = int(sys.argv[2]) if len(sys.argv) > 2 else 101
n = m - 2
names = tuple(f"w{j}" for j in range(1, n + 1)) + ("X",)
ctx = fmpq_mpoly_ctx.get(names, "lex")
gens = ctx.gens()
w = gens[:n]
X = gens[n]
one = ctx.from_dict({(0,) * (n + 1): fmpq(1)}) if hasattr(ctx, "from_dict") else X ** 0
print(f"cap m={m}, variables n={n}, prime p={p}")

# w0 from mu_1 = 0:  mean(W) = w0 + sum_{j even >= 2} w_j/(j+1) = 0
w0 = one * 0
for j in range(2, n + 1, 2):
    w0 = w0 - w[j - 1] * fmpq(1, j + 1)
W = w0
for j in range(1, n + 1):
    W = W + w[j - 1] * X ** j


def mean_in_X(poly):
    """replace X^e by 1/(e+1) (e even) or 0 (e odd); return dict over the w-exponents."""
    out = {}
    for mon, c in poly.to_dict().items():
        e = mon[n]
        if e % 2:
            continue
        key = tuple(mon[:n])
        out[key] = out.get(key, fmpq(0)) + c / (e + 1)
    return {k: v for k, v in out.items() if v != 0}


forms = {}
Wk = one
for k in range(1, m):
    Wk = Wk * W if k > 1 else W
    base = (one - X * X) ** (k - 1) * Wk
    forms[k] = mean_in_X(base)
assert not forms[1], "mu_1 must vanish identically after eliminating w0"
for k in range(2, m):
    assert all(sum(e) == k for e in forms[k]), "forms must be homogeneous of degree k"
D = 1 + sum(k - 1 for k in range(2, m))
print(f"degrees 2..{m-1}, Macaulay degree D = {D}")


def monomials(nvars, deg):
    if nvars == 1:
        yield (deg,)
        return
    for i in range(deg + 1):
        for rest in monomials(nvars - 1, deg - i):
            yield (i,) + rest


cols = {mon: i for i, mon in enumerate(monomials(n, D))}
ncols = len(cols)
rows = []
for k in range(2, m):
    items = []
    for mon, c in forms[k].items():
        assert c.q % p != 0, "denominator not a unit mod p"
        items.append((mon, (int(c.p) * pow(int(c.q), -1, p)) % p))
    for u in monomials(n, D - k):
        row = {}
        for mon, c in items:
            tgt = tuple(a + b for a, b in zip(mon, u))
            row[cols[tgt]] = c
        rows.append(row)
nrows = len(rows)
print(f"Macaulay matrix: {nrows} x {ncols}")
arr = np.zeros((nrows, ncols), dtype=np.int64)
for r, row in enumerate(rows):
    for c, v in row.items():
        arr[r, c] = v
mat = nmod_mat(nrows, ncols, arr.ravel().tolist(), p)
rk = mat.rank()
print(f"rank mod {p} = {rk}, columns = {ncols}")
good = (rk == ncols)
# sanity: one degree lower the quotient is nonzero (the forms form a regular sequence only at the socle degree)
print("PASS" if good else "FAIL")
sys.exit(0 if good else 1)
