"""Note 10, independent exact solver in the row model (not the dual/encoding calculation of the manuscript).

Model.  A = first Weyl algebra over Q, x^a D^b has weight a-b.  Acting on x^z (z a non-negative integer, then
extended polynomially in z) a weight-i operator Q_i = sum_b c_{i,b} x^{b+i} D^b acts by
    Q_i x^z = q_i(z) x^{z+i},   q_i(z) = sum_b c_{i,b} z(z-1)...(z-b+1),  b >= max(0,-i).
For multiplication by x^j:  [Q_i, x^j] x^z = (q_i(z+j) - q_i(z)) x^{z+i+j}.
The bracket with P = f(x) = sum_j a_j x^j has weight-w row  sum_j a_j (q_{w-j}(z+j) - q_{w-j}(z)).

Everything below is exact linear algebra over Q (python-flint fmpq_mat), by solving for the unknowns c_{i,b}.
Checks:
  (A) Section 7: for P = x^2+x^3, window W = [-h,u], the least order r for which the unit is matched is 2h+3.
  (B) Theorem 1: for several f and windows, the subspace of image rows of degree <= T for a large order cap has
      the same dimension for f and for x^s, s = gcd of positive exponents of f; s = 1 gives the full space.
Prints PASS/FAIL; exit status 1 on failure.
"""
import sys
from itertools import product
from math import gcd
from functools import reduce
from flint import fmpq_mat, fmpq


def falling(z, b):
    r = 1
    for k in range(b):
        r *= (z - k)
    return r


def build(f, W, r, R):
    """matrix of the map (c_{i,b}) -> (rows w in W evaluated at z=0..R) for position f = {exponent: coeff}."""
    lo, hi = W
    weights = sorted({w - j for w in range(lo, hi + 1) for j in f if j > 0})
    cols = [(i, b) for i in weights for b in range(max(0, -i), r + 1)]
    colidx = {c: k for k, c in enumerate(cols)}
    rows = [(w, z) for w in range(lo, hi + 1) for z in range(R + 1)]
    M = fmpq_mat(len(rows), max(len(cols), 1))
    for ri, (w, z) in enumerate(rows):
        for j, a in f.items():
            if j == 0:
                continue
            i = w - j
            for b in range(max(0, -i), r + 1):
                if (i, b) in colidx:
                    M[ri, colidx[(i, b)]] += fmpq(a) * (falling(z + j, b) - falling(z, b))
    return M, rows, cols


def solvable(M, rhs):
    Aug = fmpq_mat(M.nrows(), M.ncols() + 1)
    for i in range(M.nrows()):
        for j in range(M.ncols()):
            Aug[i, j] = M[i, j]
        Aug[i, M.ncols()] = rhs[i]
    return M.rank() == Aug.rank()


def min_order_unit(f, W, rmax):
    lo, hi = W
    for r in range(0, rmax + 1):
        R = r + 2          # image rows are polynomials of degree <= r-1, so r+2 sample points determine them
        M, rows, cols = build(f, W, r, R)
        rhs = [1 if w == 0 else 0 for (w, z) in rows]
        if solvable(M, rhs):
            return r
    return None


def image_dim_low_degree(f, W, r, T):
    """dim of {image rows of degree <= T}: dim(col space) + dim(V_T) - dim(col space + V_T)."""
    lo, hi = W
    R = r + T + 3
    M, rows, cols = build(f, W, r, R)
    nW = hi - lo + 1
    # V_T: tuples of polynomials (one per weight) of degree <= T, sample values at z = 0..R
    vecs = []
    for w in range(lo, hi + 1):
        l = max(0, -w)          # weight -l rows are the multiples of z(z-1)...(z-l+1)
        for d in range(T - l + 1):
            v = [fmpq(0)] * len(rows)
            for ri, (ww, z) in enumerate(rows):
                if ww == w:
                    v[ri] = fmpq(falling(z, l) * z ** d)
            vecs.append(v)
    V = fmpq_mat(len(rows), len(vecs))
    for k, v in enumerate(vecs):
        for i, x in enumerate(v):
            V[i, k] = x
    both = fmpq_mat(len(rows), M.ncols() + len(vecs))
    for i in range(len(rows)):
        for j in range(M.ncols()):
            both[i, j] = M[i, j]
        for k in range(len(vecs)):
            both[i, M.ncols() + k] = V[i, k]
    return M.rank() + V.rank() - both.rank(), V.rank()


if __name__ == "__main__":
    print("parameters: P=x^2+x^3 windows [-h,u], h=0..5, u in {0,1,3}; Theorem 1 tests below")
    f23 = {2: 1, 3: 1}
    for h in range(0, 6):
        for u in (0, 1, 3):
            r = min_order_unit(f23, (-h, u), 2 * h + 6)
            assert r == 2 * h + 3, (h, u, r)
    print("(A) minimal order for the unit is 2h+3 for h=0..5 and u in {0,1,3}   [matches Proposition, Section 7]")
    tests = [
        ({1: 1}, (-1, 1)),
        ({1: 1, 2: 1}, (-1, 1)),
        ({2: 1, 3: 1}, (-1, 1)),
        ({2: 1, 4: 1}, (-1, 1)),
        ({2: 1, 4: 1}, (-2, 2)),
        ({3: 1, 6: 2}, (-2, 2)),
        ({2: 1, 3: 1, 5: 1}, (-1, 1)),
        ({4: 1, 6: 1}, (-2, 1)),
    ]
    for f, W in tests:
        s = reduce(gcd, [j for j in f if j > 0])
        T = 3
        r = 2 * T + 4 + 2 * max(f)
        d_f, full = image_dim_low_degree(f, W, r, T)
        d_s, _ = image_dim_low_degree({s: 1}, W, r, T)
        status = "full" if d_f == full else "codim %d" % (full - d_f)
        print("f=%s window=%s s=%d: dim image(f)_{deg<=%d}=%d, dim image(x^s)=%d, whole target space dim=%d (%s)"
              % (f, W, s, T, d_f, d_s, full, status))
        assert d_f == d_s
        if s == 1:
            assert d_f == full
    print("RESULT: PASS")
