"""Independent check of Theorem 1 (first interaction degree and multiplicity on a Cartesian grid).

Written from the statement of Theorem 1: grid X = prod X_i with |X_i| = n_i, polynomials of total degree <= d,
measurements = value and all mixed second derivatives d_i d_j (i<j) at every node.
Kernel K_d = {F : all measurements vanish}; U_d = additive polynomials sum f_i(x_i) in K_d.
Claim: dim K_d - dim U_d = 0 for d < T and equals the table value at d = T, with
 T = 2s, dim = C(m,2)(s-1) if m >= 2 axes have the minimal size s,
 T = 2s+1, dim = (k-1) + b(s-1) if the minimum is unique (b = number of axes of size s+1).
Implementation: symbolic polynomials and sympy differentiation to build the measurement rows, exact rank by
flint over Q, on UNEQUALLY spaced integer node sets (chosen at random) -- no use of the block formula.
Prints PASS/FAIL.
"""
import sys, random
from itertools import combinations, product
from math import comb
import sympy as sp
from flint import fmpq_mat, fmpz_mat

random.seed(3)


def monomials(k, d):
    def rec(k, d):
        if k == 1:
            for e in range(d + 1):
                yield (e,)
            return
        for e in range(d + 1):
            for rest in rec(k - 1, d - e):
                yield (e,) + rest
    return list(rec(k, d))


def kernel_dims(sizes, d, nodes):
    k = len(sizes)
    xs = sp.symbols(f"x0:{k}")
    mons = monomials(k, d)
    # measurement functionals as rows: coefficient of monomial after differentiation and evaluation
    def row_for(J, point):
        row = []
        for e in mons:
            val = sp.Integer(1)
            for i in range(k):
                ei = e[i]
                if i in J:
                    # derivative of x^ei
                    if ei == 0:
                        val = 0
                        break
                    val *= ei * sp.Integer(point[i]) ** (ei - 1)
                else:
                    val *= sp.Integer(point[i]) ** ei
            row.append(int(val))
        return row
    rows = []
    for point in product(*nodes):
        rows.append(row_for(set(), point))
        for i, j in combinations(range(k), 2):
            rows.append(row_for({i, j}, point))
    M = fmpz_mat(rows)
    kernel = len(mons) - M.rank()
    # additive part: unknowns = constant and pure powers x_i^p, p >= 1
    keep = [t for t, e in enumerate(mons) if sum(1 for v in e if v) <= 1]
    Madd = fmpz_mat([[r[t] for t in keep] for r in rows])
    additive = len(keep) - Madd.rank()
    return kernel - additive


def predicted(sizes):
    s = min(sizes); mcount = sizes.count(s); b = sizes.count(s + 1); k = len(sizes)
    if mcount >= 2:
        return 2 * s, comb(mcount, 2) * (s - 1)
    return 2 * s + 1, (k - 1) + b * (s - 1)


ok = True
cases = [(2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (4, 4), (2, 4), (3, 6), (2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3)]
for sizes in cases:
    sizes = list(sizes)
    T, mult = predicted(sizes)
    nodes = [sorted(random.sample(range(-9, 10), n)) for n in sizes]
    vals = {}
    for d in (T - 1, T):
        vals[d] = kernel_dims(sizes, d, nodes)
    good = vals[T - 1] == 0 and vals[T] == mult
    ok &= good
    print(f"sizes {sizes}, nodes {nodes}: dim(K_d/U_d) at d={T-1}: {vals[T-1]}, at d={T}: {vals[T]}; predicted 0 and {mult}  {'ok' if good else 'MISMATCH'}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
