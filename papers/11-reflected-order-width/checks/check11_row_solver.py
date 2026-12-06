"""Note 11, independent exact solver in the row model.

Operators Q = sum_i a^i q_i(Theta) act on e_n = a^n by Q e_n = sum_i q_i(n) e_{n+i}.
P = Theta^m + (a^d - a^-d) Theta has rows p_0 = z^m, p_d = z, p_{-d} = -z.
Row s of [Q,P] = QP - PQ:   sum_j  q_{s-j}(z+j) p_j(z)  -  p_j(z+s-j) q_{s-j}(z).
Matching radius H: rows s = -H..H of [Q,P]-1 vanish identically (checked at enough integer points z).

Unknowns: coefficients of q_i, |i| <= w, deg q_i <= r.  Exact linear algebra over Q (python-flint).
Verified for several (m,d,H):
   least r (with unrestricted width)    == k(m-1),      k = floor(H/d)
   least w (with unrestricted order)    == (k+1) d
   a reflection-symmetric solution (q_{-i}(z) = q_i(-z)) exists at (r,w) = (k(m-1),(k+1)d)  [single operator attains both]
Also the first-order family P_1 = (a^d-a^-d)Theta + c H_d of Section 5: order 0 and width d(2 floor(H/(2d)) + 1).
"""
import sys
from flint import fmpq_mat, fmpq


def prow(m, d, extra=None):
    # rows of P as dict shift -> (function z -> value)
    return {0: lambda z: z ** m, d: lambda z: z, -d: lambda z: -z}


def build(prows, H, r, w, sym=False, extra_deg=0):
    idx = {}
    for i in range(-w, w + 1):
        for e in range(r + 1):
            idx[(i, e)] = len(idx)
    Z = r + max(0, extra_deg) + 6
    eqs = []
    for s in range(-H, H + 1):
        for z in range(Z + 1):
            row = {}
            for j, pj in prows.items():
                i = s - j
                if abs(i) > w:
                    continue
                for e in range(r + 1):
                    c = pj(z) * (z + j) ** e - pj(z + s - j) * z ** e
                    if c:
                        row[idx[(i, e)]] = row.get(idx[(i, e)], 0) + c
            eqs.append((row, 1 if s == 0 else 0))
    nrow = len(eqs)
    extra = []
    if sym:     # q_{-i}(z) = q_i(-z): coefficient e of q_{-i} equals (-1)^e coefficient of q_i
        for i in range(1, w + 1):
            for e in range(r + 1):
                extra.append(({idx[(-i, e)]: 1, idx[(i, e)]: -((-1) ** e)}, 0))
        # i = 0: q_0(z) = q_0(-z)  (even)
        for e in range(1, r + 1, 2):
            extra.append(({idx[(0, e)]: 1}, 0))
    allq = eqs + extra
    M = fmpq_mat(len(allq), len(idx))
    A = fmpq_mat(len(allq), len(idx) + 1)
    for k, (row, rhs) in enumerate(allq):
        for c, v in row.items():
            M[k, c] = fmpq(v)
            A[k, c] = fmpq(v)
        A[k, len(idx)] = fmpq(rhs)
    return M, A


def solvable(prows, H, r, w, sym=False):
    M, A = build(prows, H, r, w, sym)
    return M.rank() == A.rank()


def min_order(prows, H, w, rmax):
    for r in range(rmax + 1):
        if solvable(prows, H, r, w):
            return r


def min_width(prows, H, r, wmax):
    for w in range(wmax + 1):
        if solvable(prows, H, r, w):
            return w


if __name__ == "__main__":
    cases = [(2, 1, 0), (2, 1, 1), (2, 1, 3), (4, 1, 2), (4, 2, 5), (2, 2, 3), (4, 2, 4), (2, 3, 7), (6, 1, 2), (4, 3, 4)]
    print("parameters: (m,d,H) in", cases)
    for (m, d, H) in cases:
        k = H // d
        pr = prow(m, d)
        wbig = (k + 2) * d + 2
        rbig = k * (m - 1) + 3
        r_min = min_order(pr, H, wbig, rbig)
        w_min = min_width(pr, H, rbig, wbig)
        assert r_min == k * (m - 1), ("order", m, d, H, r_min, k * (m - 1))
        assert w_min == (k + 1) * d, ("width", m, d, H, w_min, (k + 1) * d)
        assert solvable(pr, H, k * (m - 1), (k + 1) * d), ("both at once", m, d, H)
        assert solvable(pr, H, k * (m - 1), (k + 1) * d, sym=True), ("symmetric both", m, d, H)
        print("m=%d d=%d H=%d k=%d: least order %d (= k(m-1)), least width %d (= (k+1)d), both attained at once; "
              "symmetric (reflected) solution exists" % (m, d, H, k, r_min, w_min))
    # first order family: P1 = (a^d - a^-d) Theta + c H_d  (rows: p_d = z + c, p_{-d} = -z + c), c in {0, 1, -3/2}
    for c in (0, 1, fmpq(-3, 2)):
        for d in (1, 2):
            for H in (0, 1, 2, 3, 5):
                pr = {d: (lambda z, c=c: z + c), -d: (lambda z, c=c: -z + c)}
                wexp = d * (2 * (H // (2 * d)) + 1)
                wbig = wexp + 2 * d + 2
                assert min_order(pr, H, wbig, 2) == 0, ("order0", c, d, H)
                assert min_width(pr, H, 0, wbig) == wexp, ("width", c, d, H, min_width(pr, H, 0, wbig), wexp)
    print("first-order family: order 0 suffices, least width d(2 floor(H/2d)+1) for c in {0,1,-3/2}, d in {1,2}, H in {0,1,2,3,5}")
    print("RESULT: PASS")
