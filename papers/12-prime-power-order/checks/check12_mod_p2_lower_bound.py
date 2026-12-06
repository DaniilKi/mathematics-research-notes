"""Note 12, Section 2: independent exact check of the first-digit lower bound (modulo p^2).

Claim (hand proof in the note): for the prescribed reduction M_p = (u, v - u^(2p-2) v^p) there is no lift (P,Q) modulo p^2
with [Q,P] = 1 (vu - uv = 1) in which both operators have v-order <= 2p-2; an order-(2p-1) pair exists.
(At p = 7: "at least thirteen modulo 49".)

Method here: lifts modulo p^2 are P = u + pX, Q = Q0 + pY with X, Y over F_p; [Q,P] = 1 mod p^2 is equivalent to the LINEAR
system over F_p    [Q0, X] + [Y, u] = f v^(p-1)    (Q0 = v - f v^p, f = u^(2p-2)),    (*)
because [Q0,u] = 1 - p f v^(p-1) exactly over Z.  We build the matrix of (*) on the monomial basis u^i v^j
(0 <= i <= D, 0 <= j <= r) for X and Y, with exact integer Weyl multiplication reduced mod p, and decide solvability by rank.
Bounded replay: u-degree cap D (the hand proof has no cap on u-degree); results for several D are printed.
"""
import sys
from math import comb
from flint import nmod_mat


def wmul(P, Q):
    out = {}
    for (a, b), x in P.items():
        for (c, d), y in Q.items():
            ff = 1
            for k in range(0, min(b, c) + 1):
                if k > 0:
                    ff *= (c - k + 1)
                key = (a + c - k, b - k + d)
                out[key] = out.get(key, 0) + x * y * comb(b, k) * ff
    return out


def comm(P, Q):
    A, B = wmul(P, Q), wmul(Q, P)
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) - v
    return {k: v for k, v in out.items() if v}


def solvable(p, r, D):
    f = {(2 * p - 2, 0): 1}
    Q0 = {(0, 1): 1, (2 * p - 2, p): -1}
    U = {(1, 0): 1}
    basis = [(i, j) for i in range(D + 1) for j in range(r + 1)]
    cols = []
    for (i, j) in basis:                       # unknown X: contributes [Q0, X]
        cols.append(comm(Q0, {(i, j): 1}))
    for (i, j) in basis:                       # unknown Y: contributes [Y, u]
        cols.append(comm({(i, j): 1}, U))
    rhs = {(2 * p - 2, p - 1): 1}
    keys = sorted({k for c in cols for k in c} | set(rhs))
    kidx = {k: n for n, k in enumerate(keys)}
    M = nmod_mat(len(keys), len(cols), [0] * (len(keys) * len(cols)), p)
    A = nmod_mat(len(keys), len(cols) + 1, [0] * (len(keys) * (len(cols) + 1)), p)
    for c, col in enumerate(cols):
        for k, v in col.items():
            M[kidx[k], c] = v % p
            A[kidx[k], c] = v % p
    for k, v in rhs.items():
        A[kidx[k], len(cols)] = v % p
    return M.rank() == A.rank(), len(keys), len(cols)


if __name__ == "__main__":
    print("parameters: primes p = 5, 7, 11; order caps r around 2p-2 / 2p-1; u-degree caps D")
    for p, Ds in ((5, (20, 40)), (7, (30, 45)), (11, (40,))):
        for r in (2 * p - 3, 2 * p - 2, 2 * p - 1):
            for D in Ds:
                ok, nr, nc = solvable(p, r, D)
                print("p=%d  order cap r=%d  u-degree cap D=%d  (%d equations, %d unknowns): %s"
                      % (p, r, D, nr, nc, "solvable" if ok else "NO SOLUTION"))
                if r <= 2 * p - 2:
                    assert not ok, ("lower bound violated", p, r, D)
                else:
                    assert ok, ("order 2p-1 should be attained", p, r, D)
    print("RESULT: PASS: no lift mod p^2 of order <= 2p-2, a lift of order 2p-1 exists (p = 5, 7, 11; bounded D)")
