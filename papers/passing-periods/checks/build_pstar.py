"""Construct P* : reflection-invariant order-15 operator passing periods 1..14 (exact).
Start: P_lambda = P_0 + lambda u^3 L K^6 D, lambda = 168/25 (period 1 exact).  For k = 2..14
add c_k(u) (L^2 D)^j, j = 14-k, with c_k polynomial of parity (-1)^j divisible by u^max(0,j-11).
c_k and a rational R_k are found by exact linear algebra: R'+k ell R = S_k + (k/15) c L^{2j}/h.
Output: pstar.json (coefficients of P*, and the c_k, R_k)."""
import json, sys, time
from pdolib import *

ctx = Ctx(3, 21)
c = fmpq(-27, 5488)


def pw(op, n):
    r = {0: Q(ONE)}
    for _ in range(n):
        r = ops_mul(ctx, r, op)
    return r


K = {2: Q(LL ** 3), 0: Q(fmpq_poly([-c]))}
Kc = ops_add(K, {0: Q(fmpq_poly([c / 2]))}, -1)
K6D = ops_mul(ctx, pw(K, 6), {1: Q(ONE)})
P0 = ops_left(Q(U ** 3), ops_mul(ctx, ops_mul(ctx, pw(K, 6), Kc), {1: Q(ONE)}))
lam = fmpq(168, 25)
Pcur = ops_add(P0, ops_left(Q(U ** 3 * LL * lam), K6D))
L2D = {1: Q(LL * LL)}


def L2Dpow(j):
    r = {0: Q(ONE)}
    for _ in range(j):
        r = ops_mul(ctx, r, L2D)
    return r


def template(k):
    j = 14 - k
    if k == 5:   # L D K^4  (order 9)
        return ops_left(Q(LL), ops_mul(ctx, {1: Q(ONE)}, pw(K, 4))) if False else ops_mul(ctx, {0: Q(LL)}, ops_mul(ctx, {1: Q(ONE)}, pw(K, 4)))
    if k == 10:  # K^2 (order 4)
        return pw(K, 2)
    return L2Dpow(j)


def period_residue(P, k):
    r, Wk = root_tower(ctx, P, k + 1)
    return Wk[k][k + 1]


repairs = {}
t0 = time.time()
for k in range(2, 15):
    j = 14 - k
    S = period_residue(Pcur, k)
    eps = (-1) ** k
    p0 = max(S.A, 3)
    p1 = max(S.B, 21 - 2 * j) + 1
    found = None
    for dR in range(0, 80):
        Rb = parity_basis_R(p0, p1, dR, eps)
        dc = dR + 44 - 4 * j
        gi = [i for i in range(max(0, j - 11), max(dc, 0) + 1) if (-1) ** i == (-1) ** j]
        T = template(k)
        top = T[j]
        cb = [Q(U ** i) * top * Q(ONE, 3, 21) * fmpq(-k, 15) for i in gi]
        cols = [x.d() + ctx.ell * x * k for x in Rb] + cb
        sol, nul = solve_columns(cols, S)
        if sol is not None:
            found = (dR, Rb, gi, sol, nul)
            break
    if found is None:
        print("k", k, "no solution"); sys.exit(1)
    dR, Rb, gi, sol, nul = found
    Rsol = Q(ZERO)
    for x, b in zip(sol[:len(Rb)], Rb):
        Rsol = Rsol + b * x
    cpoly = fmpq_poly([0])
    for x, i in zip(sol[len(Rb):], gi):
        cpoly = cpoly + x * U ** i
    rep = ops_left(Q(cpoly), template(k))
    Pold = Pcur
    Pcur = ops_add(Pcur, rep)
    # triangularity: all earlier residues unchanged, residue k changed by (k/15) c top / h
    r_new, W_new = root_tower(ctx, Pcur, k + 1)
    r_old, W_old = root_tower(ctx, Pold, k + 1)
    for kk in range(1, k):
        assert (W_new[kk][kk + 1] - W_old[kk][kk + 1]).iszero(), (k, kk)
    chg = W_new[k][k + 1] - W_old[k][k + 1]
    assert (chg - Q(cpoly) * template(k)[j] * Q(ONE, 3, 21) * fmpq(k, 15)).iszero()
    repairs[k] = (cpoly, Rsol)
    print("   c_k =", cpoly)
    print(f"k={k} j={j} dR={dR} nullity={nul} deg c={cpoly.degree()} t={time.time()-t0:.1f}", flush=True)

def ser(q):
    return {"N": [str(x) for x in q.N.coeffs()], "A": q.A, "B": q.B}
out = {"P": {str(j): ser(v) for j, v in Pcur.items()},
       "c": {str(k): [str(x) for x in repairs[k][0].coeffs()] for k in repairs}}
json.dump(out, open("pstar.json", "w"))
print("saved")
