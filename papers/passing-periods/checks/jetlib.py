"""Jet arithmetic mod p for pseudodifferential operators (used by test_triangularity.py).
Operators: dict order -> polynomial coefficient list (mod p) for a differential operator P of order n with
leading coefficient h(u).  residue_jets(P, n, u0, K) returns {k: jet of S_k = res(W^k)/alpha^k at u0}, where
W^n = P, W = alpha D + ..., alpha^n = h, computed with honest jets of alpha (p-1 prime to n).
Only for n = 15 here (prime p with gcd(p-1,15) = 1)."""
import numpy as np
p = 67108859
T = 40
assert p % 3 == 2 and p % 5 in (2, 3, 4)
inv = lambda a: pow(int(a) % p, -1, p)
def smul(a, b): return np.convolve(a, b)[:T] % p
def sder(a): return np.concatenate([(np.arange(1, T) * a[1:]) % p, [0]]).astype(np.int64)
def sinv(a):
    r = np.zeros(T, dtype=np.int64); r[0] = inv(a[0])
    for n in range(1, T):
        s = int(np.dot(a[1:n + 1], r[n - 1::-1][:n])) % p
        r[n] = (-s * int(r[0])) % p
    return r
def spow(g, a_num, a_den):
    a = a_num * inv(a_den) % p
    y = np.zeros(T, dtype=np.int64); y[0] = 1
    for n in range(1, T):
        s = 0
        for i in range(1, n + 1):
            s += ((a * i - (n - i)) % p) * int(g[i]) % p * int(y[n - i]) % p
        y[n] = s % p * inv(n) % p
    return y
def gb(i, t):
    num = 1
    for s in range(t): num *= (i - s)
    den = 1
    for s in range(1, t + 1): den *= s
    return (num // den) % p
def poly_jet(cs, u0):
    r = np.zeros(T, dtype=np.int64)
    lin = np.zeros(T, dtype=np.int64); lin[0] = u0 % p; lin[1] = 1
    for c in reversed(cs):
        r = smul(r, lin); r[0] = (r[0] + c) % p
    return r
def zero(): return np.zeros(T, dtype=np.int64)
def mulW(A, ka, r, Mx, derivs):
    out = [zero() for _ in range(Mx + 1)]
    for d, ad in enumerate(A):
        if d > Mx: break
        if not ad.any(): continue
        for e in range(0, min(len(r), Mx - d + 1)):
            for t in range(0, Mx - d - e + 1):
                cf = gb(ka - d, t)
                if cf:
                    out[d + e + t] = (out[d + e + t] + cf * smul(ad, derivs[e][t])) % p
    return out
def derivlist(r, Mx):
    L_ = []
    for re_ in r:
        lst = [re_]
        for t in range(Mx): lst.append(sder(lst[-1]))
        L_.append(lst)
    return L_
def residue_jets(P, u0, K):
    """P: dict order(0..15) -> coefficient list mod p; P[15] = h."""
    n = 15; M = K + 1
    Pj = {j: poly_jet(cs, u0) for j, cs in P.items()}
    h = Pj[15]; h0 = int(h[0]); assert h0 % p
    e15 = pow(15, -1, p - 1)
    a0 = pow(h0, e15, p); assert pow(a0, 15, p) == h0
    alpha = (spow((h * inv(h0)) % p, 1, 15) * a0) % p
    one = zero(); one[0] = 1
    a14 = one.copy()
    for _ in range(14): a14 = smul(a14, alpha)
    inv15a14 = (sinv(a14) * inv(15)) % p
    r = [alpha]
    for m in range(1, M + 1):
        rr = r + [zero()]
        dv = derivlist(rr, m)
        pw = list(rr); ka = 1
        for k in range(2, 16):
            pw = mulW(pw + [zero()] * max(0, m + 1 - len(pw)), ka, rr, m, dv); ka += 1
        tgt = Pj.get(15 - m, zero())
        r.append(smul(inv15a14, (tgt - pw[m]) % p))
    dv = derivlist(r, M)
    out = {1: r[2]}
    pw = list(r); ka = 1
    for k in range(2, K + 1):
        pw = mulW(pw + [zero()] * max(0, M + 1 - len(pw)), ka, r, M, dv); ka += 1
        out[k] = pw[k + 1]
    res = {}; ak = one.copy()
    for k in range(1, K + 1):
        ak = smul(ak, alpha)
        res[k] = smul(out[k], sinv(ak))
    return res, alpha, h
