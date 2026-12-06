"""Item 10 (independent replay of the period residues S_k, many points).
Usage: python -X utf8 verify_points.py [pstar.json|pstar2.json] [KMAX] [NPOINTS] [PRIME]
(PRIME optional, default 67108859; round 2 also ran 67108763. It must be a prime p < 2^26 with p = 2 mod 3 and
 p = 2,3 or 4 mod 5, so that p-1 is prime to 15 and every element has a unique 15th root.)

Independent of pdolib/common/verify_series in these respects:
  * the 15th root alpha of h = u^3 (u^2-1)^21 is an honest Taylor jet at u0 (p-1 prime to 15, so every
    element has a unique 15th root); no twisted derivative, no formula for ell = alpha'/alpha is used;
  * operators are arrays of jets with ordinary Leibniz rule  (a D^i)(b D^j) = sum_t C(i,t) a b^(t) D^(i+j-t);
  * W is solved level by level from W^15 = P by full recomputation of the truncated power;
  * arithmetic mod the prime p = 67108859 with numpy int64 (different prime and library from verify_series);
  * the comparison is res_D(W^k)(u0) / alpha(u0)^k  against  S_k(u0) of the exact rational function
    produced by the main code, at NPOINTS points u0 = 2,3,... : the numerator of S_k has degree <= 122, so
    agreement at >= 130 points shows N_k mod p is the same polynomial (S_k = N_k / (u^A L^B)).
Prints PASS/FAIL."""
import sys, json, time
import numpy as np
from fractions import Fraction
sys.path.insert(0, "orig")
from common import *   # exact main-code S_k (only used for the comparison)

p = int(sys.argv[4]) if len(sys.argv) > 4 else 67108859
FILE = sys.argv[1] if len(sys.argv) > 1 else "orig/pstar.json"
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 16
NPTS = int(sys.argv[3]) if len(sys.argv) > 3 else 140
T = 40
M = KMAX + 1
assert p < 2 ** 26 and p % 3 == 2 and p % 5 in (2, 3, 4)
from sympy import isprime
assert isprime(p)
e15 = pow(15, -1, p - 1)
inv = lambda a: pow(int(a) % p, -1, p)
print("file", FILE, "KMAX", KMAX, "points", NPTS, "prime", p, "jet length", T)

def smul(a, b): return np.convolve(a, b)[:T] % p
def sder(a): return np.concatenate([(np.arange(1, T) * a[1:]) % p, [0]]).astype(np.int64)
def sinv(a):
    r = np.zeros(T, dtype=np.int64); r[0] = inv(a[0])
    for n in range(1, T):
        s = int(np.dot(a[1:n + 1], r[n - 1::-1][:n])) % p
        r[n] = (-s * int(r[0])) % p
    return r
def spow(g, a_num, a_den):
    """g^(a_num/a_den) for g[0] = 1 (series), a = a_num/a_den mod p"""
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

Pd = json.load(open(FILE))["P"]
Pco = {}
for j, v in Pd.items():
    cs = []
    for s in v["N"]:
        a, _, b = s.partition("/")
        den = int(b) if b else 1
        assert den % p != 0, "prime divides a denominator: choose another"
        cs.append(int(a) % p * inv(den) % p)
    Pco[int(j)] = cs

def poly_jet(cs, u0):
    r = np.zeros(T, dtype=np.int64)
    lin = np.zeros(T, dtype=np.int64); lin[0] = u0 % p; lin[1] = 1
    for c in reversed(cs):
        r = smul(r, lin); r[0] = (r[0] + c) % p
    return r

def residues(u0):
    t1 = np.zeros(T, dtype=np.int64); t1[0] = u0 % p; t1[1] = 1
    one = np.zeros(T, dtype=np.int64); one[0] = 1
    L = (smul(t1, t1) - one) % p
    h = smul(smul(smul(t1, t1), t1), one)
    for _ in range(21): h = smul(h, L)
    h0 = int(h[0]); assert h0 != 0
    a0 = pow(h0, e15, p); assert pow(a0, 15, p) == h0
    g = (h * inv(h0)) % p
    alpha = (spow(g, 1, 15) * a0) % p
    ainv14 = sinv(alpha)
    a14 = one.copy()
    for _ in range(14): a14 = smul(a14, alpha)
    inv15a14 = (sinv(a14) * inv(15)) % p
    Pj = {j: poly_jet(cs, u0) for j, cs in Pco.items()}
    r = [alpha]
    def mulW(A, ka, r, Mx, derivs):
        out = [np.zeros(T, dtype=np.int64) for _ in range(Mx + 1)]
        for d, ad in enumerate(A):
            if d > Mx: break
            if not ad.any(): continue
            for e in range(0, min(len(r), Mx - d + 1)):
                for t in range(0, Mx - d - e + 1):
                    cf = gb(ka - d, t)
                    if cf == 0: continue
                    out[d + e + t] = (out[d + e + t] + cf * smul(ad, derivs[e][t])) % p
        return out
    def derivlist(r, Mx):
        L_ = []
        for e, re_ in enumerate(r):
            lst = [re_]
            for t in range(Mx): lst.append(sder(lst[-1]))
            L_.append(lst)
        return L_
    for m in range(1, M + 1):
        rr = r + [np.zeros(T, dtype=np.int64)]
        dv = derivlist(rr, m)
        pw = list(rr); ka = 1
        for k in range(2, 16):
            pw = mulW(pw, ka, rr, m, dv) if False else mulW(pw + [np.zeros(T, dtype=np.int64)] * max(0, m + 1 - len(pw)), ka, rr, m, dv)
            ka += 1
        got = pw[m]
        tgt = Pj.get(15 - m, np.zeros(T, dtype=np.int64))
        rm = smul(inv15a14, (tgt - got) % p)
        r.append(rm)
    # W^k residues
    dv = derivlist(r, M)
    out = {}
    pw = list(r) + [np.zeros(T, dtype=np.int64)] * 0
    ka = 1
    out[1] = pw[2] if len(pw) > 2 else None   # deficit 2 of W^1 is D^{-1}
    for k in range(2, KMAX + 1):
        pw = mulW(pw + [np.zeros(T, dtype=np.int64)] * max(0, M + 1 - len(pw)), ka, r, M, dv)
        ka += 1
        out[k] = pw[k + 1]
    # S_k(u0) = res / alpha^k
    res = {}
    ak = one.copy()
    for k in range(1, KMAX + 1):
        ak = smul(ak, alpha)
        res[k] = smul(out[k], sinv(ak))
    return res

t0 = time.time()
Pq, _ = load_P(FILE)
_, Wk = root_tower(ctx, Pq, M, kmax=max(KMAX, 15))
Sx = {k: Wk[k][k + 1] for k in range(1, KMAX + 1)}
print("main code S_k computed (%.1fs); degrees:" % (time.time() - t0), {k: Sx[k].N.degree() for k in Sx})
def mod_eval(Sq, u0):
    N = Sq.N.coeffs()
    num = 0
    for c in reversed(N):
        num = (num * u0 + int(c.p) % p * inv(int(c.q))) % p
    den = pow(u0, Sq.A, p) * pow((u0 * u0 - 1) % p, Sq.B, p) % p
    return num * inv(den) % p if den else None
bad = 0; used = 0; u0 = 1
maxdeg = max(S.N.degree() for S in Sx.values())
while used < NPTS:
    u0 += 1
    if (u0 * u0 - 1) % p == 0: continue
    res = residues(u0)
    for k in range(1, KMAX + 1):
        exact = 0 if Sx[k].iszero() else mod_eval(Sx[k], u0)
        if int(res[k][0]) != exact:
            bad += 1
            print("MISMATCH k=%d u0=%d" % (k, u0))
    used += 1
    if used % 10 == 0: print("  points done", used, "bad", bad, "time %.0fs" % (time.time() - t0), flush=True)
print("max numerator degree", maxdeg, "points used", used, "mismatches", bad)
ok = (bad == 0 and used > maxdeg + 5)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
