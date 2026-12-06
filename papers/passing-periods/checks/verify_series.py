"""Independent check of the period residues S_k (k=1..16) of P*.
Different data structure (truncated Taylor series at u0 with coefficients mod a prime), a
different algorithm (full recomputation of the truncated 15th power at every level), and no
code shared with pdolib except the stored coefficients of P* and a final comparison with the
exact rational S_k evaluated at u0.  Prints PASS or FAIL."""
import sys, json, os
from common import *

p = (1 << 61) - 1
T = 34
u0 = 3
inv = lambda a: pow(a % p, p - 2, p)

def frac(x):  # fmpq or str -> mod p
    return int(x.p) % p * inv(int(x.q)) % p

def smul(a, b):
    r = [0] * T
    for i, x in enumerate(a):
        if x:
            for j in range(T - i):
                r[i + j] = (r[i + j] + x * b[j]) % p
    return r
def sadd(a, b): return [(x + y) % p for x, y in zip(a, b)]
def sscale(a, s): return [x * s % p for x in a]
def sder(a): return [(i + 1) * a[i + 1] % p for i in range(T - 1)] + [0]
def sinv(a):
    r = [0] * T; r[0] = inv(a[0])
    for n in range(1, T):
        s = sum(a[i] * r[n - i] for i in range(1, n + 1)) % p
        r[n] = (-s * r[0]) % p
    return r
def spoly(coeffs):  # polynomial in u -> series in t = u-u0 (Taylor shift by Horner)
    r = [0] * T
    for c_ in reversed(coeffs):
        r = smul(r, [u0 % p, 1] + [0] * (T - 2))
        r[0] = (r[0] + c_) % p
    return r

import os
Pd = json.load(open(os.environ.get("PFILE", "pstar.json")))
Pser = {}
for j, v in Pd["P"].items():
    assert v["A"] == 0 and v["B"] == 0
    cs = []
    for s in v["N"]:
        a, _, b = s.partition("/")
        cs.append(int(a) % p * inv(int(b) if b else 1) % p)
    Pser[int(j)] = spoly(cs)

tt = [u0 % p, 1] + [0] * (T - 2)
one = [1] + [0] * (T - 1)
Lser = sadd(smul(tt, tt), [p - 1] + [0] * (T - 1))
hser = smul(smul(smul(tt, tt), tt), one)
for _ in range(21): hser = smul(hser, Lser)
hinv = sinv(hser)
ell = sadd(sscale(sinv(tt), inv(5)), sscale(smul(tt, sinv(Lser)), 14 * inv(5) % p))
def dtw(s, f):
    r = sder(s)
    return sadd(r, sscale(smul(ell, s), f)) if f else r

def binom(i, t):
    num, den = 1, 1
    for s in range(t):
        num *= (i - s); den *= (s + 1)
    return num // den

def mul(A, eA, B, eB, cut):
    """A,B: dict order -> series ; returns product keeping orders >= cut"""
    res = {}
    for i, a in A.items():
        for j, b in B.items():
            d = b; 
            for t in range(0, i + j - cut + 1):
                if t > 0: d = dtw(d, eB)
                if i >= 0 and t > i: break
                cf = binom(i, t) % p
                if cf:
                    n = i + j - t
                    res[n] = sadd(res.get(n, [0] * T), sscale(smul(a, d), cf))
    return res

KMAX = int(os.environ.get('KMAX', '16'))
M = KMAX + 1
r = [one]
for m in range(1, M + 1):
    W = {1 - b: r[b] for b in range(len(r))}
    pw = dict(W); e = 1
    for k in range(2, 16):
        pw = mul(pw, e, W, 1, k - m); e += 1   # keep only deficits <= m
    got = pw.get(15 - m, [0] * T)
    tgt = smul(Pser[15 - m], hinv) if (15 - m) in Pser else [0] * T
    r.append(sscale(sadd(tgt, sscale(got, p - 1)), inv(15)))

# residues
W = {1 - b: r[b] for b in range(len(r))}
Sser = {}
pw = dict(W)
Sser[1] = pw[-1 + 0] if False else pw.get(-1, [0]*T)
e = 1
for k in range(2, KMAX + 1):
    pw = mul(pw, e, W, 1, k - M); e += 1
    Sser[k] = pw.get(-1, [0] * T)

# exact rational S_k from the main code
r2, Wk = root_tower(ctx, load_P()[0], KMAX + 1, kmax=KMAX)
ok = True
for k in range(1, KMAX + 1):
    S = Wk[k][k + 1]
    f = S
    vals = []
    for n in range(4):
        v = f(u0)
        vals.append(frac(v) * inv(1) % p)
        f = f.d()
    # Taylor coefficient n = derivative / n!
    fact = 1; tay = []
    for n, v in enumerate(vals):
        if n: fact *= n
        tay.append(v * inv(fact) % p)
    same = tay == Sser[k][:4]
    ok &= same
    print(f"k={k:2d}: Taylor coefficients 0..3 of S_k at u=3 agree mod 2^61-1: {same}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
