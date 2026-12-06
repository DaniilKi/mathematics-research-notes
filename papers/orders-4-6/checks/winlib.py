"""Own window builder for the local problem at a root of multiplicity n, leading shape (h^p, h^q) with k = 2 (xi-orders 2p, 2q).
Written for the paper orders-4-6 (6 Dec 2026). Exact arithmetic over Q (sympy polynomial rings, fractions).
Symbols: dict {(i, j): coeff} = sum coeff * t^i xi^j, i >= 0, j in Z.  Star product: [xi, t] = 1, coefficients on the left."""
from fractions import Fraction as Fr
from math import comb, floor
from sympy import QQ
from sympy.polys.rings import ring

def gbinom(j, r):
    num = 1
    for q in range(r): num *= (j - q)
    den = 1
    for q in range(2, r + 1): den *= q
    return Fr(num, den)

def ff(k, r):
    o = 1
    for q in range(r): o *= (k - q)
    return o

def add(F, G, s=1):
    H = dict(F)
    for mm, c in G.items(): H[mm] = H.get(mm, 0) + s * c
    return {mm: c for mm, c in H.items() if c != 0}

def star(F, G):
    H = {}
    for (i, j), a in F.items():
        for (k, l), b in G.items():
            for r in range(0, k + 1):
                co = gbinom(j, r) * ff(k, r)
                if co == 0:
                    continue
                mm = (i + k - r, j + l - r)
                H[mm] = H.get(mm, 0) + a * b * co
    return {mm: c for mm, c in H.items() if c != 0}

def comm(Q, P): return add(star(Q, P), star(P, Q), -1)

def cmul(F, G):
    H = {}
    for (i, j), a in F.items():
        for (k, l), b in G.items(): H[(i + k, j + l)] = H.get((i + k, j + l), 0) + a * b
    return {mm: c for mm, c in H.items() if c != 0}

def poisson(F, G):
    H = {}
    for (i, j), a in F.items():
        for (k, l), b in G.items():
            co = j * k - i * l
            if co:
                mm = (i + k - 1, j + l - 1); H[mm] = H.get(mm, 0) + a * b * co
    return {mm: c for mm, c in H.items() if c != 0}

def cpow(F, e):
    R = {(0, 0): Fr(1)}
    for _ in range(e): R = cmul(R, F)
    return R

def fmonos(p, n, m, e0, a):
    """monomials of f^p, f = e0 t^n xi^2 + a t^(n-m) xi (commutative power), as {(i,j): coeff}"""
    return {(n * (p - r) + (n - m) * r, 2 * p - r): comb(p, r) * e0 ** (p - r) * a ** r for r in range(p + 1)}

def allowed(p, n, m, s0, Lb):
    """monomials (i,j) a priori allowed in P besides f^p: xi-degree <= 2p, xi^(2p)-part of t-order >= pn (strictly above the vertex),
    w_m <= p*delta - 1, and w_s0 >= Lb."""
    d = 2 * m - n; cap = p * d - 1
    out = []
    jlo = floor(Fr(Lb) / s0) - 1
    for j in range(min(jlo, 0), 2 * p):
        imin = max(0, m * j - cap)
        imax = floor(s0 * j - Fr(Lb))
        out += [(i, j) for i in range(imin, imax + 1)]
    k = 1
    while s0 * 2 * p - (p * n + k) >= Lb:
        out.append((p * n + k, 2 * p)); k += 1
    return out

def umax(p, n, m, s0):
    d = 2 * m - n; cap = p * d - 1
    best = max(s0 * j - i for (i, j) in fmonos(p, n, m, 1, 1))
    for j in range(-300, 2 * p):
        best = max(best, s0 * j - max(0, m * j - cap))
    return max(best, s0 * 2 * p - (p * n + 1))

def build(p, q, n, m, s0, mode, normalise=False):
    s0 = Fr(s0); d = 2 * m - n
    assert Fr(n, 2) < m <= n and d > 0 and s0 > 1
    UP, UQ = umax(p, n, m, s0), umax(q, n, m, s0)
    LP, LQ = (s0 - 1) - UQ, (s0 - 1) - UP
    WP, WQ = sorted(allowed(p, n, m, s0, LP)), sorted(allowed(q, n, m, s0, LQ))
    nm = lambda pre, x: '%s_%d_%s%d' % (pre, x[0], 'm' if x[1] < 0 else 'j', abs(x[1]))
    names = ['e0', 'a'] + [nm('p', x) for x in WP] + [nm('q', x) for x in WQ] + ['c', 'zz', 'yy']
    R, *gens = ring(names, QQ); G = dict(zip(names, gens))
    one = R.one
    e0, a = G['e0'], G['a']
    Pm = {mm: v * one for mm, v in fmonos(p, n, m, e0, a).items()}
    Qm = {mm: v * one for mm, v in fmonos(q, n, m, e0, a).items()}
    for x in WP: Pm[x] = G[nm('p', x)]
    for x in WQ: Qm[x] = G[nm('q', x)]
    H = {}
    def put(mm, v):
        if s0 * mm[1] - mm[0] >= 0: H[mm] = H.get(mm, R.zero) + v
    for (i, j), x in Qm.items():
        for (k, l), y in Pm.items():
            xy = x * y
            if mode == 'cl':
                co = j * k - i * l
                if co: put((i + k - 1, j + l - 1), xy * QQ(co))
            else:
                for r in range(1, k + 1):
                    co = gbinom(j, r) * ff(k, r)
                    if co: put((i + k - r, j + l - r), xy * QQ(co.numerator, co.denominator))
                for r in range(1, i + 1):
                    co = gbinom(l, r) * ff(i, r)
                    if co: put((i + k - r, j + l - r), -(xy * QQ(co.numerator, co.denominator)))
    c = G['c']; eqs = []; weq = []
    for mm, v in sorted(H.items(), key=lambda kv: -(s0 * kv[0][1] - kv[0][0])):
        if mm == (0, 0): v = v - c
        if v != 0: eqs.append(v); weq.append((s0 * mm[1] - mm[0], mm))
    if (0, 0) not in H: eqs.append(-c); weq.append((0, (0, 0)))
    return dict(R=R, G=G, names=names, eqs=eqs, weq=weq, extra=[c * G['zz'] - 1, e0 * a * G['yy'] - 1], WP=WP, WQ=WQ, nm=nm, d=d, UP=UP, UQ=UQ)
