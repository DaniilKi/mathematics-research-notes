"""Own symbol engine for formal pseudodifferential symbols (hardening pass, 6 Dec 2026).
A symbol is a dict {(i,j): Fraction} = sum c x^i xi^j with i, j in Z and [xi, x] = 1.  Exact (fractions).
Used by indep_local.py and indep_windows.py.  Validated against the generic-exponent representation in indep_local.py, Part A."""
from fractions import Fraction as Fr

# ------------------------------------------------------------------ own symbol engine: {(i,j): Fraction} = sum c x^i xi^j
def gff(j, r):
    o = 1
    for q in range(r): o *= (j - q)
    return o
def fact(r):
    o = 1
    for q in range(2, r + 1): o *= q
    return o
def sadd(F, G, c=1):
    H = dict(F)
    for k, v in G.items():
        w = H.get(k, 0) + c * v
        if w: H[k] = w
        else: H.pop(k, None)
    return H
def sstar(F, G, jmin=None, rmax=60):
    """(x^i xi^j)(x^k xi^l) = sum_r C(j,r) k(k-1)...(k-r+1) x^(i+k-r) xi^(j+l-r); k may be negative (then the sum is
    infinite and is cut at xi-order jmin)."""
    H = {}
    for (i, j), a in F.items():
        for (k, l), b in G.items():
            r = 0
            while True:
                if jmin is not None and j + l - r < jmin: break
                if jmin is None and r > rmax: raise RuntimeError("infinite sum without truncation")
                co = Fr(gff(j, r) * gff(k, r), fact(r))
                if co == 0 and ((j >= 0 and r > j) or (k >= 0 and r > k)): break
                if co:
                    key = (i + k - r, j + l - r)
                    w = H.get(key, 0) + a * b * co
                    if w: H[key] = w
                    else: H.pop(key, None)
                r += 1
    return H
def scomm(Q, P, jmin=None): return sadd(sstar(Q, P, jmin), sstar(P, Q, jmin), -1)
def spoisson(F, G):
    H = {}
    for (i, j), a in F.items():
        for (k, l), b in G.items():
            co = j * k - i * l
            if co:
                key = (i + k - 1, j + l - 1); w = H.get(key, 0) + a * b * co
                if w: H[key] = w
                else: H.pop(key, None)
    return H

