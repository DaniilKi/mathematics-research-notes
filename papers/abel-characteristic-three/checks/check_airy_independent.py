"""Independent exact check of Theorem D and of its extension Theorem D' (p-curvature of D^r - a^n).

Different method from the author's script: pure Python integer arithmetic modulo p (no computer-algebra
library).  The coordinates c_{m,i}(a) of D^m in M = W / W (D^r - a^n) are computed by the right-division
recursion of Step 2,
      D^m = sum_s binom(m-r, s) (a^n)^{(s)} D^{m-r-s}      (m >= r),
the matrix of D^p is Psi_{ij} = c_{p+j,i}, and the characteristic polynomial is expanded over permutations.

Checked for p in {2,3,5,7,11}, 1 <= r <= 5, 1 <= n <= 8:
  (D)   if p does not divide r+n:  chi = W^r - a^{np};
  (D')  in all cases: every monomial of chi is a^{p i} W^j with r i + n j <= r n and m' | (i - j + r), where
        m' is the prime-to-p part of r+n, and the part on the line r i + n j = r n is W^r - a^{np}.
  Step 2 bound: deg c_{m,i} <= n (m - i) / r.
Prints parameters and PASS / FAIL; exits non-zero on failure.
"""
import sys
from itertools import permutations
from math import comb

def padd(x, y, p):
    n = max(len(x), len(y)); out = [0]*n
    for i, c in enumerate(x): out[i] = c
    for i, c in enumerate(y): out[i] = (out[i] + c) % p
    while out and out[-1] == 0: out.pop()
    return out
def pmul(x, y, p):
    if not x or not y: return []
    out = [0]*(len(x) + len(y) - 1)
    for i, c in enumerate(x):
        if c:
            for j, e in enumerate(y):
                out[i + j] = (out[i + j] + c*e) % p
    while out and out[-1] == 0: out.pop()
    return out
def pscal(c, x, p):
    out = [(c*e) % p for e in x]
    while out and out[-1] == 0: out.pop()
    return out
def deg(x): return len(x) - 1

def coords(p, r, n, top):
    """c[m][i] for 0 <= m <= top"""
    c = []
    for m in range(top + 1):
        if m < r:
            c.append([[1] if i == m else [] for i in range(r)])
            continue
        row = [[] for _ in range(r)]
        for s in range(0, min(m - r, n) + 1):
            ff = 1
            for t in range(s): ff *= (n - t)          # falling factorial n (n-1) ... (n-s+1)
            coef = (comb(m - r, s) * ff) % p
            if coef == 0: continue
            mono = [0]*(n - s) + [coef]                 # coef * a^(n-s)
            for i in range(r):
                row[i] = padd(row[i], pmul(mono, c[m - r - s][i], p), p)
        c.append(row)
    return c

def sign(perm):
    s = 1; seen = [False]*len(perm)
    for i in range(len(perm)):
        if not seen[i]:
            j = i; L = 0
            while not seen[j]:
                seen[j] = True; j = perm[j]; L += 1
            if L % 2 == 0: s = -s
    return s

def charpoly(Psi, r, p):
    """det(W - Psi) as list over W-degree of polynomials in a; entries of W*I - Psi are (W-coefficient list)"""
    # entry (i,j): [ -Psi_ij , delta_ij ]  as polynomial in W with coefficients polys in a
    def wmul(X, Y):
        out = [[] for _ in range(len(X) + len(Y) - 1)]
        for i, x in enumerate(X):
            for j, y in enumerate(Y):
                out[i + j] = padd(out[i + j], pmul(x, y, p), p)
        return out
    total = [[] for _ in range(r + 1)]
    for perm in permutations(range(r)):
        term = [[1]]
        for i in range(r):
            j = perm[i]
            ent = [pscal(-1, Psi[i][j], p), ([1] if i == j else [])]
            term = wmul(term, ent)
        sg = sign(perm) % p
        for w in range(len(term)):
            total[w] = padd(total[w], pscal(sg, term[w], p), p)
    return total

fails = []; ncoprime = 0; ndiv = 0; examples = []
print("PARAMETERS: p in {2,3,5,7,11}; r in 1..5; n in 1..8; pure Python arithmetic mod p")
for p in (2, 3, 5, 7, 11):
    for r in range(1, 6):
        for n in range(1, 9):
            c = coords(p, r, n, p + r - 1)
            # Step 2 degree bound and top coefficients
            for m in range(p + r):
                for i in range(r):
                    if c[m][i] and deg(c[m][i])*r > n*(m - i):
                        fails.append(("degree bound", p, r, n, m, i))
            Psi = [[c[p + j][i] for j in range(r)] for i in range(r)]
            chi = charpoly(Psi, r, p)
            mprime = r + n
            while mprime % p == 0: mprime //= p
            mons = {}
            for j in range(r + 1):
                for e, co in enumerate(chi[j]):
                    if co: mons[(e, j)] = co
            ok_support = True; topline = {}
            for (e, j), co in mons.items():
                if e % p: ok_support = False; continue
                i = e // p
                if r*i + n*j > r*n or (i - j + r) % mprime: ok_support = False
                if r*i + n*j == r*n: topline[(i, j)] = co
            if not ok_support: fails.append(("support D'", p, r, n))
            if topline != {(0, r): 1, (n, 0): (p - 1) % p}:
                # in characteristic 2, -1 = 1
                fails.append(("top line", p, r, n, topline))
            if (r + n) % p:
                ncoprime += 1
                if mons != {(0, r): 1, (n*p, 0): (p - 1) % p}: fails.append(("Theorem D", p, r, n))
            else:
                ndiv += 1
                if len(examples) < 10 and len(mons) > 2:
                    examples.append((p, r, n, " + ".join("%d a^%d W^%d" % (co, e, j) for (e, j), co in sorted(mons.items(), key=lambda t: (-t[0][1], -t[0][0])))))
print("cases with p not dividing r+n:", ncoprime, "; cases with p | r+n:", ndiv)
print("examples with p | r+n and extra monomials (coefficients mod p):")
for ex in examples: print("  p=%d r=%d n=%d : %s" % ex)
print("failures:", fails)
print("PASS" if not fails else "FAIL")
sys.exit(1 if fails else 0)
