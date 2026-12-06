"""Independent exact check of the axis refinement for the Euler-row grid problem.

Problem (P = xD, symplectic chart l=aX+b*Xi, m=cX+d*Xi, ad-bc=1, grid origins (i,j), 1<=i,j<=s):
find the least total degree d of a polynomial F(l,m) with
  F(i,j) = y_ij,   (d_l d_m)^k F (i,j) = 0 for k>=1   (all grid origins),
  [X^h Xi^h] F = 0 for all h>=0   (physical diagonal coefficients, F expanded in X,Xi).
Direct linear algebra over Q (flint), written from the statement only.
Also: matrix form for the unit row at ratio 2, certified modulo p for s<=SMAX.
Prints parameters and PASS/FAIL.
"""
import sys
from math import comb
from fractions import Fraction
from flint import fmpq, fmpq_mat, nmod_mat, nmod_poly

def lm_expansion(a, b, c, d, p, q):
    """coefficients of X^u Xi^v in l^p m^q, l=aX+b Xi, m=cX+d Xi (exact)."""
    out = {}
    for r in range(p+1):
        for w in range(q+1):
            coef = comb(p, r)*comb(q, w)*a**r*b**(p-r)*c**w*d**(q-w)
            key = (r+w, p-r+q-w)
            out[key] = out.get(key, 0) + coef
    return out

def solvable(s, deg, axes, target):
    a, b, c, d = axes
    mons = [(p, n-p) for n in range(deg+1) for p in range(n+1)]
    rows, rhs = [], []
    for i in range(1, s+1):
        for j in range(1, s+1):
            for k in range(deg//2+1):
                # (d_l d_m)^k of l^p m^q = [p!/(p-k)!][q!/(q-k)!] l^(p-k) m^(q-k)
                row = []
                for p, q in mons:
                    if p < k or q < k: row.append(0); continue
                    f = 1
                    for z in range(k): f *= (p-z)*(q-z)
                    row.append(f*i**(p-k)*j**(q-k))
                rows.append(row); rhs.append(target(i, j) if k == 0 else 0)
    exps = [lm_expansion(a, b, c, d, p, q) for p, q in mons]
    for h in range(deg//2+1):
        rows.append([e.get((h, h), 0) for e in exps]); rhs.append(0)
    M = fmpq_mat(rows)
    Maug = fmpq_mat([r+[v] for r, v in zip(rows, rhs)])
    return M.rank() == Maug.rank()

def least_degree(s, axes, target):
    for deg in range(0, 4*s):
        if solvable(s, deg, axes, target):
            return deg
    raise RuntimeError("none")

ok = True
unit = lambda i, j: 1
sq = lambda i, j: i*i*j
charts = {
    "aligned (both pure)": (1, 0, 0, 1),
    "swapped (both pure)": (0, 1, -1, 0),
    "l mixed, m pure": (1, 1, 0, 1),
    "l pure, m mixed": (1, 0, 1, 1),
    "both mixed ratio 2": (1, 1, 1, 2),
}
SM = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for name, ax in charts.items():
    mixed = ax[0]*ax[1] != 0 or ax[2]*ax[3] != 0
    for s in range(2, SM+1):
        D = least_degree(s, ax, sq)
        want = 2*s if mixed else 2*s+1
        print(f"rows i^2 j, {name}, s={s}: least degree {D}, predicted {want}")
        if D != want: ok = False; print("FAIL")
# unit rows, ratio two: formula s + floor((s-1)/3)
for s in range(2, SM+1):
    D = least_degree(s, charts["both mixed ratio 2"], unit)
    want = s + (s-1)//3
    print(f"unit rows, ratio 2, s={s}: {D} predicted {want}")
    if D != want: ok = False

# matrix form for unit rows at ratio 2, certified mod p
P = 1000000007
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 150
def det_mod(rows): return int(nmod_mat(rows, P).det())
A = nmod_poly([1], P); cert = 0
for s in range(1, SMAX+1):
    A *= nmod_poly([-s, 1], P)
    t0 = (s-1)//3
    def coef(n): return int(A[n]) if 0 <= n <= s else 0
    # upper: degree s+t0 consistent: full row rank minor on rows 0..k
    t = t0; k = (s+t)//2
    scaled = range(2*t+1-k, t+1)
    rows = []
    for j in range(k+1):
        un = [coef(2*j-h) for h in range(t+1)]
        rows.append(un + [pow(2, j, P)*un[h] % P for h in scaled])
    if det_mod(rows) == 0: ok = False; print("FAIL upper", s)
    if t0 >= 1:
        t = t0-1
        rows = []
        for j in range(1, 2*t+3):
            un = [coef(2*j-h) for h in range(t+1)]
            rows.append(un + [pow(2, j, P)*u for u in un])
        if det_mod(rows) == 0: ok = False; print("FAIL lower", s)
    cert += 1
print(f"ratio two: unit-row least degree s+floor((s-1)/3) certified (mod {P}) for 1<=s<={SMAX}")
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
