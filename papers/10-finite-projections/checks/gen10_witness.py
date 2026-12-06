"""Generate explicit minimal-order witnesses for Section 7 (P = x^2 + x^3, window [-h,u]) for the Lean file."""
import sys
import sympy as sp
from math import comb

def falling(z, b):
    r = 1
    for k in range(b):
        r *= (z - k)
    return r

def witness(h, u):
    r = 2 * h + 3
    f = {2: 1, 3: 1}
    weights = sorted({w - j for w in range(-h, u + 1) for j in f})
    cols = [(i, b) for i in weights for b in range(max(0, -i), r + 1)]
    idx = {c: k for k, c in enumerate(cols)}
    rows, rhs = [], []
    for w in range(-h, u + 1):
        for z in range(r + 3):
            row = [0] * len(cols)
            for j, a in f.items():
                i = w - j
                for b in range(max(0, -i), r + 1):
                    row[idx[(i, b)]] += a * (falling(z + j, b) - falling(z, b))
            rows.append(row); rhs.append(1 if w == 0 else 0)
    M = sp.Matrix(rows); v = sp.Matrix(rhs)
    sol, params = M.gauss_jordan_solve(v)
    sol = sol.subs({p: 0 for p in params})
    terms = []
    for (i, b), c in zip(cols, sol):
        if c != 0:
            terms.append((b + i, b, sp.Rational(c)))
    return terms

if __name__ == "__main__":
    for h, u in [(0, 1), (1, 1), (2, 1), (1, 2)]:
        t = witness(h, u)
        print(h, u, len(t), max(b for a, b, c in t))
        print("[" + ", ".join("(%d, %d, (%s : ℚ))" % (a, b, str(c) if c.q == 1 else "%d/%d" % (c.p, c.q)) for a, b, c in t) + "]")
