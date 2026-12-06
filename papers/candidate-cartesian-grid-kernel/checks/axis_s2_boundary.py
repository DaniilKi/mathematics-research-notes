"""Boundary cases of Theorem 4' for s = 2 (the remark after Theorem 4' in the revised grid note).
Same problem as axis_general_nodes.py (conditions 1-3, target y_ij = a_i^2 a_j, the SAME node set on both axes), exact rank over Q.
Node sets {-1,1}, {1,-2}, {-1,-2}.  Expected (and printed): {-1,1}: D = 1 in every chart; {1,-2} and {-1,-2}: D = 4 in the three
mixed charts and D = 5 in both pure charts, as for positive nodes.  Prints PASS when the expected values occur.
"""
import sys, random
from math import comb
from fractions import Fraction
from flint import fmpq, fmpq_mat


def lm_expansion(a, b, c, d, p, q):
    out = {}
    for r in range(p + 1):
        for w in range(q + 1):
            coef = comb(p, r) * comb(q, w) * a ** r * b ** (p - r) * c ** w * d ** (q - w)
            key = (r + w, p - r + q - w)
            out[key] = out.get(key, 0) + coef
    return out


def solvable(An, Bn, deg, axes, target):
    a, b, c, d = axes
    mons = [(p, n - p) for n in range(deg + 1) for p in range(n + 1)]
    rows, rhs = [], []
    for x in An:
        for y in Bn:
            for k in range(deg // 2 + 1):
                row = []
                for p, q in mons:
                    if p < k or q < k:
                        row.append(fmpq(0)); continue
                    f = 1
                    for z in range(k):
                        f *= (p - z) * (q - z)
                    row.append(f * x ** (p - k) * y ** (q - k))
                rows.append(row); rhs.append(target(x, y) if k == 0 else fmpq(0))
    exps = [lm_expansion(a, b, c, d, p, q) for p, q in mons]
    for h in range(deg // 2 + 1):
        rows.append([fmpq(e.get((h, h), 0)) for e in exps]); rhs.append(fmpq(0))
    M = fmpq_mat(rows)
    Maug = fmpq_mat([r + [v] for r, v in zip(rows, rhs)])
    return M.rank() == Maug.rank()


def least_degree(An, Bn, axes, target):
    for deg in range(0, 4 * len(An) + 4):
        if solvable(An, Bn, deg, axes, target):
            return deg
    raise RuntimeError("none")



charts = {"aligned (both pure)": (1, 0, 0, 1), "swapped (both pure)": (0, 1, -1, 0),
          "l mixed, m pure": (1, 1, 0, 1), "l pure, m mixed": (1, 0, 1, 1), "both mixed": (1, 1, 1, 2)}
ok = True
for nodes, expect in (((-1, 1), None), ((1, -2), "std"), ((-1, -2), "std")):
    N = sorted(fmpq(v) for v in nodes)
    res = {}
    for name, ax in charts.items():
        D = least_degree(N, N, ax, lambda x, y: x * x * y)
        res[name] = D
        print(f"nodes {nodes}, {name}: D={D}")
    if expect is None:
        ok &= all(v == 1 for v in res.values())
    else:
        ok &= all(v == (5 if "both pure" in k else 4) for k, v in res.items())
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
