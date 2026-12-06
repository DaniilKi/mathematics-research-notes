"""Exact test of Theorem 4 (axis refinement) for general nodes (extension of the note).

Problem (from Section 8 of the note, nodes generalised): F in K[l,m], (l,m) = (aX+b Xi, cX+d Xi), ad-bc = 1,
  1. F(a_i, b_j) = y_ij,   2. (d_l d_m)^k F(a_i,b_j) = 0 for k >= 1,   3. [X^h Xi^h] F = 0 for h >= 0.
D = least total degree of such an F.  Targets y_ij = a_i^2 b_j.
Claim tested:  D = 2s if some axis of the chart mixes X and Xi, D = 2s+1 if both axes are pure,
for (A) one common set of positive nodes on both axes (the extension proved by hand in the revised note),
and we record what happens for (B) different positive node sets on the two axes and
(C) nodes of mixed sign.  Direct exact rank computation over Q (flint), no reductions.
Prints one line per case and PASS if all (A) cases agree with the claim.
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
random.seed(11)
ok = True


def rnd_pos(s):
    pool = list(range(1, 14)) + [Fraction(p, q) for p in range(1, 8) for q in range(2, 6)]
    vals = set()
    while len(vals) < s:
        vals.add(random.choice(pool))
    return sorted(fmpq(v.numerator, v.denominator) if isinstance(v, Fraction) else fmpq(v) for v in vals)


SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
for s in range(2, SMAX + 1):
    for trial in range(2):
        A = rnd_pos(s)
        target = lambda x, y: x * x * y
        for name, ax in charts.items():
            mixed = ax[0] * ax[1] != 0 or ax[2] * ax[3] != 0
            D = least_degree(A, A, ax, target)
            want = 2 * s if mixed else 2 * s + 1
            tag = "ok" if D == want else "MISMATCH"
            if D != want:
                ok = False
            print(f"(A) common positive nodes {[str(v) for v in A]}, {name}: D={D}, claim {want} {tag}")
    # (B) different positive node sets
    A = rnd_pos(s); B = rnd_pos(s)
    while B == A:
        B = rnd_pos(s)
    for name, ax in charts.items():
        D = least_degree(A, B, ax, lambda x, y: x * x * y)
        print(f"(B) nodes {[str(v) for v in A]} x {[str(v) for v in B]}, {name}: D={D} (2s={2*s}, 2s+1={2*s+1})")
    # (C) nodes of mixed sign, common on both axes (target a^2 b)
    if s >= 2:
        C = sorted({fmpq(-1), fmpq(1)} | ({fmpq(2)} if s >= 3 else set()))[:s]
        for name, ax in charts.items():
            D = least_degree(C, C, ax, lambda x, y: x * x * y)
            print(f"(C) mixed-sign nodes {[str(v) for v in C]}, {name}: D={D} (2s={2*s}, 2s+1={2*s+1})")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
