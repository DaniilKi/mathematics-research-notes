"""Independent implementation (python-flint, exact rational linear algebra, different library and
different method from check_leading_forms.py) of the critical-equation classification of paper 13.

For every multiplicity partition of d <= 14 and several random distinct rational root sets, decide
solvability of  d f G' - 2 f' G = d f  for G in Q[t] (deg G <= d+6) by comparing
rank(M) with rank([M | b]) over Q (fmpq_mat), where M is the matrix of G -> d f G' - 2 f' G.
Predicted: solvable iff one root, or two roots of unequal multiplicity.  When predicted solvable, also
verify that the explicit G (-(t-a) resp. d (t-a)(t-b)/((m1-m2)(b-a))) satisfies the equation exactly.
Also verifies the Lean-formalised local multiplier: at a root of multiplicity r with a pole of order k
the leading coefficient is -(d k + 2 r) (checked as a polynomial identity for sample values).
Parameters printed. Ends with PASS or FAIL.
"""
import sys, random
from flint import fmpq, fmpq_poly, fmpq_mat

random.seed(7)
ok = True

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield []; return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k): yield [k] + rest

def build(mults, roots):
    f = fmpq_poly([1])
    for r, m in zip(roots, mults):
        f *= fmpq_poly([-r, 1]) ** m
    return f

def rank(M):
    # rank via exact row reduction
    R, _ = M.rref()
    return sum(1 for i in range(R.nrows()) if any(R[i, j] != 0 for j in range(R.ncols())))

def solvable(mults, roots, extra=6):
    d = sum(mults)
    f = build(mults, roots)
    fp = f.derivative()
    N = d + extra + 1                      # unknown coefficients c_0..c_{N-1}
    rows = d + N + 2
    cols = []
    for i in range(N):
        g = fmpq_poly([0] * i + [1])
        img = d * f * g.derivative() - 2 * fp * g
        cols.append([img[j] for j in range(rows)])
    b = [(d * f)[j] for j in range(rows)]
    M = fmpq_mat(rows, N, [cols[j][i] for i in range(rows) for j in range(N)])
    Mb = fmpq_mat(rows, N + 1, [(cols[j][i] if j < N else b[i]) for i in range(rows) for j in range(N + 1)])
    return rank(M) == rank(Mb)

count = 0
for d in range(1, 15):
    for mults in partitions(d):
        pred = len(mults) == 1 or (len(mults) == 2 and mults[0] != mults[1])
        for trial in range(2):
            roots = random.sample(range(-12, 13), len(mults))
            roots = [fmpq(r, random.choice([1, 2, 3])) for r in roots]
            if len(set(str(r) for r in roots)) < len(roots): continue
            got = solvable(mults, roots)
            count += 1
            if got != pred:
                ok = False; print("FAIL", mults, [str(r) for r in roots], got, pred)
            if pred:
                f = build(mults, roots); d_ = d
                t = fmpq_poly([0, 1])
                if len(mults) == 1:
                    G = -(t - roots[0])
                else:
                    a, b = roots; m1, m2 = mults
                    G = fmpq(d_, 1) / (fmpq(m1 - m2) * (b - a)) * (t - a) * (t - b)
                if d_ * f * G.derivative() - 2 * f.derivative() * G != d_ * f:
                    ok = False; print("FAIL explicit G", mults)
print("cases checked:", count, " (d <= 14, partitions x 2 root choices)")
# local multiplier identity: f = w^r f1, m = w^k m1: coefficient of w^(r+k-1) in d f (n' m - n m') - 2 f' n m
# is -(d k + 2 r) f1(0) n(0) m1(0)  (generic numeric test)
for (d, r, k) in [(3, 0, 1), (5, 2, 2), (7, 3, 1), (4, 1, 3)]:
    w = fmpq_poly([0, 1])
    f1 = fmpq_poly([2, 1, 3]); m1 = fmpq_poly([5, -1]); n = fmpq_poly([7, 2, 1])
    f = w ** r * f1; m = w ** k * m1
    E = d * f * (n.derivative() * m - n * m.derivative()) - 2 * f.derivative() * n * m
    c = E[r + k - 1]
    want = -(d * k + 2 * r) * f1[0] * n[0] * m1[0]
    if c != want: ok = False; print("FAIL multiplier", d, r, k, c, want)
print("local multiplier -(dk+2r) checked")
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
