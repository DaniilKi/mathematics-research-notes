"""Independent count of the eigenspace of regular one-forms on the cyclic curve c^4 = L(R)
(paper 15: the three-form dimension m for L = 1 + R^(4m+1), and floor((n-1)/4) in general).

Method (different from the order-of-vanishing bookkeeping of check_doubling_k3.py): the
Chevalley-Weil / Riemann-Hurwitz formula for y^N = prod (x - a_k)^{e_k}: the eigenspace of H^0(Omega^1)
on which the deck group acts through chi^{-i} has dimension  -1 + sum_k <i e_k / N>  over all branch
data (including infinity with e_inf = -sum e_k mod N), where <.> is the fractional part.
Checks: (1) dim for i=1 equals m for L = 1 + R^(4m+1), m <= 40; genus = sum over i = 6m (cross-check of
Riemann-Hurwitz 2g-2 = -8 + 3(4m+2)).  (2) dim = floor((n-1)/4) for 2000 random multiplicity patterns
j in {1,2,3} (n = sum j, at least one odd j so the cover is connected).  (3) degree nine: dim 2.
Prints PASS/FAIL.
"""
import sys, random
from fractions import Fraction as Fr
random.seed(11)
ok = True
N = 4
def frac(x): return x - (x.numerator // x.denominator)
def dim(i, exps):
    e_inf = (-sum(exps)) % N
    s = sum(frac(Fr(i * e, N)) for e in exps + [e_inf])
    d = s - 1
    assert d.denominator == 1
    return int(d)
for m in range(1, 41):
    exps = [1] * (4 * m + 1)
    dims = [dim(i, exps) for i in (1, 2, 3)]
    g = sum(dims)
    if dims[0] != m: ok = False; print("FAIL m", m, dims)
    if g != 6 * m: ok = False; print("FAIL genus", m, g)
    if 2 * g - 2 != -8 + 3 * (4 * m + 2): ok = False; print("FAIL RH", m)
print("m = 1..40: eigenspace dimension m, genus 6m")
cnt = 0
for _ in range(2000):
    k = random.randint(1, 12)
    exps = [random.choice([1, 2, 3]) for _ in range(k)]
    if all(e % 2 == 0 for e in exps): continue
    n = sum(exps)
    if dim(1, exps) != (n - 1) // 4: ok = False; print("FAIL general", exps)
    cnt += 1
print("random multiplicity patterns checked:", cnt)
if dim(1, [1] * 9) != 2: ok = False; print("FAIL degree nine")
print("degree nine: dimension", dim(1, [1] * 9))
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
