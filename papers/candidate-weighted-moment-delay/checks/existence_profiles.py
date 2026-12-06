"""Existence side of the weighted moment note: exact profiles hiding N = 3 orders at cap 5 (deg W <= 3),
and the full solution count (Bezout 1*2*3 = 6) for that cap.

Centered coordinate X = 2b-1, K = (1-X^2)/4.  W = w1 X + w2 (X^2-1/3) + w3 X^3 (w0 eliminated by mu_1 = 0,
the mean of W).  mu_k is, up to the nonzero constant 4^(1-k)/2, the mean <(1-X^2)^(k-1) W^k> over [-1,1].
 * Case A (w2 = 0, W odd): all odd mu_k vanish identically; mu_2 = 0 reads 5 w3^2 + 18 w3 + 21 = 0
   (w1 = 1).  We verify exactly in Q(sqrt(-6)) that mu_1 = mu_2 = mu_3 = 0 and mu_4 != 0.
 * Case B (w2 != 0): 140 w3^2 + 429 w3 + 273 = 0 and 52 w2^2 = 45 w3^2 + 117 w3: 4 further solutions.
 * Count: solutions with w1 = 1 of (mu_2, mu_3) = 0: 2 (case A) + 4 (case B) = 6 = 2*3 (Bezout), none at w1 = 0.
Prints PASS/FAIL.
"""
import sys
import sympy as sp

X, w1, w2, w3 = sp.symbols('X w1 w2 w3')
W = w1 * X + w2 * (X ** 2 - sp.Rational(1, 3)) + w3 * X ** 3


def mean(e):
    return sp.integrate(sp.expand(e), (X, -1, 1)) / 2


def mu(k, Wp):
    return sp.expand(mean((1 - X ** 2) ** (k - 1) * Wp ** k))


ok = True
print("mu_1 =", mu(1, W))
ok &= (mu(1, W) == 0)
f2, f3 = sp.factor(mu(2, W)), sp.factor(mu(3, W))
print("mu_2 =", f2)
print("mu_3 =", f3)
# case A
q = 5 * w3 ** 2 + 18 * w3 + 21
sA = {w1: 1, w2: 0}
r2 = sp.rem(sp.expand(mu(2, W).subs(sA)), q, w3)
r3 = sp.rem(sp.expand(mu(3, W).subs(sA)), q, w3)
r4 = sp.rem(sp.expand(mu(4, W).subs(sA)), q, w3)
print("case A: mu_2 mod q =", r2, "; mu_3 mod q =", r3, "; mu_4 mod q =", r4, "(constant multiple of w3 + const)")
ok &= (r2 == 0 and r3 == 0 and r4 != 0)
# mu_4 nonzero at BOTH roots of q (q irreducible over Q, disc = 324 - 420 = -96 < 0 not a square):
roots = sp.solve(q, w3)
for rt in roots:
    v = sp.simplify(sp.expand(r4.subs(w3, rt)))
    print("  root", rt, ": mu_4 =", v)
    ok &= (v != 0)
# case B
sB = {w1: 1}
qb = 140 * w3 ** 2 + 429 * w3 + 273
n = 0
for rt3 in sp.solve(qb, w3):
    for rt2 in sp.solve(52 * w2 ** 2 - (45 * w3 ** 2 + 117 * w3).subs(w3, rt3), w2):
        sub = {w1: 1, w2: rt2, w3: rt3}
        v2 = sp.N(mu(2, W).subs(sub), 30)
        v3 = sp.N(mu(3, W).subs(sub), 30)
        v4 = sp.N(mu(4, W).subs(sub), 30)
        n += 1
        print(f"  case B solution {n}: |mu_2|={sp.N(abs(v2),3)}, |mu_3|={sp.N(abs(v3),3)}, |mu_4|={sp.N(abs(v4),3)}")
        ok &= (abs(v2) < 1e-20 and abs(v3) < 1e-20 and abs(v4) > 1e-12)
ok &= (n == 4)
# no solution with w1 = 0 (other than 0): mu_2, mu_3 at w1 = 0 with (w2, w3) projective
G0 = sp.groebner([sp.expand(mu(2, W).subs(w1, 0)), sp.expand(mu(3, W).subs(w1, 0))], w2, w3, order='grevlex')
print("w1 = 0: Groebner basis of (mu_2, mu_3):", G0.exprs, "(zero-dimensional radical at origin => only W = 0)" )
x0 = sp.Poly(sp.expand(mu(2, W).subs(w1, 0)), w2, w3)
sols0 = sp.solve([mu(2, W).subs(w1, 0), mu(3, W).subs(w1, 0)], [w2, w3], dict=True)
print("w1 = 0 solutions:", sols0)
ok &= all(s.get(w2, 0) == 0 and s.get(w3, 0) == 0 for s in sols0)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
