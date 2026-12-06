"""Worked example for paper 13, 'Centralizer cancellation': formal g-th root R of P in the Bernstein-degree
completion and the cancellation step, computed exactly (Fractions), and checked a second way.

Model: elements are finite sums of c * x^a D^b (a, b integers, possibly negative) with [D,x]=1 and the
product  (x^a D^b)(x^c D^e) = sum_k binom(b,k) c(c-1)...(c-k+1) x^(a+c-k) D^(b+e-k)  (generalised binomial,
Leibniz rule in the pseudodifferential ring C(x)((D^-1))).  Bernstein degree of x^a D^b is a+b; every
commutator loses two degrees.  Truncation: terms of degree < CUT are dropped.

Method 1 (the paper's recipe): R_0 = leading root; repeat: the leading homogeneous part delta of P - R^g, of
degree n < d, is removed by adding delta / (g F0^(g-1)) (degree n-(g-1)h).  F0 = x^r xi^s is a monomial in both
families below.
Method 2 (independent): solve R^g = P in the order filtration (powers of D^-1, Laurent coefficients in x),
and compare all monomials of Bernstein degree >= CUT.

Families: (A) P = D^d + x, d = 2,3,4 (F0 = xi, g = d, h = 1): R^d = P, [R,P] = 0 up to the cut, and
Q' = D - R has [Q',P] = 1, degree 2-d: the cancellation of the centralizer element (here [D,P] = 1, R in the
centralizer of P, and D - R has the critical degree).
(B) P = (x^2 D)^2 + x (F = x^4 xi^2, F0 = x^2 xi, g = 2, h = 3): root and commutation only.
Prints PASS or FAIL."""
from fractions import Fraction
import sys


def binom(b, k):
    r = Fraction(1)
    for i in range(k):
        r = r * (b - i) / (i + 1)
    return r


def falling(c, k):
    r = 1
    for i in range(k):
        r *= (c - i)
    return r


def mul(P, Q, keep):
    """keep(a,b) decides which monomials of the product are kept (truncation); both degree and order
    decrease with k, so the inner loop stops at the first rejected k."""
    out = {}
    for (a, b), u in P.items():
        for (c, e), v in Q.items():
            k = 0
            while True:
                A, B = a + c - k, b + e - k
                if not keep(A, B):
                    break
                co = u * v * binom(b, k) * falling(c, k)
                if co != 0:
                    out[(A, B)] = out.get((A, B), 0) + co
                k += 1
                if k > 400:
                    raise RuntimeError("runaway")
    return {m: c for m, c in out.items() if c != 0}


def add(P, Q, s=1):
    out = dict(P)
    for m, c in Q.items():
        out[m] = out.get(m, 0) + s * c
    return {m: c for m, c in out.items() if c != 0}


def power(R, g, keep):
    res = {(0, 0): Fraction(1)}
    for _ in range(g):
        res = mul(res, R, keep)
    return res


def comm(P, Q, keep):
    return add(mul(P, Q, keep), mul(Q, P, keep), -1)


def maxdeg(P):
    return max((a + b for (a, b) in P), default=None)


def root_bernstein(P, g, F0, CUT, slack):
    r, s = F0
    keep = lambda a, b: a + b >= CUT - slack
    R = {(r, s): Fraction(1)}
    for it in range(300):
        disc = add(P, power(R, g, keep), -1)
        disc = {m: c for m, c in disc.items() if m[0] + m[1] >= CUT}
        if not disc:
            return R
        n = maxdeg(disc)
        top = {m: c for m, c in disc.items() if m[0] + m[1] == n}
        corr = {}
        for (a, b), c in top.items():
            # divide by g * F0^(g-1) = g x^(r(g-1)) xi^(s(g-1)) at the symbol level
            corr[(a - r * (g - 1), b - s * (g - 1))] = c / g
        R = add(R, corr)
    raise RuntimeError("no convergence")


def root_order(P, g, a0, K):
    """order filtration: R = x^a0 D + lower order terms D^b, b >= -K kept."""
    keep = lambda a, b: b >= -K - g      # slack: dropped low-order terms times up to g-1 factors of order <= 1
    R = {(a0, 1): Fraction(1)}
    for it in range(600):
        disc = add(P, power(R, g, keep), -1)
        disc = {m: c for m, c in disc.items() if m[1] >= -K}
        if not disc:
            return R
        bmax = max(b for (_, b) in disc)
        top = {m: c for m, c in disc.items() if m[1] == bmax}
        corr = {}
        for (a, b), c in top.items():
            corr[(a - a0 * (g - 1), b - (g - 1))] = c / g
        R = add(R, corr)
    raise RuntimeError("no convergence (order)")


ok = True


def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name)
    ok = ok and bool(cond)


def below(P, cut):
    """True if every monomial of P has degree < cut."""
    return all(a + b < cut for (a, b) in P)


def show(R, cut):
    A = {m: str(c) for m, c in R.items() if m[0] + m[1] >= cut}
    print("   R =", dict(sorted(A.items(), key=lambda t: -(t[0][0] + t[0][1]))))


CUT = -6
print("parameters: Bernstein cut degree", CUT, "(family A), -5 (family B)")
for d in (2, 3, 4):
    P = {(0, d): Fraction(1), (1, 0): Fraction(1)}
    R = root_bernstein(P, d, (0, 1), CUT, d + 2)
    Rg = power(R, d, lambda a, b: a + b >= CUT - d - 2)
    dis = add(P, Rg, -1)
    check(f"A d={d}: R^d - P has degree < {CUT}", below(dis, CUT))
    C = comm(R, P, lambda a, b: a + b >= CUT - 2 * d)
    check(f"A d={d}: [R,P] has degree < {CUT + d - 2} (cut minus two plus d)", below(C, CUT + d - 2))
    Dm = {(0, 1): Fraction(1)}
    Qp = add(Dm, R, -1)
    check(f"A d={d}: D - R has degree {2 - d}", maxdeg(Qp) == 2 - d)
    top = {m: c for m, c in Qp.items() if m[0] + m[1] == 2 - d}
    check(f"A d={d}: leading symbol of D - R is -x/(d xi^(d-1))", top == {(1, 1 - d): Fraction(-1, d)})
    comQ = comm(Qp, P, lambda a, b: a + b >= CUT - 2 * d)
    low = {m: c for m, c in comQ.items() if m[0] + m[1] >= CUT + d - 2}
    check(f"A d={d}: [D-R, P] = 1 in all degrees >= {CUT + d - 2} (R known to degree {CUT})", low == {(0, 0): Fraction(1)})
    K = 2 * (-CUT) + 4
    R2 = root_order(P, d, 0, K)
    A1 = {m: c for m, c in R.items() if m[0] + m[1] >= CUT}
    A2 = {m: c for m, c in R2.items() if m[0] + m[1] >= CUT and m[1] >= -K}
    check(f"A d={d}: Bernstein-degree recipe and order-filtration solve give the same root (degree >= {CUT})", A1 == A2)
    show(R, CUT)

# family B
P = {(4, 2): Fraction(1), (3, 1): Fraction(2), (1, 0): Fraction(1)}   # (x^2 D)^2 + x
sq = mul({(2, 1): Fraction(1)}, {(2, 1): Fraction(1)}, lambda a, b: a + b >= -50)
check("B: (x^2 D)^2 = x^4 D^2 + 2 x^3 D", sq == {(4, 2): Fraction(1), (3, 1): Fraction(2)})
CUTB = -5
R = root_bernstein(P, 2, (2, 1), CUTB, 4)
dis = add(P, power(R, 2, lambda a, b: a + b >= CUTB - 4), -1)
check(f"B: R^2 - P has degree < {CUTB}", below(dis, CUTB))
C = comm(R, P, lambda a, b: a + b >= CUTB - 8)
check(f"B: [R,P] has degree < {CUTB + 4} (R known to degree {CUTB}, P of degree 6)", below(C, CUTB + 4))
check("B: first correction is x^-1 D^-1 / 2 (degree -2 = 1 - (g-1)h)", R.get((-1, -1)) == Fraction(1, 2))
K = 14
R2 = root_order(P, 2, 2, K)
A1 = {m: c for m, c in R.items() if m[0] + m[1] >= CUTB}
A2 = {m: c for m, c in R2.items() if m[0] + m[1] >= CUTB and m[1] >= -K}
maxord = max(-b for (_, b) in A1)
check(f"B: both methods agree on monomials of degree >= {CUTB} (max order used {maxord} of K={K})",
      A1 == A2 and maxord < K - 5)
show(R, CUTB)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
