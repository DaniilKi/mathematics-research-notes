"""Round 2 rebuild of note 11, Section 3 (residue lower bound): exact checks of the two facts used.

Algebra: pseudodifferential operators A = sum_k c_k(a) Theta^k, c_k Laurent polynomials in a, Theta a = a (Theta+1),
so Theta^i c = sum_n binom(i,n) (delta^n c) Theta^(i-n), delta = a d/da (generalised binomial, any integer i).
Operators are dicts {order: {a_exponent: Fraction}} truncated below order -L.

 (1) tau := constant (a^0) coefficient of the coefficient of Theta^-1.  tau([A,B]) = 0 for random A,B
     (the proof in the manuscript: res[A,B] is delta of a Laurent series, and delta a^0 = 0).
 (2) R = P^(-1/m) for P = Theta^m + (a^d - a^-d) Theta: construct the monic m-th root S (order 1), R = S^-1,
     check  [R,P] = 0  (to order -L+m), tau(R) = 1 (top coefficient of R is Theta^-1) and the width claim:
     the coefficient of Theta^(-1-l) of R has a-exponents in d*Z with |exponent| <= d*floor(l/(m-1)).
Exact Fractions only.  Prints PASS / FAIL.
"""
import random, sys
from fractions import Fraction
from math import floor

L = 13  # keep orders >= -L


def gbinom(i, n):
    r = Fraction(1)
    for q in range(n):
        r *= Fraction(i - q, q + 1)
    return r


def mul(A, B):
    out = {}
    for i, ca in A.items():
        for j, cb in B.items():
            for n in range(0, i + j + L + 3 + (0 if i >= 0 else 0)):
                order = i + j - n
                if order < -L:
                    break
                bn = gbinom(i, n)
                if bn == 0:
                    continue
                for ea, va in ca.items():
                    for eb, vb in cb.items():
                        w = va * vb * bn * Fraction(eb) ** n
                        if w:
                            d = out.setdefault(order, {})
                            d[ea + eb] = d.get(ea + eb, 0) + w
    return {o: {e: v for e, v in c.items() if v} for o, c in out.items() if any(v for v in c.values())}


def add(A, B, sgn=1):
    out = {o: dict(c) for o, c in A.items()}
    for o, c in B.items():
        d = out.setdefault(o, {})
        for e, v in c.items():
            d[e] = d.get(e, 0) + sgn * v
    return {o: {e: v for e, v in c.items() if v} for o, c in out.items() if any(v for v in c.values())}


def tau(A):
    return A.get(-1, {}).get(0, Fraction(0))


ok = True
# (1) random trace test
random.seed(11)
def rnd():
    A = {}
    for _ in range(random.randint(1, 4)):
        o = random.randint(-4, 3)
        A.setdefault(o, {})[random.randint(-3, 3)] = Fraction(random.randint(-5, 5) or 1)
    return A
bad = 0
for _ in range(300):
    A, B = rnd(), rnd()
    C = add(mul(A, B), mul(B, A), -1)
    if tau(C) != 0:
        bad += 1
print('(1) tau([A,B]) = 0 for 300 random pairs: failures =', bad)
ok &= bad == 0
# a non-trivial sanity check that tau is not identically zero
print('    tau(Theta^-1) =', tau({-1: {0: Fraction(1)}}))

# (2) root and width
for m in (2, 3, 4):
    for d in (1, 2):
        P = {m: {0: Fraction(1)}, 1: {d: Fraction(1), -d: Fraction(-1)}}
        S = {1: {0: Fraction(1)}}
        for j in range(1, m + L + 2):
            # coefficient of S^m at order m-j must equal P's; add m*s_j Theta^(1-j)
            Sm = S
            for _ in range(m - 1):
                Sm = mul(Sm, S)
            res = add({o: c for o, c in P.items()}, Sm, -1).get(m - j, {})
            if res and m - j >= -L:
                S = add(S, {1 - j: {e: v / m for e, v in res.items()}})
        # R = S^-1: R S = 1, R = Theta^-1 + ...
        R = {-1: {0: Fraction(1)}}
        for j in range(1, L):
            RS = mul(R, S)
            res = add({0: {0: Fraction(1)}}, RS, -1).get(-j, {})
            if res:
                R = add(R, {-1 - j: dict(res)})
        comm = add(mul(R, P), mul(P, R), -1)
        # [R,P] has order <= -L+m-ish before truncation effects; test orders >= -L + m + 1
        top = [o for o, c in comm.items() if o >= -L + m + 2 and c]
        width_ok = True
        for o, c in R.items():
            l = -1 - o
            if l < 0 or l > L - m - 2:
                continue
            for e in c:
                if e % d != 0 or abs(e) > d * (l // (m - 1)):
                    width_ok = False
        t_ok = tau(R) == 1
        print('(2) m=%d d=%d: [R,P]=0 above truncation: %s, tau(R)=1: %s, width bound: %s' % (m, d, not top, t_ok, width_ok))
        ok &= (not top) and t_ok and width_ok
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
