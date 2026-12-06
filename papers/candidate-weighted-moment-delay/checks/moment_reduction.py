"""Independent exact check of the reduction in the weighted-moment Theorem.

Setting (from the statement, not from the earlier scripts): K = b(1-b), T = K W with W in Q[b],
z = K x, E = T + T/z, F = T + z, P = E + F, Q = 2E + F, tau(H) = int_0^1 [x^-1] H(b,x) db,
mu_j = int_0^1 T^j / K db.

Checks (exact rational arithmetic, sympy):
 1. For all i + j <= ORDER and several integer profiles W:
        tau(E^i F^j) = sum_{l>=0} C(i,l+1) C(j,l) mu_{i+j-l}.
 2. For P,Q: tau(P^i Q^j) is a Q-linear combination of mu_1..mu_{i+j}, and the first (i+j)-order
    at which some tau(P^i Q^j) is nonzero equals the first nonzero index of mu, for random W
    and for W constructed to kill the first moments.
 3. The coefficient of x^-1 is computed by direct expansion in Laurent polynomials in x.
Prints PASS/FAIL.
"""
import sys, random
from math import comb
import sympy as sp

b, x = sp.symbols('b x')
K = b * (1 - b)
ORDER = int(sys.argv[1]) if len(sys.argv) > 1 else 6


def tau(H):
    H = sp.expand(H)
    c = sp.expand(sp.Poly(sp.expand(H * x ** (ORDER + 3)), x).coeff_monomial(x ** (ORDER + 2)))  # [x^-1]
    return sp.integrate(c, (b, 0, 1))


def mu(W, j):
    return sp.integrate(sp.expand(K ** (j - 1) * W ** j), (b, 0, 1))


ok = True
random.seed(5)
profiles = [b - sp.Rational(1, 2), 1 + b + b ** 3, 2 - 3 * b ** 2, (1 + b) * (2 - b) ** 2]
for _ in range(2):
    profiles.append(sum(random.randint(-3, 3) * b ** k for k in range(4)))
for W in profiles:
    T = K * W
    z = K * x
    E = T + sp.cancel(T / z)    # T/z = W/x
    F = T + z
    mus = {j: mu(W, j) for j in range(1, ORDER + 1)}
    for i in range(0, ORDER + 1):
        for j in range(0, ORDER + 1 - i):
            if i + j == 0:
                continue
            lhs = tau(E ** i * F ** j)
            rhs = sum(comb(i, l + 1) * comb(j, l) * mus[i + j - l] for l in range(0, min(i - 1, j) + 1)) if i >= 1 else 0
            if lhs != rhs:
                ok = False
                print("FAIL formula", W, i, j, lhs, rhs)
    # P, Q: first order with a nonzero tau versus first nonzero mu
    P, Q = E + F, 2 * E + F
    first_tau = None
    for order in range(1, ORDER + 1):
        if any(tau(P ** i * Q ** (order - i)) != 0 for i in range(order + 1)):
            first_tau = order
            break
    first_mu = next((j for j in range(1, ORDER + 1) if mus[j] != 0), None)
    if first_tau != first_mu:
        ok = False
        print("FAIL first order", W, first_tau, first_mu)
    print(f"W={W}: first nonzero mu index {first_mu}, first nonzero mixed order {first_tau}")

# profiles with a hidden first moment: W = X = 2b-1 kills mu_1; W = X + c (X^2 - 1/3), 20 c^2 = -63 kills mu_1, mu_2
X = 2 * b - 1
c = sp.symbols('c')
W2 = X + c * (X ** 2 - sp.Rational(1, 3))
m1 = sp.expand(mu(W2, 1))
m2 = sp.expand(mu(W2, 2))
r = sp.rem(sp.Poly(m2, c), sp.Poly(20 * c ** 2 + 63, c))
print("mu_1(W) =", m1, "; mu_2(W) mod (20c^2+63) =", r.as_expr(), " (mu_2 itself:", m2, ")")
if m1 != 0 or r.as_expr() != 0:
    ok = False
    print("FAIL: hidden-order examples")
m3 = sp.expand(mu(W2, 3))
r3 = sp.rem(sp.Poly(m3, c), sp.Poly(20 * c ** 2 + 63, c))
print("mu_3(W) mod (20c^2+63) =", r3.as_expr(), "(must be nonzero)")
if r3.as_expr() == 0:
    ok = False
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
