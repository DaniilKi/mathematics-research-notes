"""Independent re-implementation (hardening pass): fibre counts of the Chebyshev maps and the Euler-characteristic identity.

Method differs from check_chebyshev.py (which counts points through the dimension of a Groebner quotient): here the
fibre of eta = (eps*delta*s*U_{n-1}(Z)/sqrt(A), eps*T_n(Z), A*c) over q = (s0,Z0,c0) in S is counted DIRECTLY:
  c = c0/A;  Z ranges over the distinct complex roots of eps*T_n(Z) = Z0   (squarefree part, exact over Q);
  if U_{n-1}(Z) != 0 then s = s0*sqrt(A)*eps*delta/U_{n-1}(Z) is forced (and lies on S automatically);
  if U_{n-1}(Z) == 0 then s0 must be 0 and s is any of the two roots of 4 c s^2 = Z^2 - 1 (c0 != 0; none if c0 = 0).
It then verifies (a) N = n at all sampled points off the two lines {c=0}, (b) the exact values of N on the lines
{c=0, Z=+-1} for n = 2..8, (c) the identity  integral (n - N) dchi = 2n - 2  of Remark 8.4, by summing the deficiency
over the strata (each of the two lines {c=0, Z=+-1} is an affine line, chi = 1; the deficiency vanishes elsewhere by (a)
and by the double-root argument printed below), for n = 2..8.
Exact arithmetic (sympy rationals / polynomials). Prints PASS/FAIL lines, ends with RESULT: PASS or FAIL.
"""
import sys, random
import sympy as sp
from sympy import Poly, Rational, chebyshevt, chebyshevu, symbols

Zs = symbols('Z')
fails = 0
def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails += 1

def fibre_count(n, eps, delta, A, s0, Z0, c0):
    """number of points of the fibre of eta over (s0,Z0,c0) in S; requires Z0^2-1 = 4 c0 s0^2."""
    assert Z0**2 - 1 == 4*c0*s0**2
    T = Poly(eps*chebyshevt(n, Zs) - Z0, Zs)
    U = Poly(chebyshevu(n-1, Zs), Zs)
    sqf = T.sqf_part()
    roots_deg = sqf.degree()
    # distinct roots Z; split by U(Z) == 0  <=>  gcd(sqf, U) has the common roots
    g = sp.gcd(sqf, U)
    n_U0 = Poly(g, Zs).degree() if g != 1 and g != 0 else 0
    n_free = roots_deg - n_U0
    N = n_free
    if s0 == 0 and c0 != 0:
        N += 2*n_U0
    return N

print("PARAMETERS: n = 2..8, eps,delta in {+-1}, A in {1,4,9}; points of S from random rational data")
random.seed(5)

def random_point_off_c0(kind):
    """rational point of S with c0 != 0 of a given kind"""
    if kind == "L0":      # s=0, b=0 -> Z=-1, c free
        return (Rational(0), Rational(-1), Rational(random.randint(1, 9), random.randint(1, 9)))
    if kind == "L1":
        return (Rational(0), Rational(1), Rational(random.randint(1, 9), random.randint(1, 9)))
    s0 = Rational(random.randint(1, 9), random.randint(1, 9))
    Z0 = Rational(random.randint(-9, 9), random.randint(1, 9))
    c0 = (Z0**2 - 1) / (4*s0**2)
    return (s0, Z0, c0)

# (a) N = n off the lines {c = 0}
ok = True
for n in range(2, 9):
    for eps in (1, -1):
        for delta in (1, -1):
            for A in (1, 4, 9):
                for kind in ("gen", "gen", "L0", "L1"):
                    s0, Z0, c0 = random_point_off_c0(kind)
                    if c0 == 0:
                        continue
                    # c0 must be in the image of c -> A c: always (c = c0/A)
                    N = fibre_count(n, eps, delta, A, s0, Z0, c0)
                    if N != n:
                        ok = False
                        print("  deficiency", n, eps, delta, A, (s0, Z0, c0), N)
check("N = n at every sampled point with c0 != 0 (generic points and points of L_0, L_1)", ok)

# the special rational points where T_n(Z) = Z0 = +-1 has double roots: Z0 = +-1, s0 = 0 (on L_0 / L_1) is covered above.
# (b) values on the lines {c=0, Z0=+-1}, s0 arbitrary (take s0 = 1/3 and 5)
def line_N(n, Z0):
    vals = set()
    for s0 in (Rational(1, 3), Rational(5), Rational(0)):
        if Z0**2 - 1 != 0: raise ValueError
        vals.add(fibre_count(n, 1, 1, 1, s0, Z0, Rational(0)))
    return vals

ok = True
for n in range(2, 9):
    v1 = line_N(n, Rational(1)); vm = line_N(n, Rational(-1))
    exp1 = {2} if n % 2 == 0 else {1}      # Z=1 always; Z=-1 too iff n even (T_n(-1) = (-1)^n)
    expm = {0} if n % 2 == 0 else {1}      # Z0=-1: only Z=-1 (n odd); none for n even: the line is OMITTED
    if v1 != exp1 or vm != expm:
        ok = False; print("  line values", n, v1, vm)
check("fibre sizes on the lines {c=0,Z=1}: 1 (n odd), 2 (n even); on {c=0,Z=-1}: 1 (n odd), 0 (n even: omitted divisor D_0)", ok)

# (c) Euler characteristic integral
ok = True
for n in range(2, 9):
    v1 = list(line_N(n, Rational(1)))[0]; vm = list(line_N(n, Rational(-1)))[0]
    chi_int = (n - v1)*1 + (n - vm)*1
    if chi_int != 2*n - 2:
        ok = False; print("  chi", n, chi_int)
check("integral (n - N) d chi = 2n - 2 for T_n, n = 2..8 (Remark 8.4), computed from the strata", ok)

# (d) the deficiency off c = 0 is zero for a structural reason: double roots of T_n = Z0 = +-1 are zeros of U_{n-1}
ok = True
for n in range(2, 9):
    for Z0 in (1, -1):
        T = Poly(chebyshevt(n, Zs) - Z0, Zs)
        U = Poly(chebyshevu(n-1, Zs), Zs)
        Tp = T.diff(Zs)
        # T' = n U_{n-1}: the multiple roots of T - Z0 are exactly the common roots with U_{n-1}
        ok &= (Tp - n*U).is_zero
        g = sp.gcd(T, U)
        dbl = Poly(T, Zs).degree() - Poly(T, Zs).sqf_part().degree()
        # number of multiple roots counted with excess = degree of gcd(T, T') (squarefree decomposition)
        gg = sp.gcd(T, Tp)
        ok &= (Poly(gg, Zs).degree() == dbl)
check("T_n' = n U_{n-1}; the excess of multiplicities of T_n - (+-1) equals the number of roots shared with U_{n-1}", ok)

print("RESULT: PASS" if fails == 0 else "RESULT: FAIL")
sys.exit(0 if fails == 0 else 1)
