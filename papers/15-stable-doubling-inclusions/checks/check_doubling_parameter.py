"""Exact checks for the degree-nine line and the ramified parameter curves."""
import sympy as sp

R, a, b, t, u = sp.symbols("R a b t u")
twist = 1 + t*R**5 + R**9
assert sp.discriminant(twist, R) == 9**9 + 4**4*5**5*t**9
assert sp.expand(twist - R*sp.diff(twist, R)/9 - (1 + 4*t*R**5/9)) == 0
assert sp.expand(sp.diff(twist, R, 2) - 4*sp.diff(twist, R)/R - 36*R**7) == 0
translated = sp.Poly(twist.subs(R, a*R+b), R)
assert translated.nth(8) == 9*a**8*b
scaled = sp.Poly(twist.subs(R, a*R) - (1 + u*R**5 + R**9), R)
assert scaled.as_dict() == {(5,): a**5*t-u, (9,): a**9-1}

for m in range(1, 21):
    branch_places = 4*m + 2
    twice_genus_minus_two = -8 + 3*branch_places
    assert twice_genus_minus_two == 12*m - 2
    assert (-4*m-1) % 4 == 3
assert {(2*e) % 4 for e in (1, 3)} == {2}
X, Y, C, i = sp.symbols("X Y C i")
G = Y**2 - X**3 + 3*C**2*X/4
assert sp.rem(G.subs({X: -X, Y: i*Y}) + G, i**2+1, i) == 0
branches = [(Y**2-(X-s)*(X+s/2)**2) for s in (C,-C)]
assert sp.expand(sp.prod(branches) - G**2 + C**6/16) == 0

# Scalars of H, y, A, B in the interpolation-free Weyl chart.
d = a**6
b = a**3/d
def mod_twelfth(expr):
    return sp.rem(sp.cancel(expr).as_numer_denom()[0], a**12-1, a)

for identity in [d**2-1, b*d-a**3, b**2-d**3, b**(-2)-d,
                 b**(-3)-b, d/b-b, (d/a**2)*(b/a)-1]:
    assert mod_twelfth(identity) == 0
assert sp.gcd(a**12-1, a**9-1) == a**3-1
# Local orders at infinity for a connected fourth-root twist, and for its
# connected double-root component when all residual multiplicities are even.
from math import gcd
for n in range(1, 49):
    ramification_gcd = gcd(4, n)
    orders = [(n - 4*(j+1))//ramification_gcd - 1 for j in range(n+1)]
    assert sum(order >= 0 for order in orders) == (n-1)//4
    if n % 2 == 0:
        d0 = n//2
        assert (d0-1)//2 == (n-1)//4
assert {5*j % 12 for j in range(12)} == set(range(12))
print("Degree-nine and quintic scalings, elliptic sign, and cyclic differential orders passed.")
