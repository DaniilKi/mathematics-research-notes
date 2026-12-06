"""Check the ordered-root quartic and the forms for the quintic and higher twists."""
import sympy as sp
from itertools import product

u, v, w, z, omega = sp.symbols("u v w z omega")
A, B, T, c = sp.symbols("A B T c")
roots = [u+v+w, u-v-w, -u+v-w, -u-v+w]
poly = sp.Poly(sp.prod(z-root for root in roots), z)
_, linear_sum, e2, minus_e3, e4 = poly.all_coeffs()
q1 = u**2 + omega*v**2 + omega**2*w**2
q2 = u**2 + omega**2*v**2 + omega*w**2
def cyclotomic_reduce(expr):
    return sp.rem(sp.expand(expr), omega**2+omega+1, omega)

assert linear_sum == 0
assert cyclotomic_reduce(e2**2 + 12*e4 - 16*q1*q2) == 0
for v0, w0 in product([1, -1], repeat=2):
    point = {u: 1, v: v0, w: w0}
    assert all(cyclotomic_reduce(q.subs(point)) == 0 for q in [q1, q2])
    minor = sp.Matrix([q1,q2]).jacobian([v,w]).det().subs(point)
    assert cyclotomic_reduce(minor) != 0

quartic = z**4-6*A*z**2+8*B*z-3*A**2+3*c**2
branches = [B**2-(A-s)*(A+s/2)**2 for s in (c,-c)]
assert sp.expand(sp.discriminant(quartic,z)+110592*sp.prod(branches)) == 0
for m in range(1, 16):
    degree = 4*m+1
    orders = [degree-4*(a+1)-1 for a in range(m+1)]
    assert all(order >= 0 for order in orders[:-1]) and orders[-1] < 0
print("Ordered-root equation, four transverse intersections, both branch factors and differential orders passed.")
