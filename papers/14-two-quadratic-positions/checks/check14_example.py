"""Note 14: exact SymPy check of the degree-(2,2,10,10) example, midpoint identity, inversion, Jacobian determinant."""
import sympy as sp, random
x, y, p, q = sp.symbols("x y p q")
def pb(f, g):  # {f,g} = sum_i (df/dp_i dg/dx_i - df/dx_i dg/dp_i), so that {p,x} = {q,y} = 1
    return sp.expand(sp.diff(f, p) * sp.diff(g, x) - sp.diff(f, x) * sp.diff(g, p) + sp.diff(f, q) * sp.diff(g, y) - sp.diff(f, y) * sp.diff(g, q))
U = x + p**2; W = y + q**2
A = sp.expand(p + 4 * U**3 * W**2); B = sp.expand(q + 2 * U**4 * W)
degs = tuple(sp.Poly(f, x, y, p, q).total_degree() for f in (U, W, A, B))
print("parameters: U=x+p^2, W=y+q^2, A=p+4U^3W^2, B=q+2U^4W; total degrees", degs)
assert degs == (2, 2, 10, 10)
assert pb(A, U) == 1 and pb(B, W) == 1
for a, b in [(U, W), (A, W), (B, U), (A, B)]:
    assert pb(a, b) == 0
J = sp.Matrix([[sp.diff(f, v) for v in (x, y, p, q)] for f in (U, W, A, B)])
assert sp.expand(J.det()) in (1, -1), J.det()
print("Jacobian determinant", sp.expand(J.det()))
# inversion
pp = sp.expand(A - 4 * U**3 * W**2) ; assert sp.expand(pp - p) == 0
# midpoint identity for random quadratics in 4 variables
vs = sp.symbols("m1:5"); hs = sp.symbols("h1:5")
random.seed(1)
for _ in range(5):
    c = random.randint(-5, 5)
    b = [random.randint(-5, 5) for _ in range(4)]
    Aq = [[random.randint(-5, 5) for _ in range(4)] for _ in range(4)]
    def qf(z):
        return c + sum(b[i] * z[i] for i in range(4)) + sum(Aq[i][j] * z[i] * z[j] for i in range(4) for j in range(4))
    lhs = qf([vs[i] + hs[i] / 2 for i in range(4)]) - qf([vs[i] - hs[i] / 2 for i in range(4)])
    rhs = sum(sp.diff(qf(list(vs)), vs[i]) * hs[i] for i in range(4))
    assert sp.expand(lhs - rhs) == 0
print("midpoint identity verified for 5 random quadratics in 4 variables")
print("PASS")
