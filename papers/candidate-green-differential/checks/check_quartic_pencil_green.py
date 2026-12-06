"""Exact Green identities, local orders and operator controls for QUARTIC_PENCIL_GREEN."""

from math import comb

import sympy as sp


x, z, k, t = sp.symbols("x z k t", nonzero=True)


def green_equation(green, potential):
    return sp.diff(green, x, 3) - 4 * potential * sp.diff(green, x) - 2 * sp.diff(potential, x) * green


def discriminant(green, potential):
    return sp.diff(green, x) ** 2 - 2 * green * sp.diff(green, x, 2) + 4 * potential * green**2


def mul(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            for s in range(i + 1):
                power = i + j - s
                result[power] = result.get(power, 0) + comb(i, s) * a * sp.diff(b, x, s)
    return {order: sp.cancel(coefficient) for order, coefficient in result.items() if sp.cancel(coefficient) != 0}


def check_general_identities():
    a = sp.Function("a")(x)
    y = sp.sqrt(a)
    p = sp.diff(a, x) / (2 * a)
    potential = z / a + sp.diff(p, x) / 2 + p**2 / 4
    assert sp.simplify(green_equation(y, potential)) == 0
    assert sp.simplify(discriminant(y, potential) - 4 * z) == 0

    u, g, v = (sp.Function(name)(x) for name in ("u", "g", "v"))
    concomitant = g * sp.diff(u, x, 2) - sp.diff(g, x) * sp.diff(u, x) + sp.diff(g, x, 2) * u - 4 * v * u * g
    assert sp.expand(sp.diff(concomitant, x) - u * green_equation(g, v) - g * green_equation(u, v)) == 0

    f = sp.Function("F")(x)
    a = 4 * f / sp.diff(f, x) ** 2
    position = {2: a, 1: sp.diff(a, x) / 2}
    numerator = {1: -a * sp.diff(f, x) / 4}
    forward, backward = mul(numerator, position), mul(position, numerator)
    for order in set(forward) | set(backward) | set(position):
        assert sp.cancel(forward.get(order, 0) - backward.get(order, 0) - position.get(order, 0)) == 0
    print("Arbitrary a: symmetric-square equation zero, discriminant 4z. Arbitrary F: [T,P]=P.")


def check_curve_orders():
    cubic = x**3 - x
    for root in (-1, 0, 1):
        # On x=root+t², choose the sheet y=t sqrt(a(root+t²)/t²).
        unit = sp.cancel(cubic.subs(x, root + t**2) / t**2)
        assert unit.subs(t, 0) != 0
        local_form = 2 / sp.sqrt(unit)
        assert sp.series(local_form, t, 0, 2).coeff(t, -1) == 0
    cubic_infinity = -2 / sp.sqrt(1 - t**4)  # x=t⁻²
    assert sp.series(cubic_infinity, t, 0, 3).removeO() == -2
    quadratic_infinity = -1 / (t * sp.sqrt(1 - t**2))  # x=t⁻¹
    assert [sp.residue(sign * quadratic_infinity, t, 0) for sign in (1, -1)] == [-1, 1]
    print("x³−x: regular at the three finite branch points and infinity. x²−1: infinity residues −1,+1.")


def check_darboux():
    dz = lambda expression: sp.diff(expression, k) / (2 * k)
    potential = k**2 + 2 / x**2
    w = (1 - 1 / (k * x) ** 2) / (2 * k)
    primitive = (x + 1 / (k**2 * x)) / (2 * k)
    assert sp.cancel(sp.diff(primitive, x) - w) == 0
    assert sp.cancel(green_equation(w, potential)) == 0
    assert sp.cancel(discriminant(w, potential) - 1) == 0

    eigenvectors, h = [], []
    for sign in (1, -1):
        r = sp.cancel((sp.diff(w, x) + sign) / (2 * w))
        rho = dz(r)
        assert sp.cancel(sp.diff(r, x) + r**2 - potential) == 0
        h.append(sign * (primitive - w * rho))
        assert sp.cancel(sp.diff(h[-1], x) - rho) == 0
        eigenvectors.append(sp.Matrix([1, r]))
    change = sp.Matrix.hstack(*eigenvectors)
    connection = ((change * sp.diag(*h) + dz(change)) * change.inv()).applyfunc(sp.cancel)
    companion = sp.Matrix([[0, 1], [potential, 0]])
    curvature = connection.diff(x) - companion * connection + connection * companion - dz(companion)
    assert curvature.applyfunc(sp.cancel) == sp.zeros(2)
    assert (connection.subs(k, -k) - connection).applyfunc(sp.cancel) == sp.zeros(2)
    assert mul({2: 1, 0: -2 / x**2}, {1: 1, 0: -1 / x}) == mul({1: 1, 0: -1 / x}, {2: 1})
    print("Darboux: exact primitive, discriminant 1, flat matrix even in k, and P S=S D².")


if __name__ == "__main__":
    check_general_identities()
    check_curve_orders()
    check_darboux()
