"""Compare the split-root dual test with polynomial current reconstruction."""

from itertools import combinations
from math import gcd

import sympy as sp


def unit_diagonal(roots):
    shifts = sorted(roots)
    d = shifts[0]
    columns = []
    orders = []
    derivatives = []
    for j in shifts:
        counts = {}
        for rho in roots[j]:
            k = counts.get(rho, 0)
            counts[rho] = k + 1
            column = {}
            for other in shifts[1:]:
                if j == other:
                    column[other, rho, k] = 1
                    column[other, rho - d, k] = -1
                if j == d:
                    column[other, rho, k] = -1
                    column[other, rho - other, k] = 1
            columns.append(column)
            orders.append(int(j == d and k == 0))
            derivatives.append((rho if k == 0 else int(k == 1)) if j == d else 0)
    keys = sorted(set().union(*columns))
    matrix = sp.Matrix([orders] + [[col.get(key, 0) for col in columns] for key in keys])
    kernel = matrix.nullspace()
    return len(kernel), all((sp.Matrix([derivatives]) * v)[0] == 0 for v in kernel)


def bounded_current(roots, bound):
    z = sp.symbols("z")
    columns = []
    for shift, zeros in roots.items():
        generator = sp.prod(z - r for r in zeros)
        for k in range(bound - len(zeros) + 1):
            current = sp.Poly(generator * z**k, z)
            delta = current - current.shift(-shift)
            columns.append([delta.nth(i) for i in range(bound)])
    basis = sp.Matrix(columns).T
    target = sp.eye(bound)[:, 0]
    return basis.rank() == basis.row_join(target).rank()


if __name__ == "__main__":
    count = 0
    for size in (1, 2, 3):
        for shifts in combinations(range(1, 7), size):
            roots = {j: list(range(-j, 0)) for j in shifts}
            assert unit_diagonal(roots) == (gcd(*shifts) - 1, gcd(*shifts) == 1)
            count += 1
    for roots in (
        {2: [-2, -1], 3: [-3, -2, -1]},
        {2: [-2, -1], 4: [-4, -3, -2, -1]},
        {1: [-1, 0], 2: [-2, -1, 0]},
        {1: [-1, -1], 3: [-3, -2, -1]},
        {1: [-1, -1, 0], 2: [-2, -1, -1]},
        {1: [-1, sp.Rational(1, 2)], 2: [-2, -1]},
    ):
        assert bounded_current(roots, 12) == unit_diagonal(roots)[1]
    print(f"{count} gcd and codimension checks and six primal/dual comparisons passed.")
