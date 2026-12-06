"""Exact checks against raw monomial evaluations. Requires python-flint."""
from itertools import combinations, product
from math import comb, prod
from flint import fmpz_mat


def subsets(items):
    return [frozenset(a) for k in range(len(items) + 1)
            for a in combinations(items, k)]


def block_rank(sizes, measured, exponents, high_degrees=None):
    if high_degrees is None:
        high_degrees = [tuple(2*n-r for r in range(1, n+1)) for n in sizes]
    rank = 0
    for r in product(*(range(n + 1) for n in sizes)):
        active = frozenset(i for i, k in enumerate(r) if k)
        forced = frozenset(i for i, (k, n) in enumerate(zip(r, sizes)) if k == n)
        cols = [h for h in subsets(active) if forced <= h and
                tuple(high_degrees[i][v-1] if i in h else v for i, v in enumerate(r)) in exponents]
        rows = [j for j in measured if forced <= j <= active]
        if cols and rows:
            rank += fmpz_mat([[int(h <= j) for h in cols] for j in rows]).rank()
    return rank


def powers(k, budget):
    if k == 0:
        yield ()
    else:
        for j in range(budget + 1):
            for tail in powers(k - 1, budget - j):
                yield (j,) + tail


def evaluation_rank(nodes, measured, exponents):
    rows = []
    for point in product(*nodes):
        for j in measured:
            def value(exp):
                if any(exp[i] == 0 for i in j):
                    return 0
                return prod((e * x ** (e - 1) if i in j else x ** e)
                            for i, (e, x) in enumerate(zip(exp, point)))
            rows.append([value(exp) for exp in exponents])
    return fmpz_mat(rows).rank()


def main():
    checks = 0
    for sizes in [(2, 2), (2, 3), (3, 3), (3, 4), (2, 2, 2),
                  (2, 2, 3), (2, 3, 3), (2, 4, 4), (2, 2, 2, 2)]:
        k = len(sizes)
        s = min(sizes)
        m = sizes.count(s)
        threshold = 2*s + (m == 1)
        axes = tuple(range(k))
        pairs = [frozenset()] + [frozenset(j) for j in combinations(axes, 2)]
        patterns = [pairs, [frozenset([0]), frozenset(axes)], subsets(axes)]
        for irregular in (False, True):
            nodes = [tuple((v*v + (i+1)*v - 4 if irregular else v)
                           for v in range(n)) for i, n in enumerate(sizes)]
            for measured in patterns:
                for d in range(threshold + 3):
                    exponents = list(powers(k, d))
                    actual = evaluation_rank(nodes, measured, exponents)
                    assert actual == block_rank(sizes, measured, set(exponents)), (sizes, d, measured)
                    if measured == pairs and d <= threshold:
                        excess = comb(d+k, k) - actual - sum(max(0, d-n+1) for n in sizes)
                        jump = (comb(m, 2)*(s-1) if m >= 2 else
                                k-1 + sizes.count(s+1)*(s-1))
                        assert excess == (jump if d == threshold else 0)
                    checks += 1
                weighted = [e for e in powers(k, 7) if sum((i+1)*v for i,v in enumerate(e)) <= 7]
                cross = [e for e in powers(k, 7) if max(e) <= 2 or sum(bool(v) for v in e) <= 1]
                for exponents in (weighted, cross):
                    assert evaluation_rank(nodes, measured, exponents) == block_rank(sizes, measured, set(exponents))
                    checks += 1
        print(sizes, "threshold", threshold, flush=True)
    # On roots of unity, monomials on the grid have independent residue
    # classes in each exponent modulo n. This gives integer data matrices.
    for n in (3, 4, 5, 6):
        sizes = (n, n)
        high = [tuple(n + (r % n) for r in range(1, n+1))] * 2
        for measured in ([frozenset(), frozenset((0,1))], subsets(range(2))):
            for d in range(2*n+1):
                exponents = list(powers(2, d))
                rows = []
                for j in measured:
                    for residue in product(range(n), repeat=2):
                        rows.append([prod(e[i] for i in j)
                                     if all((e[i] - (i in j)) % n == residue[i] for i in range(2))
                                     else 0 for e in exponents])
                actual = fmpz_mat(rows).rank()
                assert actual == block_rank(sizes, measured, set(exponents), high)
                if len(measured) == 2 and d <= n+2:
                    excess = len(exponents) - actual - 2*max(0,d-n+1)
                    assert (excess > 0) == (d == n+2)
                checks += 1
    print(checks, "exact rank comparisons passed")


if __name__ == "__main__":
    main()
