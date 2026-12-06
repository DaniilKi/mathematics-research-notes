"""Check the mixed-position examples by normal ordering over the rationals."""

from collections import defaultdict
from fractions import Fraction
from math import comb, perm


def product(left, right):
    out = defaultdict(Fraction)
    for (i, j), c in left.items():
        for (a, b), e in right.items():
            for k in range(min(j, a) + 1):
                out[i + a - k, j + b - k] += c * e * comb(j, k) * perm(a, k)
    return {key: value for key, value in out.items() if value}


def bracket(q, p):
    left, right = product(q, p), product(p, q)
    return {key: left.get(key, 0) - right.get(key, 0) for key in left.keys() | right.keys()
            if left.get(key, 0) != right.get(key, 0)}


if __name__ == "__main__":
    p = {(2, 0): 1, (0, 3): 1}
    q = {(0, 2): Fraction(-3, 2), (1, 3): -1, (3, 0): Fraction(-2, 3)}
    assert bracket(q, p) == {(0, 0): 1, (0, 5): 3}
    for c in (1, -2, Fraction(1, 3)):
        p = {(0, 2): 1, (1, 0): -2, (4, 0): -1, (2, 0): -2*c, (0, 0): -c*c}
        coupling = {(0, 1): 1, (2, 0): 1, (0, 0): c}
        reflected = {key: (-1)**sum(key) * value for key, value in p.items()}
        assert product(p, coupling) == product(coupling, reflected)
        diagonal = {key: value for key, value in bracket({(0, 1): Fraction(-1, 2)}, p).items()
                    if key[0] == key[1]}
        assert diagonal == {(0, 0): 1}
    print("Mixed-position identity, intertwining relations and unit diagonals verified.")
