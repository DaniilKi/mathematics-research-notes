"""Construct the band witness for x²+x³ in the binomial basis of action polynomials."""

from fractions import Fraction
from math import comb


def shift(row, step):
    return [sum(comb(step, j) * row[i+j] for j in range(min(step, len(row)-1-i)+1))
            for i in range(len(row))]


def inverse_one_plus_shift(row):
    out = list(row)
    for i in reversed(range(len(row))):
        following = out[i+1] if i+1 < len(row) else 0
        out[i] = (row[i] - following) / 2
    return out


def witness(lower, upper):
    length = lower + 1
    order = 2*length + 1
    amplitude = Fraction((-1)**(length+1), 2)
    previous = [0] + [amplitude * (-2)**k for k in range(order)]
    for _ in range(length):
        previous = [a+b for a, b in zip(previous, shift(previous, 1))]
    previous[0] = 0
    rows = {-lower-3: previous}
    for w in range(-lower, upper+1):
        rhs = [-a-b-c for a, b, c in zip(previous, shift(previous, 1), shift(previous, 2))]
        rhs[1] += int(w == 0)
        current = inverse_one_plus_shift(rhs)
        current[0] = Fraction(0)
        rows[w-2] = previous = current
    assert all(not any(row[:max(0,-i)]) for i, row in rows.items())
    assert any(row[order] for row in rows.values())
    # Recompute the actual commutator action on enough monomials to certify
    # each output polynomial: all differences have degree at most order-1.
    def evaluate(row, n):
        return sum(c * comb(n, k) for k,c in enumerate(row) if k <= n)
    for w in range(-lower, upper+1):
        for n in range(order+1):
            value = sum(evaluate(rows[w-j], n+j) - evaluate(rows[w-j], n) for j in (2,3))
            assert value == int(w == 0)


if __name__ == "__main__":
    for lower in range(8):
        for upper in (0, 1, 4, 8):
            witness(lower, upper)
    print("32 exact windows passed, with predicted orders 3 through 17.")
