"""Build reflected finite windows and multiply their full Laurent stencils over Q."""

from flint import fmpq_poly as Polynomial
from fractions import Fraction
from math import factorial


z = Polynomial([0, 1])
zero = Polynomial([])
one = Polynomial([1])


def multiply(left, right):
    result = {}
    for i, u in left.items():
        for j, v in right.items():
            result[i+j] = result.get(i+j, zero) + u(z+j) * v
    return result


def bracket(left, right):
    forward = multiply(left, right)
    reverse = multiply(right, left)
    return {i: forward.get(i, zero) - reverse.get(i, zero)
            for i in forward.keys() | reverse.keys()}


def check(m, d, radius):
    p = {0: z**m, d: z, -d: -z}
    positive = {}
    for n in range(radius // d + 1):
        i = (n+1)*d
        residual = (one if n == 0 else zero) - bracket(positive, p).get(i-d, zero)
        solution = zero
        while residual:
            degree = residual.degree()
            term = z**degree * (residual.leading_coefficient() / (i + d*degree))
            solution += term
            residual -= (z+i)*term - z*term(z-d)
        positive[i] = solution
    witness = {i: q/2 for i, q in positive.items()}
    witness.update({-i: q(-z)/2 for i, q in positive.items()})
    out = bracket(witness, p)
    for j in range(-radius, radius+1):
        assert out.get(j, zero) == (one if j == 0 else zero)
    assert max(abs(i) for i, q in witness.items() if q) == (radius//d+1)*d
    assert max(q.degree() for q in witness.values()) == (radius//d)*(m-1)
    k = radius//d
    column = [Fraction(0)] + [Fraction(str(witness[i*d](0))) for i in range(1,k+2)]
    assert column[1] == Fraction(1,2*d)
    for n in range(1,k+1):
        assert (n+1)*column[n+1] == d**(m-1)*n**m*column[n] + (n-1)*column[n-1]
    assert column[-1] >= Fraction((d**k * factorial(k))**(m-1), 2*d*(k+1))


if __name__ == "__main__":
    for m in (2, 4, 6, 8):
        for d in (1, 2, 3, 5):
            for radius in range(12):
                check(m, d, radius)
    print("192 full polynomial products verified at the two sharp bounds.")
