"""Projective rank certificates for the first positive moments of (X²-1)W."""

from functools import lru_cache
from math import factorial, prod

from flint import nmod_mat, nmod_poly
import sympy as sp


@lru_cache(None)
def powers_of_degree(variables, degree):
    if variables == 1:
        return [(degree,)]
    return [(i, *tail) for i in range(degree+1)
            for tail in powers_of_degree(variables-1, degree-i)]


def certificate(m, prime):
    # The mean-zero slice has basis S(X^j-c_j) for 1<=j<=m-2.
    n = m-2
    x = nmod_poly([0, 1], prime)
    s = x*x-1
    basis = []
    for j in range(1, n+1):
        mean = 0 if j % 2 else 3*pow((j+1)*(j+3), -1, prime) % prime
        basis.append(s*(x**j-mean))
    forms = []
    for k in range(2, m):
        terms = {}
        for e in powers_of_degree(n, k):
            poly = nmod_poly([1], prime)
            for p, h in zip(basis, e):
                poly *= p**h
            avg = sum(int(v)*pow(j+1, -1, prime)
                      for j, v in enumerate(poly) if j % 2 == 0 and v)
            val = avg*(factorial(k)//prod(factorial(i) for i in e)) % prime
            if val:
                terms[e] = val
        forms.append(terms)
    degree = 1+sum(range(1, n+1))
    cols = {e:i for i, e in enumerate(powers_of_degree(n, degree))}
    rows = []
    for k, form in enumerate(forms, 2):
        for multiplier in powers_of_degree(n, degree-k):
            row = [0]*len(cols)
            for e, value in form.items():
                row[cols[tuple(i+j for i,j in zip(e, multiplier))]] = value
            rows.append(row)
    rank = nmod_mat(rows, prime).rank()
    assert rank == len(cols), (m, prime, rank, len(cols))
    print(f"cap {m}, prime {prime}, degree {degree}, {len(rows)} x {len(cols)}, rank {rank}")


def average(poly):
    return sp.expand(sum(c/(j+1) for (j,), c in poly.terms() if j % 2 == 0))


def field_controls():
    x, a, b, c = sp.symbols("X a b c")
    s = x*x-1
    profile = sp.Poly(s*(a*x+c*x**3+b*(x*x-sp.Rational(1, 5))), x)
    f = 825*a*a+550*a*c+176*b*b+125*c*c
    g = 325*a*a+450*a*c-16*b*b+125*c*c
    assert sp.expand(86625*average(profile**2)-8*f) == 0
    assert sp.expand(1876875*average(profile**3)+64*b*g) == 0
    assert sp.expand(f+11*g-100*(44*a*a+55*a*c+15*c*c)) == 0
    assert 55**2-4*44*15 == 385
    assert 550**2-4*825*125 == -11*100**2
    gaussian = sp.Poly(s*(11*x**3-3*x+sp.I*(5*x*x-1)), x)
    assert [average(gaussian**k) for k in range(1, 4)] == [
        0, 0, -sp.Rational(3072, 5005)*sp.I]
    print("Exact quartic/quintic coefficient fields and minimal Gaussian degree five verified.")
    seven = sp.Poly(s*(429*(1+sp.I)*x**5-(594+462*sp.I)*x**3
                       +(101+145*sp.I)*x), x)
    assert [average(seven**k) for k in range(1, 4)] == [0, 0, 0]
    assert sp.im(average(seven**4)) == -sp.Rational(20007140458496, 50702925)
    eleven = sp.Poly(s*(1440*x**3-416*x+sp.I*(
        96577*x**9-151164*x**7+73710*x**5-12012*x**3+441*x)), x)
    assert [average(eleven**k) for k in range(1, 4)] == [0, 0, 0]
    assert average(eleven**4) != 0
    bad_reduction = sp.Poly(s*x**5, x)
    assert average(bad_reduction) == 0
    for k in range(2, 8):
        residual = sp.Rational(17*average(bad_reduction**k))
        assert residual.q % 17 and residual.p % 17 == 0
    print("Gaussian first failures at four and the inconclusive mod-17 cap-eight test verified.")


def euler_control():
    x = sp.symbols("X")
    for t, h in [((x*x-1)*(x*x+x+2), 1), ((x**4-1)*(x**8+x**4+2), 4)]:
        t = sp.Poly(t, x, domain=sp.QQ)
        m = t.degree()
        for j in range(0, m-1, h):
            monomial = sp.Poly(x**j, x, domain=sp.QQ)
            q, r = (monomial*t).div(t.diff())
            assert all(i % h == 1 % h for (i,), c in q.terms() if c)
            assert all(i % h == 0 for (i,), c in r.terms() if c)
            if j == 0:
                assert q.diff().as_expr() == sp.Rational(1, m)
            boundary = (q.eval(1)-q.eval(-1))/2
            for k in range(4):
                lhs = k*average(monomial*t**k)
                rhs = (boundary if k == 0 else 0) - average(q.diff()*t**k)
                if k:
                    rhs += k*average(r*t**(k-1))
                assert lhs == rhs
    print("Euler coefficients and closed residue-class state spaces verified.")


if __name__ == "__main__":
    field_controls()
    euler_control()
    for m in range(3, 7):
        certificate(m, 1009)
    certificate(6, 43)
    assert 7*6 == 43-1
    print("Cap 7: the 43-integral equation 43 M_6 reduces to the sixth power "
          "of the leading coefficient; the cap-6 rank at 43 excludes the residue.")
