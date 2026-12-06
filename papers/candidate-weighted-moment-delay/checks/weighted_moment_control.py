"""Exact graded certificate for moments of T^k/(1-X^2), after imposing mean zero."""
from math import factorial, prod
from flint import nmod_poly
from graded_moment_control import certificate
from marked_scalar_control import powers_of_degree


def weighted_forms(m, prime):
    assert prime > m*(m-1)
    n = m-2
    x = nmod_poly([0, 1], prime)
    basis = [x**j - (0 if j%2 else pow(j+1,-1,prime)) for j in range(1,n+1)]
    forms = {}
    for k in range(2,m):
        terms = []
        for exp in powers_of_degree(n,k):
            polynomial = (1-x*x)**(k-1)
            for factor,e in zip(basis,exp):
                polynomial *= factor**e
            mean = sum(int(v)*pow(j+1,-1,prime) for j,v in enumerate(polynomial) if j%2==0 and v)
            coef = mean*(factorial(k)//prod(factorial(e) for e in exp)) % prime
            if coef:
                terms.append((exp,coef))
        forms[k]=terms
    return forms


def direct_controls():
    from flint import fmpq_poly, fmpq
    from math import comb
    b = fmpq_poly([0, 1])
    mark = b*(1-b)
    profile = (1+b+b**3)*mark
    e = {-1: 1+b+b**3, 0: profile}
    f = {1: mark, 0: profile}

    def multiply(a, c):
        result = {}
        for j,v in a.items():
            for l,w in c.items():
                result[j+l] = result.get(j+l, fmpq_poly([])) + v*w
        return result

    def powers(a):
        result = [{0:fmpq_poly([1])}]
        for _ in range(9):
            result.append(multiply(result[-1],a))
        return result

    def integral(poly):
        return sum(v/fmpq(j+1) for j,v in enumerate(poly.coeffs()))

    ep, fp = powers(e), powers(f)
    for i in range(1,10):
        for j in range(10-i):
            actual = integral(multiply(ep[i], fp[j])[-1])
            # Choosing l positive factors forces l+1 negative factors.
            expected = sum(comb(i,l+1)*comb(j,l)*integral((profile**(i+j-l))//mark)
                           for l in range(min(i-1,j)+1))
            assert actual == expected
    # The cap-nine cleared denominator leaves only the top coefficient mod 71.
    for j in range(0,71,2):
        assert (fmpq(71,j+1).numerator % 71 != 0) == (j==70)
    print("45 direct mixed-coefficient replays and cap-nine denominator check passed.")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("cap",type=int)
    parser.add_argument("--prime",type=int,default=101)
    args=parser.parse_args()
    direct_controls()
    print(certificate(args.cap,args.prime,weighted_forms))
