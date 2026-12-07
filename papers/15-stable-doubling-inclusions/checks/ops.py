"""Exact differential operators in the cotangent chart of paper 15.

Ring of coefficients: Laurent polynomials in r, y (negative exponents allowed)
and polynomials in extra symbols (lambda derivatives l0,l1,..., scalars t, lam,
a root of unity z with a minimal polynomial).  Coefficients are Fractions
(characteristic 0) or ints mod p.

Operator = dict {(i, j): coeff} meaning sum coeff * d_r^i * d_y^j (coefficients
on the left).  d_r acts on r and on the symbols l_k by l_k -> l_{k+1}
(l_k stands for the k-th derivative of an arbitrary lambda(r)); d_y acts on y.
Nothing here writes files.
"""
from fractions import Fraction
from math import comb


class Ring:
    def __init__(self, extra=(), modulus=None, minpoly=None):
        # extra: names of extra symbols; minpoly: (name, [c0,...,c_{d-1}]) meaning
        # name^d = -(c0 + c1 name + ... ) (monic minimal polynomial)
        self.names = ['r', 'y'] + list(extra)
        self.n = len(self.names)
        self.idx = {s: k for k, s in enumerate(self.names)}
        self.p = modulus
        self.minpoly = None
        if minpoly is not None:
            nm, cs = minpoly
            self.minpoly = (self.idx[nm], [self.c(x) for x in cs])
        # derivative of l_k is l_{k+1}
        self.lnext = {}
        for s in self.names:
            if s.startswith('l') and s[1:].isdigit():
                k = int(s[1:])
                nxt = 'l%d' % (k + 1)
                self.lnext[self.idx[s]] = self.idx.get(nxt)

    # ---- scalars
    def c(self, x):
        if self.p is None:
            return Fraction(x)
        x = Fraction(x)
        return (x.numerator * pow(x.denominator, -1, self.p)) % self.p

    def norm(self, d):
        if self.p is None:
            return {k: v for k, v in d.items() if v != 0}
        return {k: v % self.p for k, v in d.items() if v % self.p != 0}

    # ---- polynomials (dict exponent-tuple -> coeff)
    def const(self, x):
        x = self.c(x)
        return {} if x == 0 else {(0,) * self.n: x}

    def var(self, name, e=1):
        ex = [0] * self.n
        ex[self.idx[name]] = e
        return {tuple(ex): self.c(1)}

    def add(self, a, b, s=1):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + s * v
        return self.norm(out)

    def scale(self, a, x):
        x = self.c(x)
        return self.norm({k: v * x for k, v in a.items()})

    def _reduce(self, d):
        if self.minpoly is None:
            return d
        zi, cs = self.minpoly
        deg = len(cs)
        changed = True
        while changed:
            changed = False
            for k in list(d.keys()):
                if k[zi] >= deg and d.get(k, 0) != 0:
                    v = d.pop(k)
                    for j, cj in enumerate(cs):
                        if cj == 0:
                            continue
                        kk = list(k)
                        kk[zi] = k[zi] - deg + j
                        kk = tuple(kk)
                        d[kk] = d.get(kk, 0) - v * cj
                    changed = True
            d = self.norm(d)
        return d

    def mul(self, a, b):
        out = {}
        for ka, va in a.items():
            for kb, vb in b.items():
                k = tuple(x + y for x, y in zip(ka, kb))
                out[k] = out.get(k, 0) + va * vb
        return self._reduce(self.norm(out))

    def pw(self, a, e):
        out = self.const(1)
        for _ in range(e):
            out = self.mul(out, a)
        return out

    def dr(self, a):
        ri = 0
        out = {}
        for k, v in a.items():
            if k[ri] != 0:
                kk = list(k); kk[ri] -= 1
                kk = tuple(kk)
                out[kk] = out.get(kk, 0) + v * k[ri]
            for li, nx in self.lnext.items():
                if k[li] != 0:
                    if nx is None:
                        raise ValueError('need more lambda-derivative symbols')
                    kk = list(k); kk[li] -= 1; kk[nx] += 1
                    kk = tuple(kk)
                    out[kk] = out.get(kk, 0) + v * k[li]
        return self.norm(out)

    def dy(self, a):
        yi = 1
        out = {}
        for k, v in a.items():
            if k[yi] != 0:
                kk = list(k); kk[yi] -= 1
                kk = tuple(kk)
                out[kk] = out.get(kk, 0) + v * k[yi]
        return self.norm(out)

    def subs_var(self, a, name, value_poly):
        """substitute a polynomial for a (nonnegative-exponent) symbol"""
        i = self.idx[name]
        out = {}
        cache = {}
        for k, v in a.items():
            e = k[i]
            if e < 0:
                raise ValueError('negative exponent')
            if e not in cache:
                cache[e] = self.pw(value_poly, e)
            kk = list(k); kk[i] = 0
            mono = {tuple(kk): v}
            out = self.add(out, self.mul(mono, cache[e]))
        return out

    # ---- operators (dict (i,j) -> poly)
    def op(self, poly, i=0, j=0):
        return {(i, j): poly} if poly else {}

    def oadd(self, A, B, s=1):
        out = dict(A)
        for k, v in B.items():
            out[k] = self.add(out.get(k, {}), v, s)
            if not out[k]:
                del out[k]
        return out

    def oscale(self, A, poly):
        out = {}
        for k, v in A.items():
            w = self.mul(poly, v)
            if w:
                out[k] = w
        return out

    def omul(self, A, B):
        out = {}
        for (k, l), d in B.items():
            # derivatives of d needed up to max i, j of A
            mi = max((i for (i, j) in A), default=0)
            mj = max((j for (i, j) in A), default=0)
            der = {}
            cur_r = d
            for m in range(mi + 1):
                cur = cur_r
                for n in range(mj + 1):
                    der[(m, n)] = cur
                    cur = self.dy(cur)
                cur_r = self.dr(cur_r)
            for (i, j), c in A.items():
                for m in range(i + 1):
                    for n in range(j + 1):
                        dd = der[(m, n)]
                        if not dd:
                            continue
                        coef = comb(i, m) * comb(j, n)
                        term = self.mul(c, dd)
                        if coef != 1:
                            term = self.scale(term, coef)
                        key = (i + k - m, j + l - n)
                        out[key] = self.add(out.get(key, {}), term)
                        if not out[key]:
                            del out[key]
        return out

    def comm(self, A, B):
        return self.oadd(self.omul(A, B), self.omul(B, A), -1)

    def opow(self, A, e):
        out = self.op(self.const(1))
        for _ in range(e):
            out = self.omul(out, A)
        return out

    def is_zero(self, A):
        return all(not v for v in A.values())

    def oeq(self, A, B):
        return self.is_zero(self.oadd(A, B, -1))

    def show(self, A, maxterms=6):
        items = sorted(A.items())
        return '; '.join('%s:%d monos' % (k, len(v)) for k, v in items[:maxterms])


def report(results):
    """results: list of (name, bool). Print and exit nonzero on failure."""
    import sys
    ok = True
    for name, val in results:
        print(('PASS ' if val else 'FAIL ') + name)
        ok = ok and val
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)
