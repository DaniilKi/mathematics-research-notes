"""Own exact arithmetic for the sweep2-hard-paper15 referee (no code shared with the author's ops.py
or the u5 referee's rweyl.py).

Coefficient ring: Laurent polynomials in r, y with extra polynomial symbols (names in SYMS),
coefficients in Q (Fraction) or F_p (int mod p).  Monomial key: tuple (er, ey, e_sym1, ...).
Operators in the chart W = O<d_r, d_y>: dict {(a, b): coeff} meaning coeff * d_r^a d_y^b
(coefficients on the left, normal order).

d/dr acts on symbols through CHAIN: CHAIN[name] = name of its r-derivative (e.g. L0 -> L1);
a symbol with no chain entry is r-constant.
"""
from fractions import Fraction
from math import comb


class Ring:
    def __init__(self, syms=(), chain=None, p=0):
        self.syms = list(syms)
        self.n = 2 + len(self.syms)
        self.idx = {s: 2 + i for i, s in enumerate(self.syms)}
        self.chain = {} if chain is None else dict(chain)
        self.p = p

    # ---- scalars
    def sc(self, x):
        if self.p:
            if isinstance(x, Fraction):
                return x.numerator * pow(x.denominator, -1, self.p) % self.p
            return x % self.p
        return Fraction(x)

    # ---- polynomials
    def clean(self, d):
        if self.p:
            return {k: v % self.p for k, v in d.items() if v % self.p}
        return {k: v for k, v in d.items() if v}

    def const(self, x):
        x = self.sc(x)
        return {(0,) * self.n: x} if x else {}

    def mono(self, er=0, ey=0, c=1, **syms):
        e = [0] * self.n
        e[0], e[1] = er, ey
        for s, k in syms.items():
            e[self.idx[s]] = k
        c = self.sc(c)
        return {tuple(e): c} if c else {}

    def sym(self, s, k=1):
        return self.mono(**{s: k})

    def add(self, a, b, s=1):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + s * v
        return self.clean(out)

    def scale(self, a, c):
        c = self.sc(c)
        return self.clean({k: v * c for k, v in a.items()})

    def mul(self, a, b):
        out = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                out[k] = out.get(k, 0) + v1 * v2
        return self.clean(out)

    def pw(self, a, e):
        out = self.const(1)
        for _ in range(e):
            out = self.mul(out, a)
        return out

    def dy(self, a):
        out = {}
        for k, v in a.items():
            if k[1]:
                kk = list(k); kk[1] -= 1
                out[tuple(kk)] = out.get(tuple(kk), 0) + v * k[1]
        return self.clean(out)

    def dr(self, a):
        out = {}
        for k, v in a.items():
            if k[0]:
                kk = list(k); kk[0] -= 1
                out[tuple(kk)] = out.get(tuple(kk), 0) + v * k[0]
            for s, i in self.idx.items():
                if k[i]:
                    if s not in self.chain:
                        continue
                    kk = list(k); kk[i] -= 1; kk[self.idx[self.chain[s]]] += 1
                    out[tuple(kk)] = out.get(tuple(kk), 0) + v * k[i]
        return self.clean(out)

    # ---- operators
    def op(self, c, a=0, b=0):
        return {(a, b): c} if c else {}

    def oadd(self, A, B, s=1):
        out = dict(A)
        for k, v in B.items():
            out[k] = self.add(out.get(k, {}), v, s)
            if not out[k]:
                del out[k]
        return out

    def oscale(self, A, c):
        """left multiplication by the coefficient polynomial c"""
        out = {}
        for k, v in A.items():
            w = self.mul(c, v)
            if w:
                out[k] = w
        return out

    def omul(self, A, B):
        out = {}
        for (a1, b1), c1 in A.items():
            for (a2, b2), c2 in B.items():
                # d_r^a1 d_y^b1 c2 = sum C(a1,i) C(b1,j) (d_r^i d_y^j c2) d_r^(a1-i) d_y^(b1-j)
                dri = c2
                for i in range(a1 + 1):
                    dj = dri
                    for j in range(b1 + 1):
                        if not dj:
                            break
                        coef = comb(a1, i) * comb(b1, j)
                        key = (a1 - i + a2, b1 - j + b2)
                        term = self.scale(self.mul(c1, dj), coef)
                        out[key] = self.add(out.get(key, {}), term)
                        if not out[key]:
                            del out[key]
                        dj = self.dy(dj)
                    dri = self.dr(dri)
                    if not dri:
                        break
        return out

    def comm(self, A, B):
        return self.oadd(self.omul(A, B), self.omul(B, A), -1)

    def opow(self, A, e):
        out = {(0, 0): self.const(1)}
        for _ in range(e):
            out = self.omul(out, A)
        return out
