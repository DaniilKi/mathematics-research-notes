"""Exact pseudodifferential calculus over Q(u) with denominators u^A L^B, L=u^2-1.

Elements of Q(u):   Q(N, A, B)  =  N(u) / (u^A L^B),   N in Q[u] (python-flint fmpq_poly).
Operators:          PDO(coeffs, tw)  =  alpha^tw * sum_j coeffs[j] D^j,   [D,u]=1,
where alpha^15 = h = u^p L^q and  alpha'/alpha = ell = h'/(15 h)  (so alpha is formal;
only the twisted derivative  d_f s = s' + f*ell*s  on coefficients is used).
"""
from flint import fmpq_poly, fmpq
from fractions import Fraction
from math import comb

U = fmpq_poly([0, 1])
LL = U * U - 1
ZERO = fmpq_poly([0])
ONE = fmpq_poly([1])


class Q:
    __slots__ = ("N", "A", "B")

    def __init__(self, N, A=0, B=0, norm=True):
        if not isinstance(N, fmpq_poly):
            N = fmpq_poly([N])
        self.N, self.A, self.B = N, A, B
        if norm:
            self._norm()

    def _norm(self):
        N, A, B = self.N, self.A, self.B
        if N.is_zero():
            self.N, self.A, self.B = ZERO, 0, 0
            return
        while A > 0 and N[0] == 0:
            N = N.right_shift(1)
            A -= 1
        while B > 0 and N(1) == 0 and N(-1) == 0:
            N = N // LL
            B -= 1
        self.N, self.A, self.B = N, A, B

    def iszero(self):
        return self.N.is_zero()

    def _lift(self, A, B):
        return self.N * (U ** (A - self.A)) * (LL ** (B - self.B))

    def __add__(self, o):
        if not isinstance(o, Q):
            o = Q(o)
        A, B = max(self.A, o.A), max(self.B, o.B)
        return Q(self._lift(A, B) + o._lift(A, B), A, B)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.N, self.A, self.B, norm=False)

    def __sub__(self, o):
        if not isinstance(o, Q):
            o = Q(o)
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, Q):
            return Q(self.N * o.N, self.A + o.A, self.B + o.B)
        return Q(self.N * fmpq(o.numerator, o.denominator) if isinstance(o, Fraction)
                 else self.N * o, self.A, self.B, norm=False)

    __rmul__ = __mul__

    def d(self):
        N, A, B = self.N, self.A, self.B
        new = N.derivative() * U * LL - A * N * LL - 2 * B * N * U * U
        return Q(new, A + 1, B + 1)

    def __eq__(self, o):
        if not isinstance(o, Q):
            o = Q(o)
        return (self - o).iszero()

    def __call__(self, x):
        return self.N(x) / (fmpq(x) ** self.A * (fmpq(x) ** 2 - 1) ** self.B)

    def __repr__(self):
        return f"({self.N})/(u^{self.A}*L^{self.B})"


def qpoly(coeffs):
    return Q(fmpq_poly(coeffs))


def make_ell(p, q):
    """ell = h'/(15 h) for h = u^p L^q, as a Q."""
    return Q((p * LL + 2 * q * U * U) * fmpq(1, 15), 1, 1)


def gbinom(i, t):
    """generalized binomial C(i,t), i integer (possibly negative)."""
    if i >= 0:
        return comb(i, t)
    return (-1) ** t * comb(t - i - 1, t)


class Ctx:
    def __init__(self, p=3, q=21):
        self.p, self.q = p, q
        self.ell = make_ell(p, q)
        self.h = Q(U ** p * LL ** q)
        self._cache = {}

    def dtw(self, s, f):
        """twisted derivative  s' + f ell s  (acting on the coefficient of alpha^f)."""
        r = s.d()
        if f:
            r = r + self.ell * s * f
        return r

    def derivs(self, s, f, tmax):
        key = (id(s), f)
        out = [s]
        for _ in range(tmax):
            out.append(self.dtw(out[-1], f))
        return out


def gh(h_p, h_q):
    return Ctx(h_p, h_q)


def pdo_mul(ctx, a, ea, b, eb, nmin, nmax=None):
    """Product of operators a (twist ea) and b (twist eb): dicts order->Q.
    Keeps orders >= nmin.  Result has twist ea+eb."""
    res = {}
    # cache derivative lists for b
    dcache = {}
    for j, bj in b.items():
        dcache[j] = None
    for i, ai in a.items():
        for j, bj in b.items():
            tmax = i + j - nmin
            if tmax < 0:
                continue
            if i >= 0:
                tmax = min(tmax, i)
            if dcache[j] is None or len(dcache[j]) <= tmax:
                lst = dcache[j] or [bj]
                while len(lst) <= tmax:
                    lst.append(ctx.dtw(lst[-1], eb))
                dcache[j] = lst
            lst = dcache[j]
            for t in range(tmax + 1):
                cf = gbinom(i, t)
                if cf == 0:
                    continue
                n = i + j - t
                term = ai * lst[t] * cf
                if n in res:
                    res[n] = res[n] + term
                else:
                    res[n] = term
    return {n: v for n, v in res.items() if not v.iszero()}


def poly_op(coeffs):
    """polynomial-coefficient operator from {order: fmpq_poly}"""
    return {j: Q(c) for j, c in coeffs.items() if not c.is_zero()}


def ops_mul(ctx, a, b):
    """exact product of differential operators (twist 0, orders >=0)."""
    return pdo_mul(ctx, a, 0, b, 0, 0)


def ops_add(a, b, sb=1):
    r = dict(a)
    for j, v in b.items():
        r[j] = (r[j] + v * sb) if j in r else (v * sb)
    return {j: v for j, v in r.items() if not v.iszero()}


def ops_scale(a, s):
    return {j: v * s for j, v in a.items()}


def ops_left(f, a):
    """left multiplication by the Q element f"""
    return {j: f * v for j, v in a.items() if not (f * v).iszero()}


def root_tower(ctx, P, M, kmax=15):
    """Formal 15th root.  P: dict order -> Q (order 15, leading coefficient h).
    Returns (r, Wk): r[m] with W = alpha*sum r_m D^{1-m}, and Wk[k][d] = coefficient of
    alpha^k D^{k-d} in W^k, for k=1..15 and d=0..M.  Target: coefficient of D^{15-m} of
    W^15 equals P_{15-m}/h (zero for m>15)."""
    hinv = Q(ONE) if False else None
    # 1/h as Q: h = u^p L^q
    hinv = Q(ONE, ctx.p, ctx.q)
    assert (P[15] * hinv - Q(ONE)).iszero(), "leading coefficient must be h"
    target = {m: (P[15 - m] * hinv if (15 - m) in P else Q(ZERO)) if m <= 15 else Q(ZERO)
              for m in range(M + 1)}
    r = [Q(ONE)]
    Wk = {k: [] for k in range(1, kmax + 1)}
    for k in range(1, kmax + 1):
        Wk[k].append(Q(ONE))
    Wd = {1: r}  # operator W as dict order->coef: order 1-m
    for m in range(1, M + 1):
        r.append(Q(ZERO))  # provisional r_m = 0
        Wk[1].append(Q(ZERO))
        W1 = {1 - b: r[b] for b in range(m + 1) if not r[b].iszero()}
        for k in range(2, kmax + 1):
            prev = {k - 1 - a: Wk[k - 1][a] for a in range(m + 1) if not Wk[k - 1][a].iszero()}
            prod = pdo_mul(ctx, prev, k - 1, W1, 1, k - m, k - m)
            Wk[k].append(prod.get(k - m, Q(ZERO)))
        rm = (target[m] - Wk[15][m]) * fmpq(1, 15)
        r[m] = rm
        for k in range(1, kmax + 1):
            Wk[k][m] = Wk[k][m] + rm * k
    return r, Wk


from flint import fmpq_mat


def solve_columns(cols, rhs):
    """Find x (fmpq list) with sum x_i cols_i = rhs as elements of Q(u).
    Returns (x, nullity) or (None, None) if inconsistent."""
    allq = list(cols) + [rhs]
    A = max(q.A for q in allq)
    B = max(q.B for q in allq)
    nums = [q._lift(A, B) for q in allq]
    deg = max((n.degree() for n in nums if not n.is_zero()), default=0)
    nr, nc = deg + 1, len(allq)
    M = fmpq_mat(nr, nc)
    for c_, n in enumerate(nums):
        co = n.coeffs()
        for r_, v in enumerate(co):
            M[r_, c_] = v
    R, rank = M.rref()
    # rref returns (matrix, rank) in python-flint 0.6+ ; handle both
    ncols = nc - 1
    # consistency: no pivot in last column
    piv = []
    row = 0
    for r_ in range(nr):
        # find first nonzero column in row
        for c_ in range(nc):
            if R[r_, c_] != 0:
                piv.append((r_, c_))
                break
    if any(c_ == ncols for _, c_ in piv):
        return None, None
    x = [fmpq(0)] * ncols
    for r_, c_ in piv:
        x[c_] = R[r_, ncols]
    return x, ncols - len(piv)


def parity_basis_R(p0, p1, dR, eps):
    """basis (list of Q) of rational R with poles at 0,+-1, parity eps."""
    basis = []
    for a in range(1, p0 + 1):
        if (-1) ** a == eps:
            basis.append(Q(ONE, a, 0))
    for a in range(1, p1 + 1):
        # (u-1)^-a + eps*(-1)^a (u+1)^-a
        f1 = Q((U + 1) ** a, 0, a)
        f2 = Q((U - 1) ** a, 0, a)
        basis.append(f1 + f2 * (eps * (-1) ** a))
    for i in range(0, dR + 1):
        if (-1) ** i == eps:
            basis.append(Q(U ** i))
    return basis
