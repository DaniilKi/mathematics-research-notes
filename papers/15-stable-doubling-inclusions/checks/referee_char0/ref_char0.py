"""Own char-0 checks of SECTION.md C.2(a),(b), C.3, C.4 (+ reviews-5 observation lambda = 1+r^3, 1+r^4).
Exact over Q (fractions).  Usage: python -X utf8 ref_char0.py
"""
import sys, time
import sympy as sp
from fractions import Fraction as Fr
from lw import Ring
from objects import build

res = []
def rep(name, ok):
    res.append(ok); print(('PASS ' if ok else 'FAIL ') + name, flush=True)

def iszero(A):
    return not A

t0 = time.time()
# ---------------- C.2 (a),(b): generic t, lambda = L0 (r-constant symbol here: no d_r involved)
R = Ring(syms=['t', 'L0'])
for interp in (False, True):
    ob = build(R, R.sym('L0'), {}, t=R.sym('t'), interp=interp)
    A, B, Z, H = ob['A'], ob['B'], ob['Z'], ob['H']
    k = R.comm(A, B)
    rep('C.2(a) [A_t,B_t] = 3/8 r^3 t^3 (interp=%s)' % interp, k == R.op(R.mono(3, 0, Fr(3, 8), t=3)))
    rep('[H,y] = r^3 (interp=%s)' % interp, R.comm(H, R.op(R.mono(0, 1))) == R.op(R.mono(3, 0)))
    # d/dL0 coefficientwise
    def dL(Op):
        out = {}
        i = R.idx['L0']
        for key, c in Op.items():
            d = {}
            for kk, v in c.items():
                if kk[i]:
                    k2 = list(kk); k2[i] -= 1
                    d[tuple(k2)] = d.get(tuple(k2), 0) + v * kk[i]
            d = R.clean(d)
            if d: out[key] = d
        return out
    trc = R.mono(3, 0, 1, t=1)
    for nm, X in (('A', A), ('B', B)):
        lhs = R.oscale(dL(X), trc)
        rhs = R.oscale(R.comm(Z, X), R.const(-2))
        rep('C.2(b) t r^3 dLam %s = -2[Z,%s] (interp=%s)' % (nm, nm, interp), R.oadd(lhs, rhs, -1) == {})
print('C.2 time %.1f s' % (time.time() - t0), flush=True)

# ---------------- C.3 for arbitrary lambda(r): chain L0 -> L1 -> L2 -> L3
R = Ring(syms=['L0', 'L1', 'L2', 'L3', 'L4'], chain={'L0': 'L1', 'L1': 'L2', 'L2': 'L3', 'L3': 'L4'})
for interp in (False, True):
    ob = build(R, R.sym('L0'), R.sym('L1'), interp=interp)
    D, S, T = ob['D'], ob['S'], ob['T']
    rop = R.op(R.mono(1, 0))
    rep('C.3 [D,r]=1 (interp=%s)' % interp, R.comm(D, rop) == R.op(R.const(1)))
    rep('C.3 [S,T]=1 (interp=%s)' % interp, R.comm(S, T) == R.op(R.const(1)))
    rep('C.3 [D,S]=0 (interp=%s)' % interp, R.comm(D, S) == {})
    rep('C.3 [D,T]=0 (interp=%s)' % interp, R.comm(D, T) == {})
    rep('C.3 [r,S]=[r,T]=0 (interp=%s)' % interp, R.comm(rop, S) == {} and R.comm(rop, T) == {})
    G = {k: v for k, v in D.items() if k != (1, 0)}
    rep('C.3 D = d_r + G, G free of d_r, d_y-order 10 (interp=%s)' % interp,
        D.get((1, 0)) == R.const(1) and all(k[0] == 0 for k in G) and max(k[1] for k in G) == 10)
    # control: drop lambda' Z/(12 r^3)
    Dbad = R.oadd(D, R.oscale(ob['Z'], R.mul(R.sym('L1'), R.mono(-3, 0, Fr(1, 12)))), -1)
    rep('control: without lambda\'Z/(12r^3) [D,S] != 0 (interp=%s)' % interp, R.comm(Dbad, S) != {})
print('C.3 time %.1f s' % (time.time() - t0), flush=True)

# ---------------- C.4 membership (C.1(e)): c_j (-3r)^{-j} in k[x,q][syms]
x, q = sp.symbols('x q')
def polyx(R, c, j):
    """c (-3r)^{-j}, with r = x y, y = 2-3xq: return True iff polynomial in x,q (and symbols)."""
    syms = [sp.Symbol(s) for s in R.syms]
    yy = sp.Symbol('yy')
    expr_terms = []
    minx = miny = 0
    for k, v in c.items():
        er, ey = k[0] - j, k[1]
        minx = min(minx, er); miny = min(miny, er + ey)
    tot = 0
    for k, v in c.items():
        er, ey = k[0] - j, k[1]
        m = sp.Rational(v.numerator, v.denominator) * sp.Rational(-1, 3) ** j
        for s, e in zip(syms, k[2:]):
            m *= s ** e
        tot += m * x ** (er - minx) * yy ** (er + ey - miny)
    num = sp.Poly(sp.expand(tot.subs(yy, 2 - 3 * x * q)), x, q, *syms)
    den = sp.Poly(x ** (-minx) * (2 - 3 * x * q) ** (-miny), x, q, *syms)
    qu, rm = sp.div(num, den)
    return rm.is_zero

def member(R, W, allow_dr=False):
    for (a, b), c in W.items():
        if a and not allow_dr:
            return False
        if not polyx(R, c, b):
            return False
    return True

def D0(R):
    # D0 = d_r - y(2-y)(y-1)/(2r) d_y ;  y(2-y)(y-1) = -y^3 + 3y^2 - 2y
    c = R.add(R.add(R.mono(-1, 3, Fr(1, 2)), R.mono(-1, 2, Fr(-3, 2))), R.mono(-1, 1, 1))
    return R.oadd(R.op(R.const(1), 1, 0), R.op(c, 0, 1))

def test_lambda(R, lam, dlam, label, expect=None):
    ob = build(R, lam, dlam, interp=True)
    out = {}
    for nm in ('H', 'K', 'Z', 'S', 'T'):
        out[nm] = member(R, ob[nm])
    out['D-D0'] = member(R, R.oadd(ob['D'], D0(R), -1))
    print('   %s: %s' % (label, out), flush=True)
    return out

Rf = Ring(syms=['f', 'g'])  # lambda = 1 + r^5 f, lambda' = 5 r^4 f + r^5 g ; f, g free (no d_r taken)
lam = Rf.add(Rf.const(1), Rf.mono(5, 0, f=1)); dlam = Rf.add(Rf.mono(4, 0, 5, f=1), Rf.mono(5, 0, g=1))
o = test_lambda(Rf, lam, dlam, 'lambda = 1 + r^5 f (universal)')
rep('C.4 universal lambda in 1 + r^5 k[r]: H,K,Z,S,T, D-D0 polynomial', all(o.values()))
R0 = Ring()
def lamc(coeffs):
    lam = {}; dl = {}
    for e, c in coeffs.items():
        lam = R0.add(lam, R0.mono(e, 0, c))
        if e: dl = R0.add(dl, R0.mono(e - 1, 0, c * e))
    return lam, dl
o = test_lambda(R0, *lamc({0: 1}), 'lambda = 1'); rep('C.4 lambda=1 all polynomial', all(o.values()))
for e in (1, 2, 3, 4):
    o = test_lambda(R0, *lamc({0: 1, e: 1}), 'lambda = 1 + r^%d' % e)
    if e == 1: rep('control lambda=1+r: S not polynomial', not o['S'])
    if e == 2: rep('control lambda=1+r^2: S,T polynomial, D not', o['S'] and o['T'] and not o['D-D0'])
    if e in (3, 4): rep('reviews-5 obs: lambda=1+r^%d all polynomial' % e, all(o.values()))
# universal lambda = 1 + r^3 F (F, F' free symbols)
Rf3 = Ring(syms=['f', 'g'])
lam = Rf3.add(Rf3.const(1), Rf3.mono(3, 0, f=1)); dlam = Rf3.add(Rf3.mono(2, 0, 3, f=1), Rf3.mono(3, 0, g=1))
o = test_lambda(Rf3, lam, dlam, 'lambda = 1 + r^3 F (universal)')
rep('extension: universal lambda in 1 + r^3 k[r] all polynomial', all(o.values()))
# lambda = u + r^3 F with u free: is lambda(0)=1 needed?
Ru = Ring(syms=['u', 'f', 'g'])
lam = Ru.add(Ru.sym('u'), Ru.mono(3, 0, f=1)); dlam = Ru.add(Ru.mono(2, 0, 3, f=1), Ru.mono(3, 0, g=1))
o = test_lambda(Ru, lam, dlam, 'lambda = u + r^3 F (u free)')
print('INFO lambda = u + r^3 F generic u: %s' % o)
for c0 in (0, 2, -1):
    o = test_lambda(R0, *lamc({0: c0}), 'lambda = %d' % c0)
    print('INFO lambda = %d: %s' % (c0, o))
# lambda = 1 + a1 r + a2 r^2 free: which combos? test 1 + r + c r^2 skipped; test 1 + 2r^2 and 1 - r^2
for co in ({0: 1, 2: 2}, {0: 1, 2: -1}, {0: 1, 1: 1, 2: Fr(-1, 2)}):
    o = test_lambda(R0, *lamc(co), 'lambda = %s' % co)
print('time %.1f s' % (time.time() - t0))
print('PASS' if all(res) else 'FAIL')
sys.exit(0 if all(res) else 1)
