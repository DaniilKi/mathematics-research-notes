"""Proposition C.9 (cotangent scaling, the Weyl converse of step 4), exact over Q(a).

For a with a^12 = 1 (a = i, a primitive 12th root, a primitive cube root with symbolic t),
lambda_2(r) = lambda_1(a r), d = a^6, beta = a^3/d = a^-3, e = d/a^2, f = 24(d-1)/(a^2 r^2):
the chart automorphism sigma: r -> a r, y -> beta y, d_r -> d_r/a, d_y -> d_y/beta satisfies
  sigma(H1)=d H2, sigma(K1)=d K2, sigma(Z1)=Z2/beta, sigma(A1)=d A2, sigma(B1)=beta B2,
  sigma(S1)=e S2+f, sigma(T1)=T2/e, and sigma(D1) - (D2 + (f'/e) T2)/a is a function of r alone
(printed).  Control: a primitive 9th root (a^9=1, a^3!=1) with lambda_2(r)=lambda_1(ar):
the transport of Z fails (sigma(Z1) is not a scalar multiple of Z2).
"""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from ops import Ring, report
from construction import build


def run_case(name, minpoly, order, lam1_terms, extra=(), control=False):
    """minpoly: coefficients of the monic minimal polynomial of a (low to high, without leading 1).
    order: N with a^N = 1.  lam1_terms: list of (coeff_poly_builder, power)."""
    R = Ring(extra=['z'] + list(extra), minpoly=('z', minpoly))
    zi = R.idx['z']

    def apow(k):
        return R.var('z', k % order) if k % order else R.const(1)

    def lam_of(scale_pow):
        out = {}
        for cf, k in lam1_terms:
            out = R.add(out, R.mul(R.mul(cf(R), R.var('r', k)), apow(scale_pow * k)))
        return out

    lam1 = lam_of(0)
    lam2 = lam_of(1)               # lambda_1(a r)
    O1 = build(R, lam1, chart=True)
    O2 = build(R, lam2, chart=True)
    beta_exp = -3                  # beta = a^-3

    def sig_poly(c):
        out = {}
        for e, v in c.items():
            m, n = e[0], e[1]
            out = R.add(out, R.mul({e: v}, apow(m + beta_exp * n)))
        return out

    def sigma(Op):
        out = {}
        for (i, j), c in Op.items():
            cc = R.mul(sig_poly(c), apow(-i - beta_exp * j))
            out = R.oadd(out, R.op(cc, i, j))
        return out

    d = apow(6)
    beta = apow(beta_exp)
    e_ = R.mul(d, apow(-2))
    res = []
    if not control:
        res.append((name + ': sigma(H1) = d H2', R.oeq(sigma(O1['H']), R.oscale(O2['H'], d))))
        res.append((name + ': sigma(K1) = d K2', R.oeq(sigma(O1['K']), R.oscale(O2['K'], d))))
        res.append((name + ': sigma(Z1) = Z2/beta', R.oeq(sigma(O1['Z']), R.oscale(O2['Z'], apow(3)))))
        res.append((name + ': sigma(A1) = d A2', R.oeq(sigma(O1['A']), R.oscale(O2['A'], d))))
        res.append((name + ': sigma(B1) = beta B2', R.oeq(sigma(O1['B']), R.oscale(O2['B'], beta))))
        f = R.mul(R.scale(R.add(d, R.const(-1)), 24), R.mul(apow(-2), R.var('r', -2)))
        res.append((name + ': sigma(S1) = e S2 + f',
                    R.oeq(sigma(O1['S']), R.oadd(R.oscale(O2['S'], e_), R.op(f)))))
        res.append((name + ': sigma(T1) = T2/e', R.oeq(sigma(O1['T']), R.oscale(O2['T'], R.mul(apow(2), apow(-6))))))
        fp_over_e = R.mul(R.dr(f), R.mul(apow(2), apow(-6)))
        Dstar = R.oscale(R.oadd(O2['D'], R.oscale(O2['T'], fp_over_e)), apow(-1))
        diff = R.oadd(sigma(O1['D']), Dstar, -1)
        only_r = all(k == (0, 0) for k in diff) and all(ex[1] == 0 for c in diff.values() for ex in c)
        res.append((name + ': sigma(D1) - D* lies in C(r)', only_r))
        res.append((name + ': sigma(D1) = D* exactly', R.is_zero(diff)))
        print('   %s: sigma(D1) - D* = %s' % (name, diff.get((0, 0), {}) or '0'))
        # independent recheck of D*'s brackets with the images
        one = R.op(R.const(1))
        res.append((name + ': [D*, a r] = 1, [D*, eS2+f] = 0, [D*, T2/e] = 0',
                    R.oeq(R.comm(Dstar, sigma(O1['r'])), one) and R.is_zero(R.comm(Dstar, sigma(O1['S'])))
                    and R.is_zero(R.comm(Dstar, sigma(O1['T'])))))
    else:
        # control: Z transport fails, i.e. sigma(Z1) is not c * Z2 for the scalar c = beta^-1 or any constant
        sZ = sigma(O1['Z'])
        lead = (0, 2)
        c = None
        okc = True
        # find c from the d_y^2 coefficient ratio, test proportionality
        a2 = sZ.get(lead); b2 = O2['Z'].get(lead)
        prop = R.oeq(R.oscale(sZ, b2), R.oscale(O2['Z'], a2)) if a2 and b2 else False
        res.append((name + ': transport of Z fails (sigma(Z1) not proportional to Z2)', not prop))
    return res


res = []
print('check_converse: exact over Q(a), chart tuple')
one = lambda R: R.const(1)
two = lambda R: R.const(2)
# a = i: minimal polynomial z^2 + 1 (a^4 = 1, so a^12 = 1)
res += run_case('a=i, lambda1=1+r^5+2r^6-r^9', [1, 0], 4,
                [(one, 0), (one, 5), (two, 6), (lambda R: R.const(-1), 9)])
res += run_case('a=zeta12, lambda1=1+r^5+3r^7', [1, 0, -1, 0], 12,
                [(one, 0), (one, 5), (lambda R: R.const(3), 7)])
res += run_case('a=omega, lambda1=1+t r^5+r^9 (t symbolic)', [1, 1], 3,
                [(one, 0), (lambda R: R.var('t'), 5), (one, 9)], extra=['t'])
res += run_case('control a=zeta9 (a^9=1, a^3!=1), lambda1=1+r^5+r^9', [1, 0, 0, 1, 0, 0], 9,
                [(one, 0), (one, 5), (one, 9)], control=True)
report(res)
