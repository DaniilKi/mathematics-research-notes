"""Independent check of power-sum Prop 8 / 9(c) (n=3): at most two depth-1 points over y with p_m != 0.

Own parametrisation (not the author's (s,q) charpoly/interpolation): a depth-1 point {0,a,b}, t=b/a.
Normalise p_m=1, p_{m+1}=u, p_{m+2}=z.  If u != 0 then 1+t^{m+1} != 0 and
   a = u(1+t^m)/(1+t^{m+1}),  A(t)=u^m(1+t^m)^{m+1}-(1+t^{m+1})^m = 0,
   z = u^2 (1+t^m)(1+t^{m+2})/(1+t^{m+1})^2.
Classes {t,1/t} <-> unordered points; w=t+1/t.  R_mine(u,z)=Res_w(At(w), z*Dt(w)-u^2*Ct(w)).
We (1) compare R_mine with the author's printed R (up to a constant and powers of u),
(2) recompute the triple-root locus with python-flint resultants.
Usage: python ps_tparam.py m [author_R_string_file]
"""
import sys, time
import sympy as sp
import flint

t, w, u, z = sp.symbols('t w u z')

def to_w(P, k):
    """P(t) palindromic of degree 2k -> Q(w) with P = t^k Q(t+1/t)."""
    L = sp.expand(P / t**k)
    Q = sp.Integer(0)
    for _ in range(4 * k + 5):
        if L == 0:
            break
        terms = sp.Poly(sp.expand(L * t**k), t)
        j = terms.degree() - k
        c = terms.LC()
        Q += c * w**j
        L = sp.expand(L - c * (t + 1/t)**j)
    assert L == 0, 'not palindromic'
    return sp.expand(Q)

def main():
    m = int(sys.argv[1])
    t0 = time.time()
    A = sp.expand(u**m * (1 + t**m)**(m + 1) - (1 + t**(m + 1))**m)
    C = sp.expand((1 + t**m) * (1 + t**(m + 2)))
    D = sp.expand((1 + t**(m + 1))**2)
    At = to_w(A, m * (m + 1) // 2)
    Ct = to_w(C, m + 1)
    Dt = to_w(D, m + 1)
    # flint resultant in w
    R = flint.fmpq_mpoly_ctx.get(('w', 'u', 'z'), 'lex')
    fA = R.from_dict({k: flint.fmpq(int(v.p), int(v.q)) for k, v in sp.Poly(At, w, u, z).as_dict().items()})
    fB = R.from_dict({k: flint.fmpq(int(v.p), int(v.q)) for k, v in sp.Poly(sp.expand(z * Dt - u**2 * Ct), w, u, z).as_dict().items()})
    Rm = fA.resultant(fB, 'w')
    Ruz = sp.Poly(sp.sympify(str(Rm).replace('^', '**')), u, z)
    print('m =', m, ' deg_z R_mine =', Ruz.degree(z), ' deg_u =', Ruz.degree(u), ' L2 =', m * (m + 1) // 2,
          ' (%.1fs)' % (time.time() - t0))
    # strip powers of u and content
    Rex = sp.factor_list(Ruz.as_expr())
    print('factor_list of R_mine (factor, exp) degrees:', [(sp.Poly(f, u, z).total_degree(), e) for f, e in Rex[1]])
    core = sp.Integer(1)
    for f, e in Rex[1]:
        if sp.Poly(f, u, z).degree(z) > 0:
            core *= f**e
    core = sp.Poly(core, u, z)
    ok_auth = None
    if len(sys.argv) > 2:
        s = open(sys.argv[2], encoding='utf8').read().strip()
        Ra = sp.Poly(sp.sympify(s), u, z)
        q, r = sp.div(Ra.as_expr(), core.as_expr(), u, z)
        ok_auth = (r == 0 and sp.Poly(q, u, z).total_degree() == 0)
        print('author R / core(R_mine) =', q, ' remainder zero:', r == 0)
    # triple-root locus with flint: gcd of Res_z(R,R_z), Res_z(R_z,R_zz), Res_z(R,R_zz)
    ctx = flint.fmpz_mpoly_ctx.get(('u', 'z'), 'lex')
    cp = core.as_expr()
    den = sp.lcm([sp.fraction(c)[1] for c in core.coeffs()])
    cp = sp.Poly(sp.expand(cp * den), u, z)
    F = ctx.from_dict({k: int(v) for k, v in cp.as_dict().items()})
    Fz = F.derivative('z'); Fzz = Fz.derivative('z')
    r1 = F.resultant(Fz, 'z'); r2 = Fz.resultant(Fzz, 'z'); r3 = F.resultant(Fzz, 'z')
    g = r1.gcd(r2).gcd(r3)
    gs = sp.Poly(sp.sympify(str(g).replace('^', '**')), u)
    sqf = sp.sqf_list(gs.as_expr())
    print('gcd of three resultants, sqf:', [(str(f), e) for f, e in sqf[1]])
    rad = sp.Integer(1)
    for f, e in sqf[1]:
        rad *= f
    rad_ok = sp.expand(rad - (u**m - 1)) == 0 or sp.expand(rad + (u**m - 1)) == 0
    print('radical == u^m - 1 :', rad_ok)
    # at u=1: roots of multiplicity >=3
    R1 = sp.Poly(core.as_expr().subs(u, 1), z)
    mult3 = [(str(f), e) for f, e in sp.sqf_list(R1.as_expr())[1] if e >= 3]
    print('R(1,z) factors of multiplicity >=3:', mult3)
    # u = 0 is outside the parametrisation; check separately that u=0 is not a triple-root u
    ok = rad_ok and mult3 == [('z - 1', m)] and (ok_auth in (None, True))
    print('PASS' if ok else 'FAIL', 'ps_tparam m=%d (%.1fs)' % (m, time.time() - t0))
    sys.exit(0 if ok else 1)

main()
