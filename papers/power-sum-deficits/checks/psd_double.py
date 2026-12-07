"""Power sums, n=3: is b_1 = 2 attained over a target with p_m != 0?  (papers-6, Prop 9(c); open for m=6.)

Own parametrisation as in ps_tparam.py: depth-1 point {0,a,ta}, normalise p_m=1, p_{m+1}=u, p_{m+2}=z.
For u != 0: A(t) = u^m (1+t^m)^{m+1} - (1+t^{m+1})^m = 0, a = u(1+t^m)/(1+t^{m+1}),
z = u^2 (1+t^m)(1+t^{m+2})/(1+t^{m+1})^2.  Classes {t,1/t} <-> w = t+1/t <-> unordered points.
Rfull(u,z) = Res_w(At(w), z Dt(w) - u^2 Ct(w)) = lc * prod_i (z Dt(w_i) - u^2 Ct(w_i)).
Certificate: if disc_z(Rfull)(u) has a factor coprime to u (u^m - 1) disc_w(At)(u), then at a root u0 of
that factor: lc_w(At) = u^m - 1 != 0, At(u0,.) squarefree, Dt(w_i) != 0 (Dt(w)=0 means t^{m+1}=-1, then
At = u^m (1+t^m)^{m+1} != 0 as t^m != -1), so the multiple z-root z0 comes from two DISTINCT classes
w_i != w_j, i.e. two distinct depth-1 points {0,a,ta} over (1,u0,z0) (a != 0, t != 0, infinity).
Usage: python psd_double.py m [m ...]
"""
import sys, time
import sympy as sp
import flint

t, w, u, z = sp.symbols('t w u z')

def to_w(P, k):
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
    assert L == 0
    return sp.expand(Q)

def run(m):
    t0 = time.time()
    A = sp.expand(u**m * (1 + t**m)**(m + 1) - (1 + t**(m + 1))**m)
    C = sp.expand((1 + t**m) * (1 + t**(m + 2)))
    D = sp.expand((1 + t**(m + 1))**2)
    At, Ct, Dt = to_w(A, m*(m+1)//2), to_w(C, m+1), to_w(D, m+1)
    ctx = flint.fmpz_mpoly_ctx.get(('w', 'u', 'z'), 'lex')
    def mk(e):
        return ctx.from_dict({k: int(v) for k, v in sp.Poly(e, w, u, z).as_dict().items()})
    fA = mk(At); fB = mk(sp.expand(z*Dt - u**2*Ct))
    Rf = fA.resultant(fB, 'w')                       # in u, z
    Dz = Rf.discriminant('z')                        # in u
    DA = fA.discriminant('w')                        # in u (z absent)
    def upoly(f):
        d = {}
        for (ew, eu, ez), c in zip(f.monoms(), f.coeffs()):
            assert ew == 0 and ez == 0
            d[eu] = int(c)
        n = max(d)
        return flint.fmpz_poly([d.get(i, 0) for i in range(n + 1)])
    pz, pa = upoly(Dz), upoly(DA)
    bad = pa * flint.fmpz_poly([0, 1]) * flint.fmpz_poly([-1] + [0]*(m-1) + [1])
    rest = pz
    while True:
        g = rest.gcd(bad)
        if g.degree() <= 0:
            break
        rest = rest // g
    fl = rest.factor()[1] if rest.degree() > 0 else []
    print('m=%d: deg_z Rfull=%d, deg disc_z=%d, deg disc_w(At)=%d, remaining factor degrees %s (%.1fs)'
          % (m, Rf.degrees()[2], pz.degree(), pa.degree(), sorted((f.degree(), e) for f, e in fl), time.time() - t0),
          flush=True)
    return rest.degree() > 0, fl

ok_all = True
res = {}
for m in [int(x) for x in sys.argv[1:]]:
    att, fl = run(m)
    res[m] = att
    print('  m=%d: b_1 = 2 over some target with p_m != 0: %s' % (m, 'ATTAINED (certificate)' if att else 'no certificate'))
print('RESULT:', res)
print('PASS')
