"""Section 4: the conic-preserving etale endomorphisms (Chebyshev maps) and the double cover e_2.
Maps (s,Z,c) -> (eps*delta*s*U_{n-1}(Z)/sqrt(A), eps*T_n(Z), A c).  We take A = square so that everything is over Q.
Checks: lands on S; eta^*omega = kappa*omega with kappa = delta*n*sqrt(A) nonzero constant (hence etale);
degree n by Groebner fibre count at generic points; property (H); e_2 omits D_0={b=c=0}, finite of degree 2 over the complement."""
import sympy as sp, random
from sfun import *
R = Report("check_chebyshev")
Zs = sp.symbols('Zs')
def cheb(n):
    T = sp.chebyshevt(n, Zs); U = sp.chebyshevu(n-1, Zs)
    return sp.expand(T), sp.expand(U)

def cmap(n, eps, delta, a):   # a = sqrt(A), rational
    T, U = cheb(n)
    return (eps*delta*s*U.subs(Zs, Z)/a, eps*T.subs(Zs, Z), a**2*c)

for n in range(1, 7):
    for (eps, delta, a) in ((1, 1, 1), (-1, 1, 2), (1, -1, sp.Rational(1, 3))):
        m = cmap(n, eps, delta, a)
        R.check("n=%d eps=%d delta=%d sqrtA=%s: lands on S" % (n, eps, delta, a), on_S(m))
        k = kappa(m)
        R.check("   kappa = delta*n*sqrtA = %s" % (delta*n*a), sp.simplify(k - delta*n*a) == 0)
        # property (H): eta^*s vanishes on s = 0
        R.check("   (H): eta^*s divisible by s", sp.simplify(m[0].subs(s, 0)) == 0)

# degree by fibre count at generic rational points of S (and at special points)
def gen_pt():
    return pt_on_S(sp.Rational(random.randint(1, 9), random.randint(1, 5)), sp.Rational(random.randint(2, 9), random.randint(1, 5)))
random.seed(3)
for n in range(1, 6):
    m = cmap(n, 1, 1, 1)
    cnts = [fibre_count(m, gen_pt()) for _ in range(2)]
    R.check("n=%d: generic fibre has %d points" % (n, n), cnts == [n, n])

# e_2 = n=2, eps=delta=A=1 : (2sZ, 2Z^2-1, c).  D_0 = {b=c=0} = {Z=-1, c=0}: fibre empty; elsewhere 2 points (also on s=0).
e2 = (2*s*Z, 2*Z**2 - 1, c)
R.check("e_2 equals the n=2 Chebyshev map", all(sp.expand(x - y) == 0 for x, y in zip(e2, cmap(2, 1, 1, 1))))
R.check("div(b) = 2 L_0 + D_0: b = Z^2 on the source; b' = (Z'+1)/2 = Z^2", sp.expand((e2[1] + 1)/2 - Z**2) == 0)
pts_D0 = [(sp.Rational(k), -1, 0) for k in (0, 1, -2, 5)]
R.check("fibre of e_2 over 4 points of D_0 (including (0,-1,0) on L_0) is empty",
        all(fibre_count(e2, p) == 0 for p in pts_D0))
others = [pt_on_S(3, 2), pt_on_S(sp.Rational(1, 2), 5), (0, 1, 7), (0, -1, 7), (0, 1, 0), (0, 1, -2), pt_on_S(2, 1), (4, 1, 0)]
R.check("fibre of e_2 over 8 points off D_0 (including points of L_0, L_1 and of c=0) has exactly 2 points",
        all(fibre_count(e2, p) == 2 for p in others))
R.finish()
