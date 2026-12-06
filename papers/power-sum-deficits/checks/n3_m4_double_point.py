"""Certificate that for (n,m) = (3,4) two distinct points of depth 1 occur over one target (b_1 = 2 is attained), replacing the earlier
numerical-only evidence (mpmath residual 1e-25) of the paper.
Depth-1 point {0,a,b}: s = a+b, q = ab != 0, p4 = s^4-4s^2 q+2q^2, p5 = s^5-5s^3 q+5 s q^2, p6 = s^6-6 s^4 q+9 s^2 q^2-2 q^3.
Two points (s,q), (S,Q).  Normalisation p4 = 1 for both (legitimate: p_4 != 0 is forced, because over p_4 = 0 there is at most one depth-1
point, see n3_pm0_exact.py / Prop. 9(b); and the scaling (s,q) -> (tau s, tau^2 q) multiplies p_j by tau^j, so p4 can be made 1).
System: p4(s,q)=1, p4(S,Q)=1, p5(s,q)=p5(S,Q), p6(s,q)=p6(S,Q), q Q (q-Q) != 0 (so both points have depth exactly 1 and the points differ).
EXACT STEPS (sympy Groebner bases over Q):
 (1) adjoin t*q*Q*(q-Q) - 1; compute the grevlex Groebner basis; it is not [1];  (2) it is zero-dimensional (so the variety is a finite non-empty
     set by the Nullstellensatz); (3) FGLM to lex: the last generator is a polynomial in Q alone; we print its factorisation over Q;
 (4) as a sanity check (NOT part of the certificate) a numerical solution is computed from the lex basis at 60 digits and all original
     equations and inequations are verified.
Prints parameters, PASS/FAIL."""
import sys
import sympy as sp
from sympy import symbols, groebner, QQ, Poly, factor_list
import mpmath as mp
import guard
guard.start(max_gb=2.0, max_min=14)

s, q, S, Q, t = symbols('s q S Q t')
def P(s, q):
    return (s**4 - 4*s**2*q + 2*q**2, s**5 - 5*s**3*q + 5*s*q**2, s**6 - 6*s**4*q + 9*s**2*q**2 - 2*q**3)
a = P(s, q); b = P(S, Q)
base = [a[0] - 1, b[0] - 1, sp.expand(a[1] - b[1]), sp.expand(a[2] - b[2])]
print("parameters: (n,m)=(3,4); p4 normalised to 1; unknowns s,q,S,Q; inequations q*Q*(q-Q) != 0 via t")
G = groebner(base + [sp.expand(t * q * Q * (q - Q) - 1)], t, s, q, S, Q, order='grevlex', domain=QQ)
if list(G.exprs) == [1]:
    print("FAIL: unit ideal"); sys.exit(1)
print("grevlex basis: %d elements, not the unit ideal; zero-dimensional: %s" % (len(G.exprs), G.is_zero_dimensional))
if not G.is_zero_dimensional:
    print("FAIL"); sys.exit(1)
G2 = G.fglm('lex')
last = G2.exprs[-1]
assert not last.has(t, s, q, S)
fl = factor_list(last)
print("last lex generator (in Q only), factorisation over Q:")
for f, e in fl[1]: print("   (%s)^%d" % (f, e))
sqfree = all(e == 1 for _, e in fl[1])
print("squarefree:", sqfree)
# numerical sanity check
mp.mp.dps = 60
Qpoly = Poly(last, Q)
roots = mp.polyroots([mp.mpf(int(c.p)) / mp.mpf(int(c.q)) for c in Qpoly.all_coeffs()], maxsteps=2000, extraprec=600)
done = False
for Qr in roots:
    # remaining generators are linear in t, s, q (given S) and S^2 = poly(Q): solve
    sub = {Q: sp.Float(0)}  # placeholder, not used
    cand = []
    # S^2 = value from the generator of the form (... + c*S**2)
    gS = [g for g in G2.exprs if g.has(S) and not g.has(t, s, q)]
    assert len(gS) == 1
    S2 = sp.solve(gS[0], S**2)  # S**2 = poly(Q)
    gv = sp.lambdify(Q, S2[0], 'mpmath')
    S2v = gv(Qr)
    for Sr in (mp.sqrt(S2v), -mp.sqrt(S2v)):
        gq = [g for g in G2.exprs if g.has(q) and not g.has(t, s, S)][0]
        qr = mp.mpmathify(sp.lambdify(Q, sp.solve(gq, q)[0], 'mpmath')(Qr))
        gs = [g for g in G2.exprs if g.has(s) and not g.has(t, q)][0]
        sr = mp.mpmathify(sp.lambdify((Q, S), sp.solve(gs, s)[0], 'mpmath')(Qr, Sr))
        A = [x(sr, qr) if False else None for x in ()]
        def Pn(s_, q_): return (s_**4 - 4*s_**2*q_ + 2*q_**2, s_**5 - 5*s_**3*q_ + 5*s_*q_**2, s_**6 - 6*s_**4*q_ + 9*s_**2*q_**2 - 2*q_**3)
        pa = Pn(sr, qr); pb = Pn(Sr, Qr)
        res = max(abs(pa[0] - 1), abs(pb[0] - 1), abs(pa[1] - pb[1]), abs(pa[2] - pb[2]))
        if res < mp.mpf(10) ** -40 and abs(qr) > 1e-6 and abs(Qr) > 1e-6 and abs(qr - Qr) > 1e-6:
            print("numerical solution: s=%s q=%s S=%s Q=%s" % tuple(mp.nstr(x, 15) for x in (sr, qr, Sr, Qr)))
            print("  residual %s; p4,p5,p6 of both points: %s | %s" % (mp.nstr(res, 3), [mp.nstr(x, 10) for x in pa], [mp.nstr(x, 10) for x in pb]))
            done = True; break
    if done: break
if not done:
    print("FAIL: no numerical solution reproduced from the lex basis"); sys.exit(1)
print("RESULT: for (n,m)=(3,4) there are two distinct depth-1 points over one target, hence b_1 = 2 occurs (exact: proper zero-dimensional saturated ideal)")
print("PASS")
