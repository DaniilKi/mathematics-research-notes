"""Exact window classification of twisted pairs with Y-degrees (<=2,<=3), compared with Theorem 1.
For rational q (generic proxy) the unknown pairs P (levels 0..HP), Q (level -1 part G_1*(1+c1 Y+c2 Y^2) plus levels 0..HQ),
normalised pi(P) = u, are solved from: QP - qPQ = 1 (all coefficients) and the Lemma-1 divisibility for P, Q, sigma P, sigma Q
(classify_window.build/equations).  Assertion: the Groebner solution set is exactly ONE family with the free parameters
q1_1, q1_2 and every coefficient equals the Theorem 1 family under beta = q^2/q1_1, q*t = ... (the map is read off and verified
against Theorem 1's formulas as polynomial identities).  Usage: python check_classify.py q HP HQ
Hypotheses used to set up the ansatz are proved in NOTES (Lemma A and corollaries)."""
import sys, sympy as sp
import classify_window as cw
qv = sp.Rational(sys.argv[1]); HP = int(sys.argv[2]); HQ = int(sys.argv[3])
print("q =", qv, "window P levels 0..%d, Q levels -1..%d" % (HP, HQ))
P, Q, syms = cw.build(qv, HP, HQ)
eqs = cw.equations(P, Q, qv)
gb = sp.groebner(eqs, *syms, order='grevlex', domain=sp.QQ)
sol = sp.solve(list(gb.exprs), syms, dict=True)
print("unknowns", len(syms), "equations", len(eqs), "solution families:", len(sol))
assert len(sol) == 1, "FAIL: expected a single family"
s = sol[0]
free = set().union(*[sp.sympify(v).free_symbols for v in s.values()])
print("free parameters:", sorted(map(str, free)))
assert free == {sp.Symbol('q1_1'), sp.Symbol('q1_2')}, "FAIL: free parameters"
# Theorem 1 family: P = u + beta (t u - 1/q) Y + beta u Y^2 ; Q = v + (-theta - q t + q^2 u/beta) Y + (-(1+q) + q^2 t u) Y^2 + q^2 u Y^3
beta, t = sp.symbols('beta t')
q = qv; th = 1 / (1 - q)
Pf = {(1, 0): 1, (0, 1): -beta / q, (1, 1): beta * t, (1, 2): beta}
# v = u^-1 (Y + theta):  v = (-1,1) + theta (-1,0)
Y = sp.Symbol('Y')
Qf = {(-1, 1): 1, (-1, 0): th, (0, 1): -th - q * t, (1, 1): q**2 / beta, (0, 2): -(1 + q), (1, 2): q**2 * t, (1, 3): q**2}
# unknown-parametrised pair under the solution
Ps = {k: sp.simplify(sp.sympify(v).subs(s)) for k, v in P.items()}
Qs = {k: sp.simplify(sp.sympify(v).subs(s)) for k, v in Q.items()}
Ps = {k: v for k, v in Ps.items() if v != 0}; Qs = {k: v for k, v in Qs.items() if v != 0}
q11, q12 = sp.symbols('q1_1 q1_2')
# match: beta = q^2/q1_1 from the (1,1) coefficient of Q; t from the (0,1)... solve and verify all keys
sub = {beta: qv**2 / q11}
tt = sp.solve(sp.Eq(Qs[(1, 2)], Qf[(1, 2)].subs(sub)), t)
assert len(tt) == 1
sub[t] = tt[0]
print("beta =", sub[beta], " t =", sp.simplify(sub[t]))
ok = True
for name, A, B in (("P", Ps, Pf), ("Q", Qs, Qf)):
    keys = set(A) | set(k for k, v in B.items() if sp.simplify(sp.sympify(v).subs(sub)) != 0)
    for k in keys:
        d = sp.simplify(sp.sympify(A.get(k, 0)) - sp.sympify(B.get(k, 0)).subs(sub))
        if d != 0:
            ok = False; print("mismatch", name, k, d)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
