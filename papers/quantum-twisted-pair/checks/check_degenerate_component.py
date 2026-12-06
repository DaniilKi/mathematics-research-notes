"""Added after refereeing (script written by the reviewing agent, adopted here unchanged except the import path; usage: python check_degenerate_component.py q H).
Referee: the worker's classification relies on sympy.solve returning ONE family, which is not a guarantee against missed
components.  Here: (1) add q1_1 = 0 (the degenerate point beta=infinity): Groebner basis must be [1].
(2) add w*q1_1-1: the RADICAL of the ideal must contain x - f_x(q1_1,q1_2) for every unknown x (radical membership by Rabinowitsch), where f_x is the
family read off from Theorem 1 (beta=q^2/q1_1, t=q1_2/q^2).  Together: variety = Theorem 1 family exactly (over the algebraic closure).
Uses the worker's equation builder only for the ansatz, which I re-read (see REPORT); equations are verified by my own D_q test too."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import classify_window as cw
qv = sp.Rational(sys.argv[1]); H = int(sys.argv[2])
P, Q, syms = cw.build(qv, H, H)
eqs = cw.equations(P, Q, qv)
q11 = sp.Symbol('q1_1'); q12 = sp.Symbol('q1_2'); w = sp.Symbol('w')
g1 = sp.groebner(eqs + [q11], *syms, order='grevlex', domain=sp.QQ)
print("q1_1 = 0: GB =", g1.exprs)
assert g1.exprs == [1]
g2 = sp.groebner(eqs + [w*q11 - 1], *(syms + [w]), order='grevlex', domain=sp.QQ)
beta = qv**2 / q11; t = q12 / qv**2; th = 1/(1-qv); Y = sp.Symbol('Y')
Pf = {(1, 0): 1, (0, 1): -beta/qv, (1, 1): beta*t, (1, 2): beta}
Qf = {(-1, 1): 1, (-1, 0): th, (0, 1): -th - qv*t, (1, 1): qv**2/beta, (0, 2): -(1+qv), (1, 2): qv**2*t, (1, 3): qv**2}
poly = sp.Poly((Y + th)*(1 + sp.Symbol('c1')*Y + sp.Symbol('c2')*Y**2), Y)
ok = True
for name, A, B in (("P", P, Pf), ("Q", Q, Qf)):
    for k in set(A) | set(B):
        a = sp.sympify(A.get(k, 0)); b = sp.sympify(B.get(k, 0))
        if k[0] == -1:   # level -1 of Q built from c1,c2: compare coefficientwise below
            continue
        d = sp.together(a - b)
        num = sp.numer(d); den = sp.denom(d)
        # reduce (a-b) with w substituted for 1/q1_1 : multiply by q1_1 powers -> just reduce numerator times w^k
        e = sp.expand(num)
        if e == 0: continue
        z = sp.Symbol('z')
        # radical membership (Rabinowitsch): ideal + (1 - z*e) must be the unit ideal
        g3 = sp.groebner(list(g2.exprs) + [1 - z*e], *(syms + [w, z]), order='grevlex', domain=sp.QQ)
        if g3.exprs != [1]: ok = False; print("not in radical:", name, k, d)
c1, c2 = sp.symbols('c1 c2')
for e in (c1, c2):
    z = sp.Symbol('z')
    g3 = sp.groebner(list(g2.exprs) + [1 - z*e], *(syms + [w, z]), order='grevlex', domain=sp.QQ)
    if g3.exprs != [1]: ok = False; print("c not zero in radical", e)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
