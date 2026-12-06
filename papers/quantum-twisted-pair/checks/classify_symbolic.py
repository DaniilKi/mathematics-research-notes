"""Same as classify_window.py but with q a transcendental (symbolic) parameter: Groebner basis over Q(q).
Usage: python classify_symbolic.py HP HQ"""
import sys, sympy as sp
import classify_window as cw
q = sp.Symbol('q')
HP, HQ = int(sys.argv[1]), int(sys.argv[2])
P, Q, syms = cw.build(q, HP, HQ)
eqs = cw.equations(P, Q, q)
eqs = [sp.numer(sp.together(e)) for e in eqs]
print("unknowns", len(syms), "equations", len(eqs))
dom = sp.QQ.frac_field(q)
gb = sp.groebner(eqs, *syms, order='grevlex', domain=dom)
print("Groebner basis size", len(gb.exprs))
sol = sp.solve(list(gb.exprs), syms, dict=True)
print("solutions:", len(sol))
for s in sol: print("  ", {k: sp.factor(v) for k, v in s.items()})
