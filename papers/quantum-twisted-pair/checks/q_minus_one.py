"""At q = -1 the window classification (P levels <= 2, Q levels <= 2) shows a 3-parameter family, bigger than Theorem 1's.
Substitute a solution into the equations and verify identity and membership exactly; print it."""
import sympy as sp, sys
import classify_window as cw
q = sp.Integer(-1)
P, Q, syms = cw.build(q, 2, 2)
eqs = cw.equations(P, Q, q)
gb = sp.groebner(eqs, *syms, order='grevlex', domain=sp.QQ)
sol = sp.solve(list(gb.exprs), syms, dict=True)
assert len(sol) == 1
s = sol[0]
print({k: sp.factor(v) for k, v in s.items()})
Ps = {k: sp.simplify(sp.sympify(v).subs(s)) for k, v in P.items()}
Qs = {k: sp.simplify(sp.sympify(v).subs(s)) for k, v in Q.items()}
Ps = {k: v for k, v in Ps.items() if v != 0}; Qs = {k: v for k, v in Qs.items() if v != 0}
print("P =", Ps); print("Q =", Qs)
res = [sp.simplify(e.subs(s)) for e in cw.equations(P, Q, q)]
ok = all(r == 0 for r in res)
print("all identity and membership equations vanish identically on the family:", ok)
free = sorted(set().union(*[sp.sympify(v).free_symbols for v in s.values()]) , key=str)
nonfam = any(k[0] > 1 for k in Ps)  # a P-level above 1 does not occur in the Theorem 1 family
print("free parameters:", free, "; P has a level >= 2 term (outside Theorem 1):", nonfam)
ok = ok and nonfam
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
