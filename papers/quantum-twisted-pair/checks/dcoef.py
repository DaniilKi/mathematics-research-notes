"""Replace q^2/beta by a free symbol d: print the Y-coefficients of QP-qPQ-1 (should be only Y^2, Y^3, proportional to Delta=q^2-beta d)."""
import sympy as sp, sys
exec(open('check_generic.py').read().split("P,Q=pair()")[0])
d=sp.symbols('d')
P,Q=pair()
Q={k:v for k,v in Q.items()}
Q[(1,1)]=d
r=add(add(nmul(Q,P),nmul(P,Q),-q),{(0,0):1},-1)
lev={}
for (l,j),c in r.items(): lev.setdefault(j,0); lev[j]+=c*sp.Symbol('u')**l
D=q**2-b*d
ok=True
for j in sorted(lev):
    print("Y^%d:"%j, sp.factor(sp.cancel(lev[j])))
u=sp.Symbol('u')
e2=u*(q-1)*D*(q**2*t*u-q-1)/q; e3=q*u**2*(q**2-1)*D
ok = sp.cancel(lev.get(2,0)-e2)==0 and sp.cancel(lev.get(3,0)-e3)==0 and set(lev)<={2,3}
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
