import sympy as sp
exec(open('check_generic.py').read().split("P,Q=pair()")[0])
P,Q=pair()
for name,E in (("sigmaP",sigma(P)),("sigmaQ",sigma(Q)),("Q",Q)):
    lev={}
    for (l,j),c in E.items(): lev[l]=lev.get(l,0)+c*Y**j
    for l in sorted(lev):
        if l<0: print(name,l,sp.factor(sp.cancel(lev[l])))
