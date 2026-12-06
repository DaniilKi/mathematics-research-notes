"""Symbolic proof-check over Q(q,beta,t): identity QP-qPQ=1 in D_q, Y-degrees, divisibility criterion for P,Q,sigma P,sigma Q
as polynomial identities (generic q, hence every q != 0,1 with beta != 0 since all denominators are q, 1-q, beta).
Also negative controls (perturbed pair fails). Prints PASS/FAIL."""
import sys, sympy as sp
q, b, t, Y = sp.symbols('q beta t Y')
eps = 1 - q; th = 1/eps
def addto(r,k,v):
    r[k] = sp.cancel(r.get(k,0)+v)
    if r[k]==0: del r[k]
def nmul(A,B):
    r={}
    for (a,i),c in A.items():
        for (c2,j),e in B.items(): addto(r,(a+c2,i+j),c*e*q**(i*c2))
    return r
def add(A,B,c=1):
    r=dict(A)
    for k,v in B.items(): addto(r,k,c*v)
    return r
def sigma(A):
    r={}
    for (l,j),c in A.items():
        pol={0:sp.Integer(1)}
        for i in range(j):
            new={}
            for k,v in pol.items():
                addto(new,k,v); addto(new,k+1,-v*eps*q**(-i))
            pol=new
        for k,v in pol.items(): addto(r,(l-k,j),c*v)
    return r
def G(k): return sp.prod([Y+th*q**i for i in range(k)])
def member(A):
    lev={}
    for (l,j),c in A.items(): lev.setdefault(l,0); lev[l]+=c*Y**j
    for l,f in lev.items():
        if l<0:
            rem=sp.rem(sp.Poly(sp.together(f),Y,domain=sp.QQ.frac_field(q,b,t)),sp.Poly(G(-l),Y,domain=sp.QQ.frac_field(q,b,t)))
            if not rem.is_zero: return False
    return True
def pair(pert=0):
    P={(1,0):1,(1,1):b*t,(0,1):-b/q,(1,2):b}
    Q={(-1,0):th,(-1,1):1,(0,1):-th-q*t,(1,1):q**2/b,(0,2):-(1+q),(1,2):q**2*t,(1,3):q**2}
    if pert: Q=add(Q,{(2,0):pert})
    return {k:sp.cancel(v) for k,v in P.items()},{k:sp.cancel(v) for k,v in Q.items()}
P,Q=pair()
r=add(add(nmul(Q,P),nmul(P,Q),-q),{(0,0):1},-1)
ok = (r=={})
print("QP-qPQ-1 = 0 over Q(q,beta,t):",ok)
res=[member(X) for X in (P,Q,sigma(P),sigma(Q))]
print("P,Q,sigma P,sigma Q satisfy the divisibility criterion:",res); ok&=all(res)
# controls
P2,Q2=pair(1)
c1 = add(add(nmul(Q2,P2),nmul(P2,Q2),-q),{(0,0):1},-1)!={}
c2 = not member({(-1,1):1,(-1,0):th*q})  # wrong constant in G_1
c3 = not member(sigma({(-1,0):th,(-1,1):1}))
print("controls (perturbed pair fails identity; bad level-(-1) polynomial rejected; sigma v rejected):",c1,c2,c3); ok&=c1 and c2 and c3
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
