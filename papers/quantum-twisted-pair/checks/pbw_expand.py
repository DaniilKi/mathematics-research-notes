"""Expand P, Q of Theorem 1 in the PBW basis u^i v^j of A_q (rule v u = q u v + 1) over Q(q,beta,t).
Own implementation (dict of (i,j)->coeff, sympy rational functions).  Used for the q->1 analysis."""
import sympy as sp, itertools, sys
q,b,t,e=sp.symbols('q beta t epsilon')
th=1/(1-q)
def qint(n): return sum(q**i for i in range(n))
cache={}
def vb_ua(bb,a):
    if (bb,a) in cache: return cache[(bb,a)]
    if bb==0: r={(a,0):sp.Integer(1)}
    else:
        r={}
        for (aa,b2),c in vb_ua(bb-1,a).items():
            r[(aa,b2+1)]=r.get((aa,b2+1),0)+c*q**aa
            if aa>0: r[(aa-1,b2)]=r.get((aa-1,b2),0)+c*qint(aa)
    cache[(bb,a)]=r; return r
def mul(A,B):
    r={}
    for (a,bb),c in A.items():
        for (c2,d2),e2 in B.items():
            for (i,j),co in vb_ua(bb,c2).items():
                r[(a+i,j+d2)]=r.get((a+i,j+d2),0)+c*e2*co
    return {k:sp.cancel(v) for k,v in r.items() if sp.cancel(v)!=0}
def add(A,B,c=1):
    r=dict(A)
    for k,v in B.items(): r[k]=sp.cancel(r.get(k,0)+c*v)
    return {k:v for k,v in r.items() if v!=0}
ONE={(0,0):sp.Integer(1)}; U={(1,0):sp.Integer(1)}; V={(0,1):sp.Integer(1)}
Yel=add(mul(U,V),ONE,-th)
Y2=mul(Yel,Yel); Y3=mul(Y2,Yel)
def sc(A,c): return {k:sp.cancel(c*v) for k,v in A.items()}
P=add(add(U,sc(mul(add(sc(U,t),ONE,-1/q),Yel),b)),sc(mul(U,Y2),b))
Q=add(V,mul(add(sc(ONE,-th-q*t),sc(U,q**2/b)),Yel))
Q=add(Q,mul(add(sc(ONE,-(1+q)),sc(U,q**2*t)),Y2))
Q=add(Q,sc(mul(U,Y3),q**2))
if __name__=="__main__":
    r=add(add(mul(Q,P),mul(P,Q),-q),ONE,-1)  # PBW check of the identity
    print("QP-qPQ-1 == 0 :",r=={})
    for name,X in (("P",P),("Q",Q)):
        print(name)
        for k in sorted(X): print("  ",k,sp.factor(X[k]))
