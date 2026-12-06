"""Independent normal-order verification of the three higher-digit certificates."""
import json
import sys
from pathlib import Path

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rring


def reduce(A,n):
    return {key:c%n for key,c in A.items() if c%n}


def verify(label,p,precision,row):
    n=p**precision
    P,Q=[{(i,j):c for i,j,c in row[key]} for key in ("P","Q")]
    assert all(len(A)==len(row[key]) and all(i>=0 and j>=0 and 0<c<n for (i,j),c in A.items())
               for key,A in (("P",P),("Q",Q)))
    assert reduce(P,p)=={(1,0):1}
    assert reduce(Q,p)=={(0,1):1,(2*p-2,p):p-1}
    assert reduce(rring.comm(Q,P),n)=={(0,0):1}
    for A in (P,Q):
        assert reduce(rring.from_R(rring.to_R(A,n)),n)==A
    chain=[]
    for e in range(1,precision+1):
        chain.append(tuple(max(j for i,j in reduce(A,p**e)) for A in (P,Q)))
    if p==7:
        assert chain[:3]==[(0,7),(6,13),(12,13)]
        assert max(max(pair) for pair in chain)==18
        y={(i,0):c//7%7 for (i,j),c in Q.items() if j==13}
        assert all(c%343==0 for (i,j),c in P.items() if j==18)
        assert all(c%343==0 for (i,j),c in Q.items() if j==18)
        expected={(i-35,0):-c for (i,j),c in rring.wmul(rring.wmul(y,y),y).items()}
        actual={(i,0):c//343 for (i,j),c in P.items() if j==18}
        assert reduce(actual,7)==reduce(expected,7) and reduce(actual,7)
    print(label,chain,"integral two-chart basis and unit bracket verified")
    return P,Q


def check_positive_last_block(p,d):
    """c=u f', lc(X1)=-u, lc(U2)=3u/2 are polynomial test coefficients."""
    f={(2*p-2,0):1}
    Y={(2*p-2,d):-2}
    X={(1,d):-1}
    U={(1,2*d):3*pow(2,-1,p)}
    top=lambda A,j:reduce({(i,0):c for (i,h),c in A.items() if h==j},p)
    assert not top(rring.wadd(rring.comm(U,f),rring.comm(Y,X)),2*d-1)
    expected={(2*p-2,0):-15*d}
    assert top(rring.comm(Y,U),3*d-1)==reduce(expected,p)


if __name__=="__main__":
    data=json.loads((HERE/"order_jump_pairs.json").read_text())
    P,Q=verify("7^5",7,5,data["7"])
    U,V=verify("7^6",7,6,data["7-six"])
    assert reduce(P,343)==reduce(U,343) and reduce(Q,343)==reduce(V,343)
    assert (reduce(P,2401),reduce(Q,2401))!=(reduce(U,2401),reduce(V,2401))
    verify("5^5",5,5,data["5"])
    for prime in (7,11):
        for degree in range(1,(prime-3)//2+1):
            check_positive_last_block(prime,degree)
    print("Positive last-block symbols checked at 7 and 11.")
