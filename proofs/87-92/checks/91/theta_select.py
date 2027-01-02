"""Exact point selection for Sections 7 and 8. Python 3.10+, standard library.
Illustration: python -B theta_select.py 5 --out example.json
High polynomial cost. Small sizes only test selection and certificates.
"""
from fractions import Fraction as Q
from math import comb, prod, lcm, ceil, isqrt
from functools import lru_cache
import argparse, json
if not __debug__:
    raise RuntimeError("Keep assertions enabled")

def ceilroot(n):
    return isqrt(n-1)+1

@lru_cache(None)
def choose(k,l):
    return comb(k,l) if 0<=l<=k else 0

def paircount(a,b,x,y):
    # mismatches x,y in the free coordinates to the two references
    if (x+y-b)%2: return 0
    return choose(a,(x+y-b)//2)*choose(b,(x-y+b)//2)

def mat(n,f):
    return [[f(i,j) for j in range(n)] for i in range(n)]

def inv_spd(A):
    n=len(A)
    X=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        p=X[i][i]
        assert p>0
        X[i]=[a/p for a in X[i]]
        for j in range(n):
            if j!=i:
                X[j]=[b-X[j][i]*a for a,b in zip(X[i],X[j])]
    return [row[n:] for row in X]

def trace(A):
    return sum(row[i] for i,row in enumerate(A))

def build(N):
    if N<4: raise ValueError("Use N >= 4")
    h=ceilroot(N)
    m=2*ceilroot((N-1).bit_length())
    D=4**m
    u=ceilroot(m)
    rt=isqrt(D)
    assert comb(D,m)>=N**4
    # z*sqrt(D) is D-2d. Keep shells with distance d even.
    nodes=[]
    for d in range(D,0,-2):
        if -4*u*rt<=D-2*d<=-2*u*rt and (not nodes or 2*u*(nodes[-1]-d)>=rt):
            nodes.append(d)
            if len(nodes)==m: break
    if len(nodes)<m: raise ValueError("Not enough shells")
    size=1<<(D-1)
    W={}
    for d in nodes:
        others=[a for a in nodes if a!=d]
        num=sum(choose(D,k)*prod(k-a for a in others) for k in range(0,D+1,2))
        W[d]=Q(num,choose(D,d)*prod(d-a for a in others))
    for j in range(m):
        assert sum(choose(D,k)*k**j for k in range(0,D+1,2))==sum(choose(D,k)*w*k**j for k,w in W.items())
    B=ceil(max([Q(1)]+[abs(v-1) for v in W.values()]))
    c=lcm(*(v.denominator for v in W.values()))
    P={d:int(c*v) for d,v in W.items()}
    den=B*c
    # K=(P-c)/den, H=G/(size*den^2).
    G={}
    for b in range(0,D+1,2):
        G[b]=sum(v*w*paircount(D-b,b,d,e) for d,v in P.items() for e,w in P.items())-size*c*c
    denH=size*den**2
    assert 0<=G[0]<=denH
    assert sum(choose(D,k)*g*g for k,g in G.items())*N**4<=2*size*denH**2

    pts=[]
    def dist(i,j): return (pts[i]^pts[j]).bit_count()
    def K(d): return Q(P.get(d,0)-c,den)
    def resolv(n,sign):
        return inv_spd(mat(n,lambda i,j: (64*h+Q(n,h))*(i==j)+sign*K(dist(i,j))))
    for j in range(N):
        M=mat(j,lambda i,k:Q(0))
        for sign in (1,-1):
            R=inv_spd(mat(j,lambda i,k: (64*h+Q(j+1,h))*(i==k)+sign*K(dist(i,k))))
            U=mat(j,lambda i,k: sum(x*y for x,y in zip(R[i],R[k])))
            z=trace(U)
            M=mat(j,lambda i,k: M[i][k]+R[i][k]/(32*h)+U[i][k]/(16*z))
        def score(x,f):
            # f low bits free; conditional numerator, with uniform completion
            cnt=1<<max(f-1,0)
            part=[((x^y)>>f).bit_count() for y in pts]
            if f==0: assert all(t%2==0 for t in part)
            a=[sum(v*choose(f,d-t) for d,v in P.items()) for t in part]
            gram=sum(sum(choose(f,k)*G[k+t]**2 for k in range(t%2,f+1,2)) for t in part)
            val=Q(N*gram,denH**2)
            for i in range(j):
                for k in range(i+1):
                    b=(dist_xor[i][k]&((1<<f)-1)).bit_count()
                    s=sum(v*w*paircount(f-b,b,d-part[i],e-part[k]) for d,v in P.items() for e,w in P.items())
                    val+=(1+(i!=k))*M[i][k]*Q(s-c*(a[i]+a[k])+cnt*c*c,den**2)
            return val/cnt
        dist_xor=mat(j,lambda i,k:pts[i]^pts[k])
        x=0
        old=score(x,D)
        assert old<1
        for f in range(D-1,0,-1):
            left,right=score(x,f),score(x|(1<<f),f)
            assert left+right==2*old
            if right<left: x|=1<<f
            old=min(left,right)
        x|=x.bit_count()%2
        assert score(x,0)==old<=1
        pts.append(x)
        assert sum(Q(G[dist(i,k)],denH)**2 for i in range(j+1) for k in range(i))<=Q(j+1,N)
        for sign in (1,-1): assert trace(resolv(j+1,sign))<=Q(j+1,h)

    L=65*h*B
    # Exact independent checks on the unnormalized certificate and graph
    inv_spd(mat(N,lambda i,k: Q(L*(i==k))+W.get(dist(i,k),0)-1))
    F=[[i,j] for i in range(N) for j in range(i) if D-2*dist(i,j)>-rt]
    assert all(W.get(dist(i,j),0)==0 for i,j in F)
    obj=1+sum(W.get(dist(i,j),0) for i in range(N) for j in range(N))/Q(N*L)
    assert obj>=Q(N,L)
    return dict(N=N,D=D,m=m,shell_W={str(d):str(w) for d,w in W.items()},points_hex=[hex(p) for p in pts],
                edges_F=F,L=L,theta_lower=str(obj),theta_prime_upper=1+rt)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('N',type=int,nargs='?',default=5)
    ap.add_argument('--out')
    args=ap.parse_args()
    obj=build(args.N)
    print("N",obj['N'],"D",obj['D'],"m",obj['m'],"all exact checks passed")
    if args.out:
        with open(args.out,'x',encoding='utf8') as f: json.dump(obj,f,indent=2)
