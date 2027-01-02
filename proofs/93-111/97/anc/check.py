"""Enumerate optimal odd-game values; exact rational arithmetic. No search over the original problems."""
from itertools import product, combinations
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
def comps(n,m):
    if m==1:yield (n,);return
    for j in range(n+1):
        for tail in comps(n-j,m-1):yield (j,)+tail
def game(m):
    den=m*(3*m-1)
    n=1<<(m-1);full=2*n-1
    terms=[]
    trans=[]
    for j in range(m):
        setup=[(0,2*m-1),(1<<j,den-(3*m-2))]+[((1<<j)^(1<<k),1) for k in range(m) if k!=j]
        assert sum(v for _,v in setup)==den
        terms.append(setup)
        A=[[0]*n for _ in range(n)]
        freq=[[0]*n for _ in range(n)]
        for u in range(n):
            for x,w in setup:
                v=u^x;sgn=1
                if v>=n:v^=full;sgn=-1
                A[u][v]+=sgn*w
                freq[u][v]+=w
        trans.append(A)
        assert all(sum(row)==den for row in freq)
        assert all(sum(col)==den for col in zip(*freq))
    chars=[]
    for J in range(1,2*n):
        if J.bit_count()%2==0:continue
        row=[]
        for j in range(m):
            loss=sum(w for x,w in terms[j] if (x&J).bit_count()%2)
            t=J.bit_count()
            assert loss==t+(den-2*(m+t-1) if J>>j&1 else 0)
            row.append(loss)
        chars.append(row)
    worst=F(0);count=0; exhaustive=0
    for d in (m,m-1,7):
        for a in comps(d,m):
            losses=[sum(v*u for u,v in zip(row,a)) for row in chars]
            L=min(min(losses),d*den-max(losses))
            err=abs(F(L,den*d)-F(min(a),d));count+=1
            assert err<=F(1,den)
            worst=max(worst,err)
            if m==3:
                # Every deterministic pair of local replies, not just characters.
                mx=max(sum(a[j]*b[u]*T[u][v]*c[v] for j,T in enumerate(trans) for u in range(n) for v in range(n)) for b in product([-1,1],repeat=n) for c in product([-1,1],repeat=n))
                assert mx==n*(d*den-2*L)
                exhaustive+=1
    assert worst==F(1,den)
    return dict(m=m,question_count_per_side=n,grid_prior_cases=count,exact_strategy_checks=exhaustive,max_error=str(worst))
def rank(vs):
    P={}
    for x in vs:
        while x:
            h=x.bit_length()
            if h in P:x^=P[h]
            else:P[h]=x;break
    return len(P)
def m2(a,b):
    out=0
    while b:
        if b&1:out^=a
        a<<=1
        if a&16:a^=19
        b>>=1
    return out
def bc():
    n=16;t=4
    V=[1|(x<<1)|(m2(x,m2(x,x))<<5) for x in range(n)]
    D=rank([x^V[0] for x in V])
    for k in range(1,t+1):
        assert all(rank(c)==k for c in combinations(V,k))
    assert D==rank(V)-1
    q=n*(n-1)
    for a,b in product(range(1,n),range(n)):
        order=[m2(a,x)^b for x in range(n)]
        assert len(set(order))==n
        assert rank([u|(V[v]<<9) for u,v in zip(V,order)])==D+1
    return dict(n=n,t=t,rank=rank(V),difference_rank=D,subsets=sum(comb(n,j) for j in range(1,t+1)),affine_permutations=q)
def little():
    # Three option [0,1] menu, quotient questions of two bits.
    m=3;n=4;full=7
    strategies=list(product([-1,1],repeat=n))
    states=[(0,1,4),(3,0,1),(2,3,1)] # denominator 4
    matrices=[]
    for val in states:
        A=[[0]*n for _ in range(n)]
        for r in range(n):
            for z in range(8):
                mass=1
                for i,x in enumerate(val):mass*=4+(-x if (z>>i)&1 else x)
                t=r^z;sgn=1
                if t>=n:t^=full;sgn=-1
                A[r][t]+=sgn*mass
        matrices.append(A)
    outcomes=[[sum(a[u]*M[u][v]*b[v] for u in range(n) for v in range(n)) for M in matrices] for a,b in product(strategies,repeat=2)]
    count=0
    for prior in comps(12,len(states)):
        bias=max(sum(p*x for p,x in zip(prior,row)) for row in outcomes)
        expect=max(sum(p*row[j] for p,row in zip(prior,states)) for j in range(m))
        assert bias*4==n*(8**m)*expect
        count+=1
    return dict(priors=count,strategies=len(outcomes))
if __name__=='__main__':
    d=dict(scope='finite checks only',odd=[game(m) for m in (3,5,7)],binary=little(),field=bc())
    Path('checks.json').write_text(json.dumps(d,indent=2),encoding='utf8')
    print(d)
