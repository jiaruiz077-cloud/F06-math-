"""Exhaustive finite tests. Independent pmf convolutions; exact integer or fraction arithmetic.
No floating-point optimization and no finite test substituted for the real-variable proof.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
from itertools import combinations
import json

def phi(n,mu,t):
    if not t:return (1-mu)**n
    v=min(mu/t,t/(n-1-(n-2)*t))
    a=t/n
    r=(1-mu)/(1-t*v)
    A=((1-mu)/(1-a))**n
    B=r**n*(1-v)**(n-1)*(1+(n-1)*v)
    return max(A,B)

def optimizers(n,mu,t):
    if not t:
        return [{F(0):1-mu,F(1):mu}]
    v=min(mu/t,t/(n-1-(n-2)*t))
    a=t/n;z=(1-mu)/(1-a)
    r=(1-mu)/(1-t*v)
    A=z**n
    B=r**n*(1-v)**(n-1)*(1+(n-1)*v)
    laws=[]
    if A>=B:laws.append({a:z,F(1):1-z})
    if B>=A:
        w=Counter()
        w[F(0)]+=r*(1-v);w[t]+=r*v;w[F(1)]+=1-r
        laws.append({i:v for i,v in w.items()if v})
    return laws

def convol(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,r in enumerate(a):
        if r:
            for j,s in enumerate(b):
                if s:z[i+j]+=r*s
    return z

def exactlaw(law,n,t):
    s={F(0):F(1)}
    for i in range(n):
        y=Counter()
        for x,a in s.items():
            for z,b in law.items():
                if x+z<=t:y[x+z]+=a*b
        s=y
    return sum(s.values(),F(0))

def allgrid(D=5,M=6,N=10):
    # All laws on {0,1/D,...,1} in multiples of 1/M.
    cases=answers=equal=excess=negative=0
    biggestgap=F(0)
    for div in combinations(range(D+M),D):
        pmf=[b-a-1 for a,b in zip((-1,)+div,div+(D+M,))]
        mu=F(sum(i*x for i,x in enumerate(pmf)),D*M)
        if not 0<mu<1:continue
        orig={F(i,D):F(x,M) for i,x in enumerate(pmf)if x}
        dist=pmf[:]
        for n in range(2,N+1):
            dist=convol(dist,pmf)
            assert sum(dist)==M**n
            b=[comb(n,i)*mu**i*(1-mu)**(n-i) for i in range(n+1)]
            for i in range(n):
                num=sum(j*c for j,c in enumerate(dist) if j>D*i)
                den=sum(dist[D*i+1:])
                if not den:continue
                assert F(num,D*den)<=sum(j*b[j]for j in range(i+1,n+1))/sum(b[i+1:])
                excess+=1
            for j in range(D+1):
                t=F(j,D)
                if not n*mu>t:continue
                obs=F(sum(dist[:j+1]),M**n)
                price=phi(n,mu,t)
                if obs>price:raise ValueError((orig,n,mu,t,obs,price))
                opts=optimizers(n,mu,t)
                if obs==price:
                    assert orig in opts
                    equal+=1
                for q in opts:
                    assert sum(q.values())==1 and min(q.values())>=0 and sum(x*w for x,w in q.items())==mu
                    assert price==exactlaw(q,n,t)
                    answers+=1
                cases+=1
                if j and t<1 and len(opts[0])==3:
                    negative+=1
                    aa=((1-mu)/(1-t/n))**n
                    biggestgap=max(biggestgap,price-aa)
    return dict(D=D,M=M,N=N,tail_comparisons=cases,attainment_replays=answers,grid_equalities=equal,
                conditional_excess_comparisons=excess,three_atom_strict_cases=negative,
                largest_gain_over_lower_atom_branch=str(biggestgap))

def special():
    # Include exact branch crossings at unit threshold, two different laws tie.
    result=[]
    for n in (2,3,4,6,10,20):
        C=F(n,n-1)**n
        mu=(C-1)/(C+n-1)
        v=phi(n,mu,F(1))
        a,b=optimizers(n,mu,F(1))
        mixed={i:(a.get(i,F(0))+b.get(i,F(0)))/2 for i in set(a)|set(b)}
        assert exactlaw(a,n,F(1))==exactlaw(b,n,F(1))==v
        w=exactlaw(mixed,n,F(1))
        assert w<v
        result.append(dict(n=n,mean=str(mu),optimum=float(v),mixture=float(w)))
    return result

if __name__=='__main__':
    res=dict(grid=allgrid(),ties=special())
    raw=json.dumps(res,sort_keys=True,indent=2)
    Path(__file__).with_suffix('.json').write_text(raw+'\n',encoding='utf8')
    print(raw)
