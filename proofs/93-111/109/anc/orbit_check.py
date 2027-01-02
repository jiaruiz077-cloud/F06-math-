"""Independent spectrum check by counting entire contingency orbits.
Run python -B orbit_check.py. Uses NumPy, no off-machine inputs.
"""
import os
for v in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np
from functools import lru_cache
from math import factorial as fac, prod, sqrt
from itertools import permutations, product
from collections import defaultdict,Counter
from fractions import Fraction
from pathlib import Path
import json


@lru_cache(None)
def split(d,cols):
    if len(cols)==1: return [(d,)] if 0<=d<=cols[0] else []
    return [(h,)+rest for h in range(max(0,d-sum(cols[1:])),min(d,cols[0])+1)
            for rest in split(d-h,cols[1:])]


@lru_cache(None)
def tabs(rows,cols):
    if len(rows)==1: return [(cols,)] if sum(cols)==rows[0] else []
    return [(r,)+tail for r in split(rows[0],cols)
            for tail in tabs(rows[1:],tuple(x-y for x,y in zip(cols,r)))]


def count(word):
    return fac(sum(word))//prod(fac(a) for a in word)


def marg(N):
    return tuple(map(sum,N)),tuple(map(sum,zip(*N)))


def site(N):
    m,n=marg(N)
    return np.linalg.svd(np.array(N)/np.sqrt(np.outer(m,n)),compute_uv=False)[1]


@lru_cache(None)
def factor(groups,cols):
    return [(tuple(y for r in t for y in r),prod(map(count,t))) for t in tabs(groups,cols)]


def count_kernel(N):
    m,n=marg(N);a=len(m);b=len(n)
    # Hold a reference word of histogram m fixed and lump both sides
    # by the counts with the reference. No use of the degree formula.
    L=tabs(m,m); R=tabs(m,n); ix={sum(t,()):i for i,t in enumerate(R)}
    rows=[]; ld=[prod(map(count,t)) for t in L]; rd=[prod(map(count,t)) for t in R]
    kl=prod(map(count,N)); kr=prod(map(count,zip(*N)))
    assert kl*sum(ld)==kr*sum(rd)
    for X in L:
        d={(0,)*(a*b):1}
        for g,t in zip(zip(*X),N):
            nd=defaultdict(int)
            for y,v in factor(g,t):
                for z,h in d.items():
                    nd[tuple(i+j for i,j in zip(z,y))]+=v*h
            d=nd
        row=[0]*len(R)
        for y,c in d.items(): row[ix[y]]=c
        assert sum(row)==kl
        rows.append(row)
    assert [sum(w*c for w,c in zip(ld,col)) for col in zip(*rows)]==[kr*w for w in rd]
    return ld,rd,rows,kl,kr


def orbit(N):
    ld,rd,rows,kl,kr=count_kernel(N)
    mat=np.array(rows,float)*np.sqrt(np.divide.outer(ld,rd)/(kl*kr))
    vals=np.linalg.svd(mat,compute_uv=False)
    assert abs(vals[0]-1)<2e-12
    return vals[1],len(rows)


def words(profile):
    if sum(profile)==0:
        yield ()
    else:
        for i,c in enumerate(profile):
            if c>0:
                for w in words(profile[:i]+(c-1,)+profile[i+1:]): yield (i,)+w


def brute(N):
    # Construct the full unquotiented matrix using only symbol comparisons.
    rows,cols=marg(N)
    X=np.array(list(words(rows)));Y=np.array(list(words(cols)))
    A=np.ones((len(X),len(Y)),bool)
    for i,row in enumerate(N):
        for j,v in enumerate(row): A &= ((X==i).astype(int)@(Y==j).astype(int).T)==v
    sv=np.linalg.svd(A.astype(float),compute_uv=False)
    return sv[1]/sv[0]


def exact_check(N,r2):
    # Prove the upper bound for R(Q)^2 with rational r2 by exact elimination.
    # D is the orbit-size diagonal, B the stochastic lumped transition matrix.
    # Need D*(r2 I+(1-r2)J - B B*) PSD, J projects onto constants.
    from math import lcm
    ld,rd,rows,kl,kr=count_kernel(N)
    n=len(ld);tot=sum(ld);p=r2.numerator;q=r2.denominator
    div=lcm(*rd);scale=tot*q*kl*kr*div
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            C=sum(x*y*(div//d) for x,y,d in zip(rows[i],rows[j],rd))
            A[i][j]=((i==j)*tot*p*kl*kr*div*ld[i]+
                    ((q-p)*kl*kr*div-tot*q*C)*ld[i]*ld[j])
    assert all(sum(A[max(i,j)][min(i,j)] for j in range(n))==0 for i in range(n))
    prev=1;rank=0
    for i in range(n):
        v=A[i][i]
        assert v>=0,(i,v)
        if v==0:
            assert all(A[j][i]==0 for j in range(i+1,n))
            continue
        for j in range(i+1,n):
            for h in range(i+1,j+1):
                A[j][h],r=divmod(v*A[j][h]-A[j][i]*A[h][i],prev)
                assert not r
        prev=v; rank+=1
    assert rank<=n-2
    return {"table":N,"orbit_size":n,"sq_value":str(r2),"nullity_with_constant":n-rank}


def reps(s,m):
    p=list(permutations(range(s)))
    seen=set()
    for N in tabs((m,)*s,(m,)*s):
        if N in seen: continue
        r=set()
        for A in (N,tuple(zip(*N))):
            for h in p:
                B=tuple(tuple(z[i] for i in h) for z in A)
                for g in p: r.add(tuple(B[j] for j in g))
        seen.update(r)
        yield N,len(r)


def run():
    full=0;mf=0;res=[];fail=[]
    for s,m in [(3,2),(3,3),(3,4),(3,5),(3,6),(4,2)]:
        num=good=cover=classes=wrong=0; mx=0; n=s*m
        for N,w in reps(s,m):
            actual,dim=orbit(N)
            if n<=8 and s<=3 or ((s,m)==(3,3) and all(x==1 for row in N for x in row)):
                err=abs(brute(N)-actual);mf=max(mf,err);full+=1;assert err<1e-11
            pred=site(N)
            if pred<1e-10: pred=(s-1)/(n-s)
            delta=actual-pred; mx=max(mx,abs(delta))
            assert delta>=-1e-10
            if delta>1e-9:
                wrong+=1;fail.append({"s":s,"n":n,"multiplicity":w,"N":N,"global":float(actual),"predicted":float(pred)})
            else: good+=w
            num+=w;classes+=1
        assert num==len(tabs((m,)*s,(m,)*s))
        z=dict(s=s,n=n,tables=num,distinct_classes=classes,matching=good,
               mismatch_classes=wrong,orbit_dimension=dim,max_deviation=float(mx))
        print(z,flush=True);res.append(z)
    nonun=[]
    for N in [((1,2,1),(2,1,2)),((2,1),(1,2),(1,1)),((0,2,1),(2,0,2)),((1,0,2),(1,2,0),(0,1,1)),((1,2),(2,4)),((2,1),(3,0))]:
        actual,dim=orbit(N);err=abs(brute(N)-actual)
        assert err<1e-11;mf=max(float(mf),float(err));full+=1
        nonun.append(dict(N=N,global_value=float(actual),site_value=float(site(N))))
    exact=[]
    for N,x in [(((1,1,1),)*3,Fraction(1,9)),
                (((2,1,1),(1,2,1),(1,1,2)),Fraction(1,16)),
                (((1,2),(2,4)),Fraction(7,45)**2)]:
        exact.append(exact_check(N,x))
    out={"balanced":res,"mismatches":fail,"full_checks":full,"largest_full_error":float(mf),
         "rectangular_or_unequal":nonun,"exact_PSD":exact,"numpy":np.__version__}
    print("full:",full,mf,"exact:",exact,flush=True)
    Path(__file__).with_name("orbit_check.json").write_text(json.dumps(out,indent=2)+"\n",encoding='utf8')


if __name__=="__main__": run()
