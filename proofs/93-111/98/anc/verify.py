"""Deterministic finite checks. Python standard library. Not an asymptotic proof."""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import log2,comb
import json

def lowbit(i):return next(j for j in range(i.bit_length()) if i>>j&1)
def tree(rows,p):
    if len(rows)==1:return F(1),{rows[0]:0}
    i=lowbit(rows[0]^rows[-1]); bit=1<<i
    a,A=tree(tuple(x for x in rows if x&bit),p)
    b,B=tree(tuple(x for x in rows if not (x&bit)),p)
    if a<b:a,b,A,B=b,a,B,A
    return a+p*b,{**A,**{x:T|bit for x,T in B.items()}}

def descend(rows,n):
    R=set(rows)
    for j in range(n):
        bit=1<<j
        R={x^bit if (x&bit and x^bit not in R) else x for x in R}
    assert all((x&~(1<<j)) in R for x in R for j in range(n))
    return sorted(R)

def projection():
    n=4;total=1<<n
    sets=pairs=0
    worst=100
    for mask in range(1,1<<total):
        rr=tuple(x for x in range(total) if mask>>x&1)
        d=descend(rr,n)
        assert len(rr)==len(d)
        # Isolated child/parent cuts tested on every set in a 4-cube.
        p=F(1,3)
        z,paths=tree(rr,p)
        assert sum(p**s.bit_count() for s in paths.values())==z
        assert float(z)>=len(rr)**log2(1+float(p))-1e-9
        for S in range(total):
            original={x&S for x in rr}
            assert len(original)>=sum((u&S)==u for u in d)
            matched=[x&S for x in rr if (paths[x]&S)==paths[x]]
            assert len(matched)==len(set(matched))
            pairs+=1
        sets+=1
    return dict(families=sets,projection_pairs=pairs)

def markers():
    # Simultaneously enumerate all marks assigned to 1--4 words.
    n=3;total=1<<n
    tests=examples=0
    for k in range(1,5):
        for rr in combinations(range(total),k):
            z,T=tree(rr,F(1,2))
            for ii in product(range(n),repeat=k):
                examples+=1
                value=0
                for S in range(total):
                    R={x&S for x,i in zip(rr,ii) if S>>i&1}
                    seen=[x&S for x,i in zip(rr,ii) if ((T[x]|(1<<i))&S)==(T[x]|(1<<i))]
                    assert set(seen)<=R and len(R)>=len(seen)
                    value+=len(R)
                    tests+=1
                assert F(value,total)>=z/2
    return dict(marked_instances=examples,subset_checks=tests)

def edges():
    # Explicit complete truth table distributions for arbitrary two-ended
    # constraints. A distinct marked tail only needs a different head.
    n=3;count=0
    for k in range(1,5):
        # Use a four-vertex graph with repetitions and directed edges.
        es=[(x,y) for x in range(4) for y in range(4) if x!=y]
        for graph in product(es,repeat=k):
            allowed=sum(all((table>>x&1)==(table>>y&1) for x,y in graph) for table in range(16))
            ends={u for edge in graph for u in edge}
            assert (allowed**2)*(1<<len(ends))<=16**2
            best=max(sum((side>>x&1) and not (side>>y&1) for x,y in graph) for side in range(16))
            assert best*4>=k
            count+=1
    return dict(directed_graphs=count)

def polynomial():
    # For b=4,8 and 16, check all interpolation matrices up to dimension 5.
    polys={2:0b111,3:0b1011,4:0b10011}
    checks=0
    for d,mod in polys.items():
        def mul(x,y):
            v=0
            while y:
                if y&1:v^=x
                y>>=1;x<<=1
                if x>=1<<d:x^=mod
            return v
        def pwr(x,j):
            z=1
            for _ in range(j):z=mul(z,x)
            return z
        for h in range(1,min((1<<d),5)+1):
            rows=[[pwr(x,i) for i in range(h)] for x in range(1<<d)]
            for positions in combinations(range(1<<d),h):
                A=[rows[i][:] for i in positions]
                for i in range(h):
                    piv=next(j for j in range(i,h) if A[j][i])
                    A[i],A[piv]=A[piv],A[i]
                    inv=pwr(A[i][i],(1<<d)-2)
                    A[i]=[mul(v,inv) for v in A[i]]
                    for j in range(h):
                        if j!=i:
                            A[j]=[u^mul(A[j][i],v) for u,v in zip(A[j],A[i])]
                assert all(A[i][j]==int(i==j) for i,j in product(range(h),repeat=2))
                checks+=1
    return dict(vandermonde_subsets=checks)

def johnson():
    # A preliminary sanity check of the near-orthonormal list bound, for
    # every possible deterministic answer string on 8 messages.
    code=[]
    for i in range(8):
        code.append([1-2*((i&j).bit_count()&1) for j in range(8)])
    assert all(sum(x*y for x,y in zip(a,b))==0 for a,b in combinations(code,2))
    comparisons=0
    for answer in product((-1,1),repeat=8):
        scores=[F(sum(x*y for x,y in zip(answer,r)),8) for r in code]
        for t in (F(1,4),F(1,2),F(3,4)):
            assert sum(s>t for s in scores)*t*t<=1
            comparisons+=1
    return dict(list_checks=comparisons)

if __name__=='__main__':
    assert __debug__
    out={**projection(),**markers(),**edges(),**polynomial(),**johnson()}
    report=json.dumps(out,indent=2,sort_keys=True)
    print(report)
    Path(__file__).with_suffix('.json').write_text(report+'\n',encoding='utf8')
