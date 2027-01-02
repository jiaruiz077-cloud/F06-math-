"""Exhaust all translations and all automorphisms of small abelian groups."""
from itertools import product
from collections import Counter

def cycles(f):
    seen=set();out=[]
    for i in range(len(f)):
        if i in seen:continue
        a=i;n=0
        while a not in seen:
            seen.add(a);a=f[a];n+=1
        assert a==i
        out.append(n)
    return tuple(sorted(out))

def check(p,ns):
    S=list(product(*(range(n) for n in ns)));D={x:i for i,x in enumerate(S)}
    def plus(x,y):return tuple((a+b)%m for a,b,m in zip(x,y,ns))
    choices=[[x for x in S if all(a*m%n==0 for a,n in zip(x,ns))] for m in ns]
    tests=0;autos=0;types=set()
    for basis in product(*choices):
        f=[tuple(sum(x[i]*basis[i][j] for i in range(len(ns)))%n for j,n in enumerate(ns)) for x in S]
        if len(set(f))<len(S):continue
        autos+=1
        direct=[];minima=Counter();bycount={}
        for a in S:
            c=cycles([D[plus(v,a)] for v in f])
            types.add(c)
            h=min(c)
            assert all(i%h==0 for i in c)
            assert bycount.setdefault(len(c),c)==c
            direct.append(c);minima[h]+=1
        tests+=len(S)
        base=direct[0]
        for h in minima:
            # Verify the size of (U-I)A + ker S_h directly.
            roots=[]
            for i,x in enumerate(S):
                total=S[0];j=i
                for _ in range(h):total=plus(total,S[j]);j=D[f[j]]
                if total==S[0]:roots.append(x)
            diffs={plus(f[i],tuple(-a for a in x)) for i,x in enumerate(S)}
            assert len({plus(x,y) for x in roots for y in diffs})==sum(v for k,v in minima.items() if h%k==0)
        for c in set(direct):
            for d in range(1,len(S)+1):
                fx=lambda vals:sum(j for j in vals if d%j==0)
                assert fx(c)==(fx(base) if d%c[0]==0 else 0)
    print(ns,autos,tests)
    return types
if __name__=='__main__':
    for p,ns in [(2,(2,2)),(2,(2,2,2)),(2,(4,2)),(2,(4,4)),(2,(8,2)),(3,(3,3)),(3,(9,3)),(5,(5,5))]:
        t=check(p,ns)
        if ns==(2,2):assert (1,3) in t and (2,2) in t
