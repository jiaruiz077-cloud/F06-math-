"""Exact certificates for BNP SoCG 2026 Problem 6.4 (both Figure 1 examples).
No external dependencies. Vertices/column indices are 1-based in input.
Rows of each compound matrix are original faces; columns are lex target faces.
"""
from itertools import combinations
from functools import reduce
from math import gcd
from collections import Counter,defaultdict,deque
T=[(1,2,3),(1,2,4),(1,3,7),(1,4,9),(1,6,7),(1,6,9),(2,3,8),(2,4,7),(2,5,7),(2,5,8),(3,4,5),(3,5,7),(3,6,8),(3,6,10),(3,4,10),(4,7,10),(4,5,9),(5,6,8),(5,6,9),(6,7,10)]
P=[(1,2,5),(1,2,6),(1,3,6),(1,3,7),(1,5,7),(2,3,4),(2,3,5),(2,4,6),(3,4,7),(3,5,6),(4,5,6),(4,5,7)]
A=[[int(c) for c in s] for s in ["0101001011","0100011011","0011111101","1011101100","1010111010","1100000001","1110101000","1010100010","1011100100","1011010001"]]
B=[[0,1,-1,1,-1,0,-1,1,1,0],[1,-1,0,1,1,1,-1,1,-1,-1],[-1,-1,-1,0,-1,1,1,-1,-1,0],[0,1,1,-1,-1,-1,0,0,-1,0],[1,1,-1,1,-1,1,-1,0,0,-1],[-1,-1,0,-1,1,-1,-1,-1,0,0],[-1,0,0,1,1,1,1,-1,-1,0],[-1,-1,0,-1,1,0,-1,0,1,-1],[1,0,1,1,1,1,-1,1,-1,1],[1,0,0,-1,0,0,1,-1,1,1]]
M1=[[-4,0,0,-1,-2,-4,2],[-4,1,-2,-2,-1,1,4],[-3,-3,2,-2,-4,0,3],[-1,4,-4,3,2,4,1],[0,2,2,-3,2,-2,-3],[3,3,-4,2,4,-2,-3],[0,2,-3,-4,4,3,-1]]
M2=[[-4,-2,0,-3,4,-2,-1],[-1,4,-4,4,2,0,1],[-4,1,-3,2,-3,-4,-1],[1,1,-4,4,2,-1,1],[4,-1,-2,-1,2,3,0],[-1,-4,2,-1,1,-2,-3],[3,-1,4,-2,3,0,3]]
M3=[[2,1,-1,-1,4,-4,4],[-3,-3,3,-1,1,-1,4],[1,-2,0,4,-2,4,4],[1,3,-3,-1,0,-2,-1],[-1,-1,-2,-4,3,-2,-1],[-3,-3,-2,1,4,-3,2],[-4,-2,-1,3,-4,2,-1]]
M4=[[1,0,0,1,1,-1,-3],[4,1,4,4,0,-3,-4],[-2,-1,-2,-1,2,-4,4],[-1,-2,-2,3,0,1,-1],[4,-4,4,4,4,-3,1],[4,2,-1,-3,0,0,-2],[-2,-3,2,-3,4,4,2]]
M5=[[1,4,3,1,1,2,-3],[1,-2,1,4,3,1,3],[-2,3,-4,0,1,2,-3],[0,2,-1,1,-3,-4,-3],[1,-3,4,-4,4,1,3],[1,4,-3,-4,1,4,3],[-1,4,-1,-3,3,2,-4]]
def det(a):
    a=[r[:] for r in a]; n=len(a); prev=1;sgn=1
    if n==0:return 1
    for k in range(n-1):
        j=next((j for j in range(k,n) if a[j][k]),None)
        if j is None:return 0
        if j!=k:a[k],a[j]=a[j],a[k];sgn=-sgn
        d=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=a[i][j]*d-a[i][k]*a[k][j]
                assert z%prev==0
                a[i][j]=z//prev
            a[i][k]=0
        prev=d
    return sgn*a[-1][-1]
def check_surface(F):
    F=sorted(F);V=sorted(set(v for f in F for v in f)); E=sorted(set(e for f in F for e in combinations(f,2)))
    uses=defaultdict(list)
    for k,f in enumerate(F):
        for i in range(3):uses[f[:i]+f[i+1:]].append((k,(-1)**i))
    assert len(set(F))==len(F) and all(len(v)==2 for v in uses.values())
    for v in V:
        L=[tuple(u for u in f if u!=v) for f in F if v in f];d=Counter(u for e in L for u in e);assert all(x==2 for x in d.values())
        adj=defaultdict(set)
        for a,b in L:adj[a].add(b);adj[b].add(a)
        S={next(iter(d))};q=list(S)
        while q:
            u=q.pop()
            for w in adj[u]-S:S.add(w);q.append(w)
        assert len(S)==len(d)
    adj=defaultdict(list)
    for (i,a),(j,b) in uses.values():
        adj[i].append((j,-a*b));adj[j].append((i,-a*b))
    s={0:1};q=[0];orient=True
    while q:
        i=q.pop()
        for j,sign in adj[i]:
            if j not in s:s[j]=s[i]*sign;q.append(j)
            elif s[j]!=s[i]*sign:orient=False
    assert len(s)==len(F)
    return V,E,F,orient
def compound_det(M,rows,cols):
    return det([[det([[M[i-1][j-1] for j in C] for i in R]) for C in cols] for R in rows])
VT,ET,FT,ot=check_surface(T);VP,EP,FP,op=check_surface(P)
assert (len(VT),len(ET),len(FT),ot)==(10,30,20,True)
assert (len(VP),len(EP),len(FP),op)==(7,18,12,False)
print("Torus and RP2 combinatorial manifolds, topology verified")
T2=list(combinations(VT,2))[:30];T3=list(combinations(VT,3))[:19]+[(2,3,4)]
P2=list(combinations(VP,2))[:18];P3=list(combinations(VP,3))[:12];P3two=P3[:11]+[(2,3,4)]
ts=[(det(M),compound_det(M,ET,T2),compound_det(M,FT,T3)) for M in (A,B)]
assert ts==[(3,81,9),(-172,28006817792,254659072)],ts
print("Torus matrices, determinants GL/edge/triangle:",ts)
assert gcd(abs(reduce(lambda a,b:a*b,ts[0])),abs(reduce(lambda a,b:a*b,ts[1])))==1
es=[compound_det(M,EP,P2) for M in (M1,M2)]
odd=[compound_det(M,FP,P3) for M in (M3,M4)]
two=compound_det(M5,FP,P3two)
assert es==[27319244941198336,660717552047787271773]
assert odd==[1422129804249578976,297392173101875200]
assert two==-18099314629388895
assert gcd(*es)==1 and gcd(*odd)==32 and two%2==1
print("RP2 edge minors:",es,"gcd",gcd(*es))
print("RP2 triangle odd-prime minors:",odd,"gcd",gcd(*odd))
print("RP2 char2 triangle minor:",two)
print("PASS all prime characteristics; nonzero minor polynomial at any specialization suffices.")
