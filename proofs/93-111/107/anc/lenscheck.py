"""Integral exterior test on subdivisions of lens spaces from two cycles.
Coefficient ring Z_2[w]/(1+w^2+w^3+w^4+w^8) modulo 8. The computation uses no layer formula.
"""
from itertools import combinations,permutations
from collections import defaultdict
from heapq import heapify,heappop,heappush
def model(m):
    # S^3=C_(3m)*C_(3m), diagonal free rotation by three in both cycles.
    n=3*m
    def face(S):
        return min(tuple(sorted((v//n)*n+(v+3*i)%n for v in S)) for i in range(m))
    tetra=set();ids={};color=[]
    def label(S):
        x=face(S)
        if x not in ids:
            ids[x]=len(ids);color.append(len(S)-1)
        return ids[x]
    for j in range(3):
        for k in range(n):
            top=(j,(j+1)%n,n+k,n+(k+1)%n)
            for order in permutations(top):
                tetra.add(tuple(label(order[:i]) for i in range(1,5)))
    assert len(tetra)==216*m and all([color[v] for v in t]==list(range(4)) for t in tetra)
    multiplicities=defaultdict(int)
    for t in tetra:
        for f in combinations(t,3):multiplicities[f]+=1
    assert set(multiplicities.values())=={2}
    faces=sorted(multiplicities)
    edges=sorted(set(e for t in faces for e in combinations(t,2)))
    assert len(color)-len(edges)+len(faces)-len(tetra)==0
    return color,edges,faces,ids

from functools import lru_cache
# Eight lanes of eight bits separate the coefficients modulo 8, 4 or 2.
unit_mask=0x0101010101010101
@lru_cache(maxsize=300000)
def mult(u,v,p):
    a=[(u>>(8*j))%p for j in range(8)]
    b=[(v>>(8*j))%p for j in range(8)]
    c=[0]*15
    for i in range(8):
        for j in range(8): c[i+j]+=a[i]*b[j]
    for i in range(14,7,-1):
        for h in (0,2,3,4):c[i-8+h]-=c[i]
    return sum((c[i]%p)<<(8*i) for i in range(8))
@lru_cache(None)
def invert(x,p):
    assert x&unit_mask
    y=1
    v=x;exponent=1019
    while exponent:
        if exponent%2:y=mult(y,v,p)
        v=mult(v,v,p);exponent//=2
    assert mult(x,y,p)==1
    return y
def neg(x,p):return (p*unit_mask-x)&((p-1)*unit_mask)
def smith(rows,ncols):
    # Unit pivots over successively shorter local rings. Count nonpivot columns.
    tails=[]
    for p in (8,4,2):
        mask=(p-1)*unit_mask
        rs={i:{j:x for j,x in row.items() if x} for i,row in enumerate(rows)}
        cols=defaultdict(set)
        for i,row in rs.items():
            for j in row:cols[j].add(i)
        todo=[(len(v),i) for i,v in rs.items() if v];heapify(todo)
        while todo:
            l,i=heappop(todo)
            if i not in rs or l!=len(rs[i]):continue
            row=rs[i]
            js=[j for j,x in row.items() if x&unit_mask]
            if not js:continue
            j=min(js,key=lambda j:(len(cols[j]),j))
            v=invert(row[j],p)
            norm=[(k,mult(v,a,p)) for k,a in row.items()]
            for k in row:cols[k].remove(i)
            del rs[i]
            for u in list(cols[j]):
                e=rs[u];r=neg(e[j],p)
                for k,w in norm:
                    new=(e.get(k,0)+mult(r,w,p))&mask
                    if new:e[k]=new;cols[k].add(u)
                    elif k in e:del e[k];cols[k].remove(u)
                assert j not in e
                if e:heappush(todo,(len(e),u))
            ncols-=1
        assert all(not x&unit_mask for e in rs.values() for x in e.values())
        tails.append(ncols)
        rows=[{j:x>>1 for j,x in e.items()} for e in rs.values() if e]
    return tails
def homology(edges,faces):
    # Abelianized fundamental group presentation after a spanning tree contraction.
    par={}
    def root(x):
        if x not in par:par[x]=x
        while par[x]!=x:x=par[x]
        return x
    idx={}
    for e in edges:
        a,b=map(root,e)
        if a==b:idx[e]=len(idx)
        else:par[a]=b
    assert len({root(x) for x in par})==1
    rows=[{idx[e]:(1 if i!=1 else 7) for i,e in enumerate(combinations(t,2)) if e in idx} for t in faces]
    return smith(rows,len(idx))
def run(m):
    co,edges,faces,ids=model(m)
    H=homology(edges,faces)
    assert H==[int(m%(2**h)==0) for h in (1,2,3)]
    # Ordered by face size and then by the least tuple in the rotation orbit.
    labels=[68, 126, 174, 166, 201, 110, 145, 46, 16, 30, 7, 0, 151, 243, 108, 112, 173, 106, 209, 210, 150, 194, 120, 213, 114, 81, 2, 219, 141, 246, 164, 248, 171, 8, 62, 93, 204, 133, 208, 154, 223, 199, 90, 98, 14, 97, 255, 99, 216, 195, 24, 251, 252, 5, 175, 56, 88, 74, 47, 182, 167, 45, 190, 232, 79, 148, 143, 191, 29, 212, 189, 64, 65, 77, 124, 196, 58, 6, 55, 231, 241, 218, 161, 128, 127, 100, 192, 95, 27, 94, 11, 146, 51, 131, 226, 52, 115, 72, 228, 178, 26, 138, 185, 247, 206, 142, 75, 129, 122, 111, 44, 22, 41, 125, 78, 181, 215, 200, 1, 109, 205, 48, 53, 155, 184, 237, 242, 135, 59, 117, 25, 85, 104, 172, 240, 229, 69, 147, 42, 76, 102, 220, 70, 170, 179, 61, 103, 140, 130, 236, 244, 43, 3, 253, 224, 33]
    params=[None]*len(co)
    assert len(labels)==len(ids)==156
    for v,x in zip(sorted(ids,key=lambda u:(len(u),u)),labels):
        params[ids[v]]=x
    t=[sum(((v>>i)&1)<<(8*i) for i in range(8)) for v in params]
    assert len(set(t))==len(t)
    f3=[mult(x,x,8) for x in t];f4=[mult(x,y,8) for x,y in zip(t,f3)]
    # The Vandermonde columns are independent on each tetrahedron modulo two.
    rel=defaultdict(dict);image=[{} for _ in co]
    for j,F in enumerate(faces):
        for i,v in enumerate(F):
            u,w=e=F[:i]+F[i+1:]
            signed=lambda x: x if i%2==0 else neg(x,8)
            rel[0,e][j]=signed(1);rel[1,e][j]=signed(t[v])
            image[v][j]=signed((mult(f3[u],f4[w],8)+neg(mult(f3[w],f4[u],8),8))&(unit_mask*7))
    base=smith(list(rel.values()),len(faces))
    computed=smith(list(rel.values())+image,len(faces))
    print("H1",H,"Q3",base,"coker",computed)
    assert H==[1,1,0] and base==[156,156,152] and computed==[4,4,0]

def ring_check():
    # Trial division by all monic polynomials of degrees one through four over F_2.
    f=2**8+2**4+2**3+2**2+1
    for u in range(2,32):
        x=f
        while x.bit_length()>=u.bit_length():x^=u<<(x.bit_length()-u.bit_length())
        assert x
if __name__=='__main__':
    ring_check()
    run(4)
