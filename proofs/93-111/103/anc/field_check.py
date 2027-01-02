"""Revisit only the finite sample discrepancies in the split-quadratic test. Retain explicit witness coordinates."""
from pathlib import Path
import json,random
from itertools import product
from atoms_check import split_atoms,reduced
def times(x,y,d):
    s=0
    while y:
        if y&1:s^=x
        x=x<<1
        if x>=d:x^={4:7,16:19}[d]
        y>>=1
    return s
def table(q):
    M=[[times(x,y,q)for y in range(q)]for x in range(q)]
    assert all(sorted(v)==list(range(q))for v in M[1:])
    return M
def null(A,n,M):
    B=[list(x)for x in A]
    pivot=[]
    for j in range(n):
        row=next((x for x in B if x[j]),None)
        if row is None:continue
        B.remove(row)
        inv=M[row[j]].index(1)
        row=[M[inv][t]for t in row]
        for a in B:
            c=a[j]
            if c:
                for k in range(n):a[k]^=M[c][row[k]]
        pivot.append((j,row))
    for j in set(range(n))-{p for p,_ in pivot}:
        v=[0]*n;v[j]=1
        for p,row in reversed(pivot):
            for k in range(p+1,n):v[p]^=M[row[k]][v[k]]
        yield v
def lift(fs,x,M):
    def dot(mask,vec):
        tot=0
        while mask:
            bit=mask&-mask;tot^=vec[bit.bit_length()-1];mask-=bit
        return tot
    J=[]
    for a,b in fs:
        u=dot(a,x);v=dot(b,x)
        if not u or not v:return False
        J.append([(v if a>>j&1 else 0)^(u if b>>j&1 else 0)for j in range(len(x))])
    cols=list(zip(*J))
    for vec in null(J,len(x),M):
        cols.append([M[dot(a,vec)][dot(b,vec)]for a,b in fs])
    return not any(null(cols,len(fs),M))
def audit():
    rng=random.Random(7803);gen=random.Random(20270102)
    m4=table(4);m16=table(16);lines=[]
    for n in range(4,9):
        for case in range(200):
            m=rng.randrange(1,n+1)
            fs=[(rng.randrange(1,1<<n),rng.randrange(1,1<<n))for i in range(m)]
            pts=[tuple(rng.randrange(4) for j in range(n))for i in range(80)]
            A,ac=split_atoms(fs,n,pts);D=any(reduced(fs,x)for x in pts)
            if A==D:continue
            assert A and not D
            assert not any(lift(fs,x,m4)for x in pts)
            y=next((v for v in product(range(4),repeat=n)if lift(fs,v,m4)),None)
            if y is not None:assert reduced(fs,y)
            x=next((v for v in (tuple(gen.randrange(16)for _ in range(n))for k in range(500))if lift(fs,v,m16)),None)
            lines.append(dict(n=n,case=case,system=fs,rank_witness_F4=y,rank_witness_F16=x))
    assert len(lines)==20
    print('20 disagreements. Extra full-rank points, F4 and F16:',sum(x['rank_witness_F4']is not None for x in lines),sum(x['rank_witness_F16']is not None for x in lines))
    Path(__file__).with_name('extension_witnesses.json').write_text(json.dumps(lines,indent=1),encoding='utf8')
if __name__=='__main__':audit()
