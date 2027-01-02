"""Finite collinear base for the signed-area paper. Python 3.10+, standard library.
All faces and coordinates in this file and the data are indexed from zero.
"""
from collections import Counter,defaultdict,deque
from itertools import combinations,permutations,product
from pathlib import Path
from math import gcd
import json

def require(ok,*info):
    if not ok:
        raise ValueError(info)

def key(x):
    return tuple(sorted(x))

def adjacency(faces):
    d=defaultdict(list)
    for f in faces:
        for x,y in combinations(f,2):
            d[x,y].append(next(t for t in f if t!=x and t!=y))
    require(all(len(z)==2 for z in d.values()))
    return d

def canon(faces):
    edges=adjacency(faces)
    def rooted(order):
        num={v:i for i,v in enumerate(order)}
        todo=deque([order])
        seen={key(order)}
        while todo:
            f=todo.popleft()
            for a,b in combinations(f,2):
                w=next(z for z in edges[key((a,b))] if z not in f)
                if w not in num:
                    num[w]=len(num)
                tri=key((a,b,w))
                if tri not in seen:
                    seen.add(tri)
                    todo.append(tuple(sorted(tri,key=num.get)))
        require(len(seen)==len(faces))
        return key(key(num[v] for v in f)for f in seen)
    return min(rooted(o)for f in faces for o in permutations(f))

def grow(faces,n):
    for v in range(n):
        rest=set(f for f in faces if v not in f)
        nb=defaultdict(list)
        for f in faces:
            if v in f:
                a,b=sorted(set(f)-{v})
                nb[a].append(b);nb[b].append(a)
        ring=[min(nb)]
        while len(ring)<len(nb):
            ring.append(next(x for x in nb[ring[-1]] if x not in ring))
        require(ring[0] in nb[ring[-1]])
        m=len(ring)
        for i,j in combinations(range(m),2):
            if j-i in (1,m-1):
                continue
            fs=rest|{key((v,n,ring[i])),key((v,n,ring[j]))}
            for k,x in enumerate(ring):
                fs.add(key((x,ring[(k+1)%m],v if i<=k<j else n)))
            E=adjacency(fs)
            if all((a,b,c) in fs or (a,b)not in E or (a,c)not in E or (b,c)not in E
                   for a,b,c in combinations(range(n+1),3)):
                yield canon(fs)

def enumerate_bases(graphs):
    # Boundaries of octahedra are joins of three pairs.
    cur={canon(set(product((0,1),(2,3),(4,5))))}
    keys=set()
    for n in range(6,10):
        records=graphs[str(n)]
        fixed=[set(map(tuple,F)) for F in records]
        require(len(cur)==len(records) and {canon(f)for f in fixed}==cur,n)
        for j,F in enumerate(fixed):
            require(len(F)==2*n-4 and sorted(F)==list(map(tuple,records[j])))
            for a,b in adjacency(F):
                keys.add((n,j,a,b))
        if n<9:
            cur={g for f in cur for g in grow(f,n)}
    return keys

def determinant(A):
    rows=[r[:] for r in A]
    prev=sign=1
    for j in range(len(rows)-1):
        k=next((r for r in range(j,len(rows))if rows[r][j]),None)
        if k is None:
            return 0
        if k!=j:
            rows[j],rows[k]=rows[k],rows[j];sign=-sign
        z=rows[j][j]
        for r in range(j+1,len(rows)):
            for h in range(j+1,len(rows)):
                q,m=divmod(z*rows[r][h]-rows[r][j]*rows[j][h],prev)
                require(m==0)
                rows[r][h]=q
        prev=z
    return sign*rows[-1][-1]

def field(p):
    # Coefficients in ascending order in base p.
    low={2:[1,1,0,0],3:[1,2,0]}[p]
    d=len(low);q=p**d
    def digits(x):
        return [(x//p**j)%p for j in range(d)]
    def enc(t):
        return sum((x%p)*p**j for j,x in enumerate(t[:d]))
    def sub(x,y):
        return enc([a-b for a,b in zip(digits(x),digits(y))])
    def mul(x,y):
        h=[0]*(2*d-1)
        for i,a in enumerate(digits(x)):
            for j,b in enumerate(digits(y)):
                h[i+j]+=a*b
        for i in range(len(h)-1,d-1,-1):
            for j,c in enumerate(low):
                h[i-d+j]-=h[i]*c
        return enc(h)
    M=[[mul(x,y) for y in range(q)]for x in range(q)]
    S=[[sub(x,y) for y in range(q)]for x in range(q)]
    require(all(sorted(row)==list(range(q)) for row in M[1:]))
    def full(A):
        b=[row[:] for row in A]
        for j in range(len(b)):
            i=next((i for i in range(j,len(b)) if b[i][j]),None)
            if i is None:
                return False
            b[i],b[j]=b[j],b[i]
            inv=M[b[j][j]].index(1)
            for t in range(j+1,len(b)):
                k=M[inv][b[t][j]]
                b[t]=[S[x][M[k][y]] for x,y in zip(b[t],b[j])]
        return True
    return (lambda x,y:S[x][y]),full,q

def jac(F,P,rows,cols,sub):
    n=len(P);A=[]
    require(len(rows)==len(set(rows))==len(cols)==len(set(cols))==2*n-5)
    for r in rows:
        f=F[r];line=[0]*(2*n)
        for i in range(3):
            x,y,z=f[i],f[(i+1)%3],f[(i+2)%3]
            line[2*x]=sub(P[y][1],P[z][1])
            line[2*x+1]=sub(P[z][0],P[y][0])
        A.append([line[c]for c in cols])
    return A
def main():
    data=json.loads(Path(__file__).with_name('sphere_minors.json').read_text(encoding='utf8'))
    graphs=data['graphs'];missing=enumerate_bases(graphs)
    require(len(missing)==147)
    counts=Counter();exceptional={};total=0
    def validate(P,Q,n):
        require(len(P)==n and len({P[k][0]for k in Q})==4 and all(P[k][1]==0 for k in Q))
    for row in data['integer']:
        n,j,Q=row['n'],row['ig'],row['Q']
        a,b=sorted(Q[:2]);missing.remove((n,j,a,b))
        F=graphs[str(n)][j]
        require(set(adjacency(F)[a,b])==set(Q[2:]))
        g=0
        for item in row['W']:
            P=item['P'];validate(P,Q,n)
            det=determinant(jac(F,P,item['rows'],row['cols'],lambda a,b:a-b))
            require(det and abs(det)==abs(int(item['d'])),n,j,Q,det,item['d'])
            g=gcd(g,det);total+=1
        require(g==int(row['g']) and g in (1,2,3,4,6,8,12),g)
        counts[g]+=1
        for p in (2,3):
            if g%p==0:
                exceptional[(n,j,tuple(Q),p)]=row['cols']
    require(not missing and counts=={1:7,2:21,3:4,4:27,6:24,8:40,12:24})
    print('Integer witnesses:',total,'on 147 edges. GCD histogram:',dict(counts))
    fields={p:field(p) for p in (2,3)}
    checks=Counter()
    for row in data['extensions']:
        n,j,Q,p,P=row['n'],row['ig'],row['Q'],row['p'],row['P']
        cols=exceptional.pop((n,j,tuple(Q),p));validate(P,Q,n)
        sub,full,q=fields[p]
        require(q==row['N'] and all(0<=v<q for pair in P for v in pair))
        require(full(jac(graphs[str(n)][j],P,row['rows'],cols,sub)),p,n,j,Q)
        checks[p]+=1
    require(not exceptional and checks=={2:136,3:52})
    print('PASS. Extension checks by characteristic:',dict(checks))
if __name__=='__main__':
    main()
