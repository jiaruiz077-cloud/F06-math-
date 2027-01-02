"""Small exact and rational checks for the reread claims. Standard library.
Does not turn finite checks into a proof of the stream lower bound.
"""
from itertools import permutations,product,combinations
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import factorial
from json import dumps


def medians():
    # Number of strings with exactly j instances of the consecutive pattern 12.
    prev=[1]
    curr=[3]
    min_gap=F(1)
    examples=[]
    for p in range(1,1601):
        if p==1:
            vals=prev
        elif p==2:
            vals=curr
        else:
            nxt=[0]*((p-1)//2+1)
            for j,w in enumerate(curr):
                nxt[j]+=3*w
            for j,w in enumerate(prev):
                nxt[j]-=w
                nxt[j+1]+=w
            prev,curr=curr,nxt
            vals=curr
        assert min(vals)>=0 and sum(vals)==3**(p-1)
        k=(p+1)//9
        left=F(sum(vals[:k]),sum(vals))
        right=F(sum(vals[:k+1]),sum(vals))
        assert left<F(1,2)<right
        min_gap=min(min_gap,F(1,2)-left,right-F(1,2))
        if p<=17:
            examples.append(p+k)
        if p>=5 and p<=160:
            n=p-2
            mu=F(n,9)
            assert sum((j-mu)**2*w for j,w in enumerate(vals))/sum(vals)==F(6*n+2,81)
            assert sum((j-mu)**3*w for j,w in enumerate(vals))/sum(vals)==F(20*n+30,729)
    # Integral constant in the elementary lattice estimate, divided by sqrt(12/11).
    def moment(h):
        v=F(1)
        for j in range(2,h+1,2):
            v*=F(12*(j-1),11)
        return v
    E=moment(4)/60+(moment(2)/216+3*moment(4)/360+3*moment(6)/600+moment(8)/1000)/6
    E+=(moment(4)/12+moment(2)/22)/6+(moment(6)/12+moment(4)/22)/10
    assert E**2 * F(12,11) < F(36,100)**2
    return dict(up_to_pass=1600, h=examples, min_median_gap=float(min_gap),
                integral_squared_constant=str(E**2*F(12,11)))


def role_depth(order):
    d=[0]*3
    trace=[]
    for x in order:
        e=1+min(d[(x+1)%3],d[(x+2)%3])
        assert e>=d[x]
        d[x]=e
        trace.append(e)
    m=min(d)
    assert max(d)==m+1 and trace[-3]==m and max(trace[:-2])==m
    assert max(Counter(trace[:-2]).values())<=6
    return m


def schedules():
    ps=list(permutations(range(3)))
    count=0
    rows=[]
    for p in range(1,8):
        dist=Counter()
        for seq in product(ps,repeat=p):
            flat=sum(seq,())
            d=role_depth(flat)
            dist[d]+=1
            count+=1
        brute=Counter(p+sum((u[i-1],u[i])==(1,2) for i in range(1,len(u)))
                      for u in product(range(3),repeat=p-1))
        assert dist==Counter({k:v*6**p//3**(p-1) for k,v in brute.items()})
        assert role_depth((0,1,2)*p)==(3*p-1)//2
        assert role_depth(sum(((0,1,2) if i%2==0 else (2,1,0) for i in range(p)),()))==p
        rows.append(dict(dist))
    return dict(tested=count, distributions=rows)


def hash_algorithm():
    # Two levels: one hash bit, then the actual vertex. No cross-pass edge ID.
    def run(seq,hashes):
        tags=[[set(),set()] for _ in range(4)]
        for u,v in seq:
            if tags[u][1] & tags[v][1]:
                return True
            upgrade=bool(tags[u][0] & tags[v][0])
            for i,j in ((u,v),(v,u)):
                tags[i][0].add(hashes[j])
                if upgrade:
                    tags[i][1].add(j)
        return False
    answer=Counter()
    edges=list(combinations(range(4),2))
    for mask in range(1<<len(edges)):
        present=[e for i,e in enumerate(edges) if mask>>i&1]
        deg=Counter(x for e in present for x in e)
        if max(deg.values(), default=0)>2:
            continue
        tri=any(all(e in present for e in combinations(abc,2)) for abc in combinations(range(4),3))
        for first,second in product(permutations(present),repeat=2):
            for hashes in product(range(2),repeat=4):
                assert run(first+second,hashes)==tri
                answer['triangle' if tri else 'null']+=1
    return dict(answer)


def deletion_check():
    # Small nonlinear protocol. Every cell includes the full state transcript
    # and deterministic extra observations on selected turns for this check only.
    perms=list(permutations(range(3)))
    worlds=list(product(perms,repeat=3))
    def T(w):
        a,b,c=w
        return sum(a[b[z]]==c[z] for z in range(3))
    def eval_matrix(w,removed):
        mats=[]
        for j in range(3):
            mat=Counter()
            for x in w:
                for v,t in enumerate(x[j]):
                    if (j,v,t) not in removed:
                        mat[v,t]+=1
            mats.append(mat)
        return F(sum(mats[0][x,y]*mats[1][z,x]*mats[2][z,y]
                     for x,y,z in product(range(3),repeat=3)),len(w)**3)
    tests=Counter()
    for order in ((0,1,2)*3,(0,1,2,2,1,0,0,1,2),(2,0,1,0,1,2,2,0,1)):
        parts=[(worlds,0,frozenset())]
        loss=F(0)
        for turn,j in enumerate(order):
            after=[]
            for w,state,mask in parts:
                prev=eval_matrix(w,mask)
                cells=defaultdict(list)
                for x in w:
                    d=x[j]
                    nxt=(state**2+d[turn%3]+turn+1)%2
                    extra=(d if turn>=len(order)-2 else ((d[1],) if turn in (1,5) else ()))
                    cells[nxt,extra].append(x)
                before_total=0
                for (nxt,extra),child in cells.items():
                    assert len(child)==prod_count(child)
                    r=eval_matrix(child,mask)
                    before_total+=len(child)*r
                    newmask=set(mask)
                    if turn<len(order)-2:
                        c=Counter((i,v) for x in child for i,v in enumerate(x[j]))
                        for (i,v),freq in c.items():
                            if 3*freq>2*len(child):
                                newmask.add((j,i,v))
                    updated=eval_matrix(child,newmask)
                    assert updated<=r
                    loss+=len(child)*(r-updated)
                    tests['nonzero_deletions']+=int(updated<r)
                    tests['posterior_cells']+=1
                    after.append((child,nxt,frozenset(newmask)))
                assert before_total==len(w)*prev
                tests['tower_identities']+=1
            parts=after
        final_gap=sum(sum(map(T,w))-len(w)*eval_matrix(w,mask) for w,_,mask in parts)
        assert final_gap==loss>0
        tests['telescope_identities']+=1
    return dict(tests)


def prod_count(worlds):
    a,b,c=zip(*worlds)
    return len(set(a))*len(set(b))*len(set(c))


if __name__=='__main__':
    print(dumps(dict(medians=medians(),schedules=schedules(),two_level=hash_algorithm(),
                     deletion=deletion_check()),indent=2))
