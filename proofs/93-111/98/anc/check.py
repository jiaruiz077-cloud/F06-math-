"""Independent finite checks for the r-cut reduction (Python 3.10+, NumPy).
All probability comparisons except the optional diagnostic text are integral.
"""
from itertools import product, combinations, permutations
from math import comb
from fractions import Fraction as Q
from collections import Counter
import json
from pathlib import Path
import numpy as np


def exact_spectrum(r,n,k):
    assert r>2 or k%2==0
    vals=[sum(Q(comb(j,i)*comb(n-j,k-i)*(-1)**i,
                comb(n,k)*(r-1)**i)
              for i in range(min(j,k)+1))
          for j in range(1+(n if r>2 else n//2))]
    assert vals[1]==1-Q(r*k,(r-1)*n)
    delta=min(x for i,x in enumerate(vals) if i!=1)-vals[1]
    assert delta>0 and Q(k-3,n-3)>1-Q(1,r) and k<n-1
    q=Q(k,n);t1=Q(k-3,n-3)
    C=4*(2+4*r*(7*r)**2)*r*r/min(1,delta)
    T=1+2*(r**3)*C
    L=T*(2+1/(1-t1)+3*r*(r-1))
    # For exactly this rational threshold only. No optimization of constants.
    return {"r":r,"N":n,"K":k,"q":str(q),"lambda":str(vals[1]),
            "gap":str(delta),"L":str(L),"rational_p_gap":str(1/(238*L*n))}


def words(r,n):
    return np.array([x for x in product(range(r),repeat=n) if r!=2 or sum(x)%2==0],dtype=np.int16)


def all_pairs(x,k):
    h=len(x)
    distance=np.zeros((h,h),dtype=np.int16)
    for col in x.T: distance+=(col[:,None]!=col[None,:])
    inside=x[:,:3]
    const=np.all(inside==inside[:,:1],axis=1)
    one=np.array([len(set(v))==2 for v in inside])  # three sites
    equal=np.all(inside[:,None,:]==inside[None,:,:],axis=-1)
    t1=(distance==k)&const[:,None]&const[None,:]&~equal
    t2=(distance==k-2)&one[:,None]&one[None,:]&equal
    assert np.all(np.sum(distance==k,axis=1)==np.sum(distance[0]==k))
    assert not np.any(t1 & t2) and t1.any() and t2.any()
    return np.stack(np.nonzero(np.triu(distance==k,1))),np.stack(np.nonzero(t1)),np.stack(np.nonzero(t2))


def rotation(x,c):
    return np.concatenate((np.roll(x[:,:3],c,axis=1),x[:,3:]),axis=1)


def local(r,n,k,check_dictators):
    x=words(r,n);h=len(x)
    a,b,c=all_pairs(x,k)
    # All 3^2 ordered label pairs. Test every edge, never just the average.
    y=[rotation(x,i) for i in range(3)]
    for i,j in product(range(3),repeat=2):
        for arr,target in [(b,k),(c,k-2*int(i==j))]:
            d=np.count_nonzero(y[i][arr[0]]!=y[j][arr[1]],axis=1)
            assert np.all(d==target)
    for arr in [b,c]:
        for v in arr:
            assert np.max(np.bincount(v))*h<=r**3*len(v)
    if check_dictators:
        for arr in [b,c]:
            l=x[arr[0]]; w=x[arr[1]]
            for sig in permutations(range(r)):
                out=np.array(sig)[w]
                for i,j in product(range(n),repeat=2):
                    hits=int(np.count_nonzero(l[:,i]!=out[:,j]))
                    p=Q(hits,len(l))
                    if arr is b:
                        if i<3 and j<3:
                            loss=int(tuple(sig)!=tuple(range(r)))
                            assert p<=1-Q(loss,r*(r-1))
                            if not loss: assert p==1
                        else: assert p<=Q(k-3,n-3)
                    else:
                        if i<3 and j<3 and tuple(sig)==tuple(range(r)):
                            assert p==Q(2*int(i!=j),3)
                        if i>=3 and j>=3: assert p<=Q(k-2,n-3)
    return {"r":r,"N":n,"K":k,"block_vertices":h,"internal_edges":a.shape[1],
            "I":b.shape[1],"II":c.shape[1],"all_relative_dictators_tested":check_dictators}


def regular_demo():
    # This deliberately small block tests only the forward construction;
    # K=4,N=7 does not meet the soundness margin t1>1/2.
    n,k=7,4
    x=words(2,n);m,h=3,len(x)
    a,b,c=all_pairs(x,k)
    D=4*h*m
    E=m*a.shape[1]+3*(b.shape[1]+c.shape[1])
    V=2*h*(m+D)
    old=np.zeros((m,h),np.int32)
    for i in range(m):
        old[i]+=np.bincount(a.ravel(),minlength=h)
    core=Counter()
    for i,j in combinations(range(m),2):
        for typ,arr in [("I",b),("II",c)]:
            old[i]+=np.bincount(arr[0],minlength=h)
            old[j]+=np.bincount(arr[1],minlength=h)
            d=np.count_nonzero(rotation(x,i)[arr[0]]!=rotation(x,j)[arr[1]],axis=1)
            core.update({typ:int(len(d))})
            assert np.all(d==k)
    assert int(old.sum())==2*E
    # Connectivity of each internal block.
    adj=[set() for _ in range(h)]
    for u,v in a.T: adj[u].add(v);adj[v].add(u)
    s={0}
    while True:
        y=s.union(*(adj[i] for i in s))
        if y==s: break
        s=y
    assert len(s)==h
    # All endpoints of one filler group have the same label, so check
    # distances once per type, and enumerate actual neighbors by row.
    shift=np.array([1]*k+[0]*(n-k))
    attach=bridge=0
    for j,w in enumerate(x):
        y=w.copy();y[:3]=0
        count=k-int(w[:3].sum())
        y[3:3+count]^=1
        assert y.sum()%2==0 and np.count_nonzero((y^shift)!=y)==k
        for rot in range(3):
            w0=rotation(x,rot)[j]
            assert np.count_nonzero(w0!=y)==k
            assert np.count_nonzero((w0^shift)!=(y^shift))==k
        load=np.zeros(D,np.int32)
        at=0
        for i in range(m):
            count=D-int(old[i,j])
            v=(at+np.arange(count))%D
            assert count>0 and len(np.unique(v))==count and count+old[i,j]==D
            load[v]+=1;at+=count;attach+=2*count
        assert min(load)>0 and max(load)-min(load)<=1
        rmin=D-int(max(load))
        assert D//2<rmin<D
        # Row and column indices supply the actual bipartite edges.
        edges=(np.arange(D)[:,None]+np.arange(1,rmin+1)[None,:])%D
        assert np.all((edges-np.arange(D)[:,None])%D==np.arange(1,rmin+1)[None,:])
        extra=load<max(load)
        assert np.all(load+rmin+extra==D)
        assert np.all(load+np.bincount(edges.ravel(),minlength=D)+extra==D)
        bridge+=int(edges.size+extra.sum())
    assert 2*E+attach+bridge==V*D//2
    return {"example":"K3; reduction and regularization only","r":2,"N":n,"K":k,
            "vertices":V,"degree":D,"edges":V*D//2,
            "core_edges":2*E,"attachments":attach,"bipartite_edges":bridge,
            "all_new_edges_distance":k,"connected_by_common_groups":True}


if __name__=="__main__":
    blocks=[(2,11,8),(2,18,12),(2,30,18),(2,21,18),(3,13,10),(3,20,15),(4,17,14),(5,21,18)]
    result={"spectra":[exact_spectrum(*t) for t in blocks],
            "local_edges":[local(2,11,8,True),local(3,6,3,False)],
            "regular":regular_demo(),"numpy":np.__version__}
    print(result["regular"],result["local_edges"],result["spectra"][0])
    Path(__file__).with_name("check.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
