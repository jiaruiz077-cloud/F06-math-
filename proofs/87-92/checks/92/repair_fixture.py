"""Finite-field arbitrary tensor subspace repair sanity checks. Exact mod-p arithmetic.
Random generator arrows are independent per layer, unlike same-matrix evaluations.
No claim that finite trials prove theorem or infer asymptotic constants."""
import numpy as np,math,json,itertools,time
rng=np.random.default_rng(99076)
def rank(M,p):
 A=np.array(M,dtype=np.int64,copy=True)%p;n,m=A.shape;j=0
 for c in range(m):
  I=np.flatnonzero(A[j:,c])
  if len(I)==0:continue
  i=j+I[0];A[[i,j]]=A[[j,i]]
  A[j]=(A[j]*pow(int(A[j,c]),-1,p))%p
  if j+1<n:A[j+1:]=(A[j+1:]-A[j+1:,c,None]*A[j])%p
  j+=1
  if j==n:break
 return j
def eval_tensor(B,A,p):
 # starting rightmost contraction as coefficients of suffix uncontracted
 s=B.shape[0];r=A.shape[1];w=A.shape[2];k=A.shape[0]
 M=B.reshape(s,*([r]*k),1,1)*np.eye(w,dtype=np.int64)
 # Contract last tensor index, multiply selected new arrow on left.
 for j in range(k):
  # shape (s, r,...,r,w,w), last r consumed
  M=np.sum(np.matmul(A[j].reshape(*([1]*(M.ndim-3)),r,w,w),M),axis=-3)%p
 return M
rows=[]
for p,k,s in itertools.product([2,3],[2,3,4],[2,4,6]):
 r=3;D=r**k
 for kind in ['dense','shared_prefix']:
  # shared_prefix may require enough suffix positions, so choose longest possible common prefix
  sub=r**max(1,math.ceil(math.log(s,r)))
  for rep in range(2):
   if kind=='dense':
    while True:
     B=rng.integers(0,p,size=(s,D),dtype=np.int64)
     if rank(B,p)==s:break
   else:
    B=np.zeros((s,D),np.int64);sel=rng.choice(min(sub,D),s,replace=False);B[np.arange(s),sel]=1
   w=2*k*math.ceil(math.sqrt(s+math.log2(16*k)))
   for mode,ww in [('theorem',w),('small',math.ceil(math.sqrt(s)))]:
    A=rng.integers(0,p,size=(k,r,ww,ww),dtype=np.int64)
    H=eval_tensor(B,A,p).reshape(s,ww,ww)
    assert H.shape==(s,ww,ww)
    # independently compare first nonzero basis element using explicit word loop
    C=np.zeros((ww,ww),np.int64)
    for ind in np.flatnonzero(B[0]):
     word=[];z=int(ind)
     for _ in range(k):word.append(z%r);z//=r
     P=np.eye(ww,dtype=np.int64)
     for j,a in enumerate(word):P=A[j,a]@P%p
     C=(C+int(B[0,ind])*P)%p
    assert np.array_equal(C,H[0])
    inject=rank(H.reshape(s,ww*ww),p)==s
    vals=[]
    for u in itertools.product(range(p),repeat=s):
     if not any(u):continue
     M=np.tensordot(np.array(u,dtype=np.int64),H,axes=1)%p
     vals.append(rank(M,p))
    assert inject==(min(vals)>0)
    rows.append(dict(p=p,k=k,s=s,kind=kind,rep=rep,mode=mode,w=ww,nonzero_tests=len(vals),min_rank=min(vals),injective=bool(inject),rank_gt_half=bool(min(vals)>ww/2)));print(rows[-1],flush=True)
json.dump({'design':'Exact mod-p arbitrary finite-dimensional tensor subspaces, finite evaluation of all nonzero vectors. Theorem uses random arrows; no guarantee of a specific run. Small widths are deliberately below sufficient bound.', 'rows':rows},open('repair_fixture.json','w'),indent=2)
