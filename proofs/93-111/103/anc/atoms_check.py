from itertools import combinations,combinations_with_replacement,product
from collections import deque
import random
# exact GF(2) vector rank.
def brank(V):
 basis={}
 for a in V:
  while a:
   i=a.bit_length()-1
   if i not in basis:basis[i]=a;break
   a^=basis[i]
 return len(basis)
# Edmonds augmenting paths of vector/partition intersection, ground factor slots.
# Orient source M1-addable (vector), outside->inside M2 exchange, inside->outside M1 exchange.
def rado(fs):
 V=[a for pair in fs for a in pair];m=len(fs);E=set(range(2*m));S=set()
 def v_ind(T):return brank(V[i] for i in T)==len(T)
 def p_ind(T):return len({i//2 for i in T})==len(T)
 while len(S)<m:
  outside=E-S;pred={e:None for e in sorted(outside) if v_ind(S|{e})}
  q=deque(pred);sink=None
  while q:
   i=q.popleft()
   if i in outside and p_ind(S|{i}):sink=i;break
   adj=[j for j in sorted(S) if p_ind((S-{j})|{i})] if i in outside else [j for j in sorted(outside) if v_ind((S-{i})|{j})]
   for j in adj:
    if j not in pred:pred[j]=i;q.append(j)
  if sink is None:return None
  path=set();k=sink
  while k is not None:path.add(k);k=pred[k]
  S^=path; assert v_ind(S) and p_ind(S)
 return [next(i for i in S if i//2==j) for j in range(m)]
def atoms(fs,n):
 m=len(fs);sel=rado(fs)
 if sel is None:return None
 B=[fs[i][s%2] for i,s in enumerate(sel)]
 for j in range(n):
  if brank(B+[1<<j])>len(B):B.append(1<<j)
 assert len(B)==n
 # exact coords using elimination with labels
 piv={}
 for j,a in enumerate(B):
  w=1<<j
  while a:
   i=a.bit_length()-1
   if i not in piv:piv[i]=(a,w);break
   v,u=piv[i];a^=v;w^=u
 def coords(a):
  w=0
  while a:
   i=a.bit_length()-1;v,u=piv[i];a^=v;w^=u
  return w
 adj=[]
 for i in range(n):
  if i<m:
   s=coords(fs[i][1-sel[i]%2]);adj.append({j for j in range(n) if s>>j&1})
  else:adj.append(set())
 reach=[]
 for i in range(n):
  R={i};q=[i]
  while q:
   for j in adj[q.pop()]:
    if j not in R:R.add(j);q.append(j)
  reach.append(R)
 unseen=set(range(m));out=[]
 while unseen:
  i=min(unseen);S={j for j in reach[i] if i in reach[j]}
  assert S<=unseen
  unseen-=S
  if all(adj[j]<=S for j in S):out.append(tuple(sorted(S)))
 # check exact tight subsets via brute rank comparison
 expected=[]
 for k in range(1,m+1):
  for I in combinations(range(m),k):
   rr=brank(a for i in I for a in fs[i]);assert rr>=k
   if rr==k and not any(set(J)<=set(I) for J in expected):expected.append(I)
 assert sorted(out)==sorted(expected)
 return out
# exact GF4
mul=[[0]*4 for _ in range(4)]
for a,b in product(range(4),repeat=2):
 q=0
 for i in range(2):
  if b>>i&1:q^=a<<i
 if q&4:q^=7
 mul[a][b]=q
inv=[0,1,3,2]
def rref(A,n):
 A=[list(row) for row in A];piv=[]
 for j in range(n):
  s=len(piv);i=next((i for i in range(s,len(A)) if A[i][j]),None)
  if i is None:continue
  A[i],A[s]=A[s],A[i];a=inv[A[s][j]];A[s]=[mul[a][x] for x in A[s]]
  for i in range(len(A)):
   if i!=s:
    a=A[i][j]
    if a:A[i]=[x^mul[a][y] for x,y in zip(A[i],A[s])]
  piv.append(j)
  if len(piv)==len(A):break
 return A,piv
def rank(A,n):return len(rref(A,n)[1])
def dot(a,x):
 v=0
 for i,b in enumerate(x):
  if a>>i&1:v^=b
 return v
def atpoint(fs,x):
 n=len(x);lm=[(dot(a,x),dot(b,x)) for a,b in fs]
 if any(a==0 or b==0 for a,b in lm):return None
 f=[mul[a][b] for a,b in lm]
 J=[[ (bb if a>>i&1 else 0)^(aa if b>>i&1 else 0) for i in range(n)] for (a,b),(aa,bb) in zip(fs,lm)]
 return f,J
def reduced(fs,x):
 n=len(x);p=atpoint(fs,x)
 if p is None:return False
 f,J=p;A,piv=rref(J,n)
 C=[]
 for j in range(n):
  if j in piv:continue
  v=[0]*n;v[j]=1
  for k,i in enumerate(piv):v[i]=A[k][j]
  C.append([mul[dot(a,v)][dot(b,v)] for a,b in fs])
 D=[row+[c[i] for c in C] for i,row in enumerate(J)]
 return rank(D,n+len(C))==len(fs)
def split_atoms(fs,n,pts):
 at=atoms(fs,n)
 if at is None:return False,0
 for I in at:
  sub=[fs[i] for i in I]
  found=False
  for x in pts:
   p=atpoint(sub,x)
   if p is None:continue
   f,J=p
   if rank([row+[v] for row,v in zip(J,f)],n+1)==len(I):found=True;break
  if not found:return False,len(at)
 return True,len(at)
if __name__=='__main__':
    for n,m in [(3,2),(3,3)]:
     fslist=list(combinations_with_replacement(range(1,1<<n),2));pts=list(product(range(4),repeat=n));cnt=0;ind=0;fail=0;na=0
     for fs in combinations(fslist,m):
      A,c=split_atoms(fs,n,pts);D=any(reduced(fs,x) for x in pts);cnt+=1;ind+=A;na+=A and c==0
      if A!=D:fail+=1;print('mismatch',fs,A,D)
     print('GF4 exhaustive',n,m,'systems',cnt,'independent',ind,'no-atom accepted',na,'mismatches',fail,flush=True)
    # higher dimensional verify Rado+SCC exact vs brute atom enumeration; compare two RP positive-only tests at 80 points.
    rng=random.Random(7803);mismatch=0;tested=0;noatom=0;total=0;directions={}
    for n in [4,5,6,7,8]:
     for case in range(200):
      m=rng.randrange(1,n+1)
      fs=[(rng.randrange(1,1<<n),rng.randrange(1,1<<n)) for i in range(m)]
      pts=[tuple(rng.randrange(4) for _ in range(n)) for i in range(80)]
      A,c=split_atoms(fs,n,pts);D=any(reduced(fs,x) for x in pts)
      tested+=1;noatom+=A and c==0;total+=A
      if A!=D:mismatch+=1;directions[(A,D)]=directions.get((A,D),0)+1
    print('GF4 80 random evaluations per higher-dimensional system: tested',tested,'atom accepted',total,'no-atom',noatom,'finite-evaluation discrepancies',mismatch,directions,'(not correctness counterexamples)',flush=True)
