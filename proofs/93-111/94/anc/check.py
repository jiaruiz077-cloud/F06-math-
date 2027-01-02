from itertools import combinations,product,permutations
import random,time
# Pair-choice reduction for all bipartite 3×3 graphs.
def brank(vs):
 p={}
 for a in vs:
  while a:
   j=a.bit_length()-1
   if j not in p:p[j]=a;break
   a^=p[j]
 return len(p)
def pair_columns(edges,q):
 groups=[[i for i,(u,v) in enumerate(edges) if v==j] for j in range(q)]
 cols2=[0]*len(edges); offset=q
 for g in groups:
  for i,e in enumerate(g[1:]):cols2[e]=1<<(offset+i)
  cols2[g[0]]=sum(cols2[e] for e in g[1:])
  offset+=len(g)-1
 return [(1<<u,cols2[i]) for i,(u,v) in enumerate(edges)]
ntest=0; choices=0; nz=0
for mask in range(512):
 edges=[(i//3,i%3) for i in range(9) if mask>>i&1]
 if len(set(u for u,v in edges))!=3 or len(set(v for u,v in edges))!=3:continue
 pair=pair_columns(edges,3)
 exact=sum(all((i,j) in edges for i,j in enumerate(p)) for p in permutations(range(3)))
 count=0
 for s in product((0,1),repeat=len(edges)):
  count+=brank([p[a] for p,a in zip(pair,s)])==len(edges);choices+=1
 assert exact==count,(mask,exact,count)
 ntest+=1;nz+=count>0
print('Pair-choice reduction: all 512 labeled 3x3 bipartite graphs; nonisolated',ntest,'with perfect matchings',nz,'transversals checked',choices,flush=True)
# Degree checks over prime field via Groebner, compare count of independent
# transversals to dimension of k[x]/(f_i-c_i), including zero target.
import sympy as sp
from functools import reduce
q=65537
rng=random.Random(7701)
def rank(A,n):
 A=[list(row) for row in A];r=0
 for j in range(n):
  i=next((i for i in range(r,len(A)) if A[i][j]%q),None)
  if i is None:continue
  A[i],A[r]=A[r],A[i]; k=pow(A[r][j]%q,-1,q); A[r]=[(k*x)%q for x in A[r]]
  for i in range(r+1,len(A)):
   a=A[i][j]; A[i]=[(x-a*y)%q for x,y in zip(A[i],A[r])]
  r+=1
  if r==min(n,len(A)):break
 return r
def generic(A,b,n):
 for s in range(1,n+2):
  for I in combinations(range(len(A)),s):
   normal=[A[i] for i in I]; rr=rank(normal,n)
   if rr<s and rank([A[i]+[b[i]] for i in I],n+1)==rr:return False
 return True
def gbdegree(fs,vs,c):
 G=sp.groebner([f-y for f,y in zip(fs,c)],*vs,modulus=q,order='grevlex')
 # leading exponent tuple
 mons=[p.LM(order=G.order).exponents for p in G.polys]
 n=len(vs)
 if (0,)*n in mons:return 0
 if not G.is_zero_dimensional:return -1
 bounds=[min(m[j] for m in mons if m[j] and sum(m)==m[j]) for j in range(n)]
 return sum(not any(all(a>=b for a,b in zip(x,m)) for m in mons) for x in product(*(range(b) for b in bounds)))
tested=0; nzero=0; genericfail=0; degrees={}
for n in (2,3,4):
 vs=sp.symbols('x0:'+str(n))
 for case in range(25):
  # intentionally include repeated vectors, collinear, sparse and dense normals.
  pool=[[int((i==j)) for i in range(n)] for j in range(n)]
  pool += [[rng.randint(-1,1) for j in range(n)] for _ in range(n)]
  A=[rng.choice(pool)[:] for _ in range(2*n)]
  # Permit zero normals: nonzero constant factors are handled by rank/offset condition.
  b=[rng.randrange(1,q) for _ in A]
  if not generic(A,b,n):genericfail+=1;continue
  ntrans=sum(rank([A[2*i+j] for i,j in enumerate(mask)],n)==n for mask in product((0,1),repeat=n))
  fs=[sp.expand((sum(a*x for a,x in zip(A[2*i],vs))-b[2*i])*(sum(a*x for a,x in zip(A[2*i+1],vs))-b[2*i+1])) for i in range(n)]
  z=gbdegree(fs,vs,[0]*n); assert z==ntrans,(n,case,z,ntrans)
  c=[rng.randrange(1,q) for i in range(n)]
  g=gbdegree(fs,vs,c)
  assert g==ntrans,(n,case,g,ntrans)
  tested+=1;nzero+=not ntrans;degrees[(n,ntrans)]=degrees.get((n,ntrans),0)+1
  print('check',n,case,'degree',ntrans,flush=True)
print('Degree comparisons',tested,'zero-degree',nzero,'offset promise failures skipped',genericfail,'histogram',degrees,flush=True)
# Explicit Hensel path sampling representation (not a run of Chen-Liu FPRAS).
def solve(A,b):
 n=len(b);M=[list(row)+[rhs] for row,rhs in zip(A,b)]
 for j in range(n):
  i=next(i for i in range(j,n) if M[i][j]%q)
  M[j],M[i]=M[i],M[j];c=pow(M[j][j]%q,-1,q);M[j]=[c*x%q for x in M[j]]
  for i in range(n):
   if i!=j:
    a=M[i][j];M[i]=[(x-a*y)%q for x,y in zip(M[i],M[j])]
 return [row[-1] for row in M]
def calc(A,b,X,deg):
 n=len(X);L=[[ (sum(a*x for a,x in zip(row,[v[k] for v in X]))-(bb if k==0 else 0))%q for k in range(deg+1)] for row,bb in zip(A,b)]
 F=[[sum(L[2*i][j]*L[2*i+1][k-j] for j in range(k+1))%q for k in range(deg+1)] for i in range(n)]
 return L,F
n=3; A=[[1,0,0],[0,1,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1]]
b=[1,2,4,8,16,32]; assert generic(A,b,n)
a=[3,7,11];K=32; seen=set();coeffchecks=0
for selection in product((0,1),repeat=n):
 sel=[2*i+j for i,j in enumerate(selection)];M=[A[j] for j in sel]
 if rank(M,n)<n:continue
 p=solve(M,[b[j] for j in sel]);assert tuple(p) not in seen;seen.add(tuple(p))
 X=[[x]+[0]*K for x in p]
 L,F=calc(A,b,X,0);assert all(row[0]==0 for row in F)
 J=[[(L[2*i][0]*A[2*i+1][j]+L[2*i+1][0]*A[2*i][j])%q for j in range(n)] for i in range(n)]
 assert rank(J,n)==n
 for k in range(1,K+1):
  _,F=calc(A,b,X,k)
  rhs=[((a[i] if k==1 else 0)-F[i][k])%q for i in range(n)]
  dx=solve(J,rhs)
  for i in range(n):X[i][k]=dx[i]
  _,F=calc(A,b,X,k)
  assert all(F[i][j]==(a[i] if j==1 else 0) for i in range(n) for j in range(k+1))
  coeffchecks+=n*(k+1)
print('Hensel exact fixture: branches',len(seen),'precision',K+1,'coefficient equalities',coeffchecks)
