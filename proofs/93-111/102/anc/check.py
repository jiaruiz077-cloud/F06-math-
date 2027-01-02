from fractions import Fraction as F
from itertools import product
import random
pairs=[(0,1),(2,3),(4,5)]
faces=list(product(*pairs))
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def area(P,f):
 a,b,c=[P[i] for i in f];return det2((b[0]-a[0],b[1]-a[1]),(c[0]-a[0],c[1]-a[1]))
def det(A):
 A=[list(map(F,r)) for r in A];d=F(1)
 for j in range(len(A)):
  i=next((i for i in range(j,len(A)) if A[i][j]),None)
  if i is None:return 0
  if i!=j:A[i],A[j]=A[j],A[i];d=-d
  x=A[j][j];d*=x
  for i in range(j+1,len(A)):
   c=A[i][j]/x
   for k in range(j+1,len(A)):A[i][k]-=c*A[j][k]
   A[i][j]=0
 return d
def Jac(P):
 J=[]
 for f in faces[1:-1]:
  row=[F(0)]*6
  for j in range(3):
   a,b,c=f[j],f[(j+1)%3],f[(j+2)%3]
   if a in (1,3,5):
    i=a-1;row[i]=P[b][1]-P[c][1];row[i+1]=P[c][0]-P[b][0]
  J.append(row)
 return J
P=[(0,0),(4,5),(12,0),(1,4),(0,12),(4,1)]
Q=[(0,0),(F(64,15),F(71,15)),(12,0),(1,F(71,16)),(0,12),(F(256,71),1)]
v=[area(P,f) for f in faces]
assert v==[area(Q,f) for f in faces] and v==[144,12,12,-15,36,-32,-25,12]
pos=[(-1)**(1+sum(a%2 for a in f))*d for f,d in zip(faces[1:],v[1:])]
assert min(pos)>0 and sum(pos)==v[0]
print('Positive rational pair doubled areas:',v,'oriented interior',pos,'Jacobian determinants',det(Jac(P)),det(Jac(Q)))
# exact finite field computations. F16 via irreducible x^4+x+1; GF(p) otherwise.
class Field:
 def __init__(self,p):self.q=16 if p==2 else p;self.p=p
 def a(self,x,y):return x^y if self.p==2 else (x+y)%self.p
 def neg(self,x):return x if self.p==2 else (-x)%self.p
 def sub(self,x,y):return self.a(x,self.neg(y))
 def m(self,x,y):
  if self.p!=2:return x*y%self.p
  z=0
  for i in range(4):
   if y>>i&1:z^=x<<i
  for j in range(6,3,-1):
   if z>>j&1:z^=19<<(j-4)
  return z
 def div(self,x,y):
  assert y
  return self.m(x,next(z for z in range(1,self.q) if self.m(y,z)==1))
 def ar(self,P,f):
  a,b,c=[P[i] for i in f];s=self.sub;m=self.m
  return s(m(s(b[0],a[0]),s(c[1],a[1])),m(s(b[1],a[1]),s(c[0],a[0])))
rng=random.Random(7901)
for p in (2,3,5,7,11,17,101):
 g=Field(p);cnt=0;skip=0
 for i in range(500):
  t,s,u,z,e,v=(rng.randrange(g.q) for _ in range(6))
  P=[(0,0),(t,g.sub(s,t)),(1,0),(u,z),(0,1),(e,v)]
  val=[g.ar(P,f) for f in faces]
  k,l,a=val[5],val[6],g.m(z,e)
  alpha,beta=g.sub(1,v),g.sub(1,u)
  K=g.a(g.sub(k,v),s);L=g.sub(l,g.m(u,g.sub(1,s)))
  c2=g.sub(a,g.m(alpha,beta));c1=g.sub(g.sub(g.m(K,beta),g.m(alpha,L)),g.m(a,s));c0=g.m(K,L)
  assert g.a(g.a(g.m(c2,g.m(t,t)),g.m(c1,t)),c0)==0
  if not c2 or t in (0,s):skip+=1;continue
  r=g.sub(g.div(g.neg(c1),c2),t)
  if r in (0,s,t):skip+=1;continue
  E=g.div(g.sub(K,g.m(alpha,r)),g.sub(s,r));Z=g.div(g.a(L,g.m(beta,r)),r)
  Q=[(0,0),(r,g.sub(s,r)),(1,0),(u,Z),(0,1),(E,v)]
  assert val==[g.ar(Q,f) for f in faces] and P!=Q
  assert g.a(g.a(g.m(c2,g.m(r,r)),g.m(c1,r)),c0)==0
  cnt+=1
 print('field',g.q,'attempts',cnt+skip,'two distinct recovered roots',cnt,'degenerate/skipped',skip)
