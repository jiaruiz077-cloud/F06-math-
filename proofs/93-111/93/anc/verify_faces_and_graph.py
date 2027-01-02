import sympy as S
from fractions import Fraction as F
from itertools import combinations
t,n=S.symbols('t n');a=S.Rational(1,13)
h=1-a-t;u=(a+a*a)/t;v=1-a-u;m=1-a-n;D=h*n-a*a;E=v*m-a*a
x=(a,h);y=(u,v);N=(n,a);z=((n*a+a*a)/D,(a*a+h*a)/D);wB=(m*a+a*a)/E;wA=(a*a+v*a)/E;w=(1-wA-wB,wA);M=((x[0]+w[0])/2,(x[1]+w[1])/2)
nsol=(19773*t*t-9269*t+840)/(13*(1859*t*t-806*t+70));pts=dict(A=(0,1),B=(0,0),C=(1,0),x=x,y=y,z=z,w=w,N=N,M=M)
pts={k:tuple(S.cancel(S.sympify(a).subs(n,nsol)) for a in p) for k,p in pts.items()}
FACES=['ABx','AyC','Axy','Bzx','BNz','Cyw','CwN','BCN','zNw','xzM','xMy','yMw','zwM']
F2=['ABx','AyC','Axy','Bzx','BNz','Cyw','CwN','BCN','xzM','xMy','yMw','zNM','NwM']
faces=lambda fs:{''.join(sorted(f)) for f in ['ABC']+fs}
perm={'A':'A','B':'B','C':'x','x':'C','y':'y','z':'N','w':'M','N':'z','M':'w'}
assert {''.join(sorted(perm[k] for k in f)) for f in ['ABC']+F2}==faces(FACES)
edges={tuple(sorted(e)) for f in ['ABC']+FACES for e in combinations(f,2)}
verts=set('ABCxyzwNM');deg={v:sum(v in e for e in edges) for v in verts};print('degrees',sorted(deg.items()))
assert len(edges)==21 and sorted(deg.values())==[4]*3+[5]*6
cliques={''.join(sorted(tri)) for tri in combinations(sorted(verts),3) if all(tuple(sorted(e)) in edges for e in combinations(tri,2))}
assert cliques==faces(FACES)
print('all 14 three-cycles are facial: no separating triangle')
assert all(not(deg[u]==deg[v]==4) for u,v in edges)
cores=[]
for e in sorted(edges):
 rem=edges-{e};vs=set(verts)
 while True:
  rm={v for v in vs if sum(v in ed for ed in rem)<=3}
  if not rm:break
  vs-=rm;rem={ed for ed in rem if not set(ed)&rm}
 assert len(vs)>=8
 cores.append(len(vs))
print('one-edge deletions: core sizes 8/9',cores.count(8),cores.count(9))
q=1521*t*t-754*t+70; c=2197*t**3-2873*t*t+1040*t-90
ranges=[(q,123710777381,123710777383),(c,126421461184,126421461187),(q,372015718343,372015718346),(c,433106350989,433106350992),(c,748164495515,748164495518)]
for f,l,r in ranges: assert f.subs(t,S.Rational(l,10**12))*f.subs(t,S.Rational(r,10**12))<0
print("five disjoint sign-change root brackets exhaust degree five")
for f in [q,c]:
 def reduce(x):
  A,B=S.cancel(x).as_numer_denom();return S.rem(S.rem(A,f,t)*S.invert(S.rem(B,f,t),f,t),f,t)
 coords={k:tuple(reduce(x) for x in p) for k,p in pts.items()}
 print('factor:',f)
 for face in FACES:
  A,B,C=[coords[i] for i in face]
  area=reduce((B[0]-A[0])*(C[1]-A[1])-(B[1]-A[1])*(C[0]-A[0]))
  assert area==a, (face,area)
 print('all 13 face areas exactly 1/13 verified in quotient field')
 # disjoint branch: x+w != y+z algebraically, via invert one coordinate mod f
 di=reduce(coords['x'][0]+coords['w'][0]-coords['y'][0]-coords['z'][0])
 assert S.gcd(di,f)==1
 print('other diagonal unequal: gcd',S.gcd(di,f))
