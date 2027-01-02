import sys,itertools,random,collections
import sympy as S
from r63_enum import dc,canon,link_cycle,edges
from fractions import Fraction
t=S.Symbol('t');x,y=S.symbols('X Y')
H=tuple(tuple(map(int,f)) for f in '012 013 025 035 124 136 146 247 257 358 368 469 479 578 689 789'.split())
I=tuple(tuple(map(int,f)) for f in '012 013 025 035 124 136 146 247 257 358 368 469 479 579 589 689'.split())
def key(f):return tuple(sorted(f))
def oriented(F,outer):
 E=collections.defaultdict(list)
 for a,b,c in F:
  E[key((a,b))].append(c);E[key((a,c))].append(b);E[key((b,c))].append(a)
 seed=(outer[0],outer[2],outer[1]);seen={key(seed)};q=[seed]
 for a,b,c in q:
  for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:
   l,m=E[key((i,j))];d=m if l==k else l;g=(j,i,d)
   if key(g) not in seen:seen.add(key(g));q.append(g)
 return q[1:]
def det(a,b,c):return S.cancel((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
def remove(F,W,v,choice):
 a,b,c,d=link_cycle(F,v);sq=[a,b,c,d];sq=sq[choice:]+sq[:choice];a,b,c,d=sq
 new={f for f in F if v not in f};wb={f:w for f,w in W.items() if v not in f}
 f1=key((a,b,c)); f2=key((a,c,d))
 A=W[key((v,a,b))]; B=W[key((v,b,c))]; C=W[key((v,c,d))]; D=W[key((v,d,a))]
 assert A*C==B*D
 new|={f1,f2};wb[f1]=A+B;wb[f2]=C+D
 prop=S.Rational(A,A+B)
 return tuple(sorted(new)),wb,(v,a,c,prop)
def attempt(F,W,outer,total):
 ff=oriented(F,outer);V=set(itertools.chain.from_iterable(F))
 pts0={outer[0]:(S.Integer(0),S.Integer(0)),outer[1]:(S.Integer(total),S.Integer(0)),outer[2]:(S.Integer(0),S.Integer(1))}
 unknown=V-set(outer)
 def forms(pts,v):
  ans=[]
  for f in ff:
   if v not in f or any(z not in pts and z!=v for z in f):continue
   p=[(x,y) if z==v else pts[z] for z in f]
   D=det(*p)-W[key(f)]
   ans.append([S.cancel(S.diff(D,x)),S.cancel(S.diff(D,y)),S.cancel(D.subs({x:0,y:0}))])
  return ans
 def rec(pts,unknown,used):
  if not unknown:return pts
  opts=[]
  for v in sorted(unknown):
   fs=forms(pts,v)
   if len(fs)>=2:
    for a,b in itertools.combinations(fs,2):
     D=S.cancel(a[0]*b[1]-a[1]*b[0])
     if D!=0:
      coords=(S.cancel((-a[2]*b[1]+a[1]*b[2])/D),S.cancel((-a[0]*b[2]+a[2]*b[0])/D))
      opts.append((0,v,coords,used));break
   if fs and not used:
    a=fs[0]
    if a[1]!=0:opts.append((1,v,(t,S.cancel((-a[2]-a[0]*t)/a[1])),True))
    elif a[0]!=0:opts.append((1,v,(S.cancel((-a[2]-a[1]*t)/a[0]),t),True))
  for _,v,co,us in sorted(opts,key=lambda z:z[:2]):
   z=rec({**pts,v:co},unknown-{v},us)
   if z is not None:return z
  return None
 pts=rec(pts0,unknown,False)
 if pts is None:return None
 eq=[S.cancel(det(*(pts[z] for z in f))-W[key(f)]).as_numer_denom()[0] for f in ff]
 g=S.Integer(0)
 for q in eq:g=S.gcd(g,q)
 g=S.Poly(g,t)
 if g.is_zero:return None
 # Remove forbidden denominators and repeated factors; validate all candidate roots in complex solution fiber
 g=g.sqf_part();den=S.prod([p.as_numer_denom()[1] for co in pts.values() for p in co]); g=g.exquo(S.gcd(g,S.Poly(den,t)))
 return { 'pts':pts,'g':g, 'complexd':dc(canon(F)),'round':total }
if __name__=='__main__':
 for F,outer in [(H,(1,2,4)),(H,(0,1,2))]:
  print('OUTER',outer,flush=True)
  vs=[v for v in range(10) if v not in outer and len(link_cycle(F,v))==4]
  for choices in itertools.product((0,1),repeat=len(vs)):
   G=F;W={f:S.Integer(1) for f in F if f!=outer};lifts=[]
   for v,c in zip(vs,choices):G,W,li=remove(G,W,v,c);lifts.append(li)
   res=attempt(G,W,outer,15)
   print('choices',choices,'lifts',lifts,'deg',None if res is None else (res['g'].degree(),res['complexd'],S.factor(res['g'].as_expr())),flush=True)
