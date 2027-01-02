import sympy as S,itertools,collections
from r64_h_solver import *
def certify(F,outer,weights):
 vs=[v for v in range(10) if v not in outer and len(link_cycle(F,v))==4]
 faceorder=oriented(F,outer)[:-1]; intvars=sorted(set(range(10))-set(outer));total=sum(weights.values());outs=[];sect=[];sgn_total=0;totalc=0;totalr=0
 for choices in itertools.product((0,1),repeat=len(vs)):
  G=F;W=weights.copy();lifts=[]
  for v,c in zip(vs,choices):G,W,li=remove(G,W,v,c);lifts.append(li)
  res=attempt(G,W,outer,total)
  if res is None:
   print('NO p order',choices,flush=True); return
  pts=res['pts'];g=res['g']
  assert g.degree()==res['complexd']
  for v,a,b,prop in reversed(lifts):pts[v]=tuple(S.cancel((1-prop)*p+prop*q) for p,q in zip(pts[a],pts[b]))
  for fac,m in S.factor_list(g.as_expr(),t)[1]:
   assert m==1
   f=S.Poly(fac,t,domain=S.QQ).monic()
   def red(expr):
    a,b=S.cancel(expr).as_numer_denom();return S.rem(S.rem(a,f.as_expr(),t)*S.invert(S.rem(b,f.as_expr(),t),f.as_expr(),t),f.as_expr(),t)
   P={v:tuple(red(z) for z in p) for v,p in pts.items()}
   for q in oriented(F,outer):assert red(det(*(P[v] for v in q))-weights[key(q)])==0
   for v,a,b,prop in lifts:
    nbs=link_cycle(F,v);others=[u for u in nbs if u not in (a,b)]
    # equal area targets midpoint alternate
    assert any(red(P[v][i]-(P[others[0]][i]+P[others[1]][i])/2)!=0 for i in range(2))
   J=[]
   for face in faceorder:
    row=[S.Integer(0)]*14
    for j in range(3):
     v=face[j]
     if v not in intvars:continue
     k=intvars.index(v);b=P[face[(j+1)%3]];c=P[face[(j+2)%3]]
     row[2*k]=red(b[1]-c[1]);row[2*k+1]=red(c[0]-b[0])
    J.append(row)
   val=S.Integer(1)
   for i in range(14):
    k=next(j for j in range(i,14) if J[j][i]!=0)
    if k!=i:J[k],J[i]=J[i],J[k];val=-val
    p=J[i][i];val=red(val*p);inv=S.invert(p,f.as_expr(),t)
    for j in range(i+1,14):
     co=red(J[j][i]*inv)
     for l in range(i+1,14):J[j][l]=red(J[j][l]-co*J[i][l])
   assert val!=0
   vpoly=S.Poly(val,t,domain=S.QQ)
   assert S.gcd(vpoly,f).degree()==0
   roots=[];real=0
   intervals=f.intervals(eps=S.Rational(1,10**8))
   for (l,r),multip in intervals:
    assert multip==1
    if l==r:ss=S.sign(val.subs(t,l))
    else:
     # refine if sign polynomial crosses interval
     while vpoly.count_roots(l,r):
      l,r=f.refine_root(l,r,eps=(r-l)/10)
     ss=S.sign(val.subs(t,(l+r)/2))
    assert ss in (-1,1)
    def root_sign(poly,l,r):
     v=S.Poly(poly,t,domain=S.QQ)
     if v.is_zero:return 0
     if l==r:return int(S.sign(poly.subs(t,l)))
     assert S.gcd(v,f).degree()==0
     while v.count_roots(l,r): l,r=f.refine_root(l,r,eps=(r-l)/10)
     return int(S.sign(poly.subs(t,(l+r)/2)))
    diags=[]
    for v in vs:
     a,b,c,d=link_cycle(F,v)
     d1=red(det(P[v],P[a],P[c]));d2=red(det(P[v],P[b],P[d]))
     assert red(d1*d2)==0
     s1=root_sign(d1,l,r);s2=root_sign(d2,l,r)
     assert (s1==0)!=(s2==0)
     diags.append((s1,s2))
    sect.append((int(ss),diags))
    roots.append((str(l),str(r),int(ss),diags));real+=int(ss);totalr+=1
   totalc+=f.degree();sgn_total+=real
   print('branch',choices,'factor',fac,'J=',S.factor(val),'roots',roots,'sum',real,flush=True)
   outs.append((choices,str(fac),str(val),roots))
 print('TOTAL complex',totalc,'real',totalr,'degree',sgn_total,flush=True);assert totalc==dc(canon(F))
 for chamber in itertools.product((-1,1),repeat=len(vs)):
  groups=collections.Counter()
  for js,di in sect:
   sector=tuple(d1 if d1 else sig*d2 for sig,(d1,d2) in zip(chamber,di))
   groups[sector]+=js
  print('SECTOR CHAMBER',chamber,sorted(groups.items()),flush=True)
 return outs
if __name__=='__main__':
 o=(1,2,4);out=certify(H,o,{f:S.Integer(1) for f in H if f!=o})
