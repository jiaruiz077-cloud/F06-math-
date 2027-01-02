import sympy as S
from fractions import Fraction as F
t,n=S.symbols('t n')
a=S.Rational(1,13)
h=1-a-t;u=(a+a*a)/t;v=1-a-u;m=1-a-n
D=h*n-a*a;E=v*m-a*a
x=(a,h);y=(u,v);N=(n,a);z=((n*a+a*a)/D,(a*a+h*a)/D);wB=(m*a+a*a)/E;wA=(a*a+v*a)/E;w=(1-wA-wB,wA)
def d3(a,b,c):return S.factor((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
P=S.factor(S.together(d3(x,w,y)-2*a).as_numer_denom()[0])
Q=S.factor(S.together(d3(z,N,w)-a).as_numer_denom()[0])
coef=S.Poly(P,n).nth(1);con=S.Poly(P,n).nth(0)
assert S.gcd(coef,con)==1
Nsol=-con/coef
R=S.factor(S.together(Q.subs(n,Nsol)).as_numer_denom()[0])
print("P:",P,"\nQ:",Q,"\nN:",S.factor(Nsol),"\nR:",R)
R0=S.Poly((1521*t*t-754*t+70)*(2197*t**3-2873*t*t+1040*t-90),t)
assert S.degree(R,t)==6 and S.rem(R,R0.as_expr())==0
assert S.gcd(R0.as_expr(),S.diff(R0.as_expr(),t))==1
# rational isolating intervals, verified by exact Sturm counts
ranges=[("0.123710777381","0.123710777383"),("0.126421461184","0.126421461187"),("0.372015718343","0.372015718346"),("0.433106350989","0.433106350992"),("0.748164495515","0.748164495518")]
assert R0.count_roots(-S.oo,S.oo)==5
for lo,hi in ranges: assert R0.count_roots(S.Rational(lo),S.Rational(hi))==1
# exact interval rational arithmetic
class I:
 def __init__(self,a,b=None):
  if isinstance(a,I):self.a,self.b=a.a,a.b;return
  self.a=F(a); self.b=F(a if b is None else b);assert self.a<=self.b
 def __add__(self,x):
  x=I(x);return I(self.a+x.a,self.b+x.b)
 __radd__=__add__
 def __neg__(self):return I(-self.b,-self.a)
 def __sub__(self,x):return self+-I(x)
 def __rsub__(self,x):return I(x)+-self
 def __mul__(self,x):
  x=I(x);T=[self.a*x.a,self.a*x.b,self.b*x.a,self.b*x.b];return I(min(T),max(T))
 __rmul__=__mul__
 def inv(self):
  assert self.a*self.b>0
  return I(1/self.b,1/self.a)
 def __truediv__(self,x):return self*I(x).inv()
 def __rtruediv__(self,x):return I(x)*self.inv()
 def encl(self):return (float(self.a),float(self.b))
 def positive(self):return self.a>0
 def sign(self):return 1 if self.a>0 else -1 if self.b<0 else 0
 def minabs(self):return min(abs(self.a),abs(self.b)) if self.sign() else F(0)
def jac(pts):
 FACES=['ABx','AyC','Axy','Bzx','BNz','Cyw','CwN','BCN','zNw','xzM','xMy','yMw']
 vars=['x','y','z','w','N','M'];J=[]
 for face in FACES:
  row=[I(0) for _ in range(12)]
  for j in range(3):
   q=face[j]
   if q not in vars:continue
   k=vars.index(q);b=pts[face[(j+1)%3]];c=pts[face[(j+2)%3]]
   row[k*2]=b[1]-c[1];row[k*2+1]=c[0]-b[0]
  J.append(row)
 det=I(1)
 for i in range(12):
  k=max(range(i,12),key=lambda j:J[j][i].minabs())
  assert J[k][i].sign()!=0
  if k!=i:J[k],J[i]=J[i],J[k];det=-det
  pivot=J[i][i];det=det*pivot
  for j in range(i+1,12):
   coef=J[j][i]/pivot
   for l in range(i+1,12):
    J[j][l]=J[j][l]-coef*J[i][l]
 return det
A=I(F(1,13));results=[]
for lo,hi in ranges:
 T=I(lo,hi);N=(19773*T*T-9269*T+840)/(13*(1859*T*T-806*T+70));h=1-A-T;u=(A+A*A)/T;v=1-A-u;m=1-A-N
 D=h*N-A*A;E=v*m-A*A
 assert D.positive() and E.positive()
 x=(A,h);y=(u,v);z=((N*A+A*A)/D,(A*A+h*A)/D);wB=(m*A+A*A)/E;wA=(A*A+v*A)/E;w=(1-wA-wB,wA);M=((x[0]+w[0])/2,(x[1]+w[1])/2)
 pts=dict(A=(I(0),I(1)),B=(I(0),I(0)),C=(I(1),I(0)),x=x,y=y,z=z,w=w,N=(N,A),M=M)
 for k in ['x','y','z','w','N','M']:
  X,Y=pts[k];assert X.positive() and Y.positive() and (1-X-Y).positive()
 # other diagonal midpoint must not hold; at least x coord interval nonzero or y coordinate
 d=((y[0]+z[0])-(x[0]+w[0]),(y[1]+z[1])-(x[1]+w[1]))
 assert any(v.sign()!=0 for v in d)
 det=jac(pts);assert det.sign()!=0
 results.append(det.sign())
 print(lo,hi,"N",N.encl(),"D",D.encl(),"E",E.encl(),"detJ",det.encl(),"other_diag",d[0].encl(),d[1].encl())
assert sum(results)==-1
print("branch five real regular solutions, signs",results,"reflection doubles degree =>",2*sum(results))
