import sympy as S
from sympy.polys.matrices import DomainMatrix
t,n=S.symbols('t n');a=S.Rational(1,13)
h=1-a-t;u=(a+a*a)/t;v=1-a-u;m=1-a-n;D=h*n-a*a;E=v*m-a*a
x=(a,h);y=(u,v);N=(n,a);z=((n*a+a*a)/D,(a*a+h*a)/D);wB=(m*a+a*a)/E;wA=(a*a+v*a)/E;w=(1-wA-wB,wA);M=((x[0]+w[0])/2,(x[1]+w[1])/2)
nsol=(19773*t*t-9269*t+840)/(13*(1859*t*t-806*t+70));points=dict(A=(0,1),B=(0,0),C=(1,0),x=x,y=y,z=z,w=w,N=N,M=M)
points={k:tuple(S.cancel(S.sympify(a).subs(n,nsol)) for a in p) for k,p in points.items()}
I=['x','y','z','w','N','M'];FACES=['ABx','AyC','Axy','Bzx','BNz','Cyw','CwN','BCN','zNw','xzM','xMy','yMw'];J=[]
for f in FACES:
 row=[0]*12
 for j in range(3):
  q=f[j]
  if q not in I:continue
  k=I.index(q);b=points[f[(j+1)%3]];c=points[f[(j+2)%3]]
  row[k*2]=b[1]-c[1];row[k*2+1]=c[0]-b[0]
 J.append(row)
M=S.Matrix(J);mat=DomainMatrix.from_Matrix(M).convert_to(S.QQ.frac_field(t));res=mat.det();print(S.factor(mat.domain.to_sympy(res)))
R=S.factor(mat.domain.to_sympy(res));num,den=R.as_numer_denom()
for f in [1521*t*t-754*t+70,2197*t**3-2873*t*t+1040*t-90]:
 print('f=',f)
 drem=S.rem(den,f,t)
 inv=S.invert(drem,f,t)
 print('J mod f:',S.factor(S.rem(S.rem(num,f,t)*inv,f,t)))
# Independently compute determinant in number-field quotient by modular Gaussian elimination.
for f in [1521*t*t-754*t+70,2197*t**3-2873*t**2+1040*t-90]:
 def reduce(x):
  N,D=S.cancel(x).as_numer_denom();return S.rem(S.rem(N,f,t)*S.invert(S.rem(D,f,t),f,t),f,t)
 J0=[[reduce(x) for x in row] for row in J];det=S.Integer(1)
 for i in range(12):
  k=next(j for j in range(i,12) if J0[j][i]!=0)
  if k!=i:J0[k],J0[i]=J0[i],J0[k];det=-det
  p=J0[i][i];det=reduce(det*p);inv=S.invert(p,f,t)
  for j in range(i+1,12):
   c=reduce(J0[j][i]*inv)
   for l in range(i+1,12):J0[j][l]=reduce(J0[j][l]-c*J0[i][l])
 print('quotient determinant independently:',S.factor(det))
 assert S.rem(det-reduce(R),f,t)==0
