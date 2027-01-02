"""Exact Gram determinants and maximal-minor gcds for translated cyclic slices.
SymPy 1.14.0. No floating-point equality is used.
"""
from math import gcd,prod
from sympy import zeros,eye,Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
def period_det(m,n):
    # det(m^2 I + 2I-Y-Y^t) for an n-cycle
    a,b=2,m*m+2
    for _ in range(n):a,b=b,(m*m+2)*b-a
    return a-2
def probe(s,t,u,m):
    n=s*t
    X,Y=zeros(n),zeros(n)
    for i in range(s):
        for j in range(t):
            p=i*t+j
            X[((i+1)%s)*t+j,p]=1
            Y[((i+u*(j==t-1))%s)*t+(j+1)%t,p]=1
    assert X*Y==Y*X and X**s==eye(n) and Y**t==X**u
    A=(X-eye(n))*Matrix.hstack(m*eye(n),Y-eye(n))
    # Dropping one row of each X orbit leaves a basis of the row lattice.
    W=A[:(s-1)*t,:]
    assert W.rows==n-t
    if W.rows:
        D=smith_normal_form(W,domain=ZZ)
        idx=abs(prod(D.diagonal()))
        gram=(W*W.T).det(method='domain-ge')
    else:idx=gram=1
    r=gcd(s,u)
    assert idx==m**(r-1)*gcd(m,s//r)>0
    assert gram*period_det(m,t)==s**t*period_det(m,n//r)**r
    return idx,gram
if __name__=='__main__':
    cnt=0
    for m in (2,3,4,6):
        for s in range(1,7):
            for t in range(1,5):
                for u in range(s):
                    probe(s,t,u,m)
                    cnt+=1
    assert [probe(6,3,u,6)[0] for u in (0,1,2,3)]==[6**5,6,18,72]
    print(cnt,'exact quotient and coefficient tests')
