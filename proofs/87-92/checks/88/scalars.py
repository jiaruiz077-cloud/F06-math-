"""Rational checks for the proof at t<=1. This checks finitely many constants.
Standard library only. The analytic part handles all larger sample sizes.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json

def require(b):
    if not b:
        raise ArithmeticError("failed rational comparison")

def exphi(x,n=30):
    require(0<=x<n+2)
    return sum(x**j/F(factorial(j)) for j in range(n+1))+(x**(n+1)/factorial(n+1))/(1-x/(n+2))

def check():
    worst={}
    def test(n,key,x):
        require(isinstance(x,F))
        require(x>0)
        if key not in worst or x<worst[key][0]:
            worst[key]=(x,n)
    for n0 in range(3,100):
        n=F(n0)
        beta=1-1/n
        C=beta**-n0
        K=C-1
        L=1+K/n
        E=C-L
        ss=K/L
        d=(1-F(1,2)/(n-1))**(1-n0)
        test(n0,"constants",min(ss-1,F(7,4)-ss,2-L,2-E,E-2*(d-1),C/L-d,E-1))
        test(n0,"trial",2-ss+(2-4*ss)/n+ss*(1+ss)**2/n**2)
        z=K/n
        test(n0,"tail_derivative",n*(n-1)*z*z-2)
        T=(1-z)**n0
        O=n*z*(1-z)**(n0-1)
        Q=2*n*(n-1)*z*z*(1-z)**(n0-2)
        test(n0,"tail",1-(T+2*O+Q+(T+O)/(ss-1))/(1+n*z))
        t=n/(2*(n-1))
        bt=1-t/n
        def M(s):
            b=1-s/n
            return C*b**n0-L*(1-s)-min(F(1),d*b**(n0-1))
        test(n0,"derivatives",min(C*bt**(n0-1)-L,L+beta/bt-C*bt**(n0-1)))
        if n0==3:
            test(n0,"case3",min(M(t)+F(1,30),M(F(1,2)),M(F(9,10))))
        else:
            test(n0,"first_linear",M(t))
        J=E/n+max(0,d-E)/t
        if n0==3:
            Rhi=F(2,3);Dlo=F(23,54)
        elif n0==4:
            Rhi=F(25,32);Dlo=F(5,24)
        else:
            Rhi=F(11,8);Dlo=F(5,24)
        test(n0,"second_quadratic",beta**2*C*Dlo/Rhi-J**2)
    require(sum(F(1,factorial(j))for j in range(9))>F(2718,1000))
    require(exphi(1+F(1,198))<F(2734,1000))
    require(exphi(F(99,197))<F(1655,1000))
    R=F(1718,1000)
    require(exphi(F(0))==1)
    require(sum((R*F(98,100))**j/factorial(j) for j in range(12))>1/F(186,1000))
    require(R/(1+R/100)>F(1688,1000))
    require(F(186,1000)*(1+2*R+2*R**2+(1+R)/F(688,1000))/(1+R)<1)
    return {k:dict(smallest_margin=float(v[0]),at=v[1])for k,v in worst.items()}

if __name__=='__main__':
    raw=json.dumps(check(),sort_keys=True,indent=2,allow_nan=False)
    Path(__file__).with_suffix('.json').write_text(raw+'\n',encoding='utf8')
    print(raw)
