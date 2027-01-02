"""Direct formal-variable expansion for the 20 Johnson certificate regions.
Python 3.10+, standard library. Independent of interpolation in johnson_certificate.py.
"""
from itertools import product
from hashlib import sha256
import json

def require(v):
    if not v:
        raise ArithmeticError("coefficient certificate failed")

def poly(a):
    if isinstance(a,P):
        return a
    return P({(0,0,0):a})

class P(dict):
    def __add__(self,b):
        r=P(self)
        for k,v in poly(b).items():
            r[k]=r.get(k,0)+v
        return P({k:v for k,v in r.items() if v})
    __radd__=__add__
    def __neg__(self):
        return P({k:-v for k,v in self.items()})
    def __sub__(self,b):
        return self+-poly(b)
    def __rsub__(self,b):
        return poly(b)+-self
    def __mul__(self,b):
        r=P()
        for (i,j,k),x in self.items():
            for (a,c,d),y in poly(b).items():
                key=(i+a,j+c,k+d)
                r[key]=r.get(key,0)+x*y
        return P({k:v for k,v in r.items()if v})
    __rmul__=__mul__

def regions():
    u=P({(1,0,0):1})
    v=P({(0,1,0):1})
    w=P({(0,0,1):1})
    x=5+u
    yield 'right',x,x*(x+1)+v,x+x+w,x+v,1
    h=1+v
    yield 'middle',x,x*(x*h+v-1),h*(x+x-1+w),h*x,h
    a=x*(x-1)*v
    yield 'left',x,a,(x+x-2)*v+w*h,x*x*h-a,h
    for x in range(1,5):
        for a0 in ['*']+list(range(max(1,4-x),5)):
            a,b=(u+5,u+5+v)if a0=='*'else(poly(a0),20+u)
            yield str(x)+str(a0),x,a*b,a+b,a*b-x*x,1

def main():
    result={}
    for key,x,A,S,H,t in regions():
        M=A-x*x*t
        den=lambda j:A+(x-j)*S+(x-j)*(x-j)*t
        cost=H*den(1)*den(2)
        shifts=[M-2*S+4*t,M-S+2*x*t,M+(4*x-4)*t]
        factors=[A*(A-S+t),2*A*x*x*t,x*x*(x-1)*(x-1)*t*t]
        options=[(-v*q,(x+2-j)*t*q,v*q)for j,(v,q)in enumerate(zip(shifts,factors))]
        allc=[]
        for a,b,c in product(*options):
            delta=cost-a-b-c
            for (i,j,k),val in delta.items():
                require(i<=6 and j<=3 and k<=2 and val>=0)
            allc.extend(delta.get(idx,0)for idx in product(range(7),range(4),range(3)))
        require(len(allc)==27*84)
        result[key]=dict(min=min(allc),max=max(allc),sum=sum(allc),nonzero=sum(bool(x)for x in allc),
                        sha256=sha256(','.join(map(str,allc)).encode()).hexdigest())
    require(len(result)==20 and [s['sum'] for s in list(result.values())[:3]]==[2450583,13468032,16444080])
    print(json.dumps(result,sort_keys=True))
if __name__=='__main__':
    main()
