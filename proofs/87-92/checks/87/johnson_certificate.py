"""Reproduce the finite polynomial and small-case certificates using integers only.
The grid is unisolvent by the coordinate degrees, not a sample of the domain.
No input data, no external packages. Python 3.10+.
"""
from itertools import product
from math import comb, factorial, prod
from hashlib import sha256
from pathlib import Path
import json

def inverse(m):
    # m! times inverse of the evaluation matrix on 0,...,m
    rows = [[0]*(m+1) for _ in range(m+1)]
    for i in range(m+1):
        a = [(-1)**(m-i)*comb(m,i)]
        for j in range(m+1):
            if j != i:
                a = [-j*a[0]] + [a[k-1]-j*a[k] for k in range(1,len(a))] + [a[-1]]
        for k,c in enumerate(a):
            rows[k][i]=c
    return rows

def expand(f,deg):
    keys=list(product(*(range(d+1) for d in deg)))
    table={ix:f(*ix) for ix in keys}
    for k,d in enumerate(deg):
        m=inverse(d)
        nxt={}
        for ix in keys:
            v=sum(m[ix[k]][i]*table[ix[:k]+(i,)+ix[k+1:]] for i in range(d+1))
            assert v%factorial(d)==0
            nxt[ix]=v//factorial(d)
        table=nxt
    # These two evaluations aid debugging. The proof uses the degree bounds.
    for t in ((9,7,11),(-3,-2,4)):
        assert sum(c*prod(x**i for i,x in zip(key,t)) for key,c in table.items())==f(*t)
    return [table[ix] for ix in keys]

def scaled(row,u,v,w):
    x=5+u
    if row=="right":
        return x,x*x+x+v,2*x+w,x+v,1
    if row=="middle":
        t=1+v
        return x,x*x*t+x*(v-1),(2*x-1+w)*t,x*t,t
    if row=="left":
        t=1+v
        a=x*(x-1)*v
        return x,a,2*v*(x-1)+w*t,x*x*t-a,t
    x=int(row[0])
    if row[1]=="*":
        a=5+u
        b=a+v
    else:
        a=int(row[1])
        b=20+u
    return x,a*b,a+b,a*b-x*x,1

def value(row,signs,u,v,w):
    x,A,S,H,t=scaled(row,u,v,w)
    M=A-x*x*t
    D1=A+(x-1)*(S+(x-1)*t)
    D2=A+(x-2)*(S+(x-2)*t)
    W=[A*(A-S+t),2*A*x*x*t,x*x*(x-1)**2*t*t]
    shifts=[M-2*S+4*t,M-S+2*x*t,M+(4*x-4)*t]
    return H*D1*D2-sum(z*(s*m if s else (x+2-i)*t)
                            for i,(z,s,m) in enumerate(zip(W,signs,shifts)))

def poly():
    rows=["right","middle","left"]
    for x in range(1,5):
        rows.append(str(x)+"*")
        for a in range(max(1,4-x),5):
            rows.append(str(x)+str(a))
    stats={}
    for row in rows:
        allc=[]
        for signs in product((-1,0,1),repeat=3):
            c=expand(lambda u,v,w:value(row,signs,u,v,w),(6,3,2))
            assert min(c)>=0,(row,signs,min(c))
            allc.extend(c)
        stats[row]={"min":min(allc),"max":max(allc),
                    "sum":sum(allc),"nonzero":sum(v!=0 for v in allc),
                    "sha256":sha256(",".join(map(str,allc)).encode()).hexdigest()}
    return stats

def eberlein(d,e,x,i):
    return sum((-1)**r*comb(i,r)*comb(d-i,x-r)*comb(e-i,x-r)
                    for r in range(min(x,i)+1))

def finite():
    count=0; bad=[]; signed=[]
    for d in range(2,9):
        for e in range(d,24):
            for x in range(1,d+1):
                val=[eberlein(d,e,x,i) for i in range(d+1)]
                bound=max(abs(v) for v in val[1:3])
                assert max(map(abs,val[1:]))==bound
                assert (d*e)*val[1]==(d*e-(d+e)*x)*val[0]
                if 4*abs(d*e-(d+e)*x)>=d+e and abs(val[1])<bound:
                    bad.append([d,e,x,val])
                count+=1
                signed.append(val)
    assert bad==[[3,9,2,[108,12,-13,3]]]
    return {"checked":count,"quarter_exceptions":bad,
            "sha256":sha256(str(signed).encode()).hexdigest()}

if __name__=="__main__":
    result={"polys":poly(),"small":finite()}
    result["counts"]={"ranges":len(result["polys"]),"polynomials":27*len(result["polys"]),
                      "integer_coefficients":84*27*len(result["polys"])}
    print(result["counts"],result["small"])
    print("Coefficient totals", [z["sum"] for z in result["polys"].values()])
    Path(__file__).with_name("johnson_certificate.json").write_text(
        json.dumps(result,indent=2)+"\n",encoding="utf8")
