"""Second exact check. SymPy 1.14.0. Work in X, not reflected Y.
Direct trinomial expansion and Sturm chains, independent of verify_meester.py.
"""
from math import comb
from sympy import Rational as R, Poly, symbols, QQ

if not __debug__: raise RuntimeError("Run without -O.")
m=R(362500001,375000000)
t=R(437500007,75000000)
cut=R(57472745,10**9)
x=symbols('x')

def probability(law):
    ((a,u),(b,v),(c,w))=law
    assert (u+v+w-1).expand()==0 and (a*u+b*v+c*w-m).expand()==0
    return sum(comb(7,i)*comb(7-i,j)*u**i*v**j*w**(7-i-j)
               for i in range(8) for j in range(8-i)
               if i*a+j*b+(7-i-j)*c<=t)

z=probability(((R(1,12500000),R(1,50)),(R(62500001,75000000),R(2,25)),(R(1),R(9,10))))
assert z==R(280628651,4882812500)>cut
print("X witness",z,"gap",z-cut)
# All ternary discontinuities of the score with mass at 0, middle, 1.
levels={ (t-j)/i for i in range(1,8) for j in range(8-i) if 0<(t-j)/i<1 }
assert len(levels)==12
def variations(seq,a):
    vals=[s.eval(a) for s in seq if s.eval(a)!=0]
    return sum(int(bool(u*v<0)) for u,v in zip(vals,vals[1:]))
for b in sorted(levels):
    law=((R(0),1-m-(1-b)*x),(b,x),(R(1),m-b*x))
    f=Poly(cut-probability(law),x,domain=QQ)
    end=min(m/b,(1-m)/(1-b))
    assert f.eval(0)>0 and f.eval(end)>0
    seq=f.sturm()
    v0,v1=variations(seq,0),variations(seq,end)
    assert v0==v1
    print(b,"deg",f.degree(),"Sturm",v0,v1)
# Optimize the chance of a low X for each minimum low count.
bounds=[]
for k in range(1,8):
    lo=max(R(0),(t-(7-k))/k) if k==7 else min(R(1),max(R(0),(t-(7-k))/k))
    hi=R(1) if k==7 else (t-k*lo)/(7-k)
    assert k*lo+(7-k)*hi==t and 0<=lo<m<hi<=1
    q=(hi-m)/(hi-lo)
    bounds.append(sum(comb(7,j)*q**j*(1-q)**(7-j) for j in range(k,8)))
assert max(bounds)<cut
print("All checks passed. Binary bound",max(bounds))
