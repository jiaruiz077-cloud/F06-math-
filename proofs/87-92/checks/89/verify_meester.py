"""Exact finite counterexample. Python >=3.9, standard library, no input required."""
from fractions import Fraction as Q
from math import comb,prod
from itertools import product

if not __debug__: raise RuntimeError("Run without -O.")
n=7
c=1-Q(1,12500000)
b=c/6
a=7*b
d=a-1
p=c/30
mu=1-p
t=n-a
U=Q("0.057472745")
W=1-Q(49,50)**7-7*Q(1,50)*Q(9,10)**6+Q(2,25)**7

assert 0<d<b<c<1 and 0<t<n*mu and n*p<a
witness={Q(0):Q(9,10),b:Q(2,25),c:Q(1,50)}
assert sum(witness.values())==1 and sum(z*q for z,q in witness.items())==p
assert sum((prod(witness[k] for k in z) for z in product(witness,repeat=n) if sum(z)>=a),Q(0))==W>U

def tail(k,x):
    return sum(comb(n,i)*x**i*(1-x)**(n-i) for i in range(k,n+1))

def law(s,u):
    v=(p-u)/s
    assert min(u,v,1-u-v)>=0
    return (1-u-v,v,u)

def mixed(s,lo,hi,k):
    # Distribution of the counts (number of ones, number of middle atoms).
    T={(0,0):Q(1)}
    for i in range(n):
        R={}
        for (h,j),z in T.items():
            for (dh,dj),prob in zip(((0,0),(0,1),(1,0)),law(s,hi if i<k else lo)):
                r=(h+dh,j+dj)
                R[r]=R.get(r,0)+z*prob
        T=R
    assert sum(T.values())==1
    return sum((z for (h,j),z in T.items() if h+s*j>=a),Q(0))

def verify():
    print('a',a,'t',t,'mean',mu,'p',p,'c',c,'b',b)
    print('witness',W,'ceiling',U,'gap',W-U)
    assert W==Q("0.0574727477248")
    binary=[tail(1,(p-d/6)/(1-d/6))]+[tail(k,k*p/a) for k in range(2,8)]
    print('binary maximum bound',max(binary),float(max(binary)))
    assert max(binary)<U
    levels=[(f"d/{j}",d/j) for j in range(1,7)]+[(f"a/{j}",a/j) for j in range(2,8)]
    for label,s in levels:
        lo=max(0,(p-s)/(1-s))
        grid=[lo,Q('0.02'),Q('0.020004'),p]
        assert grid==sorted(grid)
        V=[mixed(s,l,r,k) for l,r in zip(grid,grid[1:]) for k in range(8)]
        assert len(V)==24 and max(V)<U
        print(label,len(V),'floor(10^10 B)=',max(V)*10**10//1,'strictly below ceiling')
    print('All 288 ternary and seven binary bounds passed. Decimals for display only.')

if __name__=='__main__':verify()
