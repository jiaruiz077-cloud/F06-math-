"""Finite cyclotomic packet checks for the character products.
Python 3.10+ only. No simulation of von Neumann ranks.
"""
from math import prod,factorial
def packets(p,n):
    # List multiplicities in increasing order of conductor, starting at p.
    deg=p-1
    sizes=[]
    while deg<=n:
        sizes.append(deg)
        deg*=p
    def rec(j,left,t):
        if j==len(sizes):
            yield (t,left)
            return
        for m in range(left//sizes[j]+1):
            yield from rec(j+1,left-m*sizes[j],t+[m])
    yield from rec(0,n,[])
def test(p,n,x,b):return prod(x-n+p*j for j in range(1,b+1))
if __name__=='__main__':
    count=0
    for n in range(2,21):
        for p in (2,3,5,7,11,13,17,19,23):
            b=n//(p-1)
            for t,left in packets(p,n):
                x=left-(t[0] if t else 0)
                assert (n-x)%p==0 and 0<=(n-x)//p<=b
                assert test(p,n,x,b)==(p**b*factorial(b) if left==n else 0)
                if p==2:
                    a=2**(n-1)*factorial(n-1)
                    assert test(2,n,x,n-1)==(a if x==n else (-1)**(n-1)*a if x==-n else 0)
                    assert (x==-n)==(t[0]==n)
                count+=1
    print('packet lists',count,'all trace tests matched')
