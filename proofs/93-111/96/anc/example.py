"""Exact finite witnesses for the one-round versus feedback separation.

Given an integer x in [0,2**n), the N=n+1 input bits are the coefficients
(low degree first) and an extra bit pad. A question returns one parity.
No learning or real-world data are used in this demonstration.
"""
from math import ceil
from functools import lru_cache

MODULUS = {2: 0b111, 3: 0b1011, 4: 0x13, 8: 0x11b,
           16: 0x1100b, 32: (1<<32) | 0x8d, 64: (1<<64) | 0x1b}

def modpoly(x,p):
    while x.bit_length()>=p.bit_length():
        x ^= p << (x.bit_length()-p.bit_length())
    return x

def mul(x,y,p):
    val=0
    while y:
        if y&1:
            val ^= x
        y >>= 1
        x <<= 1
    return modpoly(val,p)

def gcdpoly(a,b):
    while b:
        a,b=b,modpoly(a,b)
    return a

@lru_cache(maxsize=None)
def verified_field(degree):
    """Exclude every possible factor of degree at most floor(degree/2)."""
    p=MODULUS[degree]
    if p.bit_length()!=degree+1:
        raise ArithmeticError('field degree')
    h=2
    for j in range(1,degree+1):
        h=mul(h,h,p)
        if j<=degree//2 and gcdpoly(p,h^2)!=1:
            raise ArithmeticError(('reducible',degree,j))
    if h!=2:
        raise ArithmeticError(('wrong extension',degree))
    return p

def partition(n,d):
    assert n>=d
    return [(j*n//d,(j+1)*n//d) for j in range(d)]

def monomial_oracle(x,alpha,n,a):
    """First method, evaluation from the input bits via Horner.

    Multiply by alpha**8 at each step, using a table of byte contributions
    and linear maps of the accumulator's bytes to keep large examples fast.
    """
    p=verified_field(a)
    y=0
    powers=[1]
    for i in range(8):
        powers.append(mul(powers[-1],alpha,p))
    table=[]
    for j in range(ceil(a/8)):
        table.append([mul(s<<(8*j),powers[8],p) for s in range(256)])
    contributions=[]
    for u in range(256):
        r=0
        for i in range(8):
            if u>>i&1:r^=powers[i]
        contributions.append(r)
    for u in x.to_bytes(ceil(n/8),'big'):
        cur=contributions[u]
        for row in table:
            cur ^= row[y&255]
            y >>=8
        y=cur
    return y

def target(x,pad,n,a):
    if not (0<=x<1<<n and pad in (0,1)):raise ValueError('input')
    seed=sum((((x>>i)&((1<<(j-i))-1)).bit_count()%2)<<s
             for s,(i,j) in enumerate(partition(n,2*a)))
    alpha,beta=seed&((1<<a)-1),seed>>a
    value=monomial_oracle(x,alpha,n,a)
    return pad^((value&beta).bit_count()%2)

def coefficients(alpha,beta,n,a):
    """Second method, transpose of multiplication acting on linear forms."""
    p=verified_field(a)
    cols=[mul(1<<i,alpha,p) for i in range(a)]
    # For a row vector y, an output coefficient is parity(y & cols[i]).
    # A byte table implements the transposed linear map without Horner.
    tab=[]
    for j in range(ceil(a/8)):
        basis=[sum(((v>>(8*j+b))&1)<<i for i,v in enumerate(cols)) for b in range(8)]
        row=[0]*256
        for b in range(8):
            for i in range(1<<b):
                row[i+(1<<b)]=row[i]^basis[b]
        tab.append(row)
    y=beta
    for _ in range(n):
        yield y&1
        t=0
        for row in tab:
            t ^= row[y&255]
            y>>=8
        y=t

def first_round(x,n,a,L):
    """Fixed supports. Every response is a single bit."""
    reports=[]
    for j,(lo,hi) in enumerate(partition(n,2*a)):
        for start in range(lo,hi,L):
            stop=min(start+L,hi)
            part=(x>>start)&((1<<(stop-start))-1)
            reports.append((j,start,stop,part.bit_count()&1))
    return reports

def combine_first(reports):
    summary=0
    for j,lo,hi,b in reports:
        summary ^= b<<j
    return summary

def second_round(x,pad,n,a,L,summary):
    """Supports are fixed again. Only the parity coefficients change."""
    alpha,beta=summary&((1<<a)-1),summary>>a
    bits=coefficients(alpha,beta,n,a)
    reports=[]
    for start in range(0,n+1,L):
        stop=min(n+1,start+L)
        mask=bytearray(ceil((stop-start)/8))
        for j in range(start,stop):
            c=next(bits) if j<n else 1
            mask[(j-start)//8] |= c<<((j-start)&7)
        part=((x|(pad<<n))>>start)&((1<<(stop-start))-1)
        result=(part&int.from_bytes(mask,'little')).bit_count()&1
        reports.append((start,stop,result))
    return reports

def adaptive(x,pad,n,a,L):
    r=first_round(x,n,a,L)
    summary=combine_first(r)
    u=second_round(x,pad,n,a,L,summary)
    assert max(t[-2]-t[-3] for t in r+u)<=L
    return sum(t[-1] for t in u)&1, len(r),len(u)
