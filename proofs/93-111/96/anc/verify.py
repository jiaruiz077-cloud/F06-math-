"""Proof arithmetic, pivot reconstruction, finite surprise and protocol replay."""
import json
from pathlib import Path
from fractions import Fraction as Fr
from itertools import product
from random import Random
from example import (MODULUS, verified_field, partition, target, adaptive, mul,
                     coefficients, monomial_oracle)

def independence_check():
    # A small non-asymptotic instance. All possible parity pivot choices.
    n=8
    a=2
    d=2*a
    groups=partition(n,d)
    mask=(1<<a)-1
    def h(y,s):
        at=s&mask
        p=verified_field(a)
        v=0
        for j in range(n-1,-1,-1):
            v=mul(v,at,p)^((y>>j)&1)
        return (v&(s>>a)).bit_count()&1
    # Local reports with intersections and repeated reads.
    windows=[(0,1),(1,3,7),(5,6),(1,7),(3,)]
    bsum=0
    nb=0
    for pos in product(*[range(i,j) for i,j in groups]):
        seen=set()
        bsum += sum(1<<len(set(ids)&set(pos)) for ids in windows)
        for x in range(1<<n):
            s=sum((((x>>i)&((1<<(j-i))-1)).bit_count()%2)<<k
                  for k,(i,j) in enumerate(groups))
            lift=sum(((s>>k)&1)<<v for k,v in enumerate(pos))
            y=x^lift
            assert all(((y>>i)&((1<<(j-i))-1)).bit_count()%2==0 for i,j in groups)
            assert h(x,s)==(h(y,s)^h(lift,s))
            seen.add((y,s))
        assert len(seen)==(1<<n)
        nb+=1
    upper=Fr()
    for ids in windows:
        val=Fr(1)
        for lo,hi in groups:
            val*= 1+Fr(sum(lo<=j<hi for j in ids),hi-lo)
        upper+=val
    assert upper==Fr(bsum,nb)
    return dict(pivot_choices=nb,bijections_checked=nb*(1<<n),mean_cost=str(upper))

def exhaustive():
    n=8
    a=3
    hist=[0,0]
    checks=0
    for x in range(1<<n):
        for pad in [0,1]:
            ref=target(x,pad,n,a)
            hist[ref]+=1
            for L in (1,2,3,8):
                got,_,_=adaptive(x,pad,n,a,L)
                assert got==ref
                checks+=1
    assert hist==[256,256]
    return dict(n_physical=n+1,balance=hist,protocols_checked=checks)

def finite_bound():
    a=64
    n=1<<20
    L=1<<13
    m=380000
    d=2*a
    assert n==d*L
    cost=m*Fr(d+1,d)**d
    b=cost.numerator//cost.denominator
    assert Fr(b,1) <= cost < b+1
    # Squared correlation against truth table advice, not a measured rate.
    sq_corr=Fr(n-1,1<<a)+Fr(1,1<<(n-d-b))
    assert sq_corr < Fr(1,1<<44)
    max_feedback=0
    while (1<<max_feedback)*sq_corr < Fr(1,9):
        max_feedback+=1
    assert max_feedback==41
    return dict(N=n+1,locality=L,reports=m,seed_parities=d,
                table_bits_at_most=b,dimension=n-d,entropy_margin=n-d-b,
                squared_correlation_strictly_below='2^-44',
                accuracy_upper=0.5+2**-23,feedback_bits_for_two_thirds_at_least=max_feedback)

def big():
    n=1<<20
    a=64
    L=1<<13
    rng=Random(131231)
    cases=[]
    # Include zero and a parity-preserving perturbation as well as unrelated samples.
    base=rng.getrandbits(n)
    for x,pad in [(0,0),(base,0),(base^3,1),(rng.getrandbits(n),1)]:
        given=target(x,pad,n,a)
        got,j,k=adaptive(x,pad,n,a,L)
        assert (got,j,k)==(given,128,129)
        cases.append([given,got,j,k])
    return cases

def transposes():
    rng=Random(7217)
    checks=0
    for a in MODULUS:
        pp=verified_field(a)
        n=281
        for rep in range(7):
            x=rng.getrandbits(n)
            alpha=rng.getrandbits(a)
            beta=rng.getrandbits(a)
            via_Horner=monomial_oracle(x,alpha,n,a)
            at=1
            via_powers=0
            for i,coeff in enumerate(coefficients(alpha,beta,n,a)):
                assert ((at&beta).bit_count()&1)==coeff
                if x>>i&1:via_powers^=at
                at=mul(at,alpha,pp)
                checks+=1
            assert via_Horner==via_powers
    return checks

def main():
    return dict(moduli={a:hex(verified_field(a)) for a in MODULUS},
                finite=finite_bound(),pivots=independence_check(),small=exhaustive(),
                coefficient_checks=transposes(),large=big())

if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
