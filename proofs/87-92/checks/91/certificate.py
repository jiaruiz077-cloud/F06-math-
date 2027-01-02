"""Exact certificates for signed Hamming shells and the sampler estimate.
Python 3.10+, standard library only. No instance of exponential size is generated.
"""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
import json

def ceilroot(x):
    x=F(x)
    a=isqrt(x.numerator//x.denominator)
    return a+(a*a*x.denominator < x.numerator)

def solve(A):
    A=[list(map(F,r)) for r in A]
    k=len(A)
    for i in range(k):
        j=next(j for j in range(i,k) if A[j][i])
        A[i],A[j]=A[j],A[i]
        d=A[i][i]
        A[i]=[x/d for x in A[i]]
        for j in range(k):
            if i!=j:
                b=A[j][i]
                A[j]=[x-b*y for x,y in zip(A[j],A[i])]
    return [r[-1] for r in A]

def char(D,h,j):
    # Sample a j-subset relative to a fixed h-set.
    return F(sum((-1)**l*comb(h,l)*comb(D-h,j-l) for l in range(j+1)),comb(D,j))

def weights(D,dist):
    m=len(dist)
    assert all(h>D//2 and h%2==0 and h<=D for h in dist)
    assert D%2==0 and m<D//2
    w=solve([[char(D,h,j) for h in dist]+[int(j==0)] for j in range(m)])
    assert sum(w)==1 and min(w)<0
    for j in range(m):
        assert sum(a*char(D,h,j) for a,h in zip(w,dist))==int(not j)
    # Independent moment calculation by accumulating collisions of indices
    # in a power of the unnormalized sign sum (all parity submoments agree).
    coeff={0:1}
    for j in range(m):
        assert sum(a*(D-2*h)**j for h,a in zip(dist,w))==coeff.get(0,0)
        nxt={}
        for r,c in coeff.items():
            if r: nxt[r-1]=nxt.get(r-1,0)+r*c
            nxt[r+1]=nxt.get(r+1,0)+(D-r)*c
        coeff=nxt
    return w

def finite(logN,b,offset,claim):
    D=4**b;N=1<<logN;m=len(offset)
    dist=[D//2+x for x in offset]
    w=weights(D,dist)
    # For r=h-D/2: p_h >= 2^-b 2^-ceil(3r^2/(D-2r+2)).
    e=[b+(3*x*x+D-2*x+1)//(D-2*x+2) for x in offset]
    p=[F(1,1<<a) for a in e]
    sigma2=sum(v*v/pp for v,pp in zip(w,p))-1
    B=1+max(abs(v)/pp for v,pp in zip(w,p))
    H=comb(D,m)
    pops=ceilroot(F(2*N*N,H)*sigma2)
    fluc=ceilroot(21**2*N*logN*sigma2)
    bulk=(12*logN+1)*B
    L=F(pops+fluc)+bulk
    U=1+F(D,2*min(offset))
    if logN==120:
        s=137100000
        assert e==[11,11,12,14,17,20]
        assert sigma2<s and B<3990000
        paper_bound=(ceilroot(F(2*N*N*s,H))+ceilroot(21**2*N*logN*s)
                     +(12*logN+1)*3990000)
        assert U==4097 and L<=paper_bound<4*10**24
        assert N>U*(4*10**24)*(1<<26)
    ratio=N/(U*L)
    assert ratio>2**claim
    return {"log2_N":logN,"D":D,"distances":dist,"weights":[str(v) for v in w],
            "shell_probability_lower_bound_exponents":e,
            "sigma_sq_upper":str(sigma2),"B_upper":str(B),
            "population_contribution_upper":pops,"sampling_contribution_upper":fluc,
            "entry_and_diagonal_upper":str(bulk),"L":str(L),"theta_prime_upper":str(U),
            "theta_over_theta_prime_lower":str(ratio),"claimed_power_of_two":claim,
            "integer_margin_after_denominators_cleared":ratio.numerator-(1<<claim)*ratio.denominator}

def small(D,dist):
    # Explicit characters on the even group; each is represented by a
    # subset excluding the last coordinate, eliminating the complement.
    w=weights(D,dist)
    nodes=[x for x in range(1<<D) if x.bit_count()%2==0]
    mat={h:a/F(comb(D,h),len(nodes)) for h,a in zip(dist,w)}
    vals=[mat.get(x.bit_count(),F(0)) for x in nodes]
    eig=[]
    for s in range(1<<(D-1)):
        v=sum(((-1)**((x&s).bit_count()))*z for x,z in zip(nodes,vals))/len(nodes)
        j=min(s.bit_count(),D-s.bit_count())
        assert v==sum(a*char(D,h,j) for h,a in zip(dist,w))
        if j<len(dist): assert v==int(j==0)
        eig.append(v)
    assert sum(v*v for v in eig)*len(nodes)==sum(z*z for z in vals)
    assert sum(eig)==0 and eig[0]==1
    # Diagonal shift using the exact minimum, valid also in a vacuous small example.
    L=-min(eig)
    assert L>0 and min(1+x/L for x in eig)==0
    return {"D":D,"shells":dist,"vertices":len(nodes),"weights":list(map(str,w)),
            "exact_minimum":str(-L),"exact_max_abs_nonconstant":str(max(map(abs,eig[1:]))),
            "psd_shift_value":str(1+1/L)}

def six():
    # Independent 32 vertex sanity check for conventions, not a new example.
    D=6; G=[i for i in range(64) if i.bit_count()%2==0]; w={4:F(15,13),6:F(-2,13)}
    ev=[sum(a*char(D,h,j) for h,a in w.items()) for j in range(4)]
    assert ev[0]==1 and min(ev)==-F(3,13)
    assert len(G)==32 and all(1+v/F(3,13)>=0 for v in ev)
    # G has strict value >=16/3, ordinary value <=4.
    return {"weights":list(map(str,w.values())),"spectrum":list(map(str,ev)),
            "primal_value":"16/3","comparison_upper":4}

if __name__=="__main__":
    out={"finite":[finite(112,9,[64,230,396,564,730,896],23),
                   finite(120,10,[128,460,794,1126,1460,1792],26),
                   finite(160,13,[1024,3686,6348,9012,11674,14336],41)],
         "direct":[small(8,[6,8]),small(10,[6,8,10])],
         "convention_check":six()}
    for z in out["finite"]:
        print(z["log2_N"],z["D"],z["shell_probability_lower_bound_exponents"],
              z["theta_prime_upper"],z["claimed_power_of_two"])
    print(out["finite"][1])
    print(out["direct"])
    Path(__file__).with_name("certificate.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
