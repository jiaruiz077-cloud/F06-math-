"""Finite lower bound by paying only part of the target charge at a removal.

All comparisons use integers. The auxiliary test is for analysis, not sampling.
Run next to finite_certificate.py.
"""
from pathlib import Path
from hashlib import sha256
from math import isqrt
import json
import finite_certificate as fc

if not __debug__:
    raise RuntimeError("Enable asserts")
EXPECTED="6B0168F6753936DB7149292425F01A82E1EB0639A5B03534915B91D5661869CD"
assert sha256(Path(fc.__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest().upper()==EXPECTED
N,H,D,EPS,CAP=fc.N,fc.H,fc.DEN,fc.EPS,fc.CAP
ceil=fc.ceildiv
Q=H*H
T0=500492
M=131<<231
BETA=313295
SLACK=400
BMIN=BETA-SLACK
fc.T0=T0
fc.BETA=BMIN
START,END=1015,1075
W=4
CREDIT=1200
CUT=2200
GOAL=1195
assert CREDIT%W==0 and CUT%W==0
assert CAP%10==0
assert T0+CREDIT< N
assert fc.N==1_000_000 and fc.DEN==1_000_000 and fc.EPS==382925
assert (T0+CREDIT)*END <= (N//2)*END+2*N
assert END<=4*269
assert 2*827*900<=3*(T0-843)
assert 899**306*100>=71*900**306
# E[(floor(m/2)-A)_+] <= sqrt(269)/2 < 17/2.
# Tail Pr(A>a) <= 269/272^2. Total loss < 0.014.
assert 17*272**2*1000+269*1800*1000 < 14*1800*272**2
for m in range(START,END+1):
    cap=3*m//4+21
    top=3*m//4+37
    assert cap<=827 and top<=843
    assert top-m//2<=306
    assert 2*(cap+1)-m-4>=2*272

def outside(n,a,b):
    start=T0-15000
    stop=T0+15000
    l,e=fc.bin_lower(n,a,b,start,stop)
    sums=[0]
    for x in l:
        sums.append(sums[-1]+x)
    def interval(i,j=None):
        h=stop+1 if j is None else j
        assert start<=i<=h<=stop+1
        return sums[h-start]-sums[i-start]
    return interval,e,max(l)+e

def core_lower(tf,te):
    """R_j is common to every m in the middle range, rounded down in units 1/H."""
    gap=[H]*(CREDIT//W)
    denominators=[max(tf(j,j+1) for j in range(t,t+W))+te
                  for t in range(T0,T0+CREDIT,W)]
    for m in range(START,END+1):
        act,_=fc.bin_lower(m,3,4,0,m)
        k0=3*m//4
        # For fixed active count, binomial(1/2) outside is nonincreasing here.
        mode=(N-m+1)//2
        assert T0-(k0+21)>=mode
        lo=T0-13000
        rest,_=fc.bin_lower(N-m,1,2,lo,T0+13000)
        assert 0<=T0-(k0+21)-lo and T0+CREDIT-1<=lo+len(rest)-1
        for idx,t in enumerate(range(T0,T0+CREDIT,W)):
            z=t+W-1-lo
            bottom=sum(act[a]*rest[z-a] for a in range(k0-100,k0+22))
            gap[idx]=min(gap[idx],bottom//denominators[idx])
    assert all(0<=x<=H for x in gap)
    return gap

def credited(m,ratios,tmin):
    """Keep all total bins above CUT for middle A. Other decisions are exact fractions."""
    f,e,_=outside(N-m,1,2)
    ft,et,peak=outside(N-m,2003,4000)
    p,ep=fc.bin_lower(m,3,4,0,m)
    t,et0=fc.bin_lower(m,2003,4000,0,m)
    bot=3*m//4+22
    top=3*m//4+38
    # A>=top removed on F. Its target charge is bounded by the full A tail.
    raw=adjusted=H*sum(x+et0 for x in t[top:])
    kept=sum((p[a]+ep)*(f(T0-a)+e) for a in range(top))
    needed=max(0,kept-BETA*Q//D)
    cells=[]
    for a in range(bot,top):
        for j in range(0,CUT,W):
            l=T0+j-a
            supply=p[a]*f(l,l+W)
            if supply==0:
                continue
            target=(t[a]+et0)*(ft(l,l+W)+et)
            if j<CREDIT:
                wzero=1007*H
                wone=wzero-355*ratios[j//W]
            else:
                wzero=wone=1000*H
            assert 0<wone<=wzero
            # Ordering can be arbitrary. This one gives preference to a good benefit/cost ratio.
            score=(supply*1000*H)//max(1,target*wone)
            cells.append((score,a,j,supply,target,wzero,wone))
    amin=top
    for _,a,j,pj,tj,c0,c1 in sorted(cells,reverse=True):
        if needed==0:
            break
        take=min(needed,pj)
        needed-=take
        kept-=take
        raw+=ceil(take*tj*c0,pj*1000*H)
        adjusted+=ceil(take*tj*c1,pj*1000*H)
        if j<CREDIT:
            amin=min(amin,a)
    assert needed==0 and kept*D<=BETA*Q
    # On each credited shell, the conditional trigger probability is <= 1/M.
    upper_numerator=sum(x+et0 for x in t[amin:])*peak
    assert M*upper_numerator<=H*tmin
    return raw,adjusted,ceil(M*upper_numerator*10**9,H*tmin),amin

def other_sizes():
    # Charges returned here are per record, in units of 1/H^2.
    cap=BMIN*Q//D
    budget=GOAL*Q//(D*M)
    u1=(9+3*7)**10*9**7
    v1=36**10*7**7
    u2=(1997*3+2003*7)**10*3**7
    v2=(4000*3)**10*7**7
    assert u1<v1 and u2<v2
    assert u1**(CAP//10)*D<BMIN*v1**(CAP//10)
    tail=ceil(Q*u2**(CAP//10),v2**(CAP//10))
    worst=(tail,-1)
    f,e,_=outside(N-CAP,1,2)
    u=[f(T0-a) for a in range(CAP+1)]
    counts=[0,0,0]
    for m in range(CAP,-1,-1):
        if m<CAP:
            u=[(u[j]+u[j+1])//2 for j in range(m+1)]
            e+=1
        if START<=m<=END:
            continue
        p,ep=fc.bin_lower(m,3,4,0,m)
        pp=[x+ep for x in p]
        ps=[x*(y+e) for x,y in zip(pp,u,strict=True)]
        if sum(ps)<=cap:
            counts[0]+=1
            continue
        j=0
        tot=0
        while tot+ps[j]<=cap:
            tot+=ps[j]
            j+=1
        t,et=fc.bin_lower(m,2003,4000,0,m)
        tt=[x+et for x in t]
        cost=H*sum(tt[j:])
        if cost>budget:
            cost,_=fc.refine(m,j,pp,tt,ps)
            counts[2]+=1
        else:
            counts[1]+=1
        worst=max(worst,(cost,m))
    assert sum(counts)+END-START+1==CAP+1
    return worst,counts

def main():
    tf,te,_=outside(N,2003,4000)
    tmin=min(tf(j,j+1) for j in range(T0,T0+CREDIT))
    assert tmin>0
    ratios=core_lower(tf,te)
    metrics=[(*credited(m,ratios,tmin),m) for m in range(START,END+1)]
    c0,m0=max((M*x,m) for x,y,p,a,m in metrics)
    c1,m1=max((M*y,m) for x,y,p,a,m in metrics)
    mass,ms=max((p,m) for x,y,p,a,m in metrics)
    print("middle",ceil(c0*10**9,Q),m0,ceil(c1*10**9,Q),m1,mass,ms,flush=True)
    (outer,mo),counts=other_sizes()
    outcost=M*outer
    print("outer",ceil(outcost*10**9,Q),mo,counts,flush=True)
    # Actual overlap in F is bounded by the larger endpoint of an affine upper bound.
    upper0=ceil(BMIN*Q,D)+max(c0,outcost)
    upper1=ceil(BETA*Q,D)+max(c1,outcost)
    floor=H*tf(T0)-max(upper0,upper1)-ceil(Q,M)
    print("lower TV billionths",floor*10**9//Q,flush=True)
    assert floor*D>EPS*Q
    return dict(excluded_states=M,threshold=T0,beta=BETA,slack=SLACK,
                outer_worst_m=mo,outer_counts=counts,
                raw_middle_cost_ceiling_billionths=ceil(c0*10**9,Q),raw_worst_m=m0,
                credited_middle_cost_ceiling_billionths=ceil(c1*10**9,Q),credited_worst_m=m1,
                outer_cost_ceiling_billionths=ceil(outcost*10**9,Q),
                conditional_trigger_times_M_ceiling_billionths=mass,
                denominator=Q,lower_tv=floor,lower_tv_floor_billionths=floor*10**9//Q,
                first_R_billionths=ratios[0]*10**9//H,last_R_billionths=ratios[-1]*10**9//H)

if __name__=='__main__':
    result=main()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
