"""Outward integer certificate for one million sites.

The target is Bernoulli(2003/4000)^N. Every record uses Bernoulli(3/4)
at its active sites and Bernoulli(1/2) elsewhere. No floating point in
any decisions, no sampling. Fractions printed exactly in units of 1/H.
"""
from math import isqrt,comb
from pathlib import Path
import json

N=1_000_000
H=1<<352
DEN=1_000_000
EPS=382_925
LOW=3<<236
HIGH=1<<240
T0=500490
BETA=314_690
CAP=2800


def ceildiv(a,b):
    assert b>0
    return -((-a)//b)


def bin_lower(n,a,b,lo,hi,scale=H):
    """Integer lower masses on [lo,hi] and one bound on all missing mass.

    Walk away from the mode, assigning mass scale to the mode before
    normalization. Each flooring loses at most 1, ratios are <= 1.
    Beyond either endpoint all terms are bounded by the endpoint.
    """
    assert 0<a<b
    mode=(n+1)*a//b
    assert 0<=lo<=mode<=hi<=n
    z=[0]*(hi-lo+1)
    z[mode-lo]=scale
    v=scale
    for j in range(mode,hi):
        v=v*(n-j)*a//((j+1)*(b-a))
        z[j+1-lo]=v
    v=scale
    for j in range(mode,lo,-1):
        v=v*j*(b-a)//((n-j+1)*a)
        z[j-1-lo]=v
    err=len(z)
    total_hi=sum(z)+err*err+lo*(z[0]+err)+(n-hi)*(z[-1]+err)
    lower=[scale*u//total_hi for u in z]
    return lower,scale-sum(lower)


def cdf(n,a,b,lo,hi):
    l,e=bin_lower(n,a,b,lo,hi)
    sums=[0]
    for y in l:
        sums.append(sums[-1]+y)
    def interval(left,right=None):
        r=(hi+1 if right is None else right)
        assert lo<=left<=r<=hi+1
        return sums[r-lo]-sums[left-lo]
    return interval,e


def exact_check():
    for a,b in [(1,2),(3,4),(2003,4000)]:
        for n in [1,2,7,17,61]:
            p,err=bin_lower(n,a,b,0,n)
            for j,x in enumerate(p):
                y=comb(n,j)*a**j*(b-a)**(n-j)*H
                assert x*(b**n)<=y<=(x+err)*(b**n)


def refine(m,r,pp,tt,ps):
    """Fractional Neyman-Pearson test on disjoint cells.

    For a test within F, either charge a cell to its mask mass (keep) or to
    its target mass per mask (remove). Fractional decisions are allowed.
    Each table cell below carries rigorous upper bounds for both charges.
    """
    f,e=cdf(N-m,1,2,T0-13500,T0+14500)
    ft,et=cdf(N-m,2003,4000,T0-13500,T0+14500)
    bot=max(0,r-8);top=min(m+1,r+24)
    kept=sum(ps[:bot])
    removed=H*sum(tt[top:])
    cells=[]
    for a in range(bot,top):
        # The high-total tail is initially assigned to the mask.
        kept+=pp[a]*(f(T0+36*122-a)+e)
        for l in range(36):
            x=T0+122*l-a
            pm=pp[a]*(f(x,x+122)+e)
            tm=tt[a]*(ft(x,x+122)+et)
            cells.append((3*a-l,a,l,pm,tm))
    cap=BETA*H*H//DEN
    assert kept<=cap
    boundary=None
    for score,a,l,pm,tm in sorted(cells):
        take=min(pm,cap-kept)
        kept+=take
        if take<pm:
            if boundary is None:
                boundary=[a,l]
            removed+=ceildiv((pm-take)*tm,pm)
    assert kept<=cap
    return removed,boundary


def lower_bound():
    f,err=cdf(N-CAP,1,2,T0-15500,T0+15500)
    # lower suffix at active counts 0,...,m
    u=[f(T0-a) for a in range(CAP+1)]
    g,_=cdf(N,2003,4000,T0-15500,T0+15500)
    actual=g(T0)
    # Require per-mask target charge below this level, in units of H^2.
    budget=(actual*DEN-(BETA+EPS)*H)*H//(DEN*LOW)
    assert budget>0
    # For all larger masks the gate is A>=0.7m. Chernoff at 7/9 and 7/3.
    assert CAP%10==0
    U1=(9+3*7)**10*9**7
    V1=(4*9)**10*7**7
    U2=(1997*3+2003*7)**10*3**7
    V2=(4000*3)**10*7**7
    assert U1<V1 and U2<V2
    assert U1**(CAP//10)*DEN<BETA*V1**(CAP//10)
    tail=ceildiv(U2**(CAP//10)*H*H,V2**(CAP//10))
    assert tail<budget
    worst=(tail,-1)
    detail=[]
    simple=0
    trivial=0
    for m in range(CAP,-1,-1):
        if m<CAP:
            u=[(u[j]+u[j+1])//2 for j in range(m+1)]
            err+=1
        pn,ep=bin_lower(m,3,4,0,m)
        pp=[x+ep for x in pn]
        ps=[x*(y+err) for x,y in zip(pp,u)]
        cap=BETA*H**2//DEN
        if sum(ps)<=cap:
            trivial+=1
            continue
        total=0
        r=0
        while total+ps[r]<=cap:
            total+=ps[r]
            r+=1
        tn,et=bin_lower(m,2003,4000,0,m)
        tt=[x+et for x in tn]
        remove=H*sum(tt[r:])
        if remove>=budget:
            remove,split=refine(m,r,pp,tt,ps)
            detail.append((m,r,split,remove))
        else:
            simple+=1
        worst=max(worst,(remove,m))
    tv=actual-ceildiv(BETA*H,DEN)-ceildiv(LOW*worst[0],H)
    out=dict(denominator=H,upper_mixture_size_excluded=LOW,
        lower_tv_numerator=tv,worst_size=worst[1],max_removed_numerator_H2=worst[0],
        refined=len(detail),simple=simple,trivial=trivial,cap=CAP,
        all_above_cap=True,probability_threshold=T0,beta_millionths=BETA,
        floor_tv_billionths=tv*10**9//H)
    print("lower",out["floor_tv_billionths"],"worst",worst[1],"refined",len(detail),flush=True)
    assert tv*DEN>EPS*H
    assert simple+trivial+len(detail)==CAP+1
    return out


def upper_bound():
    m=1042
    bits=240
    assert (1<<bits)==HIGH
    q=1<<128
    left,right=496000,505000
    t,te=bin_lower(N,2003,4000,left,right,q)
    base,be=bin_lower(N,1,2,left-9000,right+9000,q)
    active,ae=bin_lower(m,3,4,0,m,q)
    inactive,ie=bin_lower(N-m,1,2,left-m-9000,right+9000,q)
    # The sum outside [left,right] including all T rounding losses is <= te/q.
    low,high,stop=789,825,837
    z=1<<(m+bits)
    pow3=[3**a for a in range(stop+1)]
    ratio=[ceildiv(x*q,z) for x in pow3]
    assert ratio[600]<=q>>100
    def hit(x):
        # Lower bound on q*(1-exp(-x/q)) for integer lower rate x.
        f=x*(6*q*q+3*q*x+x*x)
        return q*f//(6*q**3+f)
    def cauchy(x,mu,var):
        if x<=0:
            return 0
        d=x-mu
        return min(x,(d+isqrt(d*d+var)+2)//2)
    def merge(R,h,p):
        # floor-probability of switching to the smaller bound h
        assert h<=R
        return R-(R-h)*p//q
    total=te
    used=0
    for j,tj in enumerate(t):
        if not tj:
            continue
        b=base[j+9000]
        bup=b+be
        off=j+m+9000
        f=[active[a]*inactive[off-a] for a in range(stop+1)]
        fu=[(active[a]+ae)*(inactive[off-a]+ie) for a in range(601,stop+1)]
        # The zero-through-600 range contributes at most 2^-100.
        mu=sum(f[:low])
        vv=(q**3>>100)+sum(fu[a-601]*ratio[a] for a in range(601,low))
        suffix=[0]*(stop+2)
        for a in range(stop,low-1,-1):
            suffix[a]=suffix[a+1]+(f[a]*z)//(bup*pow3[a])
        best=tj
        for a in range(low,high+1):
            mean=mu//q
            var=bup*ceildiv(vv,q*q)
            loss=cauchy(tj,mean,var)
            for i in range(3):
                number=a+i
                maxrate=suffix[number] if i==2 else suffix[number]-suffix[number+1]
                single=b*pow3[number]//z
                loss=merge(loss,cauchy(tj-single,mean,var),hit(maxrate))
            best=min(best,loss)
            mu+=f[a]
            vv+=fu[a-601]*ratio[a]
        total+=best
        used+=1
    # Poissonization and duplicate replacement. Fixed M chosen before the test.
    total+=ceildiv(q,1<<(bits//2))
    total+=ceildiv(q*HIGH,comb(N,m))
    out=dict(denominator=q,abbreviated_total_range=[left,right],nonzero_bins_used=used,
        log2_M=bits,mask_size=m,upper_tv_numerator=total,
        ceil_tv_billionths=ceildiv(total*10**9,q),low_tier_range=[low,high],
        highest_count_in_hit_bound=stop)
    print("upper",out["ceil_tv_billionths"],flush=True)
    assert total*DEN<EPS*q
    return out


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    exact_check()
    result=dict(sites=N,error_millionths=EPS,converse=lower_bound(),existence=upper_bound())
    (Path(__file__).parent/"finite_verified.json").write_text(
        json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf8")
