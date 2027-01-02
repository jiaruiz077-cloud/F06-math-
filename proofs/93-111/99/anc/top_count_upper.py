"""Independent upper improvement by conditioning successively on top counts.
Finite exact integer calculation. Run beside finite_certificate.py.
"""
from math import isqrt,comb
from pathlib import Path
from hashlib import sha256
import json
import finite_certificate as f

if not __debug__:
    raise RuntimeError('Assertions required')
assert sha256(Path(f.__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest().upper()=="6B0168F6753936DB7149292425F01A82E1EB0639A5B03534915B91D5661869CD"
N=f.N
m=1043
M=51<<234
H=1<<144
Z=M<<m
LEFT,RIGHT=496000,505000
LOW,HIGH=800,820
TRUNC=24
assert M<=comb(N,m)

def loss(x,mu,v):
    d=x-mu
    return max(0,min(x,(d+isqrt(d*d+v)+2)//2))

def update(old,amount,rate,x,mu,v):
    # w_(i+1) / w_i <= lambda/(i+1), hence normalized w is stochastically smaller.
    w=H
    denom=w
    num=w*old
    h=old
    for i in range(1,TRUNC+1):
        w=(w*rate)//(i*H)
        if w==0:
            break
        h=min(h,loss(x-i*amount,mu,v))
        denom+=w
        num+=w*h
    return f.ceildiv(num,denom)

def verify():
    target,err=f.bin_lower(N,2003,4000,LEFT,RIGHT,H)
    base,be=f.bin_lower(N,1,2,LEFT-9000,RIGHT+9000,H)
    active,ae=f.bin_lower(m,3,4,0,m,H)
    inactive,ie=f.bin_lower(N-m,1,2,LEFT-m-9000,RIGHT+9000,H)
    p3=[3**a for a in range(HIGH+1)]
    jumps=[f.ceildiv(H*p,Z) for p in p3]
    assert jumps[600]<=H>>100
    total=err
    rows=0
    for j,x in enumerate(target):
        if x==0:
            continue
        base_lo=base[j+9000]
        base_hi=base_lo+be
        offset=j+m+9000
        r=[active[a]*inactive[offset-a] for a in range(HIGH+1)]
        hi=[(active[a]+ae)*(inactive[offset-a]+ie) for a in range(HIGH+1)]
        # Lower mean has scale H^2. Upper accumulator has scale H^3 before base.
        mean=sum(r[:LOW])
        variance=(H**3>>100)+sum(hi[a]*jumps[a] for a in range(601,LOW))
        prev=x
        for a in range(LOW,HIGH+1):
            mu=mean//H
            v=f.ceildiv(base_hi*variance,H*H)
            c=loss(x,mu,v)
            prev=min(prev,c)
            amount=base_lo*p3[a]//Z
            rate=r[a]*Z//(base_hi*p3[a])
            prev=update(prev,amount,rate,x,mu,v)
            mean+=r[a]
            variance+=hi[a]*jumps[a]
        total+=prev
        rows+=1
    print('upper TV billionths',f.ceildiv(total*10**9,H),flush=True)
    assert total*f.DEN < f.EPS*H
    return dict(mask_size=m,M=M,total=total,denominator=H,upper_tv_ceil_billionths=f.ceildiv(total*10**9,H),
                count_range=[LEFT,RIGHT],positive_rows=rows,poisson_terms=TRUNC,active_levels=[LOW,HIGH],
                distinct=True,conversion='Jensen twice; no numerical loss')

if __name__=='__main__':
    result=verify()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
