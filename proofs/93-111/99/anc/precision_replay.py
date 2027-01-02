"""Repeat four bounds with a second, directed two-sided binomial recurrence.
No writes to the original directory, no binary floating point in the bounds.
"""
from pathlib import Path
import json
import finite_certificate as f
import coupled_lower_strict as stronger
import top_count_upper as top

if not __debug__:
    raise RuntimeError('Enable assertions')
def up(a,b):
    assert a>=0 and b>0
    return (a+b-1)//b

def geometric_tail(count,last,a,b):
    assert 0<=a<=b
    if count==0:
        return 0
    if a==b:
        return count*last
    return min(count*last,up(last*a,b-a))

def binom(n,a,b,lo,hi,scale=None):
    if scale is None:
        scale=f.H
    mid=((n+1)*a)//b
    assert 0<a<b and 0<=lo<=mid<=hi<=n
    # Extra guard bits and separate upper and lower unnormalized walks.
    seed=scale<<40
    L=[0]*(1+hi-lo)
    L[mid-lo]=seed
    total=seed
    for step,end in ((-1,lo),(1,hi)):
        u=v=seed
        for j in range(mid,end+step,step):
            if step==1:
                num=(n-j)*a
                den=(j+1)*(b-a)
            else:
                num=j*(b-a)
                den=(n-j+1)*a
            assert 0<=num<=den
            if j!=end:
                u=(u*num)//den
                v=up(v*num,den)
                assert u<=v
                total+=v
                L[j+step-lo]=u
            else:
                total+=geometric_tail(n-hi if step==1 else lo,v,num,den)
    data=[scale*x//total for x in L]
    return data,scale-sum(data)

def test_math():
    from math import comb
    count=0
    for n in range(14):
        for a,b in [(1,2),(3,4),(2003,4000),(2,7),(1,67)]:
            mid=(n+1)*a//b
            for l in range(mid+1):
                for r in range(mid,n+1):
                    for scale in (127,1<<160):
                        L,e=binom(n,a,b,l,r,scale)
                        for k in range(n+1):
                            y=scale*comb(n,k)*a**k*(b-a)**(n-k)
                            z=L[k-l] if l<=k<=r else 0
                            assert z*(b**n)<=y<=(z+e)*(b**n)
                            count+=1
    return count

if __name__=='__main__':
    small=test_math()
    f.bin_lower=binom
    f.H=1<<416
    f.T0=500490
    f.BETA=314690
    f.exact_check()
    prevlo=f.lower_bound()
    prevhi=f.upper_bound()
    f.T0=stronger.T0
    f.BETA=stronger.BMIN
    stronger.H=f.H
    stronger.Q=f.H*f.H
    result=stronger.main()
    top.H=1<<160
    result2=top.verify()
    out=dict(exact_small_window_checks=small,lower_precision_bits=416,upper_original_precision_bits=128,
             upper_new_precision_bits=160,extra_binomial_precision_bits=40,
             original_lower=prevlo['floor_tv_billionths'],original_upper=prevhi['ceil_tv_billionths'],
             new_lower=result['lower_tv_floor_billionths'],new_upper=result2['upper_tv_ceil_billionths'])
    for k,v in out.items():
        print(k,v)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
