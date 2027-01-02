"""Exact finite checks of the replacement polynomial and the root observations.
Fourier/eigenvalue tests are numerical examples only; no graph generator is used by the upper bound."""
from fractions import Fraction as F
from math import pi, log, ceil, cos, sin, comb
from random import Random
from pathlib import Path
import json

def polynomial(k):
    delta=F(1,2**k); J=k+3;t=k+7
    s=F(1,2**J); xi=delta/32
    table=[F(1,2**j) for j in range(J+1)]
    def P(x):
        v=x/s
        for a in table:v*=(x+a)/(s+a)
        return v**(2*t)
    def T(x):return P(x)-xi*P(-x)
    assert P(s)==1
    assert delta**2*4**t/32>10
    cnt=0
    for j in range(-1,J+6):
        v=F(1,2**max(j,0))
        for x in [v,v*F(3,4)]:
            assert T(-x)<=1
            if x>=s:assert P(-x)<=xi*P(x)
            if x>=delta/4:assert P(x)>=4**t
            for p in [delta/10,F(1,2)]:
                assert min((1-p)*T(-x)+p*T(x),p*T(-x)+(1-p)*T(x))>=delta/16*P(x)
                cnt+=1
    return {'delta':str(delta),'degree':2*t*(J+2),'exact_checks':cnt}
def graph(d,k):
    rng=Random(999001*d+k);m=4*d
    A=rng.sample(range(m),d-k);B=rng.sample(range(1,m//2),k//2)
    nontriv=0
    for j in range(1,m):
        w=2*pi*j/m
        Ahat=sum(complex(cos(w*x),sin(w*x)) for x in A)
        Bhat=2*sum(cos(w*x) for x in B)+(k%2)*(-1)**j
        nontriv=max(nontriv,abs(Ahat)+abs(Bhat))
    assert nontriv<d-2*k
    return {'d':d,'loss':k,'max_abs_other_numeric':round(nontriv,6),'signal':d-2*k}
report={'scope':'exact dyadic examples plus floating point checks of illustrative circulants','polynomial':[polynomial(k) for k in (3,6,10)],'regular':[graph(201,k) for k in (0,1,10,30,50)]}
print(report)
Path('checks_sharp.json').write_text(json.dumps(report,indent=2),encoding='utf8')
