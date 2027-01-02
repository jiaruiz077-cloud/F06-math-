"""Small exact checks only, no assertion of asymptotic validity."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
from pathlib import Path
import json
def bit(t):return (-1)**t
def expectation(Y,sig,rho):
    return prod((1+rho*y*x)/2 for y,x in zip(Y,sig))
def cancheck():
    count=cases=0
    for n in range(2,6):
        edges=list(combinations(range(n),2)); colors=list(product([-1,1],repeat=n))
        def score(x,E):
            return sum(x[i]!=x[j] for i,j in E)
        for mask in range(1,1<<len(edges)):
            E=[e for i,e in enumerate(edges) if mask>>i&1]
            sig=max(colors,key=lambda x:score(x,E))
            for h in range(n+1):
                for a in (F(1,3),F(2,3),F(1)):
                    val=gain=F(0);opt=score(sig,E)
                    for bits in product([-1,1],repeat=n-h):
                        x=sig[:h]+bits;p=expectation(bits,sig[h:],a)
                        val+=p*score(x,E)
                        gain+=p*sum(max(0,sum(x[i]*x[j] for j in range(n) if (min(i,j),max(i,j)) in E)) for i in range(h,n))
                        count+=1
                    assert val<=opt
                    assert a*(opt-val)<=gain
                    cases+=1
    return {'graph_condition_cases':cases,'label_vectors':count}
def unbias():
    out=0
    for n in range(1,5):
        colors=list(product([-1,1],repeat=n))
        def Phi(z):
            return max(0,sum(z[0]*z[j] for j in range(1,n)))
        for q,rho in [(F(3,4),F(1,2)),(F(1,3),F(1,3)),(F(1),F(1,4))]:
            inv={Y:sum(Phi(z)*expectation(z,Y,1/q) for z in colors) for Y in colors}
            for sig in colors:
                lj=sum(inv[Y]*expectation(Y,sig,rho) for Y in colors)
                rj=sum(Phi(z)*expectation(z,sig,rho/q) for z in colors)
                assert lj==rj;out+=1
    return out
def suffix():
    out=0
    for seq in product([1,0,-1],repeat=4):
        for r in [1,2,3]:
            total=F(0)
            def phi(S):return max(F(0),F(sum(S),len(S)))
            for i in range(len(seq)):
                T=seq[i:];d=len(T)
                all_terms=list(product(range(d),repeat=r))
                inc=[phi([T[j] for j in term]) for term in all_terms if 0 in term]
                exc=[phi([T[j] for j in term]) for term in all_terms if 0 not in term]
                p=1-F(d-1,d)**r
                diff=d*p*sum(inc)/len(inc)+(1-d*p)*(sum(exc)/len(exc) if exc else 0)
                assert abs(diff)<=2*r
                total+=diff
            assert total==len(seq)*sum(phi(s) for s in product(seq,repeat=r))/len(seq)**r
            out+=1
    return out
def moment(t):
    d=2*t+1; P=[F(1,t+1)]*(t+1)
    def m(l,k):
        return sum((-2)**j*comb(l,j)*F(comb(k,j),comb(d,j)) for j in range(l+1))
    for r in range(2,80):
        c=1-F(1,2**r)
        A=[[m(l,k) for k in range(t+1)]+[c**(l+l%2)*sum(m(l,k)*P[k] for k in range(t+1))] for l in range(t+1)]
        for i in range(len(A)):
            z=A[i][i];assert z
            A[i]=[x/z for x in A[i]]
            for j in range(len(A)):
                if i!=j:
                    b=A[j][i]
                    A[j]=[x-b*y for x,y in zip(A[j],A[i])]
        Q=[a[-1] for a in A]
        if min(Q)>0:break
    assert min(Q)>0 and sum(Q)==1
    for l in range(t+1):
        assert sum(m(l,k)*Q[k] for k in range(t+1))==c**(l+l%2)*sum(m(l,k)*P[k] for k in range(t+1))
    return {'t':t,'c':str(c),'min_Q':str(min(Q)),'gap_full_normalized':str(sum(F(k,d+3*t)*(Q[k]-P[k]) for k in range(t+1)))}
report={'scope':'finite checks only','gain':cancheck(),'inverse_noise':unbias(),'suffix':suffix(),'matched_moments':[moment(t) for t in range(1,9)]}
Path('checks.json').write_text(json.dumps(report,indent=2),encoding='utf8')
print(report)
