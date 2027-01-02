"""Exact small-height verifier over K=F_16, s=4.

This uses dense *finite* linear algebra at single good fibers and dense
Laurent arithmetic to test the formulas. No runtime scaling is inferred.
All field elements and series carry exact integer coefficients; the
upper Laurent precision is tracked and an unknown coefficient raises.
"""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import itertools,json,sys
from math import comb

S=4
Q=16
def multiply(x,y):
    v=0
    while y:
        if y&1:
            v ^=x
        x <<= 1
        if x&16:
            x^=19  # X^4 + X + 1
        y>>=1
    return v
M=[[multiply(x,y) for y in range(Q)] for x in range(Q)]
def power(x,a):
    if a<0:
        if not x: raise ZeroDivisionError
        a%=15
    out=1
    while a:
        if a&1: out=M[out][x]
        x=M[x][x];a>>=1
    return out
INV=[0]+[power(x,14) for x in range(1,Q)]
assert all(M[x][INV[x]]==1 for x in range(1,Q))
def trace(x):
    return x^power(x,S)
def rhs(x):
    d=1^power(x,S-1)
    if d==0:raise ZeroDivisionError
    return M[power(x,S)][INV[d]]
A=[x for x in range(Q) if not trace(x)]
G=[x for x in range(Q) if trace(x)]
BETA=G[0]; FLIP=G[1]
assert len(A)==4
def coeffxor(xs):
    a=0
    for x in xs:a^=x
    return a

class Jet:
    __slots__='n','u','v'
    def __init__(self,n,u):
        self.n=n   # all coefficients in exponents < n are known
        self.u={i:c for i,c in u.items() if c and i<n}
        self.v=min(self.u,default=n)

    def __getitem__(self,i):
        if i>=self.n: raise ArithmeticError(('inadequate precision',self.n,i,self.v))
        return self.u.get(i,0)

    def scale(self,c):
        if c==1:return self
        return Jet(self.n,{i:M[c][a] for i,a in self.u.items()})

    def __add__(self,o):
        w=self.u.copy()
        for i,a in o.u.items():w[i]=w.get(i,0)^a
        return Jet(min(self.n,o.n),w)

    def shift(self,t):
        return Jet(self.n+t,{i+t:a for i,a in self.u.items()})

    def __mul__(self,o):
        n=min(self.n+o.v,o.n+self.v)
        w={}
        for i,a in self.u.items():
            row=M[a]
            for j,b in o.u.items():
                if i+j<n:
                    w[i+j]=w.get(i+j,0)^row[b]
        return Jet(n,w)

    def square(self):
        return Jet(2*self.n,{2*i:M[a][a] for i,a in self.u.items()})

    def __pow__(self,e):
        if e<0:return self.inverse()**(-e)
        if e==0:return Jet(10**7,{0:1})
        if e==1:return self
        if e&1:return self*(self.square()**(e//2))
        return self.square()**(e//2)

    def inverse(self):
        if not self.u:raise ZeroDivisionError((self.n,self.v))
        v=self.v
        n=self.n-v
        unit=INV[self.u[v]]
        top={i-v:a for i,a in self.u.items() if i>v}
        coeff={0:unit}
        for i in range(1,n):
            r=0
            for k,c in top.items():
                if i>=k:r^=M[c][coeff.get(i-k,0)]
            if r:coeff[i]=M[r][unit]
        return Jet(n-2*v+v,{i-v:a for i,a in coeff.items()})

    def __truediv__(self,o):return self*o.inverse()
    def trunc(self,n):
        return Jet(min(n,self.n),self.u)
    def same(self,o,n):
        if self.n<n or o.n<n:raise ArithmeticError(('need',n,self.n,o.n))
        return (self+o).v>=n


def shiftroot(t,n):
    # unique solution of u^s+u=t with positive valuation
    if t.v<=0:raise AssertionError(t.v)
    out=Jet(min(n,t.n),{})
    e=t
    while e.v<out.n:
        out=out+e
        e=(e**S).trunc(out.n)
    return out

def R(t):
    return (t**S)/(Jet(10**7,{0:1})+t**(S-1))

def lift_regular(prev,a,n):
    c=Jet(n,{0:a})
    y=R(prev)+Jet(n,{0:trace(a)})
    res=c+shiftroot(y,n)
    assert ((res**S)+res+R(prev)).v>=min(res.n,y.n)
    return res

def infinite(j,n):
    z=Jet(n,{1:1})
    rev=[z.inverse()]
    for i in range(j):
        z=shiftroot(R(z),n)
        rev.append(z.inverse())
    return tuple(reversed(rev))

def finite(path,n):
    coords=[Jet(n,{0:path[0],1:1})]
    for a in path[1:]:
        coords.append(lift_regular(coords[-1],a,n))
    return tuple(coords)

@lru_cache(None)
def paths(j,a):
    if j==0:return ((a,),)
    return tuple(w+(b,) for w in paths(j-1,a) for b in range(Q)
                 if trace(b)==rhs(w[-1]))

# A small DAG of rational expressions. A reversal is evaluated by substituting
# 1/x_i in reverse order. This independently checks the chain rule at endpoints.
nodes=[]
@lru_cache(None)
def node(op,x=0,y=0):
    k=len(nodes)
    nodes.append((op,x,y))
    return k
zero=node('c',0); one=node('c',1)
def const(c):return node('c',c)
def var(i):return node('x',i)
X=var(0)
def plus(f,g):
    if f==0:return g
    if g==0:return f
    if f==g:return zero
    return node('+',min(f,g),max(f,g))
def times(f,g):
    if f==0 or g==0:return zero
    if f==one:return g
    if g==one:return f
    return node('*',min(f,g),max(f,g))
def powe(f,e):
    if e==0:return one
    if e==1:return f
    if f==one:return f
    if not f and e>0:return zero
    return node('p',f,e)
def quotient(f,g):return times(f,powe(g,-1))
def combine(values):
    v=list(values)
    if not len(v):return zero
    while len(v)>1:
        v=[plus(v[i],v[i+1]) for i in range(0,len(v)-1,2)]+(v[-1:] if len(v)%2 else [])
    return v[0]
def lin(c,vec):
    return combine(times(const(a),f) for a,f in zip(c,vec) if a)
def subs(f,j):return node('r',f,j)
PHI=plus(powe(X,S),X)
def eta(j):
    z=powe(X,-1)
    for i in range(1,j+1):
        z=times(z,plus(one,powe(var(i),S-1)))
    return z
def reverse(f,j):return times(eta(j),subs(f,j))
def delta(a):return plus(X,const(a))
Z=delta(BETA)
HB=quotient(powe(Z,S+1),PHI)

class Context:
    def __init__(self,coords,cap):
        self.x=coords
        self.cap=cap
        self.cache={}
        self.rev={}
    def ev(self,f):
        w=self.cache.get(f)
        if w is not None:return w
        op,i,j=nodes[f]
        if op=='c': v=Jet(10**7,{0:i})
        elif op=='x':v=self.x[i]
        elif op=='+':v=self.ev(i)+self.ev(j)
        elif op=='*':v=self.ev(i)*self.ev(j)
        elif op=='p':v=self.ev(i)**j
        elif op=='r':
            if j not in self.rev:
                self.rev[j]=Context(tuple(xx.inverse() for xx in self.x[:j+1][::-1]),self.cap)
            v=self.rev[j].ev(i)
        else:raise RuntimeError(op)
        if op!='c':v=v.trunc(self.cap)
        self.cache[f]=v
        return v

def inverse(mat):
    n=len(mat)
    a=[v[:]+[int(i==j) for j in range(n)] for i,v in enumerate(mat)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i]
        c=INV[a[i][i]]
        a[i]=[M[c][x] for x in a[i]]
        for j in range(n):
            if j==i:continue
            c=a[j][i]
            if c:
                a[j]=[l^M[c][x] for l,x in zip(a[j],a[i])]
    return [t[n:] for t in a]

def mv(a,b):
    return [coeffxor(M[v][x] for x,v in zip(b,row)) for row in a]
def gram(V):
    return [[coeffxor(M[x][y] for x,y in zip(A,B)) for B in zip(*V)] for A in zip(*V)]
def pole_digit(i,j):
    return [i//(S**l)%S for l in reversed(range(j))]
def raw(j,i):
    v=one
    for l,b in enumerate(pole_digit(i,j)):
        v=times(v,powe(var(l+1),b))
    return v
def raw_gram(j):
    d=S**j
    vals=[pole_digit(i,j) for i in range(d)]
    # characteristic two, the only nonzero sums of powers are at s-1 and 2s-2
    return [[int(all(x+y in (S-1,2*S-2) for x,y in zip(a,b))) for a in vals] for b in vals]

class Tower:
    def __init__(self,H,extra):
        self.H=H
        self.extra=extra
        self.o={}
        self.p={}
        self.good={}
        self.Gamma={0:[one]}
        self.inv={}
        self.u={0:zero}
        self.stats=defaultdict(int)
        self.samples=[]
    def place(self,j,a):
        key=(j,a)
        if key not in self.good:
            prec=(self.H-j+1)*20+16+self.extra
            self.good[key]=[Context(finite(path,prec),prec) for path in paths(j,a)]
        return self.good[key]
    def endpoint(self,j,inf):
        pool=self.p if inf else self.o
        if j not in pool:
            prec=5*S**self.H+64+self.extra
            pool[j]=Context(infinite(j,prec) if inf else finite((0,)*(j+1),prec),prec)
        return pool[j]
    def V(self,j,a):
        base=self.Gamma[j]
        V=[]
        for p in self.place(j,a):
            vals=[p.ev(f) for f in base]
            assert all(v.n>0 and v.v>=0 for v in vals),('bad fiber',j,a,[(i,v.v,v.n,v.u.get(v.v)) for i,v in enumerate(vals) if v.v<0 or v.n<1][:10])
            V.append([v[0] for v in vals])
        return V

    def regular(self,j,a,f):
        # cancel every principal coefficient of f above x=a
        if not f:return zero
        pts=self.place(j,a)
        depth=max(-p.ev(f).v for p in pts)
        if depth<=0:return zero
        if (j,a) not in self.inv:
            self.inv[j,a]=inverse(self.V(j,a))
        g=zero
        for d in range(depth,0,-1):
            residue=[p.ev(plus(f,g))[-d] for p in pts]
            coeff=mv(self.inv[j,a],residue)
            g=plus(g,quotient(lin(coeff,self.Gamma[j]),powe(delta(a),d)))
            self.stats['good_principal_terms']+=len(pts)
        for p in pts:
            assert p.ev(plus(f,g)).v>=0
            assert p.ev(plus(f,g)).n>0
        return g

    def origin(self,j,f):
        p=self.endpoint(j,False)
        order=-p.ev(f).v
        if order<=0:return zero
        if order>S**j+1:raise AssertionError(('origin excess',j,order))
        g=zero
        basis=self.Gamma[j]+[X]
        for d in range(order,0,-1):
            shift=reverse(basis[d-1],j)
            assert p.ev(shift).v==-d
            r=p.ev(plus(f,g))[-d]
            g=plus(g,times(const(M[r][INV[p.ev(shift)[-d]]]),shift))
            self.stats['origin_terms']+=1
        z=p.ev(plus(f,g))
        assert z.v>=0 and z.n>0
        return g

    def transport(self,j,f,extra_pole):
        # Move the pole of f at O by the function x_j/(x_j-a).
        if not f:return
        xj=var(j)
        T=quotient(xj,plus(xj,const(FLIP)))
        F=times(powe(T,2),f)
        # x_j=a may occur over distinct good x_0. Check all affected fibers.
        used=set()
        for a in G:
            if any(w[-1]==FLIP for w in paths(j,a)):
                used.add(a)
        if extra_pole:used.add(BETA)
        h=combine(self.regular(j,a,F) for a in sorted(used))
        err=plus(h,F)
        for inf in (True,False):
            p=self.endpoint(j,inf)
            z=p.ev(err)
            assert z.n>=9 and z.v>=9,('reversal',j,inf,z.v,z.n)
            self.stats['transports']+=1
        for a in G[:4]:
            for p in self.place(j,a):
                z=p.ev(err)
                assert z.n>=3 and z.v>=3,('germ transport',j,a,z.v,z.n)
                self.stats['transport_germs']+=1

    def basis(self,j):
        beta=self.u[j-1]
        Y=plus(var(j),beta)
        basis=[]
        for g in self.Gamma[j-1]:
            for digit in range(S):
                f=[zero]*S
                f[digit]=g
                for ell in range(digit-1,-1,-1):
                    neg=combine(times(powe(beta,e-ell),f[e])
                                for e in range(ell+1,digit+1) if comb(e,ell)&1)
                    f[ell]=self.regular(j-1,BETA,neg)
                value=combine(times(powe(Y,e),f[e]) for e in range(digit+1))
                basis.append(value)
        self.Gamma[j]=basis
        p=self.endpoint(j,True)
        for i,f in enumerate(basis):
            germ=p.ev(f)
            assert germ.v==-i,(j,i,germ.v)
            assert germ.same(p.ev(raw(j,i)),1)
            if i%S==0:
                assert f==self.Gamma[j-1][i//S]
            self.stats['normalized']+=1

    def translate(self,j):
        res=zero
        for i in range(1,j+1):
            p=2*i-j-1
            if p<0:continue
            prior=self.u[i-1]
            y=plus(var(i),prior)
            v=quotient(HB,var(p))
            f2=self.origin(i-1,v)
            f0=self.origin(i-1,times(powe(prior,2),v))
            f0=plus(f0,self.regular(i-1,BETA,times(powe(prior,2),f2)))
            self.transport(i-1,f2,False)
            self.transport(i-1,f0,True)
            block=plus(f0,times(powe(y,2),f2))
            res=plus(res,block)
            self.stats['bad_blocks']+=1
        z=quotient(res,HB)
        self.u[j]=z
        p=self.endpoint(j,True).ev(z)
        o=self.endpoint(j,False).ev(z)
        assert p.v>=S**j+1 and o.v>=1,(j,p.v,o.v)
        # Spot-check the order of y+u by applying the additive equation:
        # the translated right hand side must be integral at each unramified place.
        prec=5*S**self.H+64+self.extra
        for i in range(j//2+1,j+1):
            for a in A[1:]:
                coords=list(finite([0]*i+[a],prec))
                # Heights through 3 need at most the first follow-on step.
                if j-i==0:
                    choices=[tuple(coords)]
                elif j-i==1:
                    center=coords[i-1].inverse().scale(power(a,S+1))
                    z0=R(coords[-1])+(center**S)+center
                    assert z0.v>=0
                    vals=[c for c in range(Q) if trace(c)==z0[0]]
                    assert len(vals)==S
                    choices=[]
                    for c in vals:
                        root=Jet(prec,{0:c})+shiftroot(z0+Jet(prec,{0:z0[0]}),prec)
                        choices.append(tuple(coords+[center+root]))
                else:raise ValueError("higher unramified extensions not included")
                for w in choices:
                    ctx=Context(w,prec)
                    correction=ctx.ev(z)
                    target=ctx.ev(var(2*i-j-1)).inverse().scale(power(a,S+1))
                    assert (correction+target).v>=1,('wrong principal part',j,i,a,(correction+target).v)
                    v1=R(w[-1])+(correction**S)+correction
                    assert v1.v>=0 and v1.n>=2,('not integral',j,i,a,v1.v,v1.n)
                    self.stats['exceptional_unramified_checks']+=1
        return p.v,o.v

    def run(self):
        for j in range(self.H+1):
            if j:self.basis(j)
            gs=raw_gram(j)
            cases=[]
            for a in G:
                V=self.V(j,a)
                assert gram(V)==gs,(j,a,'Gram')
                self.stats['gram_comparisons']+=len(V)**2
                cases.append(V)
                # Release caches where no further corrections will be computed.
                if j>=self.H:del self.good[j,a]
            if j:
                atp,ato=self.translate(j)
                depths=[]
                for a in G:
                    depths.extend(-p.ev(self.u[j]).v for p in self.place(j,a))
                    assert all(p.ev(self.u[j]).n>=3 for p in self.place(j,a))
                    if a!=BETA: assert max(-p.ev(self.u[j]).v for p in self.place(j,a))<=0
                assert max(depths)<=S+1
            else:atp=ato=None;depths=[0]
            import hashlib
            sha=hashlib.sha256(bytes(x for V in cases for r in V for x in r)).hexdigest()
            self.samples.append(dict(height=j,good_fibres=len(G),dimension=len(gs),
                                shift_at_P=atp,shift_at_O=ato,max_pole=max(depths),good_array_sha256=sha))
            print("level",self.samples[-1],flush=True)
        return dict(field=Q,s=S,auxiliary=BETA,other_good_value=FLIP,
                    tests=dict(self.stats),samples=self.samples)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    height=int(sys.argv[1]) if len(sys.argv)>1 else 3
    extra=int(sys.argv[2]) if len(sys.argv)>2 else 0
    assert 1<=height<=3
    result=Tower(height,extra).run()
    print(result['tests'])
    path=Path(__file__).with_name('bridge_s4_h%d_prec%d.json'%(height,extra))
    path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n','utf8')
