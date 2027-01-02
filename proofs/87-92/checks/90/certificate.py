#!/usr/bin/env python3
"""Exact standard-library certificate for the polynomial example."""
from fractions import Fraction as F
from math import comb
import json

a, b = F(3, 1000), F(351, 100)
c = [F(0) for _ in range(6)]
for j in range(5):
    w = F((-1)**j * comb(4, j), 1) / b**j
    c[j] += a*w
    c[j+1] += w

def integral(x, moment=0):
    return sum(v*x**(j+moment+1)/F(j+moment+1) for j,v in enumerate(c))

Z, M = integral(F(3)), integral(F(3), 1)
mu = M/Z
assert Z == F(25774419863,62462907000)
assert M == F(120282494341,291493566000)
assert mu == F(360847483023,360841878082)
assert 1 < mu < 2 and mu != F(3,2)

p=[F(0)]*8
for j,v in enumerate(c):
    p[j+2]=v/F((j+1)*(j+2))

def put_poly(x):
    return sum(v*x**j for j,v in enumerate(p))

d=[F(0)]*8
s0,s1 = 3*mu/2, F(-1,2)
for j,v in enumerate(p):
    for k in range(j+1):
        d[k] += 2*v*comb(j,k)*s0**(j-k)*s1**k
    d[j] -= v
d[0] -= M
d[1] += Z
beta = [sum(d[j]*3**j*F(comb(i,j),comb(7,j)) for j in range(i+1)) for i in range(8)]
lower = [F(59,1000), F(93,1000), F(144,1000), F(9,100), F(3,100), F(37,10**6), F(3,10**8), F(16,10**13)]
assert all(x>y for x,y in zip(beta,lower))

# Additional independent exact basis identity checks at rational t.
for i in range(61):
    t = F(3*i,60)
    left = 2*put_poly((3*mu-t)/2)-put_poly(t)+t*Z-M
    r=t/3
    right=sum(v*comb(7,j)*r**j*(1-r)**(7-j) for j,v in enumerate(beta))
    assert left == right

u=F(1,200)
t0=3*mu-2*u
assert t0 == F(53946701514409,18042093904100)
assert 0<u<t0<3 and t0>3*mu/2
gap=(M-t0*Z+put_poly(t0)-put_poly(u))/Z
assert gap > F(23,10**9)
assert gap == F(20677673571231229974794560725603391870319369850315514245984148165278915787767277899335673929,873075422717522351469586833563590849224219069879047279359931488026197936154779580506605351689600000)

out={'density_coefficients':c, 'Z':Z,'M':M,'mu':mu,'bernstein':beta,'lower_bounds':lower,'u':u,'t0':t0,'stop_loss_gap':gap,'rational_basis_identity_checks':61}
print(json.dumps(out,default=str,indent=2))
