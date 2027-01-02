from fractions import Fraction
from itertools import product
from math import prod

def rank_count(m,n,v,q):
    if v==0:return 1
    num=prod((q**m-q**i)*(q**n-q**i) for i in range(v))
    den=prod(q**v-q**i for i in range(v))
    assert num%den==0
    return num//den

def rank_q(A,q):
    A=[list(x) for x in A]; m,n=len(A),len(A[0]);v=0
    for j in range(n):
        i=next((i for i in range(v,m) if A[i][j]%q),None)
        if i is None:continue
        A[v],A[i]=A[i],A[v];c=pow(A[v][j]%q,-1,q);A[v]=[x*c%q for x in A[v]]
        for i in range(v+1,m):
            c=A[i][j]%q;A[i]=[(x-c*y)%q for x,y in zip(A[i],A[v])]
        v+=1
        if v==m:break
    return v

# For every rank-t M, random Q' in F_q^{t x a}, random P' in F_q^{a x t}.
# Product zero iff P' kills image Q'. Exact distribution and conservative uniform constant 4.
checks=0; total=0; brute=0
for q in (2,3,5,7):
  for t in range(1,21):
    for a in range(1,21):
      counts=[rank_count(t,a,v,q) for v in range(min(t,a)+1)]
      assert sum(counts)==q**(t*a)
      for v,c in enumerate(counts):
        assert c<=4*q**(v*(t+a-v));checks+=1
      pr=sum((Fraction(c,q**(t*a+a*v)) for v,c in enumerate(counts)),Fraction(0))
      # integral floor of exponent at most at/2 for t small; stronger exact minimum
      emin=min(a*t-t*v+v*v for v in range(min(t,a)+1))
      assert emin == (a*t-t*t//4 if t<=2*a else a*a)
      assert pr<=Fraction(4*(a+1),q**emin);total+=1
      if q in (2,3) and q**(t*a)<=100000:
        hist=[0]*len(counts)
        for flat in product(range(q),repeat=t*a):
          hist[rank_q([flat[i*a:(i+1)*a] for i in range(t)],q)]+=1
        assert hist==counts;brute+=sum(hist)
print({'rank_distribution_checks':checks,'probability_fixtures':total,'brute_matrices':brute,'all_pass':True})
