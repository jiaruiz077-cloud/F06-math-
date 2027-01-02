"""Layer test for the source extension with a torsion target. SymPy 1.14.0."""
from itertools import product
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

def power(a,p):
    if not a:return 100
    x=0
    while a%p==0:
        x+=1
        a//=p
    return x
def tail(seq,h):return sum(x>=h for x in seq)
cnt=0
for p in (2,3,5):
    for i,j,t in product(range(4),repeat=3):
        for w in (Matrix([[1,0],[0,1],[1,1]]),
                  Matrix([[p,1],[0,p],[1,0]]),
                  Matrix([[1,p],[2,2*p],[0,1]]),
                  Matrix([[0,0],[0,0],[1,1]])):
            C=Matrix.hstack(w*Matrix.diag(p**i,p**j),Matrix([0,0,p**t]))
            D=smith_normal_form(C,domain=ZZ)
            seq=[power(abs(int(D[a,a])),p) for a in range(3)]
            for h in range(1,7):
                assert tail(seq,h)>=tail((i,j,t),h)
                cnt+=1
assert all(sum(min(x,h) for x in (1,1))>=min(2,h) for h in range(1,8))
assert tail((1,1),2)<tail((2,),2)
print(cnt,'layer inequalities and one cumulative-length negative control')
