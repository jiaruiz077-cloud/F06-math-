"""Check primitive lattice volumes without diagonalizing over characters."""
from sympy import Matrix,eye,zeros,ZZ
from sympy.matrices.normalforms import smith_normal_form
for n in range(1,18):
    X=zeros(n)
    for i in range(n):X[(i+1)%n,i]=1
    A=Matrix.hstack(2*eye(n),X-eye(n))
    K=Matrix.vstack(eye(n)-X,2*eye(n))
    assert A*K==zeros(n,n)
    D=smith_normal_form(K,domain=ZZ)
    assert abs(D[:n,:].det())==2
    # A vector in the primitive kernel has bottom coordinates of equal parity.
    # The first n-1 columns and the all-ones bottom vector give its full basis.
    L=Matrix.hstack(K[:,:n-1],Matrix([0]*n+[1]*n))
    assert A*L==zeros(n,n)
    assert 4*(L.T*L).det()==(K.T*K).det()
    assert (2*K.T*(2*K)).det()==4**n*(K.T*K).det()
print('17 cyclic quotients, index and nonprimitive rescaling checked')
