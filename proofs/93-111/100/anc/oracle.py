"""Dense independent small-field oracle for the tower, with no auxiliary good shifts.

Polynomial bit k denotes coefficient of x^k in F_2.  In M and B bit V
denotes exponent zero.  All scalar matrix operations are in F_(s^2).
"""
from functools import lru_cache
from itertools import product
import numpy as np


def bitmul(a, b):
    if a.bit_count() > b.bit_count():
        a, b = b, a
    c = 0
    while a:
        c ^= b << ((a & -a).bit_length()-1)
        a &= a-1
    return c


class Local:
    """Construct M_j, B_j and C_j=(M_j B_j)(0) by local integral reduction."""
    def __init__(self, s, H):
        self.s, self.H = s, H
        w = [0]
        for i in range(2, H+1):
            w.append(s**(i-2)+(s-1)*sum(w))
        self.w = w
        self.V = V = (s-1)*sum(w)
        self.Prec = V + s**max(0, H-1)
        mask = self.mask = (1 << self.Prec)-1
        self.unit = [1]
        self.z = [2 & mask]
        self.recip = [1]
        for i in range(1, H+1):
            order = s**i
            rhs_unit = self.mul(self.pow(self.unit[-1], s),
                                self.inv(1 ^ self.pow(self.z[-1], s-1)))
            z_unit = term = rhs_unit
            shift = order*(s-1)
            while shift < self.Prec:
                term = self.pow(term, s)
                z_unit ^= (term << shift) & mask
                shift = s*shift + (s-1)*order
            self.unit.append(z_unit)
            self.z.append((z_unit << order) & mask)
            self.recip.append(self.inv(z_unit))
            assert self.mul(z_unit, self.recip[-1]) == 1
            assert self.pow(self.z[-1], s) ^ self.z[-1] == (rhs_unit << order) & mask
        self.raw = [{0: 1 << V}]
        self.j = 0

    def mul(self, a, b):
        return bitmul(a, b) & self.mask

    @lru_cache(maxsize=65536)
    def pow(self, a, n):
        if n == 0:
            return 1
        if n == 1:
            return a
        if n & 1:
            return self.mul(self.pow(a, n-1), a)
        half = self.pow(a, n//2)
        return self.mul(half, half)

    def inv(self, a):
        assert a & 1
        b = 1
        a ^= 1
        while a:
            b ^= self.mul(b, a)
            a = self.mul(a, a)
        return b

    @lru_cache(maxsize=65536)
    def prefix(self, i, p, r, h):
        # Sum over alpha != 0. A power of alpha survives exactly when
        # its exponent (including 2*h from the suffix) is 0 mod s-1.
        s = self.s
        last = 0
        for t in [r[-1]+s-1-p[-1]]+([r[-1]] if p[-1] == 0 else []):
            for n in range(t+1):
                if (t & n) == n and (t-n+2*h) % (s-1) == 0:
                    last ^= self.pow(self.z[i], n)
        for k, (pk, rk) in enumerate(zip(p[:-1], r[:-1]), 1):
            if not last:
                return 0
            bare = self.pow(self.z[k], rk+s-1-pk)
            if pk == 0:
                bare ^= self.pow(self.z[k], rk)
            last = self.mul(last, bare)
        return last

    def advance(self):
        j = self.j = self.j+1
        s, V = self.s, self.V
        assert j <= self.H
        # M_(j-1) tensor I_s. Row is local monomial index, column raw.
        M = [{r*s+l: val for r, val in row.items()} for row in self.raw for l in range(s)]
        for i in range((j+1)//2, j):
            prefix = list(product(range(s), repeat=i))
            m = s**(j-i)
            for rs_index, rs in enumerate(product(range(s), repeat=j-i)):
                choices = [[p for p in range(r+1) if p & r == p] for r in rs]
                choices[-1] = choices[-1][:-1]
                for ps in product(*choices):
                    ps_index = h = loss = 0
                    unit = 1
                    for k, (r, p) in enumerate(zip(rs, ps), i+1):
                        ps_index = s*ps_index + p
                        h += r-p
                        loss += (r-p)*s**(2*i-k)
                        unit = self.mul(unit, self.pow(self.recip[2*i-k], r-p))
                    assert 0 <= loss <= V
                    for p0, p in enumerate(prefix):
                        row = M[m*p0+ps_index]
                        for r0, r in enumerate(prefix):
                            value = self.prefix(i, p, r, h % (s-1))
                            if not value:
                                continue
                            bits = self.mul(unit, value) & ((1 << (V+loss+1))-1)
                            if bits:
                                idx = m*r0+rs_index
                                row[idx] = row.get(idx, 0) ^ (bits << (V-loss))
        self.raw = [{r: x for r, x in row.items() if x} for row in M]

    def normalize(self):
        M = self.raw
        j, s, V, d = self.j, self.s, self.V, len(M)
        weight = [sum(r*w for r,w in zip(digit, self.w))
                  for digit in product(range(s), repeat=j)]
        B = [{p: 1 << V} for p in range(d)]
        C = np.eye(d, dtype=np.uint8)
        neg_mask = (1 << V)-1
        # Strictly lower weight terms in a column correspond to later rows
        # in this elimination order. No K(x) arithmetic is needed here.
        for p in sorted(range(d), key=weight.__getitem__, reverse=True):
            assert M[p].get(p,0) == 1 << V
            accum = {}
            for k, value in M[p].items():
                if k == p:
                    continue
                assert weight[k] > weight[p]
                assert (value & -value).bit_length()-1 >= V+weight[p]-weight[k]
                for r, coeff in B[k].items():
                    val = bitmul(value, coeff)
                    assert val & neg_mask == 0
                    accum[r] = accum.get(r, 0) ^ (val >> V)
            for r, val in accum.items():
                assert p != r
                if val & neg_mask:
                    B[p][r] = val & neg_mask
                    assert (val & -val).bit_length()-1 >= V+weight[p]-weight[r]
                C[p,r] = (val >> V) & 1
        # Re-multiply in independent row/column traversal, including
        # diagonal and all entries, checking both principal part and C.
        for p in range(d):
            prod = {}
            for k, value in M[p].items():
                for r, coeff in B[k].items():
                    prod[r] = prod.get(r, 0) ^ bitmul(value, coeff)
            for r in range(d):
                assert prod.get(r, 0) & ((1 << (2*V+1))-1) == int(C[p,r]) << (2*V)
        max_neg = max(V - ((v & -v).bit_length()-1) for row in B for v in row.values())
        B_array = np.zeros((max_neg+1, d, d), np.uint8)
        for p, row in enumerate(B):
            for r, val in row.items():
                while val:
                    e = V-((val & -val).bit_length()-1)
                    B_array[e,p,r] = 1
                    val &= val-1
        return B_array, C, dict(max_negative=max_neg, weight_bound=max(weight),
                                M_nonzero=sum(len(row) for row in M),
                                B_terms=int(B_array.sum()))

class Field:
    """Exact scalar and matrix arithmetic in F_(s^2) in polynomial coordinates."""
    def __init__(self, s):
        self.s, self.q = s, s*s
        q = self.q
        polynomial = {4: 0b10011, 8: 0b1000011}[s]
        M = self.mul = np.zeros((q,q), dtype=np.uint8)
        for a,b in product(range(q),repeat=2):
            c = bitmul(a,b)
            while c >= q:
                c ^= polynomial << (c.bit_length()-polynomial.bit_length())
            M[a,b] = c
        assert all(len(set(row)) == q for row in M[1:])
        self.inv = np.argmax(M == 1,axis=1).astype(np.uint8)
        self.power = np.ones((q,q+1), dtype=np.uint8)
        for e in range(1, q+1):
            self.power[:,e] = M[self.power[:,e-1],np.arange(q)]
        assert (self.power[:,q] == np.arange(q)).all()
        self.L = self.power[:,s] ^ np.arange(q, dtype=np.uint8)
        self.A = np.where(self.L == 0)[0].astype(np.uint8)
        self.G = np.where(self.L != 0)[0].astype(np.uint8)
        assert len(self.A) == s
        self.VA = self.power[self.A,:s]
        self.VAi = self.inverse(self.VA)
        self.VG = self.power[self.G,:q-s]
        self.VGi = self.inverse(self.VG)
        # chi = product(x-a) over good a.
        self.chi = np.array([1], np.uint8)
        for a in self.G:
            self.chi = np.append(M[a,self.chi], np.uint8(0)) ^ np.insert(self.chi, 0, 0)
        assert (self.chi <= 1).all()
        assert set(np.flatnonzero(self.chi)) == {0} | {(s-1)*(1+i) for i in range(s)}
        self.chi_idx = np.flatnonzero(self.chi)
        self.eye_s = np.eye(s, dtype=np.uint8)
        self.gram_s = np.fliplr(self.eye_s).copy()
        self.gram_s[-1,-1] = 1

    def mm(self,A,B):
        """Matrix product by field table with at most 16 MiB multiplication buffer."""
        m, k = A.shape
        assert k == B.shape[0]
        n = B.shape[1]
        if not m or not k or not n:
            return np.zeros((m,n), np.uint8)
        if m*k*n <= 2**24:
            return np.bitwise_xor.reduce(self.mul[A[:,:,None],B[None,:,:]],axis=1)
        step = max(1, 2**24//(m*k))
        return np.concatenate([self.mm(A,B[:,i:i+step]) for i in range(0,n,step)],axis=1)

    def inverse(self, A):
        n = A.shape[0]
        assert A.shape == (n,n)
        M = np.concatenate((A,np.eye(n, dtype=np.uint8)), axis=1)
        for i in range(n):
            nz = np.flatnonzero(M[i:,i])
            assert nz.size > 0, ('singular', n, i)
            k = i + nz[0]
            M[[i,k]] = M[[k,i]]
            M[i] = self.mul[M[i],self.inv[M[i,i]]]
            coeff = M[:,i].copy()
            coeff[i] = 0
            M ^= self.mul[coeff[:,None], M[i][None,:]]
        assert np.array_equal(M[:,:n],np.eye(n,dtype=np.uint8))
        return M[:,n:]

    def polyeval(self, coeff, values):
        values = np.array(values, dtype=np.uint8)
        exponents = list(range(len(coeff)))
        idx = [0 if e == 0 else 1+(e-1)%(self.q-1) for e in exponents]
        powers = self.power[values[:,None],idx]
        return self.mm(powers, coeff.reshape(len(coeff),-1)).reshape((len(values),)+coeff.shape[1:])

    def good_matrices(self,j,B):
        s, M = self.s, self.mul
        B_values = self.polyeval(B, self.inv[self.G])
        Vs = []
        for a, ba in zip(self.G, B_values):
            last = np.array([a], np.uint8)
            raw = np.ones((1,1), np.uint8)
            for _ in range(j):
                children = []
                for t in last:
                    denom = self.power[t,s-1] ^ 1
                    assert denom
                    rhs = M[self.power[t,s], self.inv[denom]]
                    sol = np.flatnonzero(self.L == rhs)
                    assert len(sol) == s and rhs != 0
                    children.extend(sol)
                last = np.array(children, np.uint8)
                raw = M[np.repeat(raw,s,axis=0)[:,:,None],
                        self.power[last,:s][:,None,:]].reshape(len(last),-1)
            Vs.append(self.mm(raw,ba))
        return np.array(Vs)
