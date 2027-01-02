"""Finite exact algebra checks for the basis and trace-pairing algorithms.

Run with Python 3, assertions enabled. Reads check_bridge.py
as a library without running its driver. Dense arithmetic checks algebra only.
"""
import hashlib
import json
from math import comb
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode = True
base = Path(__file__).resolve().parent
source = base / 'check_bridge.py'
sys.path.insert(0, str(source.parent))
import check_bridge as b

assert __debug__ and b.S == 4 and len(b.G) == 12
S, M = b.S, b.M
rng = Random(20270101)
H = 3


def dot(x, y):
    assert len(x) == len(y)
    return b.coeffxor(M[a][c] for a, c in zip(x, y))


def transpose(T):
    return [list(z) for z in zip(*T)]


def matmul(T, V):
    v = transpose(V)
    return [[dot(row, col) for col in v] for row in T]


def echelon(rows):
    piv = {}
    for row in rows:
        v = list(row)
        while any(v):
            k = next(i for i in reversed(range(len(v))) if v[i])
            if k not in piv:
                piv[k] = [M[b.INV[v[k]]][r] for r in v]
                break
            v = [t ^ M[v[k]][z] for t, z in zip(v, piv[k])]
    return piv


def grow(parent, label, j, precision):
    # Children of one parent on the zero fiber up to height three.
    # A formal branch is marked by None when we need just the top Y coefficient.
    if j == 3 and label[0] != 0:
        return [(label + (None,), None)]
    if not any(label):
        return [(label + (a,), parent + (b.lift_regular(parent[-1], a, precision),))
                for a in b.A]
    assert j in (2, 3) and label[-1] in b.A[1:] and not any(label[:-1])
    c = parent[-2].inverse().scale(b.power(label[-1], S + 1))
    rs = b.R(parent[-1]) + c**S + c
    assert rs.v >= 0
    choices = [a for a in range(b.Q) if b.trace(a) == rs[0]]
    assert len(choices) == S
    root = b.shiftroot(rs + b.Jet(precision, {0: rs[0]}), precision)
    return [(label + (a,), parent + (c + root + b.Jet(precision, {0: a}),))
            for a in choices]


def row_at(twr, j, path, precision):
    ctx = b.Context(path, precision)
    germs = [ctx.ev(f) for f in twr.Gamma[j]]
    assert all(g.v >= 0 and g.n >= 1 for g in germs)
    return [g[0] for g in germs]


def build_E(twr, j, parents, prev, precision):
    d, u = S**j, S**(j//2 + 1)
    E, children, whole, groups, ram_evals = [], {}, [], [], []
    for label, path in parents.items():
        group = []
        for child, nxt in grow(path, label, j, precision):
            group.append(len(E))
            if nxt is None:
                # Gamma is polynomial of degree at most s-1 in the last variable.
                # Sum its values on A to read the last coefficient.
                formal = [row_at(twr, j, path + (b.Jet(precision, {0: a}),), precision)
                          for a in b.A]
                ram_evals.extend(formal)
                E.append([b.coeffxor(v) for v in zip(*formal)])
            else:
                whole.append(len(E))
                E.append(row_at(twr, j, nxt, precision))
            children[child] = nxt
        groups.append(group)
    assert len(whole) == u and len(E) - len(prev) == u - u//S
    for group, low in zip(groups, prev):
        direct = [b.coeffxor(E[i][k] for i in group) for k in range(d)]
        assert direct == [low[k//S] if k % S == S-1 else 0 for k in range(d)]
    gram = b.raw_gram(j)
    gram_inv = b.inverse(gram)
    pull = matmul(prev, b.inverse(b.raw_gram(j-1)))
    lifted = matmul(E, gram_inv)
    for group, row in zip(groups, pull):
        x = [b.coeffxor(lifted[i][k] for i in group) for k in range(d)]
        assert x == [row[k//S] if not k % S else 0 for k in range(d)]
    U = [E[i] for i in whole]
    assert len(echelon([row[:u] for row in U])) == u
    vectors = [lifted[i] for i in whole]
    section = matmul(b.inverse([v[-u:] for v in vectors]), vectors)
    selected = {}
    for i, row in enumerate(section, d-u):
        assert row[-u:] == [int(k == i) for k in range(d-u,d)]
        assert all(dot(row, test) == 0 for test in ram_evals)
        if i % S:
            selected[i] = [0] + row[1:]
    return E, children, selected, len(section)*len(ram_evals)
def make_short_basis(twr):
    precision = 96
    P = {(): b.finite([0], precision)}
    E = [[1]]
    by_height = [({}, E, 0)]
    for j in range(1, H+1):
        print("height",j,flush=True)
        twr.basis(j)
        E, P, new, n = build_E(twr, j, P, E, precision)
        old = {S*i: [v if k % S == 0 else 0 for v in vec for k in range(S)]
               for i, vec in by_height[-1][0].items()}
        assert old.keys().isdisjoint(new)
        basis = old | new
        assert all(max(k for k,c in enumerate(v) if c) == i and v[i] == 1 and v[0] == 0
                   for i,v in basis.items())
        by_height.append((basis, E, n))
        if j < H:
            twr.translate(j)
    return by_height


def mul(x, y):
    v = [0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,c in enumerate(y):
            v[i+j] ^= M[a][c]
    return v


def bad_lifts(j, E, basis):
    # Compare the whole span of FULL lifts (all bad values, not just U)
    # with the independent short set rho Q and powers of x.
    d = S**j
    Ginv = b.inverse(b.raw_gram(j))
    full = []
    for a in b.A:
        Ea = E if a == 0 else [[0]*(d-1)+[1]]
        vals = [1]
        for c in b.A:
            if c != a:
                vals = mul(vals, [c,1])
        for qa in matmul(Ea, Ginv):
            full.append([M[u][v] for u in vals for v in qa])
    short = [[int(k == a*d) for k in range(S*d)] for a in range(S)]
    short.extend(v + [0]*((S-2)*d) + v for v in basis.values())
    labels = set(range(0,S*d,d)) | {(S-1)*d+r for r in basis}
    assert len(labels) == len(short) == len(full)
    assert set(echelon(full)) == labels
    assert set(echelon(full + short)) == labels
    return labels
def solve_tail(observed, threshold, basis, d):
    chosen = {}
    rem = list(observed)
    step = 1
    while step < d:
        layer = {i:rem[i] for i in basis if i > threshold and i % step == 0
                 and i % (step*S) != 0}
        for i, coeff in layer.items():
            rem = [a ^ M[coeff][v] for a,v in zip(rem,basis[i])]
        chosen.update(layer)
        step *= S
    assert all(rem[k] == 0 for k in range(max(1,threshold+1),d))
    return chosen


def random_vec(n):
    return [rng.randrange(b.Q) for _ in range(n)]


def linear_combo(rows, vec, width):
    out = [0]*width
    for i,c in vec.items():
        out = [u ^ M[c][v] for u,v in zip(out, rows[i])]
    return out


def taylor_matrices(spectrum):
    t = sum(spectrum)
    J = [[b.power(a,k-r) if k >= r and comb(k,r) & 1 else 0
          for k in range(t+1)] for a,m in zip(b.G,spectrum) for r in range(m)]
    return J, b.inverse([r[:-1] for r in J]), b.inverse([r[1:] for r in J])


def exercise(j, basis, labels, spectrum):
    d = S**j
    J, inv0, inv1 = taylor_matrices(spectrum)
    t, n = len(J), len(J)*d
    count = 0
    def dim(mu):
        return sum(y <= mu for y in labels) + max(0,mu-S*d+1)
    for mu in range(n+S*d+1):
        p = min(t,mu//d+1)
        pitch = mu-(S-1)*d
        L = pitch-n
        h = [0] + [min(t,max(0,(pitch-r)//d)) for r in range(1,d)]
        piv = [i for i in basis if L < i <= pitch]
        assert p + sum(h) + len(piv) == dim(mu)-dim(mu-n)
        scalar = random_vec(p)+[0]*(t+1-p)
        word0 = b.mv(J,scalar)
        assert b.mv(inv0,word0) == scalar[:-1]
        alpha = {i:rng.randrange(b.Q) for i in piv}
        q = linear_combo(basis,alpha,d)
        pos, words, observed = {}, {}, [0]*d
        for r in range(1,d):
            row = random_vec(h[r])+[0]*(t-h[r])
            pos[r] = row
            words[r] = b.mv(J,[q[r]]+row)
            if r > L:
                observed[r] = dot(inv0[0],words[r])
        got = solve_tail(observed,L,basis,d)
        assert {i:c for i,c in got.items() if c} == {i:c for i,c in alpha.items() if c}
        qnew = linear_combo(basis,got,d)
        for r in range(1,d):
            rhs = [c ^ M[w[0]][qnew[r]] for c,w in zip(words[r],J)]
            assert b.mv(inv1,rhs) == pos[r]
        count += 1
    return count


def divide(vector, coeffs, d):
    # Long division in x, keeping d Gamma coordinates in parallel.
    assert coeffs[-1] == 1
    work = list(vector)
    end = (len(coeffs)-1)*d
    quotient = [0]*max(0,len(work)-end)
    for i in range(len(work)-1,end-1,-1):
        c = quotient[i-end] = work[i]
        if c:
            for k,f in enumerate(coeffs):
                work[i-end+k*d] ^= M[c][f]
    assert not any(work[end:])
    return work[:end], quotient


def full_remainder(j, basis):
    d,n = S**j, len(b.G)*S**j
    chi = [1]
    for a in b.G:
        chi = mul(chi,[a,1])
    phi = [0,1]+[0]*(S-2)+[1]
    for nu in range(S*d-1):
        alpha = {i:rng.randrange(b.Q) for i in basis if (S-1)*d+i > nu}
        q = linear_combo(basis,alpha,d)
        low = q + [0]*((S-2)*d) + q
        for k in range(S):
            if k*d > nu:
                low[k*d] ^= rng.randrange(b.Q)
        proj = random_vec(n+nu-S*d+1)
        f = low+[0]*(n+nu+1-S*d)
        for i,z in enumerate(proj):
            f[d+i] ^= z
            f[S*d+i] ^= z
        fstar,h = divide(f,chi,d)
        r,_ = divide(fstar,phi,d)
        assert len(h) == nu+1 and len(r) == S*d
        assert [a ^ c for a,c in zip(low,r)] == h + [0]*(S*d-len(h))
    return S*d-1
def test_integral_basis(j, basis, labels, spectra):
    d = S**j
    shifts = [0]+[(S-1 if i in basis else S)*d+i for i in range(1,d)]
    assert sum((m-i)//d for i,m in enumerate(shifts)) == S*d-len(labels)
    assert {v for v in range(S*d) if v >= shifts[v % d]} == labels
    for i in range(d):
        v = basis.get(i,[int(k == i) for k in range(d)])
        coeff = [0]*d
        rem = list(v)
        step = 1
        while step < d:
            layer = {r:rem[r] for r in basis if r % step == 0 and r % (step*S)}
            for r,c in layer.items():
                coeff[r] = c
                rem = [a ^ M[c][z] for a,z in zip(rem,basis[r])]
            for r in range(step,d,step):
                if r % (step*S) and r not in basis:
                    coeff[r],rem[r] = rem[r],0
            step *= S
        coeff[0],rem[0] = rem[0],0
        assert not any(rem) and coeff == [int(k == i) for k in range(d)]
    count = 0
    for spectrum in spectra:
        t,n = sum(spectrum),sum(spectrum)*d
        for mu in range(n+S*d+1):
            k = sum(min(t,max(0,1+(mu-m)//d)) for m in shifts)
            assert k == sum(mu-n < y <= mu for y in labels) + min(n,max(0,mu-S*d+1))
            count += 1
    return count


def test_jets(twr, j, a, ell=3):
    d = S**j
    precision = 38
    V = [[] for _ in range(ell)]
    for path in b.paths(j,a):
        ctx = b.Context(b.finite(path,precision),precision)
        germs = [ctx.ev(f) for f in twr.Gamma[j]]
        assert all(g.v >= 0 and g.n >= ell for g in germs)
        for k in range(ell):
            V[k].append([g[k] for g in germs])
    G = b.raw_gram(j)
    for k in range(ell):
        out = [[0]*d for _ in range(d)]
        for l in range(k+1):
            product = matmul(transpose(V[l]),V[k-l])
            out = [[a ^ c for a,c in zip(x,y)] for x,y in zip(out,product)]
        assert out == (G if k == 0 else [[0]*d for _ in range(d)])
    return ell*d*d

def main():
    spectra = [[1], [2], [1,1], [1,2], [3,1,1], [1]*12]
    data = {'bridge_verifier_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'field':b.Q,'s':S,'seed':20270101,'spectra':spectra,'heights':[]}
    twr = b.Tower(H,0)
    for j,(basis,E,nram) in enumerate(make_short_basis(twr)):
        labels = bad_lifts(j,E,basis)
        record = {'height':j, 'dim_b':len(labels), 'rank_E0':len(echelon(E)),
                  'ramified_vanishing_checks':nram, 'pivots':sorted(basis),
                  'short_tests':sum(exercise(j,basis,labels,s) for s in spectra),
                  'jet_gram_checks':test_jets(twr,j,b.G[1]),
                  'integral_basis_tests':test_integral_basis(j,basis,labels,spectra),
                  'full_remainder_tests':full_remainder(j,basis)}
        print(record,flush=True)
        data['heights'].append(record)
    (base/'finite.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n','utf-8')


if __name__ == '__main__':
    main()
