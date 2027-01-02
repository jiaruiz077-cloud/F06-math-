"""Exact tests of finite-place duality, compatible pole flags and noiseless maps."""
from time import monotonic
from pathlib import Path
import argparse
import json
import platform
import numpy as np
from oracle import Field, Local

def eye(n):
    return np.eye(n, dtype=np.uint8)

def zeros(*shape):
    return np.zeros(shape, dtype=np.uint8)

def same(A, B, name):
    if not np.array_equal(A, B):
        r = None if A.shape != B.shape else tuple(np.argwhere(A != B)[0].tolist())
        raise AssertionError((name, A.shape, B.shape, r))

def pivots_desc(K, A):
    """Independent descending row elimination. Input columns span regular functions."""
    X = A.copy()
    h = 0
    pivots = []
    for i in range(len(X)-1,-1,-1):
        nz = np.flatnonzero(X[i,h:])
        if not len(nz):
            continue
        k = h + nz[0]
        X[:,[h,k]] = X[:,[k,h]]
        X[:,h] = K.mul[X[:,h], K.inv[X[i,h]]]
        X[:i,h+1:] ^= K.mul[X[:i,h,None],X[None,i,h+1:]]
        pivots.append(i)
        h += 1
    assert h == A.shape[1]
    return np.array(pivots)

class Level:
    def __init__(self, K, local, prev):
        self.K, self.prev = K, prev
        self.mm = K.mm
        self.j, self.s = j,s = local.j,K.s
        self.d, self.t = d,t = s**j, len(K.G)
        self.N, self.sd = t*d, s*d
        B,C,self.stats = local.normalize()
        self.u = s**(j//2+1)
        self.gram = np.kron(prev.gram, K.gram_s) if j else eye(1)
        self.grami = K.inverse(self.gram)
        self.V = K.good_matrices(j,B)
        self.Vi = []
        for v in self.V:
            same(K.mm(v.T,v),self.gram,'trace')
            self.Vi.append(K.mm(self.grami,v.T))
        self.prepare_bad(B,C)
        self.prepare_flags()
        self.stats.update(s=s,j=j,d=d,N=self.N,b=self.b,u=self.u,
                          genus=s*d-self.b,labels=self.labels.tolist())

    def prepare_bad(self, B, C):
        j,s,d,K,prev,mm = self.j,self.s,self.d,self.K,self.prev,self.mm
        # Split only the full-zero branch by evaluation in A. Other
        # unramified suffix powers remain a basis of the residue algebra.
        if j:
            H = np.kron(prev.H,eye(s))
            H[:s] = mm(K.VA,H[:s])
        else:
            H = eye(1)
        self.H = H
        # Each row indexes the first nonzero alpha and the subsequent
        # residue-algebra powers, then all powers in the ramified suffix.
        groups, lead0, regular0 = [],[],[]
        for row in range(d):
            digits = [(row//s**(j-k)) % s for k in range(1,j+1)]
            first = next((k for k in range(1,j+1) if digits[k-1]),None)
            suffix = digits[2*first:] if first is not None else []
            if all(a == s-1 for a in suffix):
                groups.append(-1 if first is None else first)
                lead0.append(row)
            if not any(suffix):
                regular0.append(row)
        groups += [0]*(s-1)
        self.groups = np.array(groups)
        self.U = np.flatnonzero((self.groups == -1) | (2*self.groups >= j))
        assert len(self.U) == self.u
        self.b = b = len(groups)
        self.idx = [np.arange(len(lead0))]+[np.array([len(lead0)+i]) for i in range(s-1)]
        bases = [mm(H,C)] + list(K.polyeval(B,K.inv[K.A[1:]]))
        self.E = np.concatenate([bases[0][lead0]]+[v[-1:] for v in bases[1:]],axis=0)
        if j == 0:
            self.R = [eye(1) for _ in K.A]
        else:
            assert b == prev.b+(s-1)*self.u//s
            self.P = zeros(b,prev.b*s)
            self.D = zeros(prev.b*s,b)
            i = 0
            for k,tag in enumerate(prev.groups):
                p = s*k
                if tag == -1 or 2*tag >= j:
                    self.P[i:i+s,p:p+s] = K.VA if tag == -1 else eye(s)
                    self.D[p:p+s,i:i+s] = K.VAi if tag == -1 else eye(s)
                    i += s
                else:
                    self.P[i,p+s-1] = self.D[p+s-1,i] = 1
                    i += 1
            assert i == b
            same(mm(self.P,self.D),eye(b),'block section')
            self.T,self.Tsection = self.D[s-1::s],self.P[:,s-1::s]
            same(mm(self.T,self.Tsection),eye(prev.b),'trace section')
            true_trace = zeros(prev.b,d)
            true_trace[:,s-1::s] = prev.E
            same(mm(self.T,self.E),true_trace,'trace compatibility')
            self.R = [self.tri_inverse(rows,prev.idx[h],prev.R[h],d)
                      for h,rows in enumerate(self.idx)]
            L = (j+1)//2-1
            self.RU = self.desc_inverse(L)
            same(mm(self.E[self.U,:self.u],self.RU),eye(self.u),'square on U')
        # Calculate F_y twice. The second method inverts complete local
        # coordinate matrices on ordinary rows. It uses no pairing.
        q = zeros(s,d,b)
        direct = zeros(s,d,b)
        missing_gram = 0
        for a, (base, rows, right) in enumerate(zip(bases,self.idx,self.R)):
            e = self.E[rows]
            same(mm(e,right),eye(len(rows)),'right inverse')
            qa = mm(self.grami,e.T)
            same(mm(right.T,mm(self.gram,qa)),eye(len(rows)),'transposed inverse')
            loc = mm(base,qa)
            allow = regular0 if a == 0 else [0]
            forbid = np.ones(d,bool)
            forbid[allow] = False
            assert not loc[forbid].any(), ('non-regular',j,a)
            missing_gram += int(np.count_nonzero(mm(base,e.T)[forbid]))
            K.inverse(loc[allow])
            q[a][:,rows] = qa
            direct[a][:,rows] = K.inverse(base)[:,allow]
        self.F = mm(K.VAi,q.reshape(s,-1)).reshape(s*d,b)
        self.regular = mm(K.VAi,direct.reshape(s,-1)).reshape(s*d,b)
        self.stats['omit_gram_violations'] = missing_gram
        if j:
            assert missing_gram > 0
            pull = zeros(s*d,prev.b)
            pull[::s] = prev.F
            same(mm(self.F,self.T.T),pull,'pullback F')

    def tri_inverse(self, rows, parents, lower_inverse, length):
        s,mm = self.s,self.mm
        rhs = eye(len(rows))
        result = zeros(length,len(rows))
        for h in range(s-1,-1,-1):
            v = mm(self.D[parents*s+h][:,rows],rhs)
            x = mm(lower_inverse,v)
            result[h::s] = x
            rhs ^= mm(self.E[rows,h:length:s],x)
        assert not rhs.any(), ('triangular residual',self.j,length)
        return result

    def descendants(self,l):
        return np.flatnonzero((self.groups == -1) | (self.groups > l))

    def desc_inverse(self,l):
        if self.j == l:
            assert self.E[0,0] == 1
            return eye(1)
        return self.tri_inverse(self.descendants(l), self.prev.descendants(l),
                                self.prev.desc_inverse(l), self.s**(self.j-l))

    def prepare_flags(self):
        j,s,d,K,prev,mm = self.j,self.s,self.d,self.K,self.prev,self.mm
        b,u = self.b,self.u
        head = np.arange(s*d-1,s*d-u-1,-1)
        self.high = zeros(b,u)
        if j == 0:
            self.high = K.VA[:,::-1]
            self.Y = self.high
            self.labels = head
        else:
            self.high[self.U] = mm(self.RU.T,self.gram[:u,-u:][:,::-1])
            same(mm(self.gram[:u,-u:],self.F[-u:]),self.E[:,:u].T,'head pairing')
            drop = u//s
            self.Y = np.concatenate([self.high,mm(self.T.T,prev.Y[:,drop:])],axis=1)
            self.labels = np.concatenate([head,s*prev.labels[drop:]])
            assert len(set(head).intersection(s*prev.labels)) == drop
        same(self.labels,pivots_desc(K,self.regular),'actual pole profile')
        assert len(self.labels) == b
        self.Fy = mm(self.F,self.Y)
        self.Fhi = self.Fy[:,:u]
        same(self.Fhi[head],eye(u),'high section')
        for i,label in enumerate(self.labels):
            assert self.Fy[label,i] == 1 and not self.Fy[label+1:,i].any()
        self.Yi = self.to_flags(eye(b))
        same(mm(self.Yi,self.Y),eye(b),'flags inverse')
        Z = self.tail(eye(s*d),np.full(s*d,-1))
        same(mm(Z,self.Fy),eye(b),'tail inverse')
        for i,label in enumerate(self.labels):
            assert not Z[i,:label].any(), ('low leakage', j, label)
        # Test every tail threshold simultaneously, replacing all lower
        # coefficients by an unrelated deterministic sequence.
        cutoff = np.arange(-1,s*d)
        rng = np.random.default_rng(100*s+j)
        data = rng.integers(0,K.q,size=(b,len(cutoff)),dtype=np.uint8)
        view = mm(self.Fy,data)
        low = np.arange(s*d)[:,None] <= cutoff[None,:]
        view[low] = rng.integers(0,K.q,size=low.sum(),dtype=np.uint8)
        same(self.tail(view,cutoff),data*(self.labels[:,None]>cutoff),'every threshold')

    def to_flags(self,y):
        u,s,mm = self.u,self.s,self.mm
        top = mm(self.F[-u:][::-1],y)
        if not self.j:
            return top
        rem = y ^ mm(self.high,top)
        yp = mm(self.Tsection.T,rem)
        same(mm(self.T.T,yp),rem,'after high subtraction')
        down = self.prev.to_flags(yp)
        assert not down[:u//s].any()
        return np.concatenate([top,down[u//s:]])

    def tail(self,R,nu):
        u,s,mm = self.u,self.s,self.mm
        top = R[-u:][::-1] * (self.labels[:u,None] > nu)
        if not self.j:
            return top
        lower = R[::s] ^ mm(self.Fhi[::s],top)
        down = self.prev.tail(lower,nu//s)
        assert not down[:u//s].any(), ('omitted high columns',self.j)
        return np.concatenate([top,down[u//s:]])

    def short_high(self):
        # Re-evaluate the shortened construction directly, without full
        # E regularity, individual right inverses or transposed trace.
        s,d,u,mm = self.s,self.d,self.u,self.mm
        if not self.j:
            return eye(s)[:,::-1]
        A = self.E[self.U]
        # Independent dense inverse instead of the recursive inverse.
        X = mm(self.K.inverse(A[:,:u]).T,self.gram[:u,-u:][:,::-1])
        Q = mm(self.grami,mm(A.T,X))
        result = zeros(s*d,u)
        result[:d] = result[-d:] = Q
        return result

    def short_synth(self,flags):
        res = self.mm(self.high_direct,flags[:self.u])
        if self.j:
            p = zeros(self.prev.b,flags.shape[1])
            p[self.u//self.s:] = flags[self.u:]
            res[::self.s] ^= self.prev.short_synth(p)
        return res

    def encode_both(self,flags,w,mu):
        K,mm = self.K,self.mm
        n,s,t,d = len(mu),self.s,self.t,self.d
        F = mm(self.F,mm(self.Y,flags))
        same(F,self.short_synth(flags),'same synthesis at all budgets')
        f = zeros(t+s,d,n)
        f[:s] = F.reshape(s,d,n)
        f[1:1+t] ^= w
        f[s:] ^= w
        assert not f.reshape(-1,n)[np.arange((t+s)*d)[:,None] > mu].any()
        g = K.polyeval(f,K.G)
        word = np.array([mm(v,h) for v,h in zip(self.V,g)])
        return word,f,g

    def recover_both(self,word,f,g,flags,w,mu):
        K,mm = self.K,self.mm
        n,s,t,d = len(mu),self.s,self.t,self.d
        nu = mu - self.N
        ga = np.array([mm(v,h) for v,h in zip(self.Vi,word)])
        same(g,ga,'good fibers')
        star = mm(K.VGi,ga.reshape(t,-1)).reshape(t,d,n)
        bad = K.polyeval(star,K.A)
        R = mm(K.VAi,bad.reshape(s,-1)).reshape(s*d,n)
        # Unified short inverse by tails at all budgets.
        short_flags = self.tail(R,nu)
        same(short_flags,flags,'tail all budgets')
        Fs = self.short_synth(short_flags).reshape(s,d,n)
        wg = K.mul[ga ^ K.polyeval(Fs,K.G), K.inv[K.L[K.G]][:,None,None]]
        same(mm(K.VGi,wg.reshape(t,-1)).reshape(t,d,n),w,'u by good-point division')
        # Original FULL algorithm on the same data. At saturation the
        # original identifies the word with itself, but the same algebra
        # remains valid using the chosen representative phi*w.
        lo = nu < 0
        y = zeros(self.b,n)
        if lo.any():
            for a,idx in enumerate(self.idx):
                y[idx[:,None],np.flatnonzero(lo)] = mm(self.R[a].T,mm(self.gram,bad[a][:,lo]))
        fi = self.to_flags(y)
        if (~lo).any():
            fi[:,~lo] = self.tail(R[:,~lo],nu[~lo])
        same(fi,flags,'original flags')
        Fo = mm(self.F,mm(self.Y,fi)).reshape(s,d,n)
        h = R.reshape(s,d,n) ^ Fo
        assert not h.reshape(-1,n)[np.arange(s*d)[:,None] > nu].any()
        self.nontrivial_h += int(np.count_nonzero(np.any(h != 0,axis=(0,1))))
        restored = zeros(t+s,d,n)
        restored[:t] = star
        for shift in K.chi_idx:
            restored[shift:shift+s] ^= h
        same(f,restored,'restore f')
        restored[:s] ^= Fo
        u = zeros(t,d,n)
        for i in range(t-1,-1,-1):
            u[i] = restored[i+s]
            restored[i+s] ^= u[i]
            restored[i+1] ^= u[i]
        assert not restored.any()
        same(w,u,'u by exact division')

    def all_budgets(self, batch, seed):
        N,c,b,K = self.N,self.sd,self.b,self.K
        self.high_direct = self.short_high()
        same(self.high_direct,self.Fhi,'direct high from U')
        same(self.short_synth(eye(b)),self.Fy,'short and original every basis column')
        rng = np.random.default_rng(seed+self.s*100+self.j)
        self.nontrivial_h = 0
        targets = np.append(np.arange(N+c),np.int64(10**12))
        # Independent rank count from direct ordinary-value constraints.
        profile = pivots_desc(K,self.regular)
        all_dims = np.zeros(len(targets),np.int64)
        count = 0
        for k in range(0,len(targets),batch):
            mu = targets[k:k+batch]
            n = len(mu)
            ym = (self.labels[:,None] <= mu) & (mu-N < self.labels[:,None])
            wm = np.arange(N)[:,None] <= mu-c
            dim = wm.sum(axis=0)+ym.sum(axis=0)
            rr = lambda u: (profile[:,None] <= u).sum(axis=0)+np.maximum(0,u-c+1)
            same(dim,rr(mu)-rr(mu-N),'dimension from separate local space')
            assert np.all(dim <= N)
            all_dims[k:k+n] = dim
            flags = rng.integers(0,K.q,size=(b,n),dtype=np.uint8)*ym
            w = (rng.integers(0,K.q,size=(N,n),dtype=np.uint8)*wm).reshape(self.t,self.d,n)
            word,f,g = self.encode_both(flags,w,mu)
            self.recover_both(word,f,g,flags,w,mu)
            count += n
        assert np.all(np.diff(all_dims)>=0) and all_dims[-1] == N
        first_full = int(targets[np.flatnonzero(all_dims == N)[0]])
        assert first_full == N+c-self.u-1
        self.stats.update(budgets=count,nonzero_h=self.nontrivial_h,
                          full_from=first_full,dim_at_N=int(all_dims[N]),
                          dim_before_N=int(all_dims[N-1]))
        # Exhaust every input basis vector per mu at the two smallest
        # F_16 heights, checking linear equality on the entire domain.
        exhaustive = 0
        if self.s == 4 and self.j <= 1:
            for mu0 in targets[:-1]:
                idx = np.flatnonzero((self.labels <= mu0) & (mu0-N < self.labels))
                wlen = max(0,min(N,mu0-c+1))
                n = len(idx)+wlen
                flags = zeros(b,n)
                flags[idx,:len(idx)] = eye(len(idx))
                w = zeros(N,n)
                w[:wlen,len(idx):] = eye(wlen)
                w = w.reshape(self.t,self.d,n)
                mu = np.full(n,mu0)
                word,f,g = self.encode_both(flags,w,mu)
                self.recover_both(word,f,g,flags,w,mu)
                exhaustive += n
        self.stats.update(extra_basis_vectors=int(exhaustive))

def test_case(s,H,batch,seed):
    local,K = Local(s,H),Field(s)
    node = None
    stats = []
    for j in range(H+1):
        start = monotonic()
        if j:
            local.advance()
        node = Level(K,local,node)
        node.all_budgets(batch,seed)
        stats.append(node.stats)
        print(f's={s} j={j} N={node.N} b={node.b} u={node.u} '
              f'budgets={node.stats["budgets"]} first_full={node.stats["full_from"]} '
              f'nonzero_h={node.stats["nonzero_h"]} seconds={monotonic()-start:.3f}',
              flush=True)
    return stats

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--seed',type=int,default=20270101)
    parser.add_argument('--batch',type=int,default=128)
    parser.add_argument('--small',action='store_true')
    parser.add_argument('--out',default='checks.json')
    args = parser.parse_args()
    if not __debug__ or args.batch < 1:
        raise RuntimeError('requires assertions and positive batch size')
    report = dict(python=platform.python_version(),numpy=np.__version__,seed=args.seed,
                  batch=args.batch,levels=[])
    for s,H in ([(4,3),(8,1)] if args.small else [(4,4),(8,2)]):
        report['levels'].extend(test_case(s,H,args.batch,args.seed))
    if args.out:
        assert Path(args.out).name == args.out
        Path(__file__).with_name(args.out).write_text(json.dumps(report,indent=2)+'\n',
                                                      encoding='utf8')
    print('PASS',sum(u['budgets'] for u in report['levels']),'budgets')
