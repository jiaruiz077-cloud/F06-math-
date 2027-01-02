"""P08/1 direct rational verifier. Python 3.9+ standard library only.
Usage: python -B verify.py [--full] [--negative] [--prior] [--fixed]
No dependency on the search, paper, a linear solver or the local archive.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip, hashlib, json

ROOT = Path(__file__).resolve().parent

def require(test, message):
    if not test:
        raise ValueError(message)

def matrix(obj, rows, cols):
    d, a = obj
    require(type(d) is int and d > 0, "denominator")
    require(type(a) is list and len(a) == rows, "row count")
    for r in a:
        require(type(r) is list and len(r) == cols, "column count")
        require(all(type(x) is int for x in r), "noninteger entry")
    return d, a

def orient(a, b, c, d):
    x, y, z = tuple(b[i]-a[i] for i in range(3))
    u, v, w = tuple(c[i]-a[i] for i in range(3))
    l, m, n = tuple(d[i]-a[i] for i in range(3))
    return x*(v*n-w*m) - y*(u*n-w*l) + z*(u*m-v*l)

def rank_four(rows):
    require(any(orient(*four) for four in combinations(rows,4)), "lower dimension")

def hull(rows, h):
    # An independent convex-hull check. A nonvertex lies in a tetrahedron
    # of OTHER points. The barycentric numerators are oriented determinants.
    pts = [tuple(x[:3]) for x in rows]
    indices = set(range(len(pts)))
    boundary = set()
    for tri in combinations(pts, 3):
        vals = [orient(*tri, x) for x in pts]
        if any(vals) and min(vals)*max(vals) == 0:
            boundary.update(i for i, v in enumerate(vals) if v == 0)
    extreme = set(indices)
    full = False
    for ids in combinations(range(len(pts)), 4):
        simplex = [pts[i] for i in ids]
        vol = orient(*simplex)
        if not vol:
            continue
        full = True
        for j in extreme.difference(ids):
            if all(vol*orient(*(simplex[:a]+[pts[j]]+simplex[a+1:])) >= 0
                   for a in range(4)):
                extreme.remove(j)
    require(full, "upper dimension")
    require(len(extreme) == h and extreme == boundary, "upper H,B")
    return sorted(extreme)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def best(rows, acts):
    return sum(max(dot(x,u) for u in acts) for x in rows)

def check(doc, flag, h, change_prior=False):
    n, m = 11, 11 if flag == "fixed" else 35-h
    require(doc["format"] == "P08/1" and doc["family"] == flag and
            type(doc["h"]) is int and type(doc["m"]) is int and
            (doc["h"],doc["m"]) == (h,m), "case identity")
    p,P = matrix(doc["P"], n, 4)
    q,Q = matrix(doc["Q"], m, 4)
    u,U = matrix(doc["U"], m, 4)
    for d,rows in ((p,P),(q,Q)):
        require(len(set(map(tuple,rows))) == len(rows), "repeated posterior")
        require(all(sum(r)==d and min(r)>0 for r in rows), "posterior")
        require(all(4*sum(c)==d*len(rows) for c in zip(*rows)), "mean")
    require(all(0<=x<=u for r in U for x in r), "payoff range")
    vertices = hull(P,h)
    rank_four(Q)
    if change_prior:
        # pi=(1,2,3,4)/10, alpha=1/5, b=pi-alpha*(1/4,...,1/4).
        b = [1,3,5,7]  # numerator over 20
        def move(rows,d):
            return [[4*x+d*b[j] for j,x in enumerate(r)] for r in rows]
        P,Q = move(P,p),move(Q,q)
        p,q = 20*p,20*q
        U = [[20*u+20*x-dot(b,r) for x in r] for r in U]
        u = 40*u
        for d,rows in ((p,P),(q,Q)):
            require(all(sum(r)==d and min(r)>0 for r in rows), "moved row")
            require(all(10*sum(c)==len(rows)*d*(i+1)
                        for i,c in enumerate(zip(*rows))), "moved mean")
        require(all(0<=x<=u for r in U for x in r), "moved payoff")
        require(vertices==hull(P,h), "moved hull")
        rank_four(Q)
    gap = F(best(Q,U),m*q*u)-F(best(P,U),n*p*u)
    require(gap>0, "no strict reversal")
    pairs = set(combinations(range(m),2))
    count = 0
    least = F(1)
    for i,j,mat in doc["K"]:
        require(type(i) is int and type(j) is int and (i,j) in pairs, "pair label")
        pairs.remove((i,j))
        d,K = matrix(mat,m-1,n)
        z = min(map(min,K))
        require(z>0 and all(sum(c)==d for c in zip(*K)), "kernel")
        least = min(least,F(z,d))
        for row,s in zip(K,(s for s in range(m) if s!=j)):
            for a,col in enumerate(zip(*P)):
                target = Q[s][a]+(Q[j][a] if s==i else 0)
                require(m*q*dot(row,col)==n*p*d*target, "merge identity")
                count += 1
    require(not pairs and count==m*(m-1)//2*(m-1)*4, "incomplete pair list")
    return gap,vertices,least,count

def mutations(raw, flag):
    # Corrupt only copies in memory. No saved inputs are changed.
    for j,reason in enumerate(("no strict reversal","incomplete pair list","kernel",
                               "pair label","merge identity","upper H,B","posterior",
                               "repeated posterior","denominator","noninteger entry","lower dimension")):
        x = json.loads(raw)
        if j == 0: x["U"][1] = [[0]*4 for _ in x["U"][1]]
        if j == 1: x["K"].pop()
        if j == 2: x["K"][0][2][1][0][0] = 0
        if j == 3: x["K"][1] = x["K"][0]
        if j == 4: x["P"][1].reverse()
        if j == 5: x["h"] = 5
        if j == 6: x["Q"][1][0][0] = 0
        if j == 7: x["P"][1][0] = x["P"][1][1][:]
        if j == 8: x["U"][0] = 0
        if j == 9: x["U"][1][0][0] = True
        if j == 10:
            m = x["m"]
            x["Q"] = [4*m, [[m+r,m-r,m,m] for r in range(1-m,m,2)]]
        try:
            if j==5:
                hull(x["P"][1],5)
            else:
                check(x,flag,4)
        except ValueError as err:
            require(str(err)==reason,"wrong rejection: "+str(err))
        else:
            raise ValueError("accepted corruption "+str(j))
    return 11

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for f in ("full","negative","prior","fixed"):
        ap.add_argument("--"+f,action="store_true")
    args = ap.parse_args()
    bad = moved = 0
    for flag in (["fixed"] if args.fixed else ["fixed","open"]):
        pairs = eqs = 0
        for h in range(4,12):
            name = f"{flag}-{h:02d}.json.gz"
            data = (ROOT/"cases"/name).read_bytes()
            raw = gzip.decompress(data)
            x = json.loads(raw)
            g,V,z,c = check(x,flag,h)
            pairs += len(x["K"])
            eqs += c
            # A rigorous two-digit interval expressed as an integer floor.
            digits = 0
            while g*10**digits < 10:
                digits += 1
            print(flag,h,x["m"],"floor(gap*10^%d)=%d"%(digits,g*10**digits),
                  "ranks=4/4","vertices",*V,"checks",c)
            if args.full:
                print("gap",g,"\nmin_kernel",z,"\nsha256",hashlib.sha256(data).hexdigest())
            if args.prior:
                g2,V2,_,c2 = check(x,flag,h,True)
                require(10*g2==g and V2==V and c==c2, "prior transport")
                moved += 1
            if h==4 and args.negative:
                bad += mutations(raw,flag)
        require((pairs,eqs)==((440,17600) if flag=="fixed" else (2936,315752)), "totals")
        print("PASS",flag,"pairs",pairs,"scalar identities",eqs)
    print("PASS prior transports",moved,"corruptions rejected",bad)

if __name__ == "__main__":
    main()
