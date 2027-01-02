from itertools import combinations, permutations
from collections import defaultdict, Counter, deque
from functools import lru_cache
import json,time
def canon(F):
 F=tuple(sorted(tuple(sorted(f)) for f in F)); E=defaultdict(list);deg=Counter()
 for a,b,c in F:
  E[(a,b)].append(c);E[(a,c)].append(b);E[(b,c)].append(a)
 for a,b in E:deg[a]+=1;deg[b]+=1
 # min degree vector of a root triple (all orders)
 root_type=min(tuple(sorted(deg[v] for v in f)) for f in F)
 best=None
 def edge(a,b):return (a,b) if a<b else (b,a)
 for f in F:
  if tuple(sorted(deg[v] for v in f))!=root_type:continue
  for a,b,c in permutations(f):
   if (deg[a],deg[b],deg[c])!=root_type:continue
   dic={a:0,b:1,c:2}; seen={f};q=deque([(a,b,c)])
   while q:
    a,b,c=q.popleft()
    for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
     x,y=E[edge(i,j)];d=y if x==k else x
     g=tuple(sorted((i,j,d)))
     if g in seen:continue
     seen.add(g)
     if d not in dic:dic[d]=len(dic)
     q.append((j,i,d))
   key=tuple(sorted(tuple(sorted(dic[x] for x in f)) for f in F))
   if best is None or key<best:best=key
 return best
def link_cycle(F,v):
 L=defaultdict(list)
 for f in F:
  if v in f:
   x,y=(x for x in f if x!=v);L[x].append(y);L[y].append(x)
 u=min(L);a=[u];prev=None
 while True:
  x=next(x for x in L[a[-1]] if x!=prev)
  if x==u:break
  prev=a[-1];a.append(x)
 assert len(a)==len(L)
 return a
def edges(F):return {e for f in F for e in combinations(f,2)}
def separating(F):
 E=edges(F);V=sorted({x for f in F for x in f});fs=set(F)
 return [t for t in combinations(V,3) if t not in fs and all(e in E for e in combinations(t,2))]
def connected_parts(F,t):
 E=edges(F);V={x for f in F for x in f}-set(t);out=[]
 while V:
  w=V.pop();c={w};q=[w]
  for u in q:
   for v in list(V):
    if tuple(sorted((u,v))) in E: V.remove(v);c.add(v);q.append(v)
  out.append(c)
 return out
@lru_cache(None)
def dc(F):
 V=sorted({x for f in F for x in f});n=len(V)
 if n==4:return 1
 E=edges(F);deg=Counter(x for e in E for x in e)
 # degree-3
 for v in V:
  if deg[v]==3:
   link=tuple(sorted(link_cycle(F,v)))
   G=set(f for f in F if v not in f)|{link}
   return dc(canon(G))
 # split along separating triangle
 sep=separating(F)
 if sep:
  t=sep[0];cc=connected_parts(F,t);assert len(cc)==2
  out=1
  for p in cc:
   U=p|set(t);G={f for f in F if set(f)<=U}|{t};out*=dc(canon(G))
  return out
 for v in V:
  if deg[v]==4:
   a,b,c,d=link_cycle(F,v);assert tuple(sorted((a,c))) not in E and tuple(sorted((b,d))) not in E
   H={f for f in F if v not in f}
   H1=H|{tuple(sorted(f)) for f in [(a,b,c),(a,c,d)]}
   H2=H|{tuple(sorted(f)) for f in [(a,b,d),(b,c,d)]}
   return dc(canon(H1))+dc(canon(H2))
 raise ValueError(('irreducible',n,F))
def extend(F):
 n=len(set(x for f in F for x in f));fs=set(F)
 for v in range(n):
  a=link_cycle(F,v);d=len(a)
  # split sectors; every endpoint pair, either choice is isomorphic by swapping v and n
  for i,j in combinations(range(d),2):
   G=set(fs)
   for k in range(i,j):
    e=(a[k],a[(k+1)%d]);G.remove(tuple(sorted((v,*e))));G.add(tuple(sorted((n,*e))))
   G.add(tuple(sorted((v,n,a[i]))));G.add(tuple(sorted((v,n,a[j]))))
   yield canon(G)
if __name__=='__main__':
 F0=tuple(combinations(range(4),3));cur={F0};out=[]
 for n in range(4,12):
  C4=[f for f in cur if not separating(f)]
  degrees=Counter(dc(f) for f in C4)
  print(n,len(cur),'4conn',len(C4),'complex degrees',sorted(degrees.items()),'odd',sum(v for k,v in degrees.items() if k%2), 'cache',dc.cache_info(),flush=True)
  out.append({'n':n,'count':len(cur),'four_conn':len(C4),'d_counts':sorted(degrees.items()),'spheres':[{'F':f,'d':dc(f)} for f in sorted(C4)]})
  if n<11:
   nextset=set()
   for f in cur: nextset.update(extend(f))
   cur=nextset
  with open('r63_enum.json','w') as o:json.dump(out,o)
