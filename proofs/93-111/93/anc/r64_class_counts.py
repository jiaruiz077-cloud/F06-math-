from r63_enum import *
from r64_h_solver import *
from itertools import permutations
import sys, time
# Nine-vertex graph with labels A,B,C,x,y,z,w,N,M -> 0..8
F9_raw=['ABC','ABx','AyC','Axy','Bzx','BNz','Cyw','CwN','BCN','zNw','xzM','xMy','yMw','zwM'];mp={v:i for i,v in enumerate('ABCxyzwNM')};F9=tuple(sorted(key(mp[v] for v in f) for f in F9_raw));O9=(0,1,2)
def rooted(F,outer):
 E=defaultdict(list)
 for a,b,c in F:
  E[key((a,b))].append(c);E[key((a,c))].append(b);E[key((b,c))].append(a)
 best=None
 for a,b,c in permutations(outer):
  dic={a:0,b:1,c:2};seen={key(outer)};q=deque([(a,b,c)])
  while q:
   a,b,c=q.popleft()
   for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
    x,y=E[key((i,j))];d=y if x==k else x;g=key((i,j,d))
    if g in seen:continue
    seen.add(g)
    if d not in dic:dic[d]=len(dic)
    q.append((j,i,d))
  v=tuple(sorted(key(dic[x] for x in f) for f in F))
  if best is None or v<best:best=v
 return best
good9=rooted(F9,O9)
def near3(F):
 E=edges(F);V=set(x for e in E for x in e)
 for e in E:
  vs=V.copy();hs=E-{e}
  while True:
   r={x for x in vs if sum(x in f for f in hs)<=3}
   if not r:break
   vs-=r;hs={f for f in hs if not (set(f)&r)}
  if not vs:return True
 return False
@lru_cache(None)
def known(rootF):
 V=sorted(set(x for f in rootF for x in f));n=len(V);outer=(0,1,2)
 if n==4:return True
 sep=separating(rootF)
 if sep:
  t=sep[0];cc=connected_parts(rootF,t);assert len(cc)==2
  a=[p for p in cc if (set(outer)-set(t))<=p];assert len(a)==1
  p=a[0];q=next(c for c in cc if c!=p)
  G={f for f in rootF if set(f)<=p|set(t)}|{t};H={f for f in rootF if set(f)<=q|set(t)}|{t}
  return known(rooted(G,outer)) and known(rooted(H,t))
 d=dc(canon(rootF))
 if d%2:return True
 if n<=8:return False # known Kleist classification (octa / 8a)
 if n==9:return rootF==good9
 if n==10:return not near3(rootF) # all formerly unresolved 14 positive; even p-order known negative
 raise ValueError()
cur={tuple(combinations(range(4),3))};rows=[]
for n in range(4,11):
 plane=0;pos=0;four=0;fpos=0
 for F in cur:
  rooted_types={rooted(F,f) for f in F}
  j=sum(known(r) for r in rooted_types)
  plane+=len(rooted_types);pos+=j
  if not separating(F):four+=len(rooted_types);fpos+=j
 print(n,'sphere',len(cur),'all plane',plane,'universal',pos,'nonuniversal',plane-pos,'4conn plane',four,'4conn universal',fpos,'4conn nonuniversal',four-fpos,flush=True)
 rows.append((n,len(cur),plane,pos,plane-pos,four,fpos,four-fpos))
 if n<10:
  nxt=set()
  for F in cur:nxt.update(extend(F))
  cur=nxt
json.dump(rows,open('r64_class_counts.json','w'))
