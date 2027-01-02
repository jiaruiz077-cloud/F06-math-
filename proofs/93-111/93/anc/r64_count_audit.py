from r64_class_counts import *
cur={tuple(combinations(range(4),3))};checks=0
for n in range(4,11):
 for F in cur:
  for rootF in {rooted(F,f) for f in F}:
   true=known(rootF);outer=(0,1,2)
   for t in separating(rootF):
    cc=connected_parts(rootF,t);assert len(cc)==2
    p=next(p for p in cc if (set(outer)-set(t)) <=p);q=next(c for c in cc if c!=p)
    G={f for f in rootF if set(f)<=p|set(t)}|{t};H={f for f in rootF if set(f)<=q|set(t)}|{t}
    assert (known(rooted(G,outer)) and known(rooted(H,t)))==true
    checks+=1
 if n<10:
  nxt=set()
  for F in cur:nxt.update(extend(F))
  cur=nxt
 print('n',n,'all separator choices checked',checks,flush=True)
