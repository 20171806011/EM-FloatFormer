from itertools import combinations
import random,json
def masks(n,b):
  for s in range(b+1):
    for I in combinations(range(n),s): yield sum(1<<i for i in I)
def mat(m,b):
  allowed=list(masks(m,b))
  rng=random.Random(111*m+b)
  cols=[rng.randrange(1<<min(m,max(1,2*b*m.bit_length()))) for j in range(m)]
  def sig(v):
    h=0
    for j,c in enumerate(cols):
      if v>>j&1:h^=c
    return h
  if len({sig(v) for v in allowed})!=len(allowed):
    cols[:]=[1<<j for j in range(m)]
  return sig,{sig(v):v for v in allowed}
def check(n,g,d):
  st=[]; b=g
  while b:st.append(b);b//=2
  m=(n+d-1)//d
  ms=[mat(m,b) for b in st]
  bad=unsafe=safe=0
  for seed in range(8):
    rng=random.Random(seed)
    path=[]
    for b in st:
      p=list(range(n)); rng.shuffle(p)
      path.append([sum(1<<j for j in p[i:i+d]) for i in range(0,n,d)])
    for I in combinations(range(n),g):
      S=sum(1<<j for j in I); R=0; good=True
      for b,bins,(sig,decoder) in zip(st,path,ms):
        T=S&~R; good &= T.bit_count()<=b
        odd=sum(((T&g0).bit_count()%2)<<j for j,g0 in enumerate(bins))
        sketch=sig(odd)
        # Compute through legal address XORs rather than an occupancy oracle.
        for l in range(m+1):
          addresses=0
          for j,g0 in enumerate(bins):
            if sig(1<<j)>>l&1: addresses|=g0&~R
          assert (sketch>>l)&1==(addresses&S).bit_count()%2
        found=decoder.get(sketch,0)
        if good: assert found==odd
        for j,g0 in enumerate(bins):
          if found>>j&1 and (R|g0).bit_count()<=g*d:R|=g0
        assert R.bit_count()<=g*d
      safe+=good;unsafe+=not good
      if good: assert S&~R==0
      if S&~R:bad+=1
  if d==1: assert bad==0
  return dict(n=n,g=g,d=d,safe=safe,over_bound=unsafe,failure=bad)
def matches(v):
  if not v:yield ();return
  x,*w=v
  for y in w:
    for z in matches([a for a in w if a!=y]):yield ((x,y),)+z
allm=list(matches(list(range(6))))
assert len(allm)==15
for x,y in combinations(range(6),2):assert sum((x,y) in M for M in allm)==3
print(json.dumps([check(12,3,2),check(16,4,2),check(12,3,1)],sort_keys=True))
