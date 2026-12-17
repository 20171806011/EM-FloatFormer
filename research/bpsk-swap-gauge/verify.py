"""Exact finite CPU oracle: XOR signs; no numerical libraries or random input."""
from itertools import product,combinations
from collections import defaultdict
from functools import lru_cache

def word(bits,edges):
    return sum((((bits>>i)^(bits>>j))&1)<<r for r,(i,j) in enumerate(edges))

def solve(n,edges,d,q):
    # arbitrary starting offset set to 1 at q. Reject contradictory loops.
    adj=[[] for _ in range(n)]
    for e,(i,j) in enumerate(edges):
        c=(d>>e)&1;adj[i].append((j,c));adj[j].append((i,c))
    a={q:1}; stack=[q]
    while stack:
        i=stack.pop()
        for j,c in adj[i]:
            val=a[i]^c
            if j not in a:a[j]=val;stack.append(j)
            elif a[j]!=val:return None
    if len(a)!=n:raise ValueError("disconnected graph outside contract")
    return a

def cutclass(a,R,k):
    if a is None:return 0
    w=sum(a[j] for j in R)
    return (int(len(R)-w<=k) | (int(w<=k)<<1))

def menu_min(m,h,edges,q,k):
    best=None
    for H in range(1<<h):
        if H.bit_count()>k or h-H.bit_count()<=k:continue
        edit=0
        for i in range(m):
            z=sum((H>>(j-m))&1 for a,j in edges if a==i)
            deg=sum(a==i for a,j in edges)
            edit+=deg-z if i==q else min(z,deg-z)
        best=edit if best is None else min(best,edit)
    return best

def all_small():
    ng=ncase=nmin=0;classes=[0]*4
    for m,h in product(range(1,4),repeat=2):
        R=list(range(m,m+h)); possible=list(product(range(m),R)); n=m+h
        for mask in range(1<<len(possible)):
            edges=[e for i,e in enumerate(possible) if mask>>i&1]
            try: solve(n,edges,0,0)
            except ValueError:continue
            ng+=1; words=[word(x,edges) for x in range(1<<n)]
            for q in range(m):
                for k in range(h+1):
                    oracle=defaultdict(int)
                    for x,delta in enumerate(words):
                        if (x>>m).bit_count()<=k:
                            oracle[delta]|=1<<((x>>q)&1)
                    mincost=min((delta.bit_count() for delta,v in oracle.items() if v==2),default=None)
                    assert menu_min(m,h,edges,q,k)==mincost
                    nmin+=1
                    for delta in range(1<<len(edges)):
                        v=cutclass(solve(n,edges,delta,q),R,k)
                        assert oracle[delta]==v
                        ncase+=1;classes[v]+=1
    return ng,ncase,nmin,classes

def full_packets():
    # Independent enumeration of BOTH raw captures instead of relative changes.
    m,h=2,3; R=list(range(2,5)); edges=list(product(range(2),R))
    table=defaultdict(int)
    for x,x2 in product(range(32),repeat=2):
        kmin=((x^x2)>>m).bit_count()
        for k in range(kmin,h+1):
            for q in range(m):
                table[word(x,edges),word(x2,edges),q,k]|=1<<(((x^x2)>>q)&1)
    # Failing per-capture parity gives empty support even if delta fits!
    # Restrict this comparison to individually attainable old waveforms.
    old=set(word(x,edges) for x in range(32))
    cnt=0
    for y,y2,q,k in product(sorted(old),range(1<<len(edges)),range(m),range(h+1)):
        assert table[y,y2,q,k]==cutclass(solve(m+h,edges,y^y2,q),R,k)
        cnt+=1
    return cnt

def bisect_test():
    ng=0;nassign=0
    for s in (1,2):
        n=2*s; pairs=list(combinations(range(n),2))
        for graph in range(1<<len(pairs)):
            E=[e for i,e in enumerate(pairs) if graph>>i&1]; W=len(E)+2
            bis=min(sum(((H>>i)^(H>>j))&1 for i,j in E) for H in range(1<<n) if H.bit_count()==s)
            # Enumerate all physical change patterns in the *expanded* multigraph,
            # with q forced to flip. Its alternative has >s receiver changes.
            m=len(E)+1
            def physical_edit(X,H):
                return (W*sum((1^((H>>j)&1)) for j in range(n))+(1^((H>>n)&1))
                       +sum((((X>>i)&1)^((H>>j)&1))+(((X>>i)&1)^((H>>l)&1)) for i,(j,l) in enumerate(E)))
            best=None
            for X in range(1<<len(E)):
                for H in range(1<<(n+1)):
                    if H.bit_count()>s:continue
                    nassign+=1
                    v=physical_edit(X,H)
                    best=v if best is None else min(v,best)
            assert best==W*s+1+bis
            ng+=1
    return ng,nassign

def witness():
    m=2;h=3;R=list(range(2,5));edges=list(product(range(m),R))
    qflip=word(1,edges);otherflip=word(2,edges)
    assert qflip.bit_count()==otherflip.bit_count()==3
    assert cutclass(solve(5,edges,qflip,0),R,1)==2
    assert cutclass(solve(5,edges,otherflip,0),R,1)==1
    assert cutclass(solve(5,edges,1,0),R,1)==0 # parity-inconsistent hybrid
    m=2;h=4;R=list(range(2,6));e=list(product(range(m),R))
    d=word(1|(3<<2),e)
    assert cutclass(solve(6,e,d,0),R,1)==0
    assert cutclass(solve(6,e,d,0),R,2)==3
    return qflip,otherflip,d
if __name__=="__main__":
    ng,n,nd,cls=all_small()
    print("connected simple bipartite supports (1..3 payload/1..3 receivers):",ng)
    print("delta/target/budget checks:",n,"; counts [unsupported,unchanged-only,flip-only,both]:",cls)
    print("min-edit optimization checks against literal waveform-support oracle:",nd)
    print("full ordered packet-pair/target/budget checks, including illegal second endpoints:",full_packets())
    print("all labelled 2/4-vertex bisection graphs and enumerated physical changes:",bisect_test())
    print("matched K2,3 flip-only/unchanged-only edge masks then K2,4 budget-switch mask:",witness())
