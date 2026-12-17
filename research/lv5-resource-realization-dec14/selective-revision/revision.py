"""Exact synthetic replay. All probabilities and update certificates are rational."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations_with_replacement, product
from math import prod
import json


def char(mask,x):
    return (-1)**((mask&x).bit_count()%2)


def density(n,coef):
    p=tuple((1+sum(v*char(s,x) for s,v in coef.items()))/Q(1<<n) for x in range(1<<n))
    assert min(p)>0 and sum(p)==1
    return p


def view(n,p,mask):
    cols=[sum(p[x] for x in range(1<<n) if x&mask==s)
          for s in range(1<<n) if s&mask==s]
    assert sum(cols)==1
    return tuple(cols)


def pack(n,views,features):
    a=len(features)
    full=(1<<a)-1
    amps=[Q(i+1,2*a*(a+1)) for i in range(a)]
    states=[]
    for mask in range(full+1):
        p=density(n,{features[i]:v for i,v in enumerate(amps) if mask>>i&1})
        states.append(tuple(view(n,p,c) for c in views))
    cuts=[sum(any(mask>>i&1 and s&c==s for i,s in enumerate(features))
              for c in views) for mask in range(full+1)]
    allcost=[[sum(old!=new for old,new in zip(states[x],states[y]))
              for y in range(full+1)] for x in range(full+1)]
    assert all(allcost[x][y]==cuts[x^y] for x in range(full+1) for y in range(full+1))
    tested=0
    peak=max(cuts[1<<i] for i in range(a))
    for b in range(len(views)+1):
        def submasks(S):
            x=S
            while x:
                yield x
                x=(x-1)&S
        for use_cost in (False,True):
            @lru_cache(None)
            def opt(remaining):
                if not remaining:
                    return 0
                return min((opt(remaining^s)+(cuts[s] if use_cost else 1)
                            for s in submasks(remaining) if cuts[s]<=b),default=10000)
            start=[(0,0)]
            dist={0:0}
            while start:
                cost,x=heappop(start)
                if dist[x]!=cost:
                    continue
                if x==full:
                    break
                for y in range(full+1):
                    c=allcost[x][y]
                    if y!=x and c<=b and (t:=cost+(c if use_cost else 1))<dist.get(y,10000):
                        dist[y]=t
                        heappush(start,(t,y))
            expected=dist.get(full,10000)
            assert min(opt(full),10000)==expected
            assert (expected<10000)==(b>=peak)
            tested+=1
    return tested


def footprint_checks():
    cases=tests=0
    for vmask in range(1,8):
        views=[k for k in range(1,4) if vmask>>(k-1)&1]
        poss=[i for i in range(1,4) if any(i&j==i for j in views)]
        for choose in range(1,1<<len(poss)):
            fs=[x for i,x in enumerate(poss) if choose>>i&1]
            tests+=pack(2,views,fs)
            cases+=1
    for vs,fs in (([3,5,6],[1,2,4]),
                  ([1,2,3,4,5,6],[1,2,4,3]),
                  ([3,6,7],[2,3,6,7]),
                  ([1,3,5,7],[1,4,5,7])):
        tests+=pack(3,vs,fs)
        cases+=1
    return dict(hypergraphs=cases,independent_graph_checks=tests)


def sources():
    ns=[]
    for r in range(2,7):
        all_results=[]
        for shared in (True,False):
            samples=0
            one_by_one=[defaultdict(Q) for _ in range(r)]
            hist=defaultdict(Q)
            Zmass=Q(1,2)
            for z in (-1,1):
                for scores in product((-1,1),repeat=r):
                    if shared and len(set(scores))!=1:
                        continue
                    marks=scores[:1] if shared else scores
                    p=Zmass*prod(Q(3,4) if y==z else Q(1,4) for y in marks)
                    for e in (-1,1):
                        pe=p*(Q(3,4) if e==z else Q(1,4))
                        hist[e]+=pe
                        for j,y in enumerate(scores):
                            for u in (-1,1):
                                one_by_one[j][e,y,u]+=pe/2
                        samples+=1
            assert hist=={-1:Q(1,2),1:Q(1,2)}
            conditional=tuple(tuple(u[e,y,b]/hist[e] for e,y,b in product((-1,1),repeat=3))
                              for u in one_by_one)
            assert all(x==tuple(Q(4+e*y,16) for e,y,b in product((-1,1),repeat=3))
                       for x in conditional)
            all_results.append(conditional)
            ns.append(dict(r=r,model='diagonal' if shared else 'full_support',
                           world_report_pairs=samples,
                           exact_peak=r if shared else 1))
        assert all_results[0]==all_results[1]
    return ns


def likelihood(x,bit,reply):
    return (1+Q(1,2)*reply*char(1<<bit,x))/2


def norm(p,w):
    return sum(v*prod(likelihood(x,i,r) for i,r in w) for x,v in enumerate(p))


def key(p,w,mask):
    return sum(v*char(mask,x)*prod(likelihood(x,i,r) for i,r in w) for x,v in enumerate(p))


def signatures(n,h,views,check_all=True):
    candidates=[s for s in range(1,1<<n) if any((s&~c).bit_count()<=h for c in views)]
    observed=[s for s in range(1,1<<n) if any(s&c==s for c in views)]
    readouts=[0]+observed
    walls=list(product(range(n),(-1,1)))
    words=[w for d in range(h+1) for w in product(walls,repeat=d)]
    # Build exact scaled integer factors (common denominator even when word lengths differ).
    rows=[tuple(char(mask,x)*prod(3 if reply==char(1<<i,x) else 1 for i,reply in w)
                for x in range(1<<n)) for w in words for mask in readouts]
    H=[[sum(row[x]*char(s,x) for x in range(1<<n)) for s in candidates]
       for row in rows]
    vectors=product((-1,1),repeat=len(candidates))
    if not check_all:
        vectors=(tuple(-1 if i==j else 1 for i in range(len(candidates)))
                 for j in range(-1,len(candidates)))
    past=defaultdict(set)
    signatures_seen=set()
    for signs in vectors:
        signkey=tuple(sum(hi*si for hi,si in zip(row,signs)) for row in H)
        prior=tuple(signs[candidates.index(s)] for s in observed)
        assert signkey not in signatures_seen
        signatures_seen.add(signkey)
        past[prior].add(signkey)
    m=len(candidates)
    if check_all:
        assert len(signatures_seen)==1<<m
        assert max(map(len,past.values()))==1<<(m-len(observed))
    # Verify the exact causal moment recurrence against direct likelihood products.
    p=density(n,{s:Q((-1)**i,2*m) for i,s in enumerate(candidates)})
    calls=0
    for w in words:
        zz=norm(p,w)
        assert zz>0
        for i,r in walls:
            for s in readouts:
                y=key(p,w,s)/zz
                ysup=key(p,w,s^(1<<i))/zz
                zsup=key(p,w,1<<i)/zz
                w1=w+((i,r),)
                assert key(p,w1,s)/norm(p,w1)==(y+Q(r,2)*ysup)/(1+Q(r,2)*zsup)
                calls+=1
    return dict(h=h,views=views,old_visible=len(observed),
                required=m,auxiliary=m-len(observed),explicit_keys=len(signatures_seen),
                directly_compared_transitions=calls)


def protected_pair():
    p=tuple(map(Q,('27/40','3/40','3/40','7/40')))
    q=p[::-1]
    priormarg=(p[2]+p[3],p[1]+p[3])
    postmarg=(q[2]+q[3],q[1]+q[3])
    report=tuple(Q(1,8)*new/old for old,new in zip(p,q))
    assert all(0<z<1 for z in report)
    assert sum(w*r for w,r in zip(p,report))==Q(1,8)
    assert tuple(8*w*r for w,r in zip(p,report))==q
    assert p[1]+p[2]==q[1]+q[2]==Q(3,20)
    assert priormarg==(Q(1,4),)*2 and postmarg==(Q(3,4),)*2
    path=((2,2),(3,2),(3,4),(5,4),(5,6),(6,6))
    assert all(sum(x!=y for x,y in zip(a,b))==1 for a,b in zip(path,path[1:]))
    for a8,b8 in path:
        a,b=Q(a8,8),Q(b8,8)
        c=(a+b-Q(3,20))/2
        temp=(1-a-b+c,b-c,a-c,c)
        assert sum(temp)==1 and min(temp)>0 and temp[1]+temp[2]==Q(3,20)
    return dict(guarded_mismatch='3/20',minimum_peak=1,exact_steps=5,
                staircase_eighths=path)


def throttle():
    count=0
    for r in range(2,6):
        for D in range(1,8):
            for eps in range(1,4):
                vals=[x for x in combinations_with_replacement(range(D+1),r)
                      if x[-1]-x[0]<=eps]
                multisets=[Counter(x) for x in vals]
                costs=[[r-sum((a&b).values()) for b in multisets] for a in multisets]
                for b in range(1,r):
                    qu=deque([(0,0)])
                    seen={0}
                    while qu:
                        i,t=qu.popleft()
                        if i==len(vals)-1:
                            break
                        for j,used in enumerate(costs[i]):
                            if used<=b and j not in seen:
                                seen.add(j)
                                qu.append((j,t+1))
                    assert i==len(vals)-1
                    formula=((r-1)//b)*((D+eps-1)//eps)+1
                    assert t==formula
                    g=[0]*r
                    for s in range(t):
                        g=g[b:]+[min(D,g[b]+eps)]*b
                        assert max(g)-min(g)<=eps
                        if s<t-1:
                            assert g[0]<D
                    assert g==[D]*r
                    count+=1
    return dict(exact_bfs_cases=count)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('leave assertions enabled')
    print(json.dumps(dict(footprints=footprint_checks(),sources=sources(),
                          memory=[signatures(3,1,[1,2,4]),signatures(3,2,[1,2,4]),
                                  signatures(4,1,[3,6,12],False)],
                          protected=protected_pair(),slack=throttle()),indent=2))
