"""Finite checks of the released timing, calibration and live-query models."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from math import comb
import json

if not __debug__:
    raise RuntimeError("Assertions must remain enabled.")


def pairs(r,s):
    return list(product(range(r),range(s)))


def feature(t,z):
    c,a=t
    return (c,a,a-c)[z]


def valid(t,task):
    c,a=t
    p,q=task
    return int(p<c and a<=q)


def vector(v):
    return {j:Q(x) for j,x in enumerate(v) if x}


def reduce_row(basis,row):
    """Exact sparse Gaussian elimination; no floating-point rank tolerance."""
    w=row.copy()
    for k,u in basis.items():
        if k not in w:
            continue
        scale=w[k]
        for j,x in u.items():
            y=w.get(j,0)-scale*x
            if y:
                w[j]=y
            else:
                w.pop(j,None)
    return w


def adjoin(basis,row):
    w=reduce_row(basis,row)
    if not w:
        return basis
    k=min(w)
    return {**basis,k:{j:x/w[k] for j,x in w.items()}}


def rank(rows):
    b={}
    for row in rows:
        b=adjoin(b,row)
    return len(b)


def diagonals(tasks):
    d=defaultdict(list)
    for p,q in tasks:
        d[q-p].append((p,q))
    return d


def dim(tasks,subset):
    return sum(min(len(u)-1,len(set(u)&set(subset))) for u in diagonals(tasks).values())


def layout(r,s):
    cells=pairs(r,s)
    tasks=pairs(r-1,s-1)
    for t,(k,diag) in product(cells,diagonals(tasks).items()):
        c,a=t
        raw=sum(valid(t,tq) for tq in diag)
        assert raw==max(k-a+c,0)-max(c+k-s+1,0)-max(k-a,0)
    for t,u in product(cells,tasks):
        c,a=t
        p,q=u
        old,cap,export,ready,target=2*p+1,2*c,2*r,2*r+2+2*a,2*r+3+2*q
        assert cap<export<ready
        assert (old<cap and ready<target)==valid(t,u)
    base={}
    for z in range(3):
        for val in sorted(set(feature(t,z) for t in cells)):
            base=adjoin(base,vector(feature(t,z)==val for t in cells))
    assert len(base)==r*s-(r-2)*(s-2)
    residual={u:reduce_row(base,vector(valid(t,u) for t in cells)) for u in tasks}
    counts=Counter()
    # Exhaust requested families via rank increment from the direct map.
    def dfs(j,used,basis):
        if j==len(tasks):
            assert len(basis)==dim(tasks,used),(r,s,used,len(basis))
            counts[len(basis)]+=1
            return
        t=tasks[j]
        dfs(j+1,used,basis)
        dfs(j+1,used+[t],adjoin(basis,residual[t]))
    dfs(0,[],{})
    assert sum(counts.values())==2**len(tasks)
    return {"base_rank":len(base),"families":sum(counts.values()),"rank_histogram":dict(counts),
            "physical_pairs":len(tasks)*len(cells),"diagonal_checks":len(cells)*(r+s-3)}


def gap(n):
    """All histograms of n observations on a single selected 3x3 table."""
    bins=defaultdict(set)
    for items in combinations_with_replacement(pairs(3,3),n):
        sig=tuple(tuple(sorted(feature(t,z) for t in items)) for z in range(3))
        bins[sig].add(sum(valid(t,(0,0)) for t in items))
    largest=max(max(g)-min(g) for g in bins.values())
    assert largest==n//3
    return dict(tables=comb(n+8,8),strata=len(bins),max_gap=str(Q(largest,n)))


def witnesses(m):
    """Same full inventory AND same route-conditional one stamp per lane."""
    pos=((0,1),(1,0),(2,2))
    neg=((0,0),(1,2),(2,1))
    worlds=[Counter(),Counter()]
    for plus in range(m):
        for inv in product(*(pos if i==plus else neg for i in range(m))):
            worlds[0][plus,inv]+=m-1
            for j in range(m):
                if j!=plus:
                    worlds[1][j,inv]+=1
    def project(world,key):
        out=Counter()
        for (j,inv),n in world.items():
            out[key(j,inv)]+=n
        return out
    def same(key):
        assert project(worlds[0],key)==project(worlds[1],key)
    same(lambda j,inv:inv)
    for modes in product(range(3),repeat=m):
        same(lambda j,inv:(j,tuple(feature(t,z) for t,z in zip(inv,modes))))
    def rate(w,pred):
        return Q(sum(n for (j,inv),n in w.items() if pred(inv[j])),sum(w.values()))
    for w in worlds:
        assert rate(w,lambda t:t[0]>0)==Q(2,3)
        assert rate(w,lambda t:t[1]<=0)==Q(1,3)
    rates=tuple(rate(w,lambda t:valid(t,(0,0))) for w in worlds)
    assert rates==(Q(1,3),Q(0))
    return dict(weighted_count_per_law=sum(worlds[0].values()),conditioned_histograms=3**m,
                valid=[str(v) for v in rates])


def minimum_span(candidates,targets):
    """Exhaust fixed small moment designs, checking all target rows simultaneously."""
    tried=0
    for n in range(len(candidates)+1):
        for ix in combinations(range(len(candidates)),n):
            tried+=1
            base={}
            for j in ix:
                base=adjoin(base,candidates[j])
            if all(not reduce_row(base,v) for v in targets):
                return n,tried
    raise AssertionError("No separating design")


def full_population(r,s):
    """Direct two-lane law, ALL states. No assumed switch basis.
    Free information: full timing law plus J crossed with any one feature
    per lane. Paid probes: prefix times differences of cut indicators,
    or prefix times one lane cut indicator. Target: selected lane's cuts.
    """
    cells=pairs(r,s)
    tasks=pairs(r-1,s-1)
    states=list(product(range(2),product(cells,repeat=2)))
    base={}
    checked=0
    for assignment in [None,*product(range(3),repeat=2)]:
        obs=defaultdict(dict)
        for ix,(j,inv) in enumerate(states):
            key=inv if assignment is None else (j,*(feature(t,z) for t,z in zip(inv,assignment)))
            obs[key][ix]=Q(1)
        for row in obs.values():
            base=adjoin(base,row); checked+=1
    def residual(fn):
        return reduce_row(base,vector(fn(j,x) for j,x in states))
    goals=[];diff=[];single=[]
    for u in tasks:
        goals.append(residual(lambda j,x:valid(x[j],u)))
        diff.append(residual(lambda j,x:(j==0)*(valid(x[0],u)-valid(x[1],u))))
        for i in (0,1):
            single.append(residual(lambda j,x:(j==0)*valid(x[i],u)))
    a,n=minimum_span(diff,goals)
    b,k=minimum_span(single,goals)
    assert a==rank(goals)==(r-2)*(s-2) and b==2*a
    return dict(states=len(states),free_rows=checked,free_rank=len(base),
                new_target_rank=rank(goals),contrast_min=a,single_lane_min=b,designs_checked=n+k)


def more_lanes(m):
    """Test the paid moments on a restricted set of legal invisible variations.
    Every trial here uses 3x3 clocks, a single nontrivial task. Perturb a
    single lane on the six cells and compensate at the reference route.
    """
    pos=((0,1),(1,0),(2,2))
    neg=((0,0),(1,2),(2,1))
    dirs=list(product(range(m-1),range(m)))
    def variation(func):
        row=[]
        for i,ell in dirs:
            delta=0
            for j,sgn in ((i,1),(m-1,-1)):
                for t in pos+neg:
                    vals=[(0,0)]*m
                    vals[ell]=t
                    delta+=sgn*(1 if t in pos else -1)*func(j,vals)
            row.append(delta)
        return vector(row)
    def g(x,i):
        return valid(x[i],(0,0))
    goal=variation(lambda j,x:g(x,j))
    diff=[];single=[]
    for k in range(m-1):
        diff.append(variation(lambda j,x:(j<=k)*(g(x,k)-g(x,k+1))))
        for i in range(m):
            single.append(variation(lambda j,x:(j<=k)*g(x,i)))
    a,n=minimum_span(diff,[goal])
    b,k=minimum_span(single,[goal])
    assert a==m-1 and b==2*(m-1)
    mat=[vector(goal.get(t*m+i,0) for i in range(m)) for t in range(m-1)]
    assert rank(mat)==m-1
    return dict(contrast_min=a,single_lane_min=b,rank_on_legal_perturbations=rank(mat),designs=n+k)


def live(m):
    """Exhaust binary decision policies by reachable sets and fixed query submenus."""
    states=list(product(range(m),product(range(2),repeat=2*m)))
    full=(1<<len(states))-1
    def mask(test):
        return sum(1<<i for i,(j,x) in enumerate(states) if test(j,x))
    good=mask(lambda j,x:x[2*j] and x[2*j+1])
    tests=[mask(lambda j,x:j<=t) for t in range(m-1)]
    tests+=[mask(lambda j,x:x[k]) for k in range(2*m)]
    @lru_cache(None)
    def rec(roster):
        if not (roster & good) or not (roster & (full^good)):
            return 0
        return 1+min(max(rec(a),rec(roster^a)) for q in tests
                     if (a:=q&roster) and a!=roster)
    adaptive=rec(full)
    # Signatures agreeing on every paid bit have to agree on the target.
    profiles=[sum(1<<h for h,q in enumerate(tests) if q>>i&1) for i in range(len(states))]
    positives=[p for i,p in enumerate(profiles) if good>>i&1]
    negatives=[p for i,p in enumerate(profiles) if not (good>>i&1)]
    clashes={p^q for p in positives for q in negatives}
    fixed=min(s.bit_count() for s in range(1<<len(tests)) if all(s&e for e in clashes))
    assert fixed==3*m-1 and adaptive==(m-1).bit_length()+2
    return dict(states=len(states),reachable_subproblems=rec.cache_info().currsize,
                fixed_menus=1<<len(tests),fixed=fixed,adaptive=adaptive)


def main():
    print(json.dumps({
       "grids":{f"{r}x{s}":layout(r,s) for r,s in product(range(2,6),repeat=2)},
       "three_by_three_histograms":{n:gap(n) for n in range(1,10)},
       "matched_laws":{m:witnesses(m) for m in range(2,6)},
       "two_lane_direct_span":{f"3x{s}":full_population(3,s) for s in (3,4)},
       "more_lanes_restricted_span":{m:more_lanes(m) for m in (3,4)},
       "live":{m:live(m) for m in range(1,5)}
    },indent=2,sort_keys=True))


if __name__=="__main__":
    main()
