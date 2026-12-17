"""Exact finite structural checks. No empirical data, training or model files."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
import json
from heapq import heappop,heappush


def distances(n, arcs):
    if all(c>=0 for _,_,c in arcs):
        outgoing=[[] for _ in range(n)]
        for u,v,c in arcs:
            outgoing[u].append((v,F(c)))
        d=[]
        for u in range(n):
            w=[None]*n
            w[u]=F(0)
            Q=[(F(0),u)]
            while Q:
                a,v=heappop(Q)
                if a!=w[v]:
                    continue
                for j,c in outgoing[v]:
                    b=a+c
                    if w[j] is None or b<w[j]:
                        w[j]=b
                        heappush(Q,(b,j))
            d.append(w)
        return d
    d=[[F(0) if i==j else None for j in range(n)] for i in range(n)]
    for u,v,c in arcs:
        if d[u][v] is None or c<d[u][v]:
            d[u][v]=F(c)
    for j in range(n):
        for i in range(n):
            if d[i][j] is not None:
                for k in range(n):
                    if d[j][k] is not None:
                        x=d[i][j]+d[j][k]
                        if d[i][k] is None or x<d[i][k]:
                            d[i][k]=x
    if any(d[i][i]<0 for i in range(n)):
        return None
    return d


def choose(d, lo, hi):
    if d is None:
        return None
    n=len(d)
    inc=[min(hi[u]+d[u][v] for u in range(n) if d[u][v] is not None)
         for v in range(n)]
    if any(i<v for i,v in zip(inc,lo)):
        return None
    assert all(a<=z<=b for a,b,z in zip(lo,hi,inc))
    assert all(inc[j]-inc[i]<=d[i][j]
               for i in range(n) for j in range(n) if d[i][j] is not None)
    return inc


def min_unclipped(d,a):
    assert d is not None
    r=max(F(0),max((a[j]-a[i]-d[i][j])/2
                   for i in range(len(a)) for j in range(len(a)) if d[i][j] is not None))
    u=choose(d,[t-r for t in a],[t+r for t in a])
    assert u is not None and max(abs(x-y) for x,y in zip(a,u))==r
    return r,u


def ordinal_input(scores, pairs, slow=0, fast=None):
    keys=sorted(set(scores)); ix={v:i for i,v in enumerate(keys)}
    arcs=[]
    for i,(x,y) in enumerate(zip(keys,keys[1:])):
        arcs.append((i+1,i,-slow*(y-x)))
        if fast is not None:
            arcs.append((i,i+1,fast*(y-x)))
    for a,b,e in pairs:
        i,j=ix[scores[a]],ix[scores[b]]
        arcs.extend([(i,j,e),(j,i,e)])
    return keys,ix,arcs


def compare(actual, scores, equiv, slow=0, fast=None):
    key,ix,arcs=ordinal_input(scores,equiv,slow,fast)
    d=distances(len(key),arcs)
    assert d is not None and len(actual)==len(key)
    expected=[dict(zip(scores,actual))[s] for s in key]
    delta,_=min_unclipped(d,expected)
    g=choose(d,[max(F(1,16),v-delta) for v in expected],[min(F(15,16),v+delta) for v in expected])
    assert g is not None
    assert all(abs(g[ix[scores[a]]]-g[ix[scores[b]]])<=eta for a,b,eta in equiv)
    return delta,g


def interval_audit():
    n=3
    target_ranges=[(0,0),(1,1),(2,2),(0,1),(1,2),(0,2)]
    V=range(n)
    pairs=[(0,1),(1,0),(1,2),(2,1)]
    checks_bad=good=tests=0
    for ss in product([-2,-1,0,1,2,None],repeat=4):
        A=[(u,v,c) for (u,v),c in zip(pairs,ss) if c is not None]
        d=distances(n,A)
        if d is None:
            checks_bad+=1
        for ivs in product(target_ranges,repeat=n):
            lo,hi=zip(*ivs)
            result=choose(d,lo,hi)
            brute=any(all(zz[v]-zz[u]<=c for u,v,c in A)
                       for zz in product(*[range(x,y+1) for x,y in ivs]))
            assert (result is not None)==brute
            assert result is None or all(t.denominator==1 for t in result)
            good+=brute; tests+=1
    # Mixed directed constraints can be jointly infeasible without a local two-cycle.
    cyc=[(0,1,0),(1,2,-1),(2,0,0)]
    assert distances(3,cyc) is None
    assert all(distances(3,[e for j,e in enumerate(cyc) if j!=i]) is not None for i in V)
    return dict(graph_cases=6**4,negative_cycle_graphs=checks_bad,
                bounded_integer_feasibility_checks=tests,feasible=good)


def ladder(n):
    g=F(1,4*(n-1))
    p=[F(5,8)+i*g for i in range(n)]
    r=[2*i+1 for i in range(n)]
    s=[v+3 for v in r]
    # Entire experiment balanced: equally many mirrored negative-score histories.
    q=p+p+[1-x for x in p]+[1-x for x in p]
    z=r+s+[-v for v in r]+[-v for v in s]
    assert sum(q)==2*n and all((m>F(1,2))==(u>0) for m,u in zip(q,z))
    for i in [0,n]:
        for u,v in combinations(sorted(zip(z[i:i+n],q[i:i+n])),2):
            assert u[1]<v[1]
    maxraw=max(x-y for a,x in zip(z,q) for b,y in zip(z,q) if a<b)
    assert maxraw==g
    o=[]
    for eps in [F(0),g/3,g/2,g,2*g]:
        eq=[(i,i+n,eps) for i in range(n)]+[(2*n+i,3*n+i,eps) for i in range(n)]
        d,out=compare(q,z,eq)
        assert d==max(g,F(1,4)-(n-2)*eps)/2
        f=min(g,eps)
        x=p[0]+(F(1,4)-n*f)/2
        aa=[x+i*f for i in range(n)]
        bb=[a+f for a in aa[:-1]]+[aa[-1]]
        aa[0]=max(aa[0],p[0]-g/4)
        w=aa+bb+[1-a for a in aa]+[1-b for b in bb]
        assert all(ra>=rb or a<=b for ra,a in zip(z,w) for rb,b in zip(z,w))
        assert all(abs(w[i]-w[j])<=cap for i,j,cap in eq)
        assert max(abs(a-b) for a,b in zip(w,q))==d
        assert all((v>F(1,2))==(raw>0) for v,raw in zip(w,z))
        o.append(dict(equivalence_tolerance=str(eps),minimax_probability_error=str(d)))
    avg=sum((a-F(3,4))**2 for a in p)/n
    assert avg==F(n+1,192*(n-1))
    return dict(levels_per_polarity=n,largest_raw_inversion=str(g),worst_brier_exact_invariance='1/64',
                mean_brier_exact_invariance=str(avg),frontier=o)


def paired_world(mode):
    Q=defaultdict(F)
    for u,v,y,e in product([0,1],repeat=4):
        r=F(1,4) if mode==0 else [F(1,16),F(7,16)][u]
        mass=(r if e else 1-r)/8
        Q[(u,v,y,y^e)]+=mass
    assert sum(Q.values())==1
    dec_truth=defaultdict(F); cache_path=defaultdict(F)
    post={}
    accuracy=[]
    for e in [0,1]:
        d=defaultdict(F)
        for (u,v,y,a),mass in Q.items():
            d[(u if not e else v,y,a)]+=mass
        gap=F(0)
        for u,a in product([0,1],repeat=2):
            m=d[(u,0,a)]+d[(u,1,a)]
            post[e,u,a]=p=d[(u,1,a)]/m
            assert F(0)<p<F(1) and (p>F(1,2))==bool(a)
            for t in [F(9,20),F(1,2),F(11,20)]:
                assert (p>t)==bool(a)
            g= F(3,4) if a else F(1,4)
            gap+=m*(p-g)**2
        accuracy.append(gap)
    for (u,v,y,a),mass in Q.items():
        dec_truth[(y,a,a,a^1,a^1)]+=mass   # target flip holds same errors
        cache_path[(u,v,a)]+=mass
    assert len(Q)==16 and all(p>0 for p in Q.values())
    # Environment-0 intervals connect all same-decision states via full support of U_1.
    w=max(abs(a-(F(3,4) if j else F(1,4))) for (_,_,j),a in post.items())
    return dec_truth,cache_path,dict(mode=mode,output_disagreement_either_environment=0,
      avg_brier_excess=str(sum(accuracy)/2),minimax_calibration_error=str(w),
      posterior_env0=[str(post[(0,u,1)]) for u in range(2)],
      posterior_env1=[str(post[(1,u,1)]) for u in range(2)])


def greedy(lo,hi):
    n=len(lo)
    L=[max(lo[:i+1]) for i in range(n)]
    U=[min(hi[i:]) for i in range(n)]
    if any(a>b for a,b in zip(L,U)):
        return None
    b=0; runs=[]
    while b<n:
        end=max([j for j in range(b,n) if L[j]<=U[b]])
        runs.append((b,end,L[end]))
        b=end+1
    return runs


def levels_audit():
    cases=[(0,0),(1,1),(2,2),(0,1),(1,2),(0,2)]
    checks=feasible=0
    for h in product(cases,repeat=5):
        l,r=zip(*h)
        q=greedy(l,r)
        valid=[len(set(vals)) for vals in product(*[range(u,v+1) for u,v in h])
               if list(vals)==sorted(vals)]
        assert bool(valid)==(q is not None)
        assert not valid or len(q)==min(valid)
        checks+=1; feasible+=bool(valid)
    return dict(checks=checks,feasible=feasible)


def main():
    assert __debug__
    x,y,e0=paired_world(0); u,v,e1=paired_world(1)
    assert x==u and y==v and e1['avg_brier_excess']=='9/512'
    print(json.dumps(dict(intervals=interval_audit(),cap=levels_audit(),
      words=[ladder(n) for n in (2,3,8,32,101)],
      observational_equivalence=[e0,e1],
      path_tests=dict(identical_decision_truth_path=True,identical_raw_cache_path_law=True)),
      indent=2,sort_keys=True))


if __name__=='__main__':
    main()

