"""Exact finite replay: legal coherent two-window intervention and audit ranks."""
from itertools import combinations, product
from math import comb


def waveform(ref, data):
    p = [(1,0),(0,1),(-1,0),(0,-1)]
    q = [(1,0),(-1,0),(1,0),(-1,0)]
    a,b = (-1)**ref,(-1)**data
    return tuple((a*x+b*u,a*y+b*v) for (x,y),(u,v) in zip(p,q))


states = list(product(range(2),repeat=3))
windows = {(r,u,v):(waveform(r,u),waveform(r,v)) for r,u,v in states}


def truth(rv):
    r,u,v=rv
    return r^u^v,v


def model(rv, bad=True):
    r,u,v=rv
    a,b=truth(rv)
    return a,b^(r if bad else 0)


def online(rv, touched):
    a,b=truth(rv)
    return a,b^touched


def delta(x,y):
    return tuple(a^b for a,b in zip(x,y))


def fixture():
    legal1 = ref_edits = witness1 = witness2 = 0
    controls = 0
    p=((1,0),(0,1),(-1,0),(0,-1))
    q=((1,0),(-1,0),(1,0),(-1,0))
    for s in states:
        r,u,v=s
        for w,data in zip(windows[s],(u,v)):
            projection=lambda v: sum(x*a+y*b for (x,y),(a,b) in zip(w,v))
            assert projection(p)==4*((-1)**r) and projection(q)==4*((-1)**data)
            assert sum(x*x+y*y for x,y in w)==8
        if r==0:
            assert model(s)==truth(s)
        assert online(s,0)==truth(s)
        for t in states:
            diff=sum(x!=y for x,y in zip(windows[s],windows[t]))
            assert not (s!=t and diff==0)
            if s!=t and diff==1:
                assert r==t[0]
                assert delta(model(s),model(t))==delta(truth(s),truth(t))
                for h in (0,1):
                    assert delta(online(s,h),online(t,h))==delta(truth(s),truth(t))
                    controls+=1
                # Each cited window has a lawful, non-null effect on A.
                assert truth(s)[0]!=truth(t)[0]
                legal1+=1
                witness1+=u!=t[1]
                witness2+=v!=t[2]
            if t==(1-r,u,v):
                assert diff==2
                assert delta(truth(s),truth(t))==(1,0)
                assert delta(model(s),model(t))==(1,1)
                assert delta(online(s,0),online(t,1))==(1,1)
                assert online(t,0) == truth(t) != online(t,1)
                ref_edits+=1
    assert legal1==16 and witness1==witness2==8 and ref_edits==8 and controls==32
    print(f"Legal coherent panels={len(states)}, directed realisable single-window checks={legal1}, "
          f"witness effects window1/window2={witness1}/{witness2}, "
          f"directed legal reference edits exposing collateral flip={ref_edits}, "
          f"context-preserving online delta checks={controls}")


def graph_oracle():
    n=4
    all_edges=list(combinations(range(n),2))
    cases=0
    for code in range(1<<len(all_edges)):
        E=[(u,v) for j,(u,v) in enumerate(all_edges) if code>>j&1]
        for A in range(1<<n):
            adj=[set() for i in range(n+1)]
            for u,v in E+[(u,n) for u in range(n) if A>>u&1]:
                adj[u].add(v)
                adj[v].add(u)
            allowed=[p for p in range(1<<n) if not p&A and
                     all((p>>u&1)==(p>>v&1) for u,v in E)]
            for u in range(n):
                reach={u}
                stack=[u]
                while stack:
                    for v in adj[stack.pop()]-reach:
                        reach.add(v)
                        stack.append(v)
                for v in range(n):
                    test=all((p>>u&1)==(p>>v&1) for p in allowed)
                    assert test==(v in reach)
                    if not test:
                        # Zero output and this possible bad residual fool the same audit.
                        witness=[p for p in allowed if (p>>u&1)!=(p>>v&1)]
                        assert witness
                    cases+=1
    print(f"Four vertices: {cases:,} exact audit/anchor/target queries matched exhaustive error tables")


def rank(qs):
    base={}
    for r in qs:
        while r:
            i=r.bit_length()-1
            if i not in base:
                base[i]=r
                break
            r^=base[i]
    return len(base)


def row(mon,x):
    return sum((int((x&a)==a)<<i) for i,a in enumerate(mon))


def degree_audits():
    design_count=exact_subsets=0
    for k in range(1,9):
        for d in range(k+1):
            mon=[a for a in range(1,1<<k) if a.bit_count()<=d]
            coeffs=len(mon)
            assert coeffs==sum(comb(k,j) for j in range(1,d+1))
            design=[row(mon,x)^row(mon,x&(x-1)) for x in mon]
            assert rank(design)==coeffs
            if k<=3:
                hyperedges=[(x,x|(1<<j)) for x in range(1<<k)
                            for j in range(k) if not (x>>j&1)]
                equations=[row(mon,x)^row(mon,y) for x,y in hyperedges]
                minima=len(equations)+1
                for e in range(1<<len(equations)):
                    if rank(q for j,q in enumerate(equations) if e>>j&1)==coeffs:
                        minima=min(minima,e.bit_count())
                    exact_subsets+=1
                assert minima==coeffs
            design_count+=1
    print(f"{design_count} polynomial support/rank designs through k=8; "
          f"{exact_subsets:,} exhaustive small legal reference audit menus agree with exact lower bounds")
    print("k=8: arbitrary residual needs 255 tests, degree<=1 needs 8, degree<=2 needs 36, degree<=3 needs 92")


if __name__=="__main__":
    fixture()
    graph_oracle()
    degree_audits()
