#!/usr/bin/env python3
"""Rational replay of finite cal updates, no hardware, files or model involved."""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations


def edges(nodes, h, D):
    """Construct by raw guard-interval intersection and true power, not role formulas."""
    out = {x:set() for x in nodes}
    eta = h/2
    for x,y in combinations(nodes,2):
        if max(x-eta,y-eta) <= min(x+eta,y+eta):
            if x*y<0 or abs(x*x-y*y)>D:
                out[x].add(y)
                out[y].add(x)
    return out


def check_coloring(adj, palette):
    for v, near in adj.items():
        assert all(palette[v] != palette[w] for w in near)
    return len(set(palette.values()))


def two_colors(adj):
    palette = {}
    for v in adj:
        if v in palette:
            continue
        queue = deque([v]); palette[v] = 0
        while queue:
            x = queue.popleft()
            for y in adj[x]:
                if y not in palette:
                    palette[y] = 1-palette[x]
                    queue.append(y)
                elif palette[x]==palette[y]:
                    return None
    return palette


def contiguous_dp(vals, adj):
    n = len(vals)
    best = [0]+[n]*n
    for end in range(1,n+1):
        old = []
        for start in range(end-1,-1,-1):
            x = vals[start]
            if any(y in adj[x] for y in old):
                break
            old.append(x)
            best[end] = min(best[end],1+best[start])
    return best[-1]


def max_clique(adj, n):
    def has_size(candidates,needed):
        if not needed:
            return True
        for x in sorted(candidates):
            candidates.remove(x)
            if len(candidates) < needed-1:
                return False
            if has_size(candidates & adj[x],needed-1):
                return True
        return False
    for k in range(n,0,-1):
        if has_size(set(adj),k):
            return k
    return 0


def shortest_odd_cycle(adj):
    best = float("inf")
    for v in sorted(adj):
        q=deque([(v,0,0)]); seen={(v,0)}
        while q:
            x,flip,d=q.popleft()
            if d>=best:
                break
            if x==v and flip:
                best=d
                break
            for z in adj[x]:
                if (z,1-flip) not in seen:
                    seen.add((z,1-flip))
                    q.append((z,1-flip,d+1))
    return best


def replay_fixed_family():
    summaries = []
    for D,den in ((Q(1),128),(Q(1,2),256),(Q(1,4),512)):
        h=D/4
        w=D/6
        vals=[Q(i,den) for i in range(den,3*den+1)]
        adj=edges(vals+[-x for x in vals],h,D)
        assert check_coloring(adj,{x:int((abs(x)-1)//w)%3 for x in adj})==3
        assert two_colors(adj) is None
        a=2-D/8
        cover=(9-a*a)/D
        exact=-((-cover.numerator)//cover.denominator)
        finite=contiguous_dp(vals,adj)
        assert finite==exact, (D,finite,exact)
        summaries.append((str(D),len(adj),finite))
    print("fixed fixture (cap, signed grid nodes, unrestricted colors, connected positive colors):")
    for D,n,k in summaries:
        print(f"  D={D}: {n}, 3, {k}")

    cycle=[Q(j,32) for j in (83,91,85,93,87,95,89)]
    small=edges(cycle,Q(1,4),Q(1))
    assert all(small[c]=={cycle[(i+1)%7],cycle[(i-1)%7]} for i,c in enumerate(cycle))
    assert shortest_odd_cycle(small)==7 and max_clique(small,4)==2
    # Sampled full calibration band also has no triangle and shortest odd cycle 7.
    sampled=edges([Q(j,32) for j in range(32,97)],Q(1,4),Q(1))
    assert shortest_odd_cycle(sampled)==7 and max_clique(sampled,4)==2
    print("D=1: exact rational induced C7; sampled full graph clique number 2 and odd girth 7")


def replay_signed_transition():
    vals=[Q(j,16) for j in range(16,49)]
    for h in [Q(3),Q(7,2),Q(9,2)]:
        D=Q(4); adj=edges(vals+[-x for x in vals],h,D)
        # F=sqrt(5), tested directly via actual power threshold.
        regime = [Q(3),Q(7,2),Q(9,2)].index(h)
        if regime==0:
            col={x:int(x*x>5) ^ int(x<0) for x in adj}
        if regime==1:
            col={x:1 if x*x>5 else (0 if x>0 else 2) for x in adj}
        if regime==2:
            col={x:int(x*x>5)+(0 if x>0 else 2) for x in adj}
        assert check_coloring(adj,col)==2+regime
        assert max_clique(adj,4)==2+regime
        print(f"signed h={h}, D=4: exact palette and clique certify {2+regime} labels on grid")


def roles_panel():
    # Tests algebraically derived colorings against rational ground-truth graphs.
    # Continuous lower bounds do not assume any grid hits a strict overlap.
    checked=0
    for L,U in ((Q(1),Q(3)),(Q(1,2),Q(2)),(Q(3,2),Q(5,2))):
        vals=[L+(U-L)*Q(i,24) for i in range(25)]
        for h in map(Q,["0","1/8","1/4","1/2","1","3/2","2","5/2","3","4","5"]):
            for D in map(Q,["1/16","1/4","1/2","1","2","3","4","5","6","8"]):
                adj=edges(vals+[-x for x in vals],h,D)
                S=U*U-max(L,U-h)**2
                if D>=S:
                    want=1 if h<2*L else 2
                    col={x:0 if x>0 or want==1 else 1 for x in adj}
                else:
                    a=max(L,(D-h*h)/(2*h))
                    F2=a*a+D
                    if U*U-D>F2:
                        continue
                    if h-L<=0 or (h-L)**2<=F2:
                        want=2
                        col={x:int(x*x>F2) ^ int(x<0) for x in adj}
                    elif h*h<=4*F2:
                        want=3
                        col={x:1 if x*x>F2 else (0 if x>0 else 2) for x in adj}
                    else:
                        want=4
                        col={x:int(x*x>F2)+(0 if x>0 else 2) for x in adj}
                assert check_coloring(adj,col)==want
                assert max_clique(adj,4)==want
                checked+=1
    print(f"role thresholds: {checked} independent exact rational signed graphs and matching finite cliques")
    print("scope: deterministic abstract calibration, no actual physical or host result")


if __name__=="__main__":
    replay_fixed_family()
    replay_signed_transition()
    roles_panel()
