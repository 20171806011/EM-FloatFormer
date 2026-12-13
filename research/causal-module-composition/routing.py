"""Single entry, no hidden exit, multiple hard budgets.

Synthesize a writer AND decoder. Search over sets of compatible resource levels,
not policies. All flows and capacities are exact, including cases where some
mass cannot be matched. No third-party dependencies.
"""
from collections import deque
from itertools import product, combinations
from fractions import Fraction as Q
import oracle
import pricing


def le(a,b):
    return all(x <= y for x,y in zip(a,b,strict=True))


def schedule(c):
    """Distinct nonempty joins, retaining only those with nonempty upper cone."""
    states = set()
    for item in c:
        states |= {tuple(map(max,item,old)) for old in states}
        states.add(item)
    return tuple(t for t in sorted(states) if any(le(t,s) for s in c))


def connect(c, ceilings):
    return tuple(tuple(s for s,y in enumerate(c)
                       if any(le(x,t) and le(t,y) for t in ceilings)) for x in c)


def route(p, edges):
    """Augmenting paths on the bipartite network. The residual reachable set supplies
    a cut whose deficit equals the unmatched mass. Extra mass is sent along allowed edges.
    """
    n = len(p)
    if not all(edges):
        return None
    source, sink, dim = 2*n, 2*n+1, 2*n+2
    residual = [[Q(0)]*dim for _ in range(dim)]
    for i,row in enumerate(edges):
        residual[source][i] = residual[n+i][sink] = p[i]
        for j in row:
            residual[i][n+j] = Q(2)  # bigger than total possible flow
    matched = Q(0)
    while True:
        parent = {source:None}
        q = deque([source])
        while q:
            i = q.popleft()
            for j,remaining in enumerate(residual[i]):
                if remaining and j not in parent:
                    parent[j] = i
                    q.append(j)
        if sink not in parent:
            break
        path = []
        v = sink
        while v != source:
            path.append((parent[v],v))
            v = parent[v]
        amount = min(residual[u][v] for u,v in path)
        assert amount > 0
        for u,v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
        matched += amount
    cut = tuple(i for i in range(n) if i in parent)
    hood = sorted({s for i in cut for s in edges[i]})
    loss = sum(p[i] for i in cut) - sum(p[j] for j in hood)
    assert loss == 1-matched
    flow = [[residual[n+j][i] for j in range(n)] for i in range(n)]
    for i, row in enumerate(flow):
        row[edges[i][0]] += p[i]-sum(row)
        assert min(row)>=0 and sum(row)==p[i] and all(not x or j in edges[i] for j,x in enumerate(row))
    q = [sum(col) for col in zip(*flow, strict=True)]
    assert sum(abs(a-b) for a,b in zip(p,q,strict=True))/2 == loss
    return {"loss":loss,"cut":cut,"neighbors":hood,"flow":flow,"delivered":q}


def implement(p,c,T,cert):
    n,m = len(p),len(T)
    left = [[Q(0)]*m for _ in range(n)]
    right = [[Q(0)]*n for _ in range(m)]
    for i,row in enumerate(cert["flow"]):
        for j,w in enumerate(row):
            if w:
                a = next(a for a,t in enumerate(T) if le(c[i],t) and le(t,c[j]))
                left[i][a] += w
                right[a][j] += w
    F = [[u/p[i] for u in row] for i,row in enumerate(left)]
    G = [[v/sum(row) if sum(row) else Q(j==0) for j,v in enumerate(row)] for row in right]
    rebuilt = [sum(p[i]*F[i][a]*G[a][j] for i in range(n) for a in range(m))
               for j in range(n)]
    assert rebuilt == cert["delivered"]
    assert all(le(c[i],c[j]) for i,j,a in product(range(n),range(n),range(m))
               if F[i][a] and G[a][j])
    lp = pricing.solve([[p]],[[c]],F)
    oracle.audit_exact([[p]],[[c]],F,lp)
    assert lp["value"] == cert["loss"]
    return F,G


def optimize(p,c,m):
    assert len(p)==len(c)>0 and m>=1 and min(p)>0 and sum(p)==1
    assert all(type(x) in (int,Q) for x in p)
    assert all(type(x) is int and x>=0 for row in c for x in row)
    states = schedule(c)
    width = min(m,len(states))
    best = None
    total, possible = 0,0
    proofs = []
    # More usable endpoints only add edges. Padding to this size does not hurt.
    for subset in combinations(states,width):
        total += 1
        edges = connect(c,subset)
        cert = route(p,edges)
        if cert is None:
            proofs.append((subset,None,edges.index(())))
            continue
        possible += 1
        proofs.append((subset,cert["loss"],cert["cut"]))
        if best is None or cert["loss"] < best[0]["loss"]:
            best = (cert,subset)
    result = {"joins":states,"schedules":total,"feasible":possible,"loss":None}
    if best is not None:
        cert,T = best
        F,G = implement(p,c,T,cert)
        result.update({**cert,"levels":T,"writer":F,"decoder":G})
    return result,proofs


def check_cuts(p,c,proofs,best):
    """Independent finite oracle enumerates subsets, never augmenting paths."""
    n = len(p)
    mask_mass = [sum(p[i] for i in range(n) if bits>>i&1) for bits in range(1<<n)]
    for T,loss,witness in proofs:
        masks = [0]*n
        for i,j in product(range(n),repeat=2):
            if any(all(c[i][k]<=t[k]<=c[j][k] for k in range(len(t))) for t in T):
                masks[i] |= 1<<j
        if loss is None:
            assert not masks[witness]
            continue
        assert all(masks)
        adj = [0]*(1<<n)
        for bits in range(1,1<<n):
            last = bits & -bits
            adj[bits] = adj[bits-last] | masks[last.bit_length()-1]
        scores = [mask_mass[x]-mask_mass[y] for x,y in enumerate(adj)]
        assert max(scores)==loss==scores[sum(1<<i for i in witness)]
    assert min((q for _,q,_ in proofs if q is not None),default=None)==best


def partitions(n,m,row=(0,)):
    if len(row)==n:
        yield row
    else:
        for u in range(min(m,max(row)+2)):
            yield from partitions(n,m,row+(u,))


def physical_menus(p,c,F):
    """Each action s is priced B-c[s]. U is the known set of failed actions.
    Check actual bills on every possible old row. Minimize separately at each visible code.
    """
    n,m = len(p),len(F[0])
    B = tuple(map(max,zip(*c,strict=True)))
    rights = []
    for z in range(m):
        rules = [s for s in range(n) if all(c[r][d]+B[d]-c[s][d] <= B[d]
                 for r in range(n) if F[r][z] for d in range(len(B)))]
        if not rules:
            return None,0
        rights.append(rules)
    w = [sum(p[r]*F[r][a] for r in range(n)) for a in range(m)]
    count,excess = 0,Q(0)
    for bits in range(1<<n):
        bad = {i for i in range(n) if bits>>i&1}
        if any(le(c[i],c[j]) and j not in bad for i in bad for j in range(n)):
            continue
        count += 1
        risk = sum(w[z] for z,options in enumerate(rights) if all(s in bad for s in options))
        full = sum(p[i] for i in bad)
        excess = max(excess,risk-full)
    return excess,count


def fork():
    p = tuple(Q(x,12) for x in (2,3,1,1,3,1,1))
    c = ((0,0),(1,0),(2,0),(3,0),(0,1),(0,2),(0,3))
    all_widths = []
    for m in range(1,8):
        result,proofs = optimize(p,c,m)
        check_cuts(p,c,proofs,result["loss"])
        if result["loss"] is not None:
            actual,count = physical_menus(p,c,result["writer"])
            assert actual==result["loss"] and count==17
        all_widths.append((m,result["loss"],result["schedules"],result["feasible"]))
        if m == 4:
            focus = result
    assert focus["loss"] == Q(1,6)
    det = []
    inspected = 0
    for labels in partitions(7,4):
        inspected += 1
        price,_ = physical_menus(p,c,pricing.deterministic(labels))
        if price is not None:
            det.append((price,labels))
    assert min(det)[0]==Q(1,4)
    Fsplit = list(pricing.deterministic((0,0,1,1,2,3,3)))
    Fsplit[0] = (Q(1,2),Q(0),Q(1,2),Q(0))
    assert physical_menus(p,c,Fsplit)==(Q(1,6),17)
    return {"start":p,"cost":c,"optimum_four":focus,"all_widths":all_widths,
            "partitions":inspected,"feasible_partitions":len(det),"best_deterministic":min(det),
            "upward_tests":17,"hand_split":Fsplit}


def synthetic_join():
    c = ((1,0),(0,1),(2,1),(1,2),(2,2))
    p = (Q(1,5),)*5
    sol,proofs = optimize(p,c,2)
    check_cuts(p,c,proofs,sol["loss"])
    restricted = min(v for T,v,_ in proofs if v is not None and set(T).issubset(c))
    assert sol["loss"]==Q(2,5) and restricted==Q(3,5)
    assert (1,1) in sol["levels"] and (1,1) not in c
    return {"original":p,"bills":c,"unrestricted":sol,"observed_levels_only":restricted,
            "all_lower_certificates":proofs}


def varied():
    import random
    from hashlib import sha256
    gen = random.Random(47251)
    profiles, count, menus = [], 0, 0
    for _ in range(100):
        n, d = gen.randrange(1,7),gen.randrange(1,4)
        weights = [gen.randrange(1,21) for _ in range(n)]
        p = tuple(Q(x,sum(weights)) for x in weights)
        c = tuple(tuple(gen.randrange(4) for _ in range(d)) for _ in range(n))
        width = gen.randrange(1,min(n,3)+1)
        best,cuts = optimize(p,c,width)
        expected = best["loss"]
        check_cuts(p,c,cuts,expected)
        count += len(cuts)
        if expected is not None:
            got,tested = physical_menus(p,c,best["writer"])
            menus += tested
            assert got==expected
        profiles.append((p,c,width,expected))
    return {"instances":len(profiles),"total_schedules":count,
            "infeasible":sum(x[-1] is None for x in profiles),"upward_menus":menus,
            "digest":sha256(str(profiles).encode()).hexdigest()}


def run():
    return {"fork":fork(),"missing_level":synthetic_join(),"varying":varied()}
