"""Standard library only. Exact full-board oracle and integer-scaled path tests."""
from itertools import accumulate, combinations, product
from functools import lru_cache
from math import comb, lcm
from random import Random
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def bit(i):
    return 1 << i


def lit(i, sign):
    return bit(2*i+int(sign > 0))


def panel(word):
    return sum(lit(i, s) for i, s in enumerate(word) if s)


def dist(x,y):
    return (x^y).bit_count()


def cum(slots):
    return tuple(accumulate(slots,initial=0))


def clear_first(x,y,cap):
    # A canonical shortest path, never using the unknown actual target.
    for _ in range(cap):
        change = (x & ~y) or (y & ~x)
        if not change:
            break
        x ^= change & -change
    return x


def scenarios(k):
    main = 4*k
    for s,c in product((-1,1),repeat=2):
        for r in range(k+1):
            for E in combinations(range(main),r):
                w = tuple(-s if i in E else s for i in range(main)) + (c,)*(main+1)
                p = (0,)*k+(int(s>0),)+(0,)*(2*k-1)+(int(c>0),)
                p += tuple(int(i in E) for i in range(main))+(0,)*(4*k)
                assert len(w)==8*k+1 and len(p)==11*k+1
                yield p,panel(w)


def tree(rows,T):
    # Exact prefix DAG, ordered by receipt time. No family formula used.
    nodes = [{} for _ in range(T+1)]
    for tape,target in rows:
        assert len(tape)>=T
        for t in range(T+1):
            nodes[t].setdefault(tape[:t],set()).add(target)
    return nodes


def oracle(m):
    # One bit per entire physical board, including both-on and both-off.
    n = 2*m
    N = bit(n)
    universe = bit(N)-1
    zero = []
    for j in range(n):
        d = bit(j)
        x = bit(d)-1
        size = 2*d
        while size < N:
            x |= x << size
            size *= 2
        assert x.bit_count()==N//2
        zero.append((d,x))

    @lru_cache(maxsize=1000)
    def expand(A,r):
        if not A or not r or A==universe:
            return A
        prev = expand(A,r-1)
        out = prev
        for d,mask in zero:
            out |= ((prev & mask)<<d) | ((prev>>d) & mask)
        return out

    @lru_cache(maxsize=240)
    def bound(F,L):
        if L>=m:
            return universe
        # DP over wrong-branch bits, counting up to L. No direction projection.
        low = [universe]*(L+1)
        for j,(_,mask) in enumerate(zero):
            if not F & bit(j):
                low = [(ok & mask) | (low[i-1] if i else 0) for i,ok in enumerate(low)]
        return low[-1]

    def solve(nodes,caps,L):
        assert len(nodes)==len(caps)+1
        ok = {p:bit(next(iter(W))) if len(W)==1 else 0 for p,W in nodes[-1].items()}
        for i in reversed(range(len(caps))):
            prev = {}
            for p,W in nodes[i].items():
                # After receipt one may choose different child boards. Child
                # neighborhoods are taken BEFORE intersecting at the parent.
                choices = [ok[p+(s,)] for s in (0,1) if p+(s,) in ok]
                assert choices
                live = universe
                for child in choices:
                    live &= expand(child,caps[i])
                for target in W:
                    live &= bound(target,L)
                prev[p] = live
            ok = prev
        return bool(ok[()] & 1)

    if m<=3:
        for A in range(N):
            for r in range(4):
                assert expand(bit(A),r)==sum(bit(B) for B in range(N) if dist(A,B)<=r)
        for w in product((-1,1), repeat=m):
            F = panel(w)
            for L in range(m+1):
                assert bound(F,L)==sum(bit(Q) for Q in range(N) if (Q & ~F).bit_count()<=L)
    return solve


def protected_test(nodes,caps,m):
    # Cardinality of common lit branches versus suffix supply.
    V = cum(caps)
    if V[-1]<m:
        return False
    for t,layer in enumerate(nodes):
        for W in layer.values():
            allowed = bit(2*m)-1
            for F in W:
                allowed &= F
            if m-allowed.bit_count()>V[-1]-V[t]:
                return False
    return True


def price(k,V):
    assert V[-1]-V[5*k]>=4*k and V[-1]-V[7*k]>=2*k
    if V[-1]-V[3*k]>=8*k+1:
        return 0
    if V[-1]-V[3*k]>=6*k+1 and V[-1]-V[k]>=10*k+1:
        return k
    return None


def timed_family():
    k,T,m = 1,11,9
    solve = oracle(m)
    nodes = tree(scenarios(k),T)
    assert len(nodes[0][()])==20
    cases = set()
    for n in range(3):
        for boosted in combinations(range(T),n):
            cases.add(tuple(1+int(i in boosted) for i in range(T)))
    # Include hard blackouts, long gaps and simultaneous releases/commits.
    for first,A,B,end in product((0,2), range(6), range(4,11), (0,1)):
        c = [0]*T
        c[0],c[1] = first,A
        if end:
            c[-1] = B
        else:
            c[3],c[5],c[7] = B-4,2,2
        cases.add(tuple(c))
    totals = [0,0,0]
    pulse = []
    for caps in sorted(cases):
        L = price(k,cum(caps))
        vals = [solve(nodes,caps,r) for r in (0,1,m)]
        assert vals==[L==0,L is not None,L is not None]
        assert vals[0]==protected_test(nodes,caps,m)
        totals[2 if L is None else L] += 1
        if min(caps)==1 and sum(caps)==12:
            pulse.append([1+caps.index(2),*vals])
    assert len(pulse)==T
    return dict(rows=m,targets=20,boards=bit(2*m),deadline=T,schedules=len(cases),
                protected_speculative_infeasible=totals,boost_tick_L0_L1_terminal=sorted(pulse),
                board_tree_games=3*len(cases))


def covers(u,v):
    return all(sum(u[i:])<=sum(v[i:]) for i in range(len(u)+1))


def tiny():
    solve = oracle(2)
    signals = list(product(range(2),repeat=2))
    targets = [panel(w) for w in product((-1,1),repeat=2)]
    caps = list(product(range(3),repeat=2))
    covered = [(u,v) for u in caps for v in caps if covers(u,v)]
    games = laws = 0
    for words in product(targets,repeat=4):
        nodes = tree(zip(signals,words),2)
        for L in range(3):
            vals = {c:solve(nodes,c,L) for c in caps}
            if L==0:
                assert all(vals[c]==protected_test(nodes,c,2) for c in caps)
            assert all(not vals[u] or vals[v] for u,v in covered)
            games += len(caps)
            laws += len(covered)
    # Three-tick converse. Use both polarities, all unrestricted intermediate
    # boards, and the precise number of rows forced by each failed suffix.
    caps = list(product(range(3),repeat=3))
    grid = {m:oracle(m) for m in range(1,7)}
    failed = witnesses = 0
    for u,v in product(caps,repeat=2):
        if covers(u,v):
            continue
        failed += 1
        for i in range(3):
            n = sum(u[i:])
            if n>sum(v[i:]):
                signals = [(0,0,0), tuple(int(r==i) for r in range(3))]
                nodes = tree(zip(signals,[panel((s,)*n) for s in (-1,1)]),3)
                assert grid[n](nodes,u,0)
                assert not grid[n](nodes,v,n)
                witnesses += 1
    return dict(complete_binary_two_tick_maps=4**4,board_tree_games=games,
                covered_implications=laws,three_tick_pairs=27**2,failed_pairs=failed,
                failed_suffix_counterexamples=witnesses)


def witness(k):
    h,m,T = 4*k,8*k+1,10*k+1
    rows = list(scenarios(k))
    assert len(rows)==len({w for _,w in rows})==4*sum(comb(h,r) for r in range(k+1))
    schedules = {tuple(1+int(s<=i<s+k) for i in range(T)) for s in (k,3*k)}
    # Exact boundary for every allowed number of deferred true main rows.
    for y in range(2*k+1):
        v = [0]*T
        v[k] = h-y
        v[3*k],v[5*k],v[7*k] = 2*k+1+y,2*k,2*k
        schedules.add(tuple(v))
    ticks = micros = peak_wrong = branches = 0
    for slots in sorted(schedules):
        V = cum(slots)
        L = price(k,V)
        assert L in (0,k)
        y = 2*k if L==0 else V[-1]-V[3*k]-(6*k+1)
        g = 0 if L==0 else h-y
        assert 0<=y<=2*k
        states = {}
        worst = 0
        for tape,F in rows:
            # Board choices are explicit functions of received bits:
            # two shared signs, then the first y and finally all mask bits.
            s,c = 2*tape[k]-1, 2*tape[3*k]-1
            def truth(i):
                return (-s if tape[3*k+1+i] else s)
            first = sum(lit(i,s) for i in range(y,y+g))
            second = first | sum(lit(i,c) for i in range(h,m))
            third = second | sum(lit(i,truth(i)) for i in range(y))
            final = sum(lit(i,truth(i)) for i in range(h)) | sum(lit(i,c) for i in range(h,m))
            assert final==F
            path = [0]
            for release,bill,next_board in ((k,g,first),(3*k,h+1,second),
                                            (5*k,y,third),(7*k,2*k,final)):
                while len(path)<=V[release]:
                    path.append(path[-1])
                assert dist(path[-1],next_board)<=bill
                for _ in range(bill):
                    new = clear_first(path[-1],next_board,1)
                    assert dist(path[-1],new)<=1 and (new & ~F).bit_count()<=L
                    path.append(new)
                    micros += 1
                assert path[-1]==next_board
            assert len(path)<=V[-1]+1 and path[-1]==F
            path.extend([F]*(V[-1]+1-len(path)))
            for t in range(T+1):
                # Compare not only the deployed board but also all choices
                # inside a tick at every repeated signal history.
                block = tuple(path[V[t-1]:V[t]+1]) if t else (0,)
                assert states.setdefault(tape[:t],block)==block
                assert not t or dist(block[0],block[-1])<=slots[t-1]
                worst = max(worst,(block[-1] & ~F).bit_count())
                ticks += 1
        assert worst==L
        peak_wrong = max(peak_wrong,worst)
        branches += len(states)
    return dict(k=k,worlds=len(rows),schedules=len(schedules),time_world_pairs=ticks,
                virtual_steps=micros,distinct_prefix_schedule_pairs=branches,max_wrong=peak_wrong)


def fractional_tree(seed,m,S):
    # Full binary tree of depth five, with noisy oscillatory motion and
    # arbitrary known internal plateaus. Finish on constant padding symbols.
    rng = Random(seed)
    u = [rng.randrange(1,5),0,2,rng.randrange(1,5),3]
    paths = {():[(0,)*m]}
    for cap in u:
        nxt = {}
        for p,path in paths.items():
            for s in range(2):
                x = list(path[-1])
                for _ in range(cap):
                    j = rng.randrange(m)
                    x[j] = max(-S,min(S,x[j]+rng.randrange(-S,S+1)))
                nxt[p+(s,)] = path+[tuple(x)]
        paths = nxt
    tail = [0,1,3]*((2*m+3)//4)
    for p,path in paths.items():
        goal = tuple(S if rng.randrange(2) else -S for i in range(m))
        for cap in tail:
            r = cap*S
            x = list(path[-1])
            for j in range(m):
                jump = max(-r,min(r,goal[j]-x[j]))
                x[j] += jump
                r -= abs(jump)
            path.append(tuple(x))
        assert path[-1]==goal
    return u+tail, paths


def chase(S,a,U,V,path):
    # Coordinates are multiples of 1/S; actual threshold is a/S. U,V
    # are cumulative schedules; no reads after T.
    m,T = len(path[0]),len(U)-1
    y = (0,)*m
    board = ref = E = lag = hit = hit_E = maximum = switches = 0
    route = [0]
    for t in range(1,T+1):
        x = path[t]
        assert all(abs(z)<=S for z in x)
        assert sum(abs(z-w) for z,w in zip(x,path[t-1]))<=S*(U[t]-U[t-1])
        def latch(z,r):
            return 1 if z>=a else -1 if z<=-a else r if z*r>0 else 0
        updated = tuple(latch(z,r) for z,r in zip(x,y))
        new_ref = panel(updated)
        new_E = sum(abs(z-a*r) for z,r in zip(x,updated))
        switches += sum(r*w<0 for r,w in zip(y,updated))
        clicks = dist(ref,new_ref)
        assert a*clicks+new_E==sum(abs(z-a*r) for z,r in zip(x,y))
        assert a*clicks+new_E<=E+S*(U[t]-U[t-1])
        assert new_E<=min(a*m,S*U[t])
        cap = V[t]-V[t-1]
        nxt = clear_first(board,new_ref,cap)
        new_lag = dist(nxt,new_ref)
        assert dist(board,nxt)<=cap
        assert not new_lag or new_lag+cap<=lag+clicks
        if not new_lag:
            hit,hit_E = t,new_E
        assert a*new_lag+new_E+a*(V[t]-V[hit])<=hit_E+S*(U[t]-U[hit])
        y,board,ref,E,lag = updated,nxt,new_ref,new_E,new_lag
        route.append(board)
        maximum = max(maximum,lag)
    assert ref==panel(path[-1]) and E==(S-a)*m and lag+V[T]<=V[-1]
    for t in range(T+1,len(V)):
        board = clear_first(board,ref,V[t]-V[t-1])
        route.append(board)
    assert board==ref
    return route,maximum,lag,switches


def timed_rounding():
    S = lcm(2,5,13)
    out = {}
    for p,d in ((1,2),(3,5),(8,13),(1,1)):
        a = S*p//d
        samples = trees = swaps = lag = tail = improved = 0
        for m in (1,4,9,17):
            u,paths = fractional_tree(1591+m,m,S)
            U = cum(u)
            T = len(u)
            rng = Random(577+m)
            caps = [[2*g for g in u],[0]+[2*g for g in u[:-1]],
                    [rng.randrange(2*g+2) for g in u],u,[0]*T]
            for v in caps:
                V0 = cum(v)
                def ceildiv(z,d):
                    return -((-z)//d)
                # Amount of additional final service certified by each bound.
                dim = max([0]+[ceildiv(min(S*U[s],a*m)+S*(U[T]-U[s])-
                       (S-a)*m-a*(V0[T]-V0[s]),a) for s in range(T)])
                rate = max([0]+[ceildiv(S*a*U[T]-S*(S-a)*U[s]-
                        a*a*(V0[T]-V0[s]),a*a) for s in range(T)])
                assert dim<=rate
                improved += int(dim<rate)
                if p*2==d and v==caps[0]:
                    assert dim==rate==0
                V = cum(v+([0,dim//2,dim-dim//2] if dim else []))
                states = {}
                for prefix,path in paths.items():
                    tape = prefix+(0,)*(T-len(prefix))
                    route,g,h,j = chase(S,a,U,V,path)
                    for t,Q in enumerate(route):
                        code = (t,tape[:min(t,T)])
                        assert states.setdefault(code,Q)==Q
                    samples += 1
                    lag,tail,swaps = max(lag,g),max(tail,h),swaps+j
                trees += 1
        assert lag and tail and swaps
        out[f'{p}/{d}'] = dict(tree_schedule_pairs=trees,paths=samples,
                               max_lag=lag,max_padding_flips=tail,sign_changes=swaps,
                               profiles_where_dimension_saves_slots=improved)
    return out


if __name__=='__main__':
    print(json.dumps(dict(orders=tiny(),exact_family=timed_family(),
                          routes=[witness(k) for k in range(1,4)],
                          rounding=timed_rounding()),indent=2,sort_keys=True))
