"""Independent finite-action / concrete receipt matching. No binomial formulas."""
from itertools import combinations
from collections import deque, Counter
import json


def masks(k, count):
    if count < 0:
        return []
    return [sum(1 << j for j in S) for S in combinations(range(k),count)]


def subs(V):
    U = V
    while True:
        yield U
        if not U:
            break
        U = (U-1) & V


def sweep(B, p):
    trace = 0
    for i in range(p):
        step = 1 << i
        if B & step:
            trace |= step
            B ^= step
    return trace,B


class Flow:
    """Integer residual network. Vertices 0 and 1 are source and sink."""
    def __init__(self):
        self.edges = [[],[]]

    def node(self):
        self.edges.append([])
        return len(self.edges)-1

    def add(self,u,v,c):
        a = [v,c,None]
        b = [u,0,a]
        a[2] = b
        self.edges[u].append(a)
        self.edges[v].append(b)
        return b

    def solve(self):
        volume = 0
        while True:
            dist = [-1]*len(self.edges)
            dist[0] = 0
            queue = deque([0])
            while queue:
                u = queue.popleft()
                for v,n,_ in self.edges[u]:
                    if n and dist[v] < 0:
                        dist[v] = dist[u]+1
                        queue.append(v)
            if dist[1] < 0:
                return volume,dist
            index = [0]*len(self.edges)

            def push(u,k):
                if u == 1:
                    return k
                E = self.edges[u]
                while index[u] < len(E):
                    a = E[index[u]]
                    v,n,back = a
                    if n and dist[v] == dist[u]+1:
                        got = push(v,min(n,k))
                        if got:
                            a[1] -= got
                            back[1] += got
                            return got
                    index[u] += 1
                return 0

            while True:
                delta = push(0,10**15)
                if not delta:
                    break
                volume += delta


def literal(k,s,p,r,late,b):
    """Enumerate *all* early/late bit masks and both physical sweeps."""
    choices = {}
    controllers = {}
    for B in masks(k,s):
        receipt,base = sweep(B,k)
        assert receipt == B and base == 0
        choices[B] = set()
        for E in range(1 << k):
            if E & ~B or E.bit_count() > r:
                continue
            T,after = sweep(base | E,p)
            for A in range(1 << k):
                if (A.bit_count() > late or E.bit_count()+A.bit_count() > s+b
                        or A & after or A | after != B):
                    continue
                program = tuple((B >> j & 1, A) for j in range(p,k)) + ((0,A),)
                assert controllers.setdefault(program,B) == B
                choices[B].add(T)
    return choices


def direct_count(options,M):
    net = Flow()
    targets = {}
    for receipts in options.values():
        src = net.node()
        net.add(0,src,1)
        for t in sorted(receipts):
            if t not in targets:
                targets[t] = net.node()
                net.add(targets[t],1,M)
            net.add(src,targets[t],1)
    return net.solve()[0]


def minimum(options):
    if not all(options.values()):
        return None
    low,high = 0,len(options)
    while low+1 < high:
        mid = (low+high)//2
        if direct_count(options,mid) < len(options):
            low = mid
        else:
            high = mid
    return high


def physical_choices(s,r,late,b,visible,hidden):
    """Try all counts of early relights in the two physical regions."""
    allowed = {}
    for t in range(visible+1):
        for e in range(hidden+1):
            before = t+e
            after = visible + hidden - e
            if before <= r and after <= late and before + after <= s+b:
                allowed[t] = e
                break
    return allowed


def concrete(k,s,p,r,late,b,M,run_paths):
    # Use actual visible masks, not one vertex per weight. All hidden masks
    # of a given weight give the same edges and are counted separately.
    hidden = {}
    rights = {}
    supply = {}
    for i in range(min(p,s)+1):
        hs = masks(k-p,s-i)
        if not hs:
            continue
        hidden[i] = hs
        rights[i] = physical_choices(s,r,late,b,i,s-i)
        assert i in rights[i] and set(rights[i]) == set(range(i+1))
        for V in masks(p,i):
            supply[V] = len(hs)
    worlds = sum(supply.values())
    net = Flow()
    left = {}
    right = {}
    arcs = {}
    excess = 0
    # First reserve each V's exact V-slots. A reassignment out of its own
    # slot can always be swapped with a superset currently occupying it.
    # A positive answer below also supplies an explicit matching; a negative
    # answer is separately witnessed on the unmodified physical graph.
    for V,n in supply.items():
        if n <= M:
            continue
        u = left[V] = net.node()
        net.add(0,u,n-M)
        arcs[V] = []
        excess += n-M
        for T in subs(V):
            free = M-min(M,supply.get(T,0))
            if free:
                if T not in right:
                    right[T] = net.node()
                    net.add(right[T],1,free)
                arcs[V].append((T,net.add(u,right[T],worlds+1)))
    sent,dist = net.solve()
    out = dict(k=k,s=s,p=p,r=r,late=late,b=b,M=M,worlds=worlds,
               visible_masks=len(supply), overflow=excess, assigned_overflow=sent,
               feasible=sent == excess)
    if sent != excess:
        # Recover a literal Hall obstruction: downward closure of unsatisfied
        # reachable masks. Each of its actual boards can emit only those tapes.
        shadow = {T for V,u in left.items() if dist[u] >= 0 for T in subs(V)}
        loads = Counter()
        cells = Counter()
        for V in shadow:
            assert all(T in shadow for T in subs(V))
            loads[V.bit_count()] += supply.get(V,0)
            cells[V.bit_count()] += 1
        demand = sum(loads.values())
        assert demand > M * len(shadow)
        out.update(deficit=demand-M*len(shadow), deficient_worlds=demand,
                   available_slots=M*len(shadow), shadow_tapes=len(shadow),
                   shadow_sizes=sorted(cells.items()), world_counts=sorted(loads.items()))
        assert not run_paths
        return out
    assert run_paths
    assigned = {T:min(M,supply.get(T,0)) for T in right}
    checked = branches = 0
    for V,n in supply.items():
        i = V.bit_count()
        hs = hidden[i]
        table = [(V,0,min(n,M))]
        for T,flow in arcs.get(V,()):
            load = flow[1]
            start = assigned[T]
            if load:
                table.append((T,start,load))
            assigned[T] += load
            assert assigned[T] <= M
        offset = 0
        for T,start,load in table:
            assert not (T & ~V)
            assert start + load <= M
            e = rights[i][T.bit_count()]
            # The decoder uses (T,tag) to recover this unique row, then the
            # original H, via its index in the fixed hidden-mask list.
            for index in range(offset,offset+load):
                H = hs[index]
                tag = start + index-offset
                assert hs[offset+(tag-start)] == H
                kept = 0
                for _ in range(e):
                    kept |= (H ^ kept) & -(H ^ kept)
                early = (kept << p) | T
                original = (H << p) | V
                remaining = early & ~((1 << p)-1)
                actual = early & ((1 << p)-1)
                restore = ((H ^ kept) << p) | V
                assert actual == T and not early & ~original
                assert not remaining & restore and remaining | restore == original
                assert early.bit_count() <= r and restore.bit_count() <= late
                assert early.bit_count()+restore.bit_count() <= s+b
                assert H == original >> p  # all permitted answers at once
                checked += 1
                branches += k-p+1
            offset += load
        assert offset == n
    assert checked == worlds
    out.update(reconstructed=checked,questions_including_none=branches)
    return out


def holdout():
    samples = []
    for data,m in [((6,3,2,3,2,2),6),((31,8,22,8,8,8),125)]:
        samples += [concrete(*data,m-1,False),concrete(*data,m,True)]
    crossing = []
    for p in [2,3]:
        for r,late in [(3,2),(1,4)]:
            choices = literal(6,3,p,r,late,2)
            crossing.append(dict(p=p,r=r,late=late,minimum=minimum(choices),
                                 matched_at_six=direct_count(choices,6)))
    return dict(matches=samples,crossing=crossing)


if __name__ == '__main__':
    print(json.dumps(holdout(),indent=2,sort_keys=True))
