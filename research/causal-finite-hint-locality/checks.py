"""Two exact suffix algorithms and fixed-process tests. Python standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import json

if not __debug__:
    raise RuntimeError('assertions disabled')


def bit(i):
    return 1 << i


def ones(mask):
    while mask:
        h = mask & -mask
        yield h.bit_length()-1
        mask -= h


def width(words):
    z = 0
    for w in words:
        z |= w ^ words[0]
    return z.bit_count()


def ideal(m,w):
    return sum(bit(2*j+((w>>j)&1)) for j in range(m))


def advance(x,y,n):
    for _ in range(n):
        diff = x ^ y
        if not diff:
            break
        x ^= diff & -diff
    return x


def limit(b,q):
    i = next(i for i in range(1,2*b+2) if q**i >= b*i+1)
    return i,b*i+1 if q<=b else b+2


def spokes(n):
    return tuple(bit(i) for i in range(n))


def split(b):
    return tuple(bit(i) | ((((1<<(b-1))-1)<<(b+2)) if i<2 else 0)
                 for i in range(b+2))


class Physical:
    """One bit per unrestricted board, no symmetry reduction or row quotient."""
    def __init__(self,m,b):
        self.total = bit(2*m)
        self.all = bit(self.total)-1
        self.b = b
        self.shifts = []
        for j in range(2*m):
            d = bit(j)
            low = bit(d)-1
            block = 2*d
            while block<self.total:
                low |= low<<block
                block *= 2
            self.shifts.append((d,low))

    def expand(self,A):
        for _ in range(self.b):
            if not A or A==self.all:
                return A
            B = A
            for s,mask in self.shifts:
                B |= ((A & mask)<<s) | ((A>>s)&mask)
            A = B
        return A

    def below(self,positions):
        A = self.all
        for j,(_,low) in enumerate(self.shifts):
            if not positions & bit(j):
                A &= low
        return A


def unrestricted(m,b,q,words):
    """Optimize all suffix signal partitions, with no prior support cutoff."""
    n = len(words)
    assert len(set(words))==n
    g = Physical(m,b)
    current = [0]*bit(n)
    for j,w in enumerate(words):
        current[bit(j)] = bit(ideal(m,w))
    layers = [current]
    sizes = list(map(int.bit_count,range(bit(n))))
    for t in range(1,(m-1)//b+1):
        pred = [g.expand(A) for A in current]
        @lru_cache(None)
        def solve(S,c):
            if not S:
                return g.all
            if S.bit_count()>c*q**(t-1):
                return 0
            if c==1:
                return pred[S]
            # Partition by the block containing the first live word.
            a = S & -S
            todo = S-a
            tail = todo
            B = 0
            while True:
                if pred[a+tail]:
                    B |= pred[a+tail] & solve(todo-tail,c-1)
                if not tail or B==g.all:
                    break
                tail = (tail-1)&todo
            return B
        current = [0]+[solve(S,q) for S in range(1,bit(n))]
        solve.cache_clear()
        layers.append(current)
    bad = {}
    for S in range(1,bit(n)):
        d = width([words[j] for j in ones(S)])
        for t,layer in enumerate(layers):
            if b*t<d and layer[S]:
                bad[S] = t
                break
    minimal = [S for S in bad if not any(U!=S and (U & S)==U for U in bad)]
    stat = dict(m=m,n=n,b=b,q=q,boards=g.total,all_subsets=bit(n)-1,
                bad_supports=len(bad),minimal_count=len(minimal),
                minimal_sizes=sorted(set(sizes[S] for S in minimal)),
                whole_first_bad_round=bad.get(bit(n)-1))
    return layers,bad,stat


def families():
    report = []
    for b,q,n in ((2,2,7),(3,3,7),(4,3,9)):
        _,bad,stat = unrestricted(n,b,q,spokes(n))
        h,k = limit(b,q)
        assert n==k and bad=={bit(n)-1:h}
        report.append(dict(example='unit',**stat))
    for b in range(2,5):
        for q in sorted({2,3,b+1}):
            _,bad,stat = unrestricted(2*b+1,b,q,split(b))
            assert bad==({bit(b+2)-1:2} if q*(q-1)>=b else {})
            report.append(dict(example='split',**stat))
    return report


# Independent compressed algorithm. Global column complementation fixes word
# zero's orientation. Row types are computed on the initial candidate book.
def profile_game(m,b,q,words):
    n = len(words)
    groups = {}
    for j in range(m):
        pattern = sum(bit(i) for i,w in enumerate(words) if (w^words[0]) & bit(j))
        groups.setdefault(pattern,[]).append(j)
    def normalized(x,j):
        pair = (x>>(2*j)) & 3
        return ((pair>>1)+2*(pair&1)) if words[0] & bit(j) else pair
    def profile(x):
        out = []
        for rows in groups.values():
            occ = [0]*4
            for j in rows:
                occ[normalized(x,j)] += 1
            out.extend(occ)
        return tuple(out)

    # Fill all weak compositions of each row type into its four physical states.
    def counts(d):
        return [(u,v,w,d-u-v-w) for u in range(d+1) for v in range(d-u+1)
                for w in range(d-u-v+1)]

    states = [sum(P,()) for P in product(*(counts(len(g)) for g in groups.values()))]
    assert len(states)==prod(comb(len(g)+3,3) for g in groups.values())
    assert len(groups)<=2**(n-1)
    ids = {x:i for i,x in enumerate(states)}
    adj = []
    for x in states:
        neigh = {ids[x]}
        for j,val in enumerate(x):
            if val:
                for flip in (1,2):
                    y = list(x)
                    y[j] -= 1
                    y[j^flip] += 1
                    neigh.add(ids[tuple(y)])
        adj.append(neigh)
    def reach(A):
        for _ in range(b):
            A = {k for j in A for k in adj[j]}
        return A

    current = [set() for _ in range(bit(n))]
    for j,w in enumerate(words):
        current[bit(j)] = {ids[profile(ideal(m,w))]}
    layers = [current]
    for _ in range((m-1)//b):
        pred = [reach(V) for V in current]
        current = [set() for _ in range(bit(n))]
        # Exhaust all assignments to q labelled symbols plus the absent flag.
        for f in product(range(q+1),repeat=n):
            groups_at = [0]*q
            for j,v in enumerate(f):
                if v<q:
                    groups_at[v] |= bit(j)
            mask = sum(groups_at)
            if mask:
                active = [pred[M] for M in groups_at if M]
                current[mask].update(set.intersection(*active))
        layers.append(current)
    return [ids[profile(z)] for z in range(bit(2*m))],layers,len(states),len(groups)


def compare(m,b,q,words):
    layers,_,_ = unrestricted(m,b,q,words)
    ids,packed,states,types = profile_game(m,b,q,words)
    assert set(ids)==set(range(states)) and len(layers)==len(packed)
    checks = 0
    counts = Counter(ids)
    for direct,cl in zip(layers,packed):
        for S in range(1,bit(len(words))):
            assert direct[S].bit_count()==sum(counts[j] for j in cl[S])
            assert all(ids[x] in cl[S] for x in ones(direct[S]))
            checks += 1
    return dict(m=m,b=b,q=q,words=words,profiles=states,row_types=types,
                boards=len(ids),complete_set_comparisons=checks)


def profiles():
    out = []
    for m,b,q,words in [
        (4,2,2,(0,1,6,7)), (5,2,3,(12,15,16,19)), (5,2,2,split(2)),
        (6,2,3,(3,12,48)), (6,2,2,(7,24,48,31)), (7,3,3,(0,127)),
        (7,2,2,(0,3,12,112)), (8,2,3,(0,15,240,255))
    ]:
        out.append(compare(m,b,q,words))
    return out


def supports(paths):
    T = len(paths[0][0])
    assert all(len(p)==T for p,_ in paths)
    levels = [{} for _ in range(T+1)]
    for p,w in paths:
        for i in range(T+1):
            levels[i].setdefault(p[:i],[]).append(w)
    return levels


def secure_test(m,b,paths):
    levels = supports(paths)
    T = len(levels)-1
    return (m<=b*T and all(width(W)<=b*(T-i)
             for i,layer in enumerate(levels) for W in layer.values()))


def fixed_game(g,m,paths):
    """No freedom to redesign the tapes. Both contracts start at zero."""
    levels = supports(paths)
    ok = {}
    for p,W in levels[-1].items():
        assert len(W)==1
        goal = bit(ideal(m,W[0]))
        ok[p] = [goal,goal]
    for i in reversed(range(len(levels)-1)):
        new = {p:[g.all,g.all] for p in levels[i]}
        for p,(terminal,guard) in ok.items():
            new[p[:-1]][0] &= g.expand(terminal)
            new[p[:-1]][1] &= g.expand(guard)
        for p,W in levels[i].items():
            common = bit(2*m)-1
            for w in W:
                common &= ideal(m,w)
            new[p][1] &= g.below(common)
        ok = new
    return tuple(bool(A & 1) for A in ok[()])


def fixed_experiment(b,R):
    N = b*R+1
    assert R>=3 and N<=bit(R)
    paths = [((0,)*N+tuple((j>>i)&1 for i in range(R)),bit(j)) for j in range(N)]
    count = raw = 0
    if N<=9:
        g = Physical(N,b)
    for mask in range(1,bit(N)):
        subset = [paths[j] for j in ones(mask)]
        good = secure_test(N,b,subset)
        assert good==(len(subset)<N)
        count += 1
        if N<=9 and len(subset)>=N-1:
            assert fixed_game(g,N,subset)==(True,good)
            raw += 1
    return dict(b=b,N=N,R=R,T=N+R,all_nonempty_restrictions=count,
                physical_replays=raw,universal_limit=limit(b,2)[1])


def private(m,words):
    common = 0
    votes = {w:[] for w in words}
    for j in range(m):
        one = [w for w in words if w & bit(j)]
        zero = [w for w in words if not w & bit(j)]
        if not one or not zero:
            common |= bit(2*j+int(not zero))
        elif len(one)==1:
            votes[one[0]].append(2*j)
        elif len(zero)==1:
            votes[zero[0]].append(2*j+1)
    return common,votes


def planted(m,b,q,C):
    L,K = limit(b,q)
    assert q<=b and len(C)==K
    words = list(C)
    d = width(C)
    R = (d-1)//b
    assert R>=L
    need_extra = (d%b==0)
    depth = 1
    deletions = 0
    if need_extra:
        for _ in range(q-1):
            common,v = private(m,words)
            assert min(map(len,v.values()))>=1
            single = [w for w in words if len(v[w])==1]
            if not single:
                depth = 2
                need_extra = False
                break
            words.remove(single[0])
            deletions += 1
            assert width(words)==d-deletions
    common,v = private(m,words)
    assert min(map(len,v.values()))>=depth
    Q = common | sum(bit(j) for w in words for j in v[w][:depth])
    assert Q.bit_count()==m-width(words)+depth*len(words)
    assert b*R<width(words)
    if need_extra:
        j = next(j for j in range(m) if (Q & (3<<(2*j)))==0)
        parts = [[w for w in words if bool(w&bit(j))==z] for z in (False,True)]
    else:
        parts = [words]
    buckets = [part[t:t+q] for part in parts for t in range(0,len(part),q)]
    assert len(buckets)<=q**(L-1)
    names = {}
    for a,bucket in enumerate(buckets):
        head = tuple(a//q**h % q for h in range(L-1))
        for i,w in enumerate(bucket):
            names[w] = head+(i,)+(0,)*(R-L)
    D = 3*m+1
    paths,seen = [],{}
    max_before = max_after = 0
    for w in C:
        selected = w in words
        goal = ideal(m,w)
        init = Q if selected else goal
        p = (int(selected),)+tuple(0 if selected else (w>>z)&1 for z in range(m))
        p += (0,)*(2*m)+names.get(w,(0,)*R)
        assert len(p)==D+R and max(p)<q
        paths.append((p,w))
        state = 0
        for t in range(D+R+1):
            old = state
            if m+1<t<=D:
                state = advance(state,init,1)
            elif t==D+L-1 and selected:
                max_before = max(max_before,(state^goal).bit_count())
                if need_extra:
                    state |= bit(2*j+((w>>j)&1))
                max_after = max(max_after,(state^goal).bit_count())
            elif t>=D+L:
                state = advance(state,goal,b)
            if t==D:
                assert state==init
            assert (old^state).bit_count()<=b
            assert seen.setdefault(p[:t],state)==state
        assert state==goal
    assert max_after<=b*(R-L+1) and not secure_test(m,b,paths)
    if need_extra:
        assert max_before==max_after+1==b*(R-L+1)+1
    if m<=9:
        assert fixed_game(Physical(m,b),m,paths)==(True,False)
    return dict(b=b,q=q,L=L,K=K,R=R,m=m,D=D,full_code=len(C),kept=len(words),
                deletions=deletions,vote_depth=depth,bucket_cap=q**(L-1),
                buckets=list(map(len,buckets)),spare=need_extra,
                max_before=max_before,max_after=max_after,tail_budget=b*(R-L+1),
                all_board_DP=m<=9)


def endpoints():
    def clustered(n,e,g):
        return tuple(bit(i) | ((bit(e)-1)<<n if i<g else 0) for i in range(n))
    # Divisibility, non-divisibility, the exact name boundary, and a forced
    # switch to double votes after removing the only single-vote word.
    partial = tuple(bit(i) | (bit(9+i) if i<8 else 0) | ((7<<17) if i<4 else 0)
                    for i in range(9))
    return [planted(8,2,2,clustered(7,1,3)),planted(10,4,3,clustered(9,1,4)),
            planted(12,4,3,clustered(9,3,4)),planted(20,4,3,partial)]


def check_numbers():
    pairs = split_counts = stages = 0
    exact = []
    for b in range(2,65):
        for q in range(2,b+1):
            L,K = limit(b,q)
            assert L>=2 and b*L+1==K and K<=q**L
            assert all(q**i<=b*i for i in range(1,L))
            pairs += 1
            if K==q**L:
                exact.append([b,q,L,K])
            for R in (L,L+1,L+4):
                d = b*(R+1)
                for i in range(q):
                    n = K-i
                    assert d-i>b*R and n>=b+2
                    assert d-i+2-n==b*(R-L+1)+1
                    assert d-i+4-2*n<=b*(R-L+1)
                    stages += 1
            for a in range(n+1):
                assert (a+q-1)//q+(n-a+q-1)//q<=q**(L-1)
                split_counts += 1
    return dict(max_batch=64,narrow_pairs=pairs,peeling_stages=stages,
                bucket_splits=split_counts,exact_name_capacity=exact)


def main():
    print(json.dumps(dict(variable_process=families(),profile_checks=profiles(),
        fixed_process=[fixed_experiment(2,r) for r in (3,4,5)],
        divisibility=endpoints(),arithmetic=check_numbers()),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
