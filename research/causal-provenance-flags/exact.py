"""Exact finite cross-checks only. No imports from the machine or any RF assets."""
from hashlib import sha256
from json import dumps
from math import factorial

if not __debug__:
    raise SystemExit("requires assertions; do not use -O")


def faces(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & mask


def bits(n):
    return range(1 << n)


def lin(cols, x):
    z = 0
    while x:
        b = x & -x
        z ^= cols[b.bit_length()-1]
        x ^= b
    return z


def rank(cols):
    piv = {}
    for x in cols:
        while x:
            b = x.bit_length()
            if b not in piv:
                piv[b] = x
                break
            x ^= piv[b]
    return len(piv)


def apply(G, m, U, a):
    g = lin(G, a)
    r = rank(G)
    return sum((((U >> (i*r)) & g).bit_count() & 1) << i for i in range(m))


def cut(d, m, r, i, j, q):
    n = (1 << (m*(r-q)+i-q)) * ((1 << j)+((1 << q)-1) * (1 << m))
    b = (n-1).bit_length()
    private = m*(r-q) + (m if q else j)
    assert b == i+private and 1 <= n <= (1 << (m*r+i+j))
    return n, b, private


def bayes(G, m):
    # Full latent enumeration, including both members of each hidden pair.
    d, r = len(G), rank(G)
    z = 1 << (d+m)
    mask, vmask = (1 << d)-1, (1 << m)-1
    rows, queries, events = 0, 0, 0
    for U in bits(m*r):
        for y in range(z):
            sums = [0]*(d+3*m)
            norm = 0
            for world in bits(d+2*m):
                a, v, w = world & mask, (world >> d) & vmask, world >> (d+m)
                obs = a | ((v ^ w ^ apply(G, m, U, a)) << d)
                mass = 1 + (z if obs == y else 0)
                assert mass > 0
                norm += mass
                truth = world | ((v ^ w) << (d+2*m))
                for k in range(d+3*m):
                    sums[k] += mass * ((truth >> k) & 1)
                events += 1
            assert norm == 2 * (1 << (d+2*m))
            expected = [1+2*((y >> i)&1) for i in range(d)] + [2]*(2*m)
            pair = (y >> d) ^ apply(G,m,U,y & mask)
            expected += [1+2*((pair >> i)&1) for i in range(m)]
            assert [4*s for s in sums] == [norm*w for w in expected]
            rows += 1
            queries += len(sums)
    return dict(physical_histories=rows, positive_latent_events=events, posterior_checks=queries)


def brute(G, m):
    # Direct suffix functions: do not assume a tail basis or conditional tag.
    d, r = len(G), rank(G)
    N, amask = (1 << (d+m))-1, (1 << d)-1
    nmat = 1 << (r*m)
    words = []
    for U in range(nmat):
        trans = [apply(G,m,U,a) for a in bits(d)]
        words.append([y ^ (trans[y & amask] << d) for y in range(N+1)])
    profiles = {}
    transitions = 0
    dims = {}
    h = sha256()
    for C in range(N+1):
        S = C & amask
        J = C >> d
        suffixes = tuple(faces(N ^ C))
        board = {}
        tags = {}
        q = r-rank(g for idx,g in enumerate(G) if not (S >> idx)&1)
        for a in faces(C):
            keys = board.setdefault(a & amask, set())
            for U in range(nmat):
                sig = tuple(words[U][a | y] for y in suffixes)
                tags[U,a] = sig
                keys.add(sig)
        n, b, p = cut(d,m,r,S.bit_count(),J.bit_count(),q)
        assert len(set(tags.values())) == n == sum(map(len,board.values()))
        assert max(map(len,board.values())) == 1 << p
        assert len(board) == 1 << S.bit_count()
        for idx in range(d+m):
            bit = 1 << idx
            if not (C & bit):
                continue
            prev = profiles[C ^ bit]
            kernel = {}
            for (U,a),sig in tags.items():
                key = (prev[U,a & ~bit], int(bool(a & bit)))
                assert kernel.setdefault(key,sig) == sig
                transitions += 1
            assert len(kernel) == 2*len(set(prev.values()))
        profiles[C] = tags
        dims[C] = (n, b, p)
        h.update(f'{C}:{n}:{b}:{p};'.encode())
    return dict(G=G,m=m,cuts=len(dims),histories=sum(map(len,profiles.values())),
                suffix_cells=nmat*(1 << (2*(d+m))), transition_checks=transitions,
                peak_names_over_all_cuts=max(t[0] for t in dims.values()),
                widths_sha256=h.hexdigest())


def all_spaces():
    # Enumerate the full lattice by adding one dimension at a time.
    levels = [{frozenset([0])}]
    for _ in range(6):
        curr = set()
        for H in levels[-1]:
            covered = set(H)
            for v in range(64):
                if v not in covered:
                    coset = {x ^ v for x in H}
                    covered.update(coset)
                    curr.add(H | coset)
        levels.append(curr)
    assert list(map(len,levels)) == [1,63,651,1395,651,63,1]
    return [sorted(level, key=lambda s:tuple(sorted(s))) for level in reversed(levels)]


def flag_test(G, labs, X):
    chosen = set(G)
    H = frozenset(range(16))
    J = frozenset([0,1,16,17,32,33,48,49])
    assert len(chosen)==15 and 0 not in chosen and rank(G)==6
    assert chosen - H == J-{0,1} and 1 not in chosen
    v = {E: len(chosen & E) for layer in labs for E in layer}
    counts = [max(v[E] for E in layer) for layer in labs]
    assert counts == [15,11,9,6,3,1,0]
    m3 = [v[E] for E in labs[3] if E < H]
    cnt = [sum((a & x).bit_count()%2==0 for x in H & chosen) for a in range(1,16)]
    assert sorted(cnt)==sorted(m3)
    assert max(cnt[1::2])==5 and max(cnt)==(5 if X else 6)
    maximizers = [E for E in labs[2] if v[E]==9]
    assert H in maximizers and (not X or maximizers == [H])
    fits = sum(E3<E2 for E2 in maximizers for E3 in labs[3] if v[E3]==6)
    assert bool(fits) != X
    hmask = 5 if X else 9
    E3 = frozenset(x for x in H if (x & hmask).bit_count()%2 == 0)
    E4 = frozenset([0,5,10,15] if X else [0,2,9,11])
    assert E4 < E3 and v[E4]==3 and v[E3] == (5 if X else 6)
    # Independent minimax recursion over every neighbouring incidence.
    score = {E:15-v[E] for E in labs[2]}
    edges = 0
    for k in range(3,7):
        new = {}
        for F in labs[k]:
            earlier = [value for E,value in score.items() if F<E]
            assert len(earlier) == (1 << k)-1
            edges += len(earlier)
            new[F] = max(min(earlier), 15-v[F]-3*(k-2))
        score = new
    optimum = min(score.values())
    assert optimum == (7 if X else 6)
    return dict(columns=G, spaces=sum(map(len,labs)), neighbours=edges,
                counts=counts, ghw=[15-i for i in counts[1:]],
                H_hyperplanes=cnt, nested_23_maximizers=fits, minimax_support=optimum,
                exact_bits=max(18,18+optimum-1))


def orders(G, target):
    # S is any anchor subset; j the number of b-bits seen. This does not
    # require anchors first or assume the support-flag theorem.
    r,d,m = rank(G), len(G), 3
    amax = (1 << d)-1
    stages = [None]*(1 << d)
    cap = [[0]*(1 << d) for _ in range(m+1)]
    best = [[0]*(1 << d) for _ in range(m+1)]
    private = [[0]*(1 << d) for _ in range(m+1)]
    counts = [[0]*(1 << d) for _ in range(m+1)]
    prev = [[None]*(1 << d) for _ in range(m+1)]
    obj = sha256()
    for S in range(amax+1):
        q = r-rank(g for i,g in enumerate(G) if not (S >> i)&1)
        stages[S] = q
        i = S.bit_count()
        earlier = [(S ^ (1 << b),b) for b in range(d) if (S >> b)&1]
        for j in range(m+1):
            n,u,w = cut(d,m,r,i,j,q)
            cap[j][S] = u
            edges = [(j,p,k) for p,k in earlier]
            if j:
                edges.append((j-1,S,d+j-1))
            if not edges:
                best[j][S],private[j][S] = u,w
                counts[j][S] = int(n <= 1 << target)
            else:
                old, ne = min((best[h][p],(h,p,k)) for h,p,k in edges)
                prev[j][S] = ne
                best[j][S] = max(u,old)
                private[j][S] = max(w,min(private[h][p] for h,p,k in edges))
                counts[j][S] = (sum(counts[h][p] for h,p,k in edges)
                                if n <= 1 << target else 0)
            obj.update(f'{S}:{j}:{q}:{n}:{u}:{w}:{best[j][S]}:{counts[j][S]};'.encode())
    assert best[m][amax] == target
    assert private[m][amax] == m*r
    j,S = m,amax
    trace = []
    while prev[j][S]:
        h,p,k = prev[j][S]
        trace.append((k,stages[S],cap[j][S]))
        j,S = h,p
    assert (j,S)==(0,0)
    trace.reverse()
    assert sorted(t[0] for t in trace) == list(range(d+m))
    norder = counts[m][amax]*factorial(m)
    assert 1 <= norder <= factorial(d+m)
    return dict(anchor_subsets=1 << d, DP_cells=(m+1) << d, minimum_bits=best[m][amax],
                private_with_board=private[m][amax], optimal_orders=norder,
                all_orders=factorial(d+m), trace_slot_rankdrop_bits=trace, DP_sha256=obj.hexdigest())


def lifted(x,y,ell):
    # Extrapolation of dimension bounds, not enumeration of larger spaces.
    L=1 << ell
    r=6+ell
    def spectrum(c):
        return [max((L >> a)*c[t-a] for a in range(ell+1) if 0<=t-a<=6) for t in range(r+1)]
    cx,cy=spectrum(x['counts']),spectrum(y['counts'])
    assert cx==cy and cx[2:4]==[9*L,6*L]
    assert 11*L <= 2*(8*L) and 9*L <= 2*(5*L)
    charges=[]
    for e2,e3 in ((8,6),(9,5),(9,6)):
        charges.append(max(15*L-e2*L,15*L-e3*L-3*L))
    assert charges==[7*L,7*L,6*L]
    assert 15*L-3*L-6*L==6*L and 15*L-9*L==6*L
    pre=3*L*r
    return dict(ell=ell,L=L,rank=r,old_bits=pre,final_bits=18*L,
                common_ghw=[15*L-i for i in cx[1:]],X=pre+7*L-1,Y=pre+6*L-1)


def main():
    small = [([1,2,3],2),([1,2,4,7],2)]
    labs=all_spaces()
    common=[16,17,32,33,48,49]
    U=[5,6,7,9,10,11,13,14,15]
    X=flag_test(U+common,labs,True)
    Y=flag_test([2]+U[1:]+common,labs,False)
    assert X['ghw']==Y['ghw']
    return {'scope':'synthetic; exact integer arithmetic, no RF or model',
            'bayes':bayes(*small[0]),'cuts':[brute(*case) for case in small],
            'lattice':[X,Y],'orders':[orders(D['columns'],D['exact_bits']) for D in (X,Y)],
            'projection_arithmetic':[lifted(X,Y,ell) for ell in range(11)]}


if __name__=='__main__':
    print(dumps(main(),sort_keys=True,indent=2))

