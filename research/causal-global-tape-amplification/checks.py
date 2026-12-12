"""Independent exact checks of the all-word event, slack geometry and codes."""
from collections import deque, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json

if not __debug__:
    raise RuntimeError('Python assertions disabled')


def table(m,L):
    # Name i*L+t encodes BOTH lane i and phase t. C=0, S=1.
    A, B = m*L, m*L+1
    D = []
    for i in range(m):
        for t in range(L):
            c = i*L+(t+1)%L
            s = ((i+1)%m)*L+t+1 if t+1<m else A if t+1==m else i*L+t
            D.append((c,s))
    return D+[(A,A),(B,B)]


def toy():
    m,L,n = 2,4,5
    f = ['1100','1110']
    D = table(m,L)
    T, A, B, W = m+L+n, m*L, m*L+1, m*L+2
    out = list(map(int,''.join(f)))+[1,0]
    # One bit per word: this is a complete truth table, not sampling.
    target = 0
    masks = [[0,0] for _ in range(T)]
    for i,x in enumerate(product((0,1),repeat=T)):
        b = 1<<i
        z = 0
        for j,a in enumerate(x):
            masks[j][a] |= b
            z = B if j+1==m and a==1 else D[z][a]
        if out[z]:
            target |= b
    profile = []
    for cut in range(T+1):
        block = 2**(T-cut)
        profile.append(len({(target >> (i*block)) & ((1<<block)-1) for i in range(2**cut)}))
    assert profile[m+L:m+L+3]==[W]*3

    def run(d,s,tape):
        bits = [0]*len(d)
        bits[s] = (1<<(2**T))-1
        for reset,mask in zip(tape,masks):
            nxt = [0]*len(d)
            for z,v in enumerate(bits):
                if not v:
                    continue
                if reset and z==A:
                    nxt[B] |= v
                else:
                    c,h = d[z]
                    nxt[c] |= v & mask[0]
                    nxt[h] |= v & mask[1]
            bits = nxt
        assert not any(bits[W:])
        return sum(v for v,b in zip(bits,out) if b)

    d = D[:]
    for i in range(m):
        for t in range(m):
            if t==m-1:
                d.append((i*L+m,B))
            else:
                d.append((W+i*m+t+1, W+((i+1)%m)*m+t+1))
    assert len(d)==W+m*m and run(d,W,[0]*T)==target
    good = 0
    weight = 0
    for tape in product((0,1),repeat=T):
        ok = run(D,0,tape)==target
        assert ok==(any(tape[m:m+L]) and not any(tape[m+L:]))
        if ok:
            good += 1
            weight += 4**(T-sum(tape))
    rho = Fraction(weight,5**T)
    assert rho==(1-Fraction(4,5)**L)*Fraction(4,5)**n
    return dict(m=m,L=L,n=n,W=W,T=T,words=2**T,tapes=2**T,all_word_tape_pairs=4**T,
                simultaneous_good_tapes=good,success_at_p_one_fifth=str(rho),cut_widths=profile,
                deterministic_upper_size=len(d))


def finite():
    # Check rank persistence and orbit trapping for every small unary map,
    # including all noninvertible maps. Repetition certifies the infinite tail.
    maps = ranks = traps = 0
    for v in range(1,7):
        allnames = set(range(v))
        for C in product(range(v),repeat=v):
            maps += 1
            P = [allnames]
            for _ in range(v+1):
                P.append({C[i] for i in P[-1]})
            assert P[v]==P[v+1]
            for k in range(v):
                if len(P[k+1])>=v-k:
                    assert len(P[-1])>=v-k
                    ranks += 1
            for i in range(v):
                seen = {i}
                z = i
                sizes = []
                for _ in range(v+1):
                    z = C[z]
                    seen.add(z)
                    sizes.append(len(seen))
                assert sizes[-1]==sizes[-2]
                for k in range(v):
                    if sizes[k]<=k+1:
                        assert sizes[-1]==sizes[k]
                        traps += 1
    return dict(unary_maps=maps,rank_hypotheses=ranks,orbit_hypotheses=traps)


def arithmetic():
    assert 9913**761*1000 < 999*13*10000**760
    fixtures=[]
    for k in [0,1,2,10,100]:
        m = (2*k+1)*(k+1)+1
        N = 2*760+1
        M = m+m*N+3
        L,n = N*M, 2*M+k+2
        W = m*L+2
        assert L>=760*n and m>=k+2
        fixtures.append(dict(k=k,m=m,N=N,M=M,L=L,n=n,W=W,T=m+L+n,
                             deterministic_lower=W+k+1,deterministic_upper=W+m*m))
    for u in [1,2,3,10,100]:
        qn = Fraction(2*u-1,2*u)
        assert qn*(1-qn**(4*u*u)) > 1-Fraction(1,u)
    for m,N in [(2,3),(7,5),(16,9)]:
        M = m+m*N+3
        cols = [''.join('1' if i<m or i==m+1+a*N+j else '0'
                        for j in range(N) for i in range(M)) for a in range(m)]
        assert len({(f+f)[i:i+2*M+1] for f in cols for i in range(N*M)}) == m*N*M
        for f in cols:
            assert f[:m]=='1'*m
            assert all(((f+f)[i:i+3]=='011')==(i%M==M-1) for i in range(N*M))
    return fixtures


# Compact secondary certificate: merge distinct 17-bit rotation classes
# via shared 16-bit contexts. The generator need not be trusted because the
# actual seven complete strings are checked for the required properties.
def build(m,h,num):
    mask = (1<<h)-1
    def rots(x):
        return [((x<<d)&mask)|(x>>(h-d)) for d in range(h)]
    ids = {}
    for x in range(1,mask):
        if x not in ids:
            R=rots(x)
            assert len(set(R)) == h
            ids.update(dict.fromkeys(R,x))
    left=set(ids.values())
    roots=sorted(x for x in left if '1'*m in bin(x))
    for i in range(m):
        root=next(u for u in roots if u in left)
        used=[root]
        left.remove(root)
        for x in used:
            if len(used)>=num: break
            for j in range(h):
                nbr = ids.get(x^(1<<j))
                if nbr in left:
                    left.remove(nbr)
                    used.append(nbr)
                    if len(used)==num:break
        assert len(used)==num
        edges=defaultdict(list)
        for x in used:
            for e in rots(x):
                edges[e>>1].append(e & (mask>>1))
        stack=[root>>1];rev=[]
        while stack:
            x=stack[-1]
            if edges[x]: stack.append(edges[x].pop())
            else: rev.append(stack.pop() & 1)
        f=''.join(map(str,rev[-2::-1]))
        assert len(f)==num*h
        j=(f+f).index('1'*m)
        yield f[j:] + f[:j]


def compact():
    k,m,L,r,n = 1,7,14450,16,19
    colors = list(build(m,17,850))
    W = m*L+2
    assert m>(2*k+1)*(k+1) and n>=k+2+r and len(colors)==m
    assert all(len(f)==L and f[:m]=='1'*m for f in colors)
    seen = set()
    for f in colors:
        doubled = f+f
        for i in range(L):
            w = doubled[i:i+r+1]
            assert '0' in w and '1' in w and w not in seen
            seen.add(w)
    assert len(seen)==W-2
    D = table(m,L)
    assert len({c for c,_ in D})==W
    indeg = [0]*W
    for _,s in D:
        indeg[s] += 1
    assert max(indeg[:-2])==1 and indeg[-2:]==[m+1,1]
    # All possible selector prefixes, with no free label.
    frontier = {0}
    for _ in range(m-1):
        frontier = {y for z in frontier for y in D[z]}
    assert frontier=={i*L+m-1 for i in range(m)}
    assert {D[z][1] for z in frontier}=={W-2}
    live = {D[z][0] for z in frontier}
    assert all(D[z][1]==z for z in live)
    # BFS plus the live self-loops certifies exact padding to a common cut.
    dist,q = {v:0 for v in live},deque(live)
    while q:
        z = q.popleft()
        for v in D[z]:
            if v not in dist:
                dist[v]=dist[z]+1
                q.append(v)
    assert len(dist)==W-1 and W-1 not in dist and max(dist.values())==dist[W-2]==L
    # Bottom-up equality of full suffix functions, without a window argument.
    ids = list(map(int,''.join(colors)))+[1,0]
    profile = []
    for j in range(1,n+1):
        signatures = {}
        ids = [signatures.setdefault((ids[c],ids[s]),len(signatures)) for c,s in D]
        profile.append(len(signatures))
    assert profile[-(k+3):]==[W]*(k+3)
    d = 2178
    num = (d**L-(d-1)**L)*(d-1)**n
    den = d**(L+n)
    assert 100*num>99*den
    return dict(m=m,k=k,L=L,r=r,n=n,W=W,T=m+L+n,p='1/2178',
                first_late_bright=m+L,distinct_windows=len(seen),suffix_counts=profile,
                color_sha256_ascii=sha256(''.join(colors).encode()).hexdigest(),
                deterministic_lower=W+2,deterministic_upper=W+m*m,
                floor_success_times_10_power_12=10**12*num//den)


if __name__=='__main__':
    print(json.dumps(dict(toy=toy(),finite=finite(),arithmetic=arithmetic(),compact=compact()),
                     indent=2,sort_keys=True))
