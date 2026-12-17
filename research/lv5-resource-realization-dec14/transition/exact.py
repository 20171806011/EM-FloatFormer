"""Exact offline checks; scalar gates on the live data path, integers in compiler."""
from collections import Counter, deque
from itertools import combinations, product
from fractions import Fraction as F
import json


def parity(x):
    return x.bit_count() & 1


def graph_rows(n, edges):
    rows = [0] * n
    for i, j in edges:
        assert 0 <= i < j < n and not ((rows[i] >> j) & 1)
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def direct(edges, lin, x):
    return (sum((x >> i) & (x >> j) & 1 for i, j in edges) & 1) ^ parity(x & lin)


def xlin(rows, x):
    y = 0
    for i, row in enumerate(rows):
        if (x >> i) & 1:
            y ^= row
    return y


def basis(items):
    piv = {}
    dependencies = []
    for i, x in enumerate(items):
        p = 1 << i
        for j, (y, u) in sorted(piv.items()):
            if (x >> j) & 1:
                x, p = x ^ y, p ^ u
        if x:
            piv[(x & -x).bit_length()-1] = (x, p)
        else:
            dependencies.append(p)
    return sorted(piv.items()), dependencies


def coords(B, x):
    out = 0
    for k, (j, (y, _)) in enumerate(B):
        if (x >> j) & 1:
            out |= 1 << k
            x ^= y
    assert x == 0
    return out


def residual_width_formula(n, edges, lin, t):
    rows = graph_rows(n, edges)
    mask = (1 << t)-1
    cm = ((1 << n)-1) ^ mask
    B, K = basis([x & cm for x in rows[:t]])
    rank = len(B)
    polar = {k: xlin(rows[:t], k) & mask for k in K}
    h = [e for e in edges if e[1] < t]
    if any(parity(v & l) for v in polar.values() for l in K):
        one = 0
    else:
        eqs = [sum(parity(v & p) << i for i, (_, (_, p)) in enumerate(B))
               for v in polar.values()]
        eq_aug = [a | (direct(h, lin, k) << rank) for a, k in zip(eqs, K)]
        rk = len(basis(eqs)[0])
        one = (1 << (rank-rk)) if len(basis(eq_aug)[0]) == rk else 0
    return rank, (2 << rank)-one


def mul_program(cols, r):
    """Produce in-place linear map, no branching on a run's data."""
    a = [sum(((c >> i) & 1) << j for j, c in enumerate(cols)) for i in range(r)]
    rowops, colops = [], []
    rank = 0
    while rank < r:
        k = rank
        chosen = next(((i, j) for i in range(k, r)
                       for j in range(k, r) if (a[i] >> j) & 1), None)
        if chosen is None:
            break
        i, j = chosen
        if i != k:
            a[i], a[k] = a[k], a[i]
            rowops.append(('S', i, k))
        if j != k:
            for i in range(r):
                if (((a[i] >> j) ^ (a[i] >> k)) & 1):
                    a[i] ^= (1 << j) | (1 << k)
            colops.append(('S', j, k))
        for i in range(r):
            if i != k and ((a[i] >> k) & 1):
                a[i] ^= a[k]
                rowops.append(('L', i, k))
        for j in range(r):
            if j != k and ((a[k] >> j) & 1):
                # column j <- j XOR k, so right multiplication on a
                # state vector instead changes its coordinate k.
                for i in range(r):
                    if (a[i] >> k) & 1:
                        a[i] ^= 1 << j
                colops.append(('L', k, j))
        rank += 1
    assert a == [1 << i if i < rank else 0 for i in range(r)]
    return colops + [('Z', i) for i in range(rank, r)] + rowops[::-1]


def gates(reg, input_bit, prog):
    """Each instruction only reads at most two data bits and one incoming bit."""
    for op, *arg in prog:
        i = arg[0]
        if op == 'S':
            j = arg[1]
            # Three addressed XOR gates. No copy of the register file.
            reg[i] ^= reg[j]
            reg[j] ^= reg[i]
            reg[i] ^= reg[j]
        elif op == 'L':
            reg[i] ^= reg[arg[1]]
        elif op == 'Z':
            reg[i] = 0
        elif op == 'I':
            reg[i] ^= input_bit
        elif op == 'Q':
            reg[i] ^= reg[arg[1]] & input_bit
        else:
            raise AssertionError(op)


def compile_program(n, edges, lin):
    rows = graph_rows(n, edges)
    masks = [((1 << n)-1) ^ ((1 << t)-1) for t in range(n+1)]
    bb = [basis([x & mask for x in rows[:t]])[0] for t, mask in enumerate(masks)]
    r = max(map(len, bb))
    prog = []
    for t in range(n):
        old, new = bb[t:t+2]
        right = masks[t+1]
        a = [('Q', r, j) for j, (_,(v,_)) in enumerate(old) if (v >> t) & 1]
        if (lin >> t) & 1:
            a.append(('I', r))
        a += mul_program([coords(new, v & right) for _, (v, _) in old]
                         + [0]*(r-len(old)), r)
        w = coords(new, rows[t] & right)
        a += [('I', i) for i in range(r) if (w >> i) & 1]
        prog.append(a)
    return r, prog, bb


def run_program(n, x, r, prog, bb, rows, edges, lin):
    z = [0]*(r+1)
    for t, ops in enumerate(prog):
        gates(z, (x >> t) & 1, ops)
        s = x & ((1 << (t+1))-1)
        cut = ((1 << n)-1) ^ ((1 << (t+1))-1)
        assert z[r] == direct([e for e in edges if e[1] <= t], lin, s)
        assert xlin([v for _, (v,_) in bb[t+1]], sum(z[i] << i for i in range(r))) == (xlin(rows,s)&cut)
        assert not any(z[len(bb[t+1]):r])
    return z[r]


def matrix_check():
    checks = matrices = 0
    for r in range(4):
        for a in product(range(1<<r), repeat=r):
            prog = mul_program(a,r)
            for x in range(1<<r):
                reg=[(x>>i)&1 for i in range(r)]
                gates(reg,0,prog)
                assert xlin(a,x)==sum(b << i for i,b in enumerate(reg))
                checks += 1
            matrices += 1
    return dict(matrices=matrices, vectors=checks)


def graph_check():
    graphs = cuts = evals = 0
    width_changes = Counter()
    for n in range(1,6):
        universe = list(combinations(range(n),2))
        for g in range(1 << len(universe)):
            edges = [e for j,e in enumerate(universe) if (g>>j)&1]
            rows = graph_rows(n,edges)
            for lin in [0,(g^n)&((1<<n)-1)]:
                r, pg, bb = compile_program(n,edges,lin)
                table = [direct(edges,lin,x) for x in range(1<<n)]
                for x,z in enumerate(table):
                    assert run_program(n,x,r,pg,bb,rows,edges,lin)==z
                    evals+=1
                for t in range(n+1):
                    a,w = residual_width_formula(n,edges,lin,t)
                    actual = len({tuple(table[x+(y<<t)] for y in range(1<<(n-t)))
                                  for x in range(1<<t)})
                    assert a==len(bb[t]) and actual==w
                    width_changes['power_r' if w==(1<<a) else
                                  ('power_r_plus_1' if w==(2<<a) else 'in_between')] += 1
                    cuts+=1
                graphs+=1
    return dict(graph_affine_instances=graphs, cuts=cuts, exact_traces=evals,
                width_classes=dict(sorted(width_changes.items())))


def bounded_scan(n,p,x,y):
    b=(n+2*p-2)//(2*p-1)
    z=[0]*b
    a=0
    peak=0
    for k in range(2*p):
        seq=x if k%2==0 else y
        old = range(max(0,(k-1)*b), min(n,k*b)) if k else range(0)
        new = range(k*b,min(n,(k+1)*b)) if k < 2*p-1 else range(0)
        for i in range(n):
            c=(seq>>i)&1
            if i in old:
                a^=c & z[i-old.start]
                z[i-old.start]=0
            elif i in new:
                z[i-new.start]=c
        peak=max(peak,len(old)+1,len(new)+1)
    assert not any(z)
    return a, peak


def scan_check():
    runs=0
    for n in range(1,7):
        for p in range(1,n+2):
            for x,y in product(range(1<<n),repeat=2):
                a,s=bounded_scan(n,p,x,y)
                assert a==parity(x&y) and s<=(n+2*p-2)//(2*p-1)+1
                runs+=1
    return runs


def spectral_check():
    checks=0
    win=[]
    for n in range(1,4):
        N=1<<n
        h=[[(-1)**parity(x&y) for y in range(N)] for x in range(N)]
        assert all(sum(v*w for v,w in zip(a,b)) == (N if i==j else 0)
                   for i,a in enumerate(h) for j,b in enumerate(h))
        for a in range(1<<N):
            vals=[sum(h[x][y] for x in range(N) if (a>>x)&1) for y in range(N)]
            assert sum(v*v for v in vals)==N*a.bit_count()
            best=sum(abs(v) for v in vals)+sum(abs(v-N*(y==0)) for y,v in enumerate(vals))
            assert best*best <= 2*N**3
            checks+=1
            win.append((n,F(best,N*N)))
    return dict(one_bit_one_transfer_encoders=checks,
                max_certified_corr={str(n):str(max(q for k,q in win if n==k)) for n in range(1,4)})


def one_bit_checks():
    # Complete reachable truth tables of all 1-bit fixed-address programs on 4 bits.
    n=2
    N=1<<(2*n)
    all_bits=(1<<N)-1
    on=[sum(((x>>i)&1)<<x for x in range(N)) for i in range(2*n)]
    def run_rule(M,T,o):
        return ( (o&((M if T&4 else 0)|((all_bits^M) if T&8 else 0)))
               | ((all_bits^o)&((M if T&1 else 0)|((all_bits^M) if T&2 else 0))) )
    seen={0,all_bits}
    q=deque(seen)
    while q:
        m=q.popleft()
        for o,t in product(on,range(16)):
            z=run_rule(m,t,o)
            if z not in seen:
                seen.add(z); q.append(z)
    ip=sum(parity(x&(x>>n)&((1<<n)-1))<<x for x in range(N))
    err=min((m^ip).bit_count() for m in seen)
    assert err==2 and ip not in seen
    out=[]
    for n in range(1,9):
        # product recursion; group current clean parity, true answer and one-bit state
        D=Counter({(0,0):1})
        for _ in range(n):
            E=Counter()
            for (u,v),n0 in D.items():
                for x,y in product([0,1],repeat=2):
                    E[u^(x&y),x&(y^v)]+=n0
            D=E
        er=F(sum(k for (u,v),k in D.items() if u!=v),4**n)
        assert er==F(1,2)-F(n+1,2**(n+1))
        out.append(str(er))
    return dict(reachable_n2=len(seen), min_n2=str(F(err,N)), recursive_risks=out)


def grid_check():
    counts=[]
    for m in [2,3,4]:
        n=m*m
        e=[(i,j) for i,j in combinations(range(n),2)
           if abs(i//m-j//m)+abs(i%m-j%m)==1]
        rows=graph_rows(n,e)
        _,_,bb=compile_program(n,e,0)
        assert max(map(len,bb)) <= m
        ub=len(e)
        minimum_r=n
        count=0
        for S in combinations(range(n),n//2):
            a=sum(1<<i for i in S)
            cap=((1<<n)-1)^a
            crossing=[(u,v) if a&(1<<u) else (v,u) for u,v in e
                      if bool(a&(1<<u)) != bool(a&(1<<v))]
            r=len(basis([rows[i]&cap for i in S])[0])
            original=len(crossing)
            assert original*4>=m
            k=0
            while crossing:
                u,v=crossing[0]
                crossing=[(i,j) for i,j in crossing
                          if not (rows[u]&(1<<j) or rows[v]&(1<<i))]
                k+=1
            assert k*32>=original and r>=k
            minimum_r=min(minimum_r,r)
            ub=min(ub,original)
            count+=1
        counts.append(dict(side=m, balanced_cuts=count, min_cut_rank=minimum_r,
                           min_edge_crossings=ub,row_major_max_rank=max(map(len,bb))))
    return counts


def main():
    if not __debug__:
        raise RuntimeError('Do not disable assertions.')
    result=dict(in_place=matrix_check(), compiler=graph_check(),
                split_scan_exact_traces=scan_check(), signed_bound=spectral_check(),
                width_one=one_bit_checks(), grids=grid_check())
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
