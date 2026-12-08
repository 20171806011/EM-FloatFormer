import itertools
import json
import random

def par(q,x):
    return (q & x).bit_count() & 1

def cell_check(n):
    N = 1 << n
    truths = [sum(par(q,x)<<x for x in range(N)) for q in range(N)]
    pair = [(1<<i)|(1<<j) for i,j in itertools.combinations(range(n),2)]
    max_cell = cells = 0
    for S in range(1,1<<N):
        forms = {0,S}
        for i in range(n):
            f = truths[1<<i] & S
            forms.update((f,S^f))
        pair_ok = all((truths[q]&S) in forms for q in pair)
        all_ok = all((v&S) in forms for v in truths)
        assert pair_ok == all_ok
        if pair_ok:
            cells += 1
            max_cell = max(max_cell,S.bit_count())
    assert max_cell == 1<<((n+1).bit_length()-1)
    return dict(n=n,subsets=(1<<N)-1,good=cells,max_cell=max_cell)

def basis_test(n):
    N=1<<n
    r=(n+1).bit_length()-1
    cols = [i if i<(1<<r) else 0 for i in range(1,n+1)]
    pivots = {1<<k for k in range(r)}
    other = [i for i in range(1,n+1) if i not in pivots]
    ck = [((1<<(i-1)) ^ sum(1<<((1<<k)-1) for k in range(r) if (cols[i-1]>>k)&1)) for i in other]
    def syn(q):
        s = 0
        for j,col in enumerate(cols):
            if q>>j&1:
                s ^= col
        return s
    assert all(syn(c)==0 for c in ck)
    assert len(ck)==n-r
    for q in range(N):
        s = syn(q)
        ep = (1<<(s-1)) if s else 0
        rest = ep^q
        combined = ep
        for i,c in zip(other,ck):
            if rest>>(i-1)&1:
                combined ^= c
        assert combined==q
    rng=random.Random(20261208+n)
    n_eval = 0
    stream = itertools.product(range(N),repeat=2) if n<=7 else ((rng.randrange(N),rng.randrange(N)) for _ in range(4096))
    for x,q in stream:
        s = syn(q)
        ep = (1<<(s-1)) if s else 0
        rest = q^ep
        cache = tuple(par(c,x) for c in ck)
        reply = (sum(v for i,v in zip(other,cache) if rest>>(i-1)&1)+par(ep,x))&1
        assert reply == par(q,x)
        n_eval += 1
    return dict(n=n,cache=n-r,masks=N,decoder_checks=n_eval)

print(json.dumps(dict(exhaustive_cells=[cell_check(n) for n in range(5)],
    basis=[basis_test(n) for n in (*range(8),8,9,10,11,12,13,14,15)]), indent=2))
