"""Exact independent checks. No use of the packed inverse or generator."""
from collections import deque
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError('Python assertions disabled')


def table(L):
    return [((i+1) % L, i if i else L) for i in range(L)]+[(L,L),(L+1,L+1)]


def levels(f,n):
    # Complete binary suffix response equality via bottom-up exact signatures.
    D = table(len(f))
    ids = list(map(int, f))+[1,0]
    yield ids
    for _ in range(n):
        sig = {}
        ids = [sig.setdefault((ids[a],ids[b]), len(sig)) for a,b in D]
        yield ids


def packed():
    data = Path('ShortData.lean').read_text()
    match = re.search(r'^def ink : Nat := (0x[0-9a-f]+)$',data,re.M)
    L,n = 11393,15
    ink = int(match.group(1),16)
    assert ink < 2**L
    f = format(ink, '0%db'%L)[::-1]
    assert f[:2] == '11'
    u = f+f
    w = [u[i:i+14] for i in range(L)]
    assert len(set(w)) == len(w) and all(set(x)=={'0','1'} for x in w)
    key = sha256(f.encode('ascii')).hexdigest()
    assert key == '31ff5e07090872b1515efa0543701f44bdd839079e82a8b1c39b6333c4547e0b'
    counts = [len(set(ids)) for ids in levels(f,n)]
    assert counts[-3:] == [L+2]*3
    # Reach from the non-shortcut first letter, free padding via the S loop.
    D = table(L)
    dist, q = {1:0}, deque([1])
    while q:
        z = q.popleft()
        for v in D[z]:
            if v not in dist:
                dist[v] = dist[z]+1
                q.append(v)
    assert D[1][1]==1 and len(dist)==L+1 and L+1 not in dist
    assert dist[L]==max(dist.values())==L
    # Optimize the two terms exactly at a nearby real ratio via integer powers.
    assert 100**11392 * 11392**11392 * 15**15 < 99**11392 * 11407**11407
    assert all(15*(2**(n-1)+n-1) <= 11392*n for n in range(2,15))
    d = 1719
    z, y = (d**L-(d-1)**L)*(d-1)**n, d**(L+n)
    assert 100*z>99*y
    return dict(ink_sha256_ascii=key,distinct_windows=len(w),response_counts=counts,
                L=L, n=n, W=L+2, left=L+1, T=L+1+n, p='1/1719',
                floor_10_power_12_success=(10**12*z)//y)


def arbitrary():
    total = full = tested = 0
    for L in range(4,10):
        for f in product('01',repeat=L):
            for b,ids in enumerate(levels(f,7)):
                total += 1
                same = {}
                # Without a wrap-around the entire suffix function factors
                # through the b+1-bit word, for every possible coloring.
                for i in range(1,L-b):
                    w = f[i:i+b+1]
                    assert same.setdefault(w,ids[i])==ids[i]
                    tested += 1
                if len(set(ids))==L+2:
                    full += 1
                    assert L <= 2**(b+1)+b+1
    return dict(configurations=total, distinguishable=full, local_responses=tested)


print(json.dumps(dict(packed=packed(), arbitrary_colors=arbitrary()),sort_keys=True,indent=2))
