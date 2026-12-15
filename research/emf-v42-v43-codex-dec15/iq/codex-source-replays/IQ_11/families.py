#!/usr/bin/env python3
"""Additional per-label certificate and all 36 retained search tables.
No floating point is used for the no-go tests. Run python3 -I -B families.py.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from math import prod
from functools import lru_cache
import runpy
import sys
if not __debug__:
    raise RuntimeError('Leave assertions enabled')

root=Path(__file__).resolve().parent
v=runpy.run_path(str(root/'verify.py'))
n,M,q,D,T,beta=[v[x] for x in ('n','M','q','D','T','beta')]
h_lo=lru_cache(None)(v['h_lo'])
K=2*n*beta*(1-beta*151**2*n)
A=28945
gamma=K*A/(1+K*A)
cost=K*q*q/(4*n*(1+K*A))
assert gamma-M*cost>F(1,100)

def trunc(x,k=12):
    d=10**k
    return str(int(x))+'.'+str(int((x%1)*d)).zfill(k)

def rank(seq):
    piv={}
    for a in seq:
        while a:
            k=a.bit_length()
            if k not in piv:
                piv[k]=a
                break
            a ^= piv[k]
    return len(piv)

def count(rows,b):
    assert len(rows)==192
    cols=[v for p in rows for v in p]
    assert rank(cols)==b
    sig=[(x,y,x^y)for x,y in rows]
    S={v for z in sig for v in z}
    assert 0 not in S and len(S)==576 and max(S)<1<<b
    freq=[0]*(1<<b)
    for s,t in combinations(sig,2):
        for x in s:
            for y in t:freq[x^y]+=1
    assert sum(freq)==D and freq[0]==0
    # Walsh convolution of the one-symbol signatures. Remove same-symbol pairs.
    def wh(a):
        h=1
        while h<len(a):
            for k in range(0,len(a),2*h):
                for i in range(k,k+h):a[i],a[i+h]=a[i]+a[i+h],a[i]-a[i+h]
            h*=2
        return a
    other=wh([x*x for x in wh([int(i in S)for i in range(1<<b)])])
    assert all(other[s]==(1<<b)*(2*f+576*(s==0)+2*(s in S)) for s,f in enumerate(freq))
    digest=sha256(b''.join(x.to_bytes(2,'little')for x in cols)).hexdigest()
    return cols,freq,digest

def h12():
    def mul(a,b):
        return (b if a&1 else 0)^((0,2,3,1)[b] if a&2 else 0)
    rows=[]
    for i in range(n):
        x,y,u,w=[(i>>(2*j))&3 for j in range(4)]
        a=mul(x,x)^mul(x,y)^mul(2,mul(y,y))
        rows.append(tuple(sum(mul(t,z)<<(2*j) for j,z in enumerate((x,y,a,u,w,1))) for t in (1,2)))
    cols,f,hash12=count(rows,12)
    assert hash12=='b9037ecc0f6d931bef32f7f3d700f62a9b49af5d545967296d5bdc5f15f909dc'
    assert all(f[x^y]>0 for x,y in combinations(cols,2))
    holes=[k for k in range(1,4096) if not f[k]]
    assert len(holes)==48 and min(f[k^x] for k in holes for x in cols)==40
    # A fresh parity-preserving rank-11 code with no direct collision.
    # At positions 0,32,48 change the two bits, second bit, first bit respectively.
    fresh,fresh_f,fresh_hash=count([(512 | i,1024 | (2*i))for i in range(n)],11)
    delta=lambda a: a[0]^a[1]^a[65]^a[96]
    assert delta(cols)==0 and delta(fresh)==112
    assert (min(fresh_f[x]for x in fresh),max(fresh_f[x]for x in fresh))==(31,95)
    print('Fresh 11-bit example: direct collisions 0; same 12-bit syndrome, new difference 112.')
    print('12-bit check: rank 12, 4047 direct differences, 48 holes, min shifted frequency 40.')
    H15=1-(1-F(h_lo(15)[2],T))**384
    assert H15>F(1,98)
    print('All 384 weights >= 15 forces failure >=',trunc(H15/(1+2*H15)))
    for t in range(1,9):
        k=40*(t-1)
        H=1-(1-F(h_lo(k)[2],T))**384
        d=H/(1+2*H)
        required=gamma-4096*cost/t if t<8 else gamma
        assert d>=required
        print('remaining cosets',str(t)+('+' if t==8 else ''),'failure >=',trunc(d))
    print('Full-fiber mergers and parity-constrained labels obey the same per-label inequality.')

def build(k,raw):
    low=11-k
    L=1<<low
    modulus={2:7,3:11,4:19}[low]
    def step(v):
        return (v<<1)^(modulus if (v<<1)>=L else 0)
    assert sorted(map(step,range(L)))==list(range(L))
    assert sorted(v^step(v)for v in range(L))==list(range(L))
    S=[a for row in raw for a in row]
    assert len(S)==len(set(S)) and min(S)>0 and max(S)<1<<k
    hist=[0]*(1<<k)
    for a,b in combinations(S,2):hist[a^b]+=1
    rows=[]
    for triple in raw:
        assert triple[0]^triple[1]==triple[2]
        # A stable tie-break by the order in the table.
        a,b,_=sorted(triple,key=lambda z:hist[z])
        for u in range(L):
            rows.append(((a<<low)|u,(b<<low)|step(u)))
    cols,f,digest=count(rows,11)
    assert all(f[x]==hist[x>>low]*L-1 for x in cols)
    # A label determining either complete pair of parities (even with swaps)
    # must in particular determine the XOR of all 384 bits.
    allxor=any(all((h&v).bit_count()%2==1 for v in cols)for h in range(1,2048))
    weights=[f[x]for x in cols]
    H=1-prod(1-F(h_lo(w)[2],T)for w in weights)
    d=H/(1+2*H)
    assert d>gamma-M*cost
    return rows,weights,d,allxor,digest

def search(mode):
    results=[]
    for k in (7,8,9):
        lines=(root/'search'/('run%d.txt'%k)).read_text().splitlines()
        entries=[s.split() for s in lines if s.startswith('TABLE ')]
        assert len(entries)==12
        for i,e in enumerate(entries):
            assert int(e[1])==i
            raw=[tuple(map(int,a.split(',')))for a in e[3:]]
            rows,w,d,ax,digest=build(k,raw)
            results.append((d,k,i,rows,w,ax,digest))
    d,k,i,rows,w,ax,digest=min(results)
    if mode=='--columns':
        print('position\ta\tb\tF_a\tF_b')
        for j,(a,b)in enumerate(rows):print(j,a,b,w[2*j],w[2*j+1],sep='\t')
    elif mode=='--search':
        print('outer_bits\trestart\tsum_weights\tmin_w\tmax_w\tall_bit_xor\tfailure_lower_floor\tcolumns_sha256_u16le')
        for delta,x,r,table,weights,flag,key in results:
            print(x,r,sum(weights),min(weights),max(weights),int(flag),trunc(delta),key,sep='\t')
    else:
        print('Tables:',len(results),'edits per table:',D,'total enumerated:',len(results)*D)
        print('Tables without a total-bit parity:',sum(not r[5] for r in results))
        print('Weakest lower bound:',trunc(d),'at k, restart:',k,i,'all-bit parity:',ax)
        print('Columns SHA-256 (u16le):',digest)
        print('All retained tables fail even with clean old word and arbitrary decoder.')
if __name__=='__main__':
    mode=sys.argv[1:] or ['--verify']
    assert mode in [['--verify'],['--columns'],['--search']]
    if mode==['--verify']:h12()
    search(mode[0])
