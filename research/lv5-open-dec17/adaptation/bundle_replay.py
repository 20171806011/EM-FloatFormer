#!/usr/bin/env python3
"""Synthetic precommit / hard-prefix replay. Paired comparison only."""
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random
from collections import Counter
import json

T=32768
N=8

def tick_phase(beta,phase,t):
    n,d=beta.numerator,beta.denominator
    assert 0<=phase<d
    return (n*t+phase)//d > (n*(t-1)+phase)//d

def parity(x,a,b):
    return ((x>>a)^(x>>b))&1

def seal(x,S,pads,groups):
    if not S: return 0
    vals=[((x>>i)&1)^pads[groups[i]] for i in S] # external device fixture
    return sum((y^vals[0])<<j for j,y in enumerate(vals[1:]))

def query_bit(e,sealword,S):
    u,v=e
    if u not in S or v not in S: return None
    z=lambda i: (sealword>>(i-1))&1 if i else 0
    return z(S.index(u))^z(S.index(v))

def run(name,seed):
    data=Random(seed)
    private=Random(seed+20000)
    # Read-only labels and seeds are chosen before packets.
    phases=[private.randrange(8),private.randrange(8)]
    phases8=[private.randrange(16),private.randrange(16)]
    two_groups=name in ('known_group','unknown_group')
    if two_groups:
        V=[tuple(range(4)),tuple(range(4,8))]
        G=(0,)*4+(1,)*4
    else:
        V=[tuple(range(8))]
        G=(0,)*8
    a=Q(3) if name=='unknown_group' else Q(3,2)
    phases4=[private.randrange(4),private.randrange(4)]
    K={'blind4':4,'cap2':2,'known_edge':2,'exposed8':8,
       'known_group':3,'unknown_group':3}[name]
    data_bits=2 if two_groups else 3
    seen=[0,0]
    c=Counter()
    mleft=a*N
    for t in range(1,T+1):
        v=data.getrandbits(1) if two_groups else 0
        e=tuple(sorted(data.sample(V[v],2)))
        # Fix the oblivious target and pair without looking at the seal.
        raw=data.randrange(256)
        pads=(data.getrandbits(1),data.getrandbits(1))
        seen[v]+=1
        dither=private.randrange(256) if name=='exposed8' else 0
        if name=='blind4':
            S=tuple(sorted(private.sample(V[0],4))) if tick_phase(Q(3,8),phases[0],t) else ()
        elif name=='cap2':
            S=tuple(sorted(private.sample(V[0],2))) if tick_phase(Q(3,4),phases4[0],t) else ()
        elif name=='known_edge':
            S=e if tick_phase(Q(3,4),phases4[1],t) else ()
        elif name=='exposed8':
            S=V[0] if tick_phase(Q(3,16),phases8[0],t) else ()
        elif name=='unknown_group':
            group=(t+phases[0])%2
            S=tuple(sorted(private.sample(V[group],3)))
        else:
            S=tuple(sorted(private.sample(V[v],3))) if tick_phase(Q(1,2),phases[v]%2,seen[v]) else ()
        # Actuation checks the entire scheduled width before any read.
        assert len(S)<=K and c['probes']+len(S)<=a*(N+t)
        c['probes']+=len(S)
        c['purchased_bundles']+=bool(S)
        mleft=min(mleft,a*(N+t)-c['probes'])
        code=seal(raw^dither,S,pads,G)
        if name=='exposed8':
            # The label is now visible before the query. Complete cells
            # support every edge; the catchall deliberately abstains.
            label=min(code,7) if S else 7
            assert label<1<<data_bits
            if label!=7:
                e=(0,7)
                ans=query_bit(e,label,S)^parity(dither,*e)
            else:
                e=(0,1)
                ans=None
        else:
            assert code<1<<data_bits
            ans=query_bit(e,code,S)
        truth=parity(raw,*e)
        c['accepted']+=ans is not None
        c['wrong']+=ans is not None and ans!=truth
        assert c['wrong']==0
    return dict(name=name,seed=seed,ticks=T,initial_quiet_ticks=N,
                max_width=K,data_bits=data_bits,rate=str(a),minimum_balance=str(mleft),
                realized_coverage=c['accepted']/T,
                realized_probe_rate=str(Q(c['probes'],T)),**c)

def phase_certificate():
    # The complete star sets are all triples of four. The test reads no
    # target labels and counts every hidden rotor phase, not a lucky one.
    chosen=list(combinations(range(4),3))
    counts=Counter()
    for j,e in enumerate(combinations(range(4),2)):
        for t,v in enumerate([0,1,0,0,1,1,1,0]*13,1):
            matches=0
            for phase,S in product(range(2),chosen):
                matches+=((phase+t)%2==v and set(e)<=set(S))
            assert Q(matches,2*len(chosen))==Q(1,4)
            m=0
            for phase,S in product(range(2),chosen):
                m+=tick_phase(Q(1,2),phase,t) and set(e)<=set(S)
            assert Q(m,2*len(chosen))==Q(1,4)
            counts['edge_and_slot_checks']+=2
    return dict(counts,coverage_per_group_each_fixed_slot='1/4',late_context_mean_cost=3,
                early_context_mean_cost='3/2')

if __name__=='__main__':
    names=('blind4','cap2','known_edge','exposed8','unknown_group','known_group')
    rows=[run(name,93000+i) for i,name in enumerate(names)]
    print(json.dumps(dict(rows=rows,executed_ticks=len(rows)*T,
                         balanced_phase_crosscheck=phase_certificate()),
                     sort_keys=True,indent=2))
