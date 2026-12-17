"""Independent rational soft-codebook theory and frozen-bit receipt replay."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

S=(-1,1)
G=tuple(product(S,repeat=2))

def scores(panel):
    utility=lambda m,g:sum(a*b for a,b in zip(m,g))
    val=lambda m,g,h:F(1,2)+max(utility(m,g),utility(m,h))/4
    f=lambda p: sum(w*val(m,*p) for m,w in panel)
    return {q:f(q) for q in product(G,repeat=2)}

def panel(sample):
    return [(tuple(r*s for r,s in zip(ab,ss)),w/4) for ab,w in sample for ss in G]

def theory():
    mags=tuple(F(i,6) for i in range(7))
    tested=0;strict=0
    for a,b,c,d in product(mags,repeat=4):
        sample=(((a,b),F(1,3)),((c,d),F(2,3)))
        pop=panel(sample)
        ex=max(sum(w*ab[k] for ab,w in sample) for k in (0,1))
        mx=sum(w*max(ab) for ab,w in sample)
        pr=scores(pop)
        assert max(pr.values())==pr[((1,1),(-1,-1))]==F(1,2)+mx/4
        assert max(pr[((1,1),(-1,1))],pr[((1,1),(1,-1))])==F(1,2)+ex/4
        lhs=mx-ex
        d1=sum(w*max(0,ab[0]-ab[1]) for ab,w in sample)
        d2=sum(w*max(0,ab[1]-ab[0]) for ab,w in sample)
        assert lhs==min(d1,d2)
        assert (lhs>0)==(d1>0 and d2>0)
        strict+=lhs>0
        tested+=1
    a,b=F(3,4),F(1,4)
    e=((a,b),F(1,2)),((b,a),F(1,2))
    pop=panel(e)
    results=scores(pop)
    joint=lambda m,g:(1+g[0]*m[0])*(1+g[1]*m[1])/4
    J=sum(w*max(joint(m,g) for g in G) for m,w in pop)
    Sh=sum(w*joint(m,(z,z)) for m,w in pop if (z := (1 if sum(m)>=0 else -1)))
    assert (max(results.values()),J,Sh)==(F(11,16),F(35,64),F(7,16))
    return {'finite_symmetric_calibration_panels':tested,'strict_diagonal_gain_cases':strict,
            'example_shared_average':str(max(results.values())),'example_best_specialist_average':'5/8',
            'example_shared_both':str(Sh),'example_two_bits_both':str(J)}

def empirical(result_path,commit_path):
    x=json.loads(result_path.read_bytes()); c=json.loads(commit_path.read_bytes())
    h=sha256(commit_path.read_bytes()).hexdigest()
    assert h==x['commit_sha256']
    width={'shared':1,'short_only':1,'long_only':1,'both_two_bit':2,'zero':0}
    assert c['bits_per_trial']==width
    bl={k:int.from_bytes(bytes.fromhex(v),'little') for k,v in c['caches_packed'].items()}
    tab={r['id']:r for r in x['both_query_receipts']}
    assert len(tab)==384 and set(tab)==set(c['tokens'])
    pooled=Counter(); dates=defaultdict(Counter); byp=defaultdict(Counter)
    for j,u in enumerate(c['tokens']):
        r=tab[u]; lab=int(r['s']>0),int(r['r']>0)
        for k,w in width.items():
            z=(bl[k]>>(w*j))&((1<<w)-1)
            dp=((z,z) if k=='shared' else (z,1) if k=='short_only' else (1,z) if k=='long_only'
                else ((z&1),(z>>1)) if k=='both_two_bit' else (1,1))
            a=dp[0]==lab[0]; b=dp[1]==lab[1]
            assert r['correct'][k]==[a,b]
            for group in (pooled,dates[r['day']],byp[(r['day'],r['station'])]):
                group[k,'S']+=a;group[k,'R']+=b;group[k,'both']+=a and b
    for k in width:
        assert all(x['pooled'][k][d]==pooled[k,d] for d in ('S','R','both'))
    for date,g in dates.items():
        for k in width:
            assert all(x['by_day'][str(date)][k][d]==g[k,d] for d in ('S','R','both'))
    for (n,s),g in byp.items():
        for k in width:
            assert all(x['by_parent'][f'{n}-{s}'][k][d]==g[k,d] for d in ('S','R','both'))
    ave=lambda g,k,n: F(g[k,'S']+g[k,'R'],2*n)
    gains={n:ave(g,'shared',96)-max(ave(g,'short_only',96),ave(g,'long_only',96)) for n,g in dates.items()}
    gain0=ave(pooled,'shared',384)-max(ave(pooled,'short_only',384),ave(pooled,'long_only',384))
    assert gain0==F(1,24) and gains=={10:F(5,96),11:F(0),14:F(1,24),15:F(7,96)}
    assert x['gate']=='FINITE_NO_GO'
    assert F(pooled['shared','both'],384)==F(47,96)
    return {'commit_sha256':h,'bit_and_seal_decodings_verified':384*5*2,
            'pooled_shared_average_gain':str(gain0),'date_gains':{str(n):str(v) for n,v in gains.items()},
            'both_shared':'47/96','both_two_bits':'11/16'}
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--result',type=Path,default=Path(__file__).resolve().parent/'RESULT.json')
    p.add_argument('--commit',type=Path,default=Path(__file__).resolve().parent/'COMMITTED.json')
    a=p.parse_args()
    print(json.dumps({'posterior_theory':theory(),'empirical_frozen_bits':empirical(a.result,a.commit)},sort_keys=True))
