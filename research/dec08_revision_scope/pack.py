"""Compact the immutable logprobs; rescore independently from the source table."""
from pathlib import Path
import csv,sys,json
from run import render, load, stats, VARIANTS

def equivalent(a,b,tol=1e-4):
    keys=['logp_a','logp_b']
    for k in keys:
        x,y=a[k],b[k]
        if x is None or y is None:
            assert x==y
        else:
            assert abs(x-y)<=tol,(a,b)
    assert {k:v for k,v in a.items() if k not in keys}=={k:v for k,v in b.items() if k not in keys}

def pack(raw):
    items=load()
    m={r['id']:i for i,r in enumerate(items)}
    for mode,rep in VARIANTS:
        selected=[r for r in raw if (r['mode'],r['rep'])==(mode,rep)]
        assert len(selected)==340
        with Path(f'logits-{mode}-{rep}.csv').open('w',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['index','swap','ask','greedy_token','logp_A','logp_B'])
            for r in selected: w.writerow([m[r['id']],r['swap'],r['ask'],r['greedy'],r['logp_a'],r['logp_b']])

def unpack():
    items=load()
    rows=[]
    for mode,rep in VARIANTS:
        with Path(f'logits-{mode}-{rep}.csv').open() as f:
            seen=set()
            for r in csv.DictReader(f):
                i,s,k=int(r['index']),int(r['swap']),r['ask']
                assert (i,s,k) not in seen
                seen.add((i,s,k))
                _,z=render(mode,rep,i,s,k,items)
                rows.append(z|dict(greedy=r['greedy_token'],
                                   logp_a=float(r['logp_A']) if r['logp_A'] else None,
                                   logp_b=float(r['logp_B']) if r['logp_B'] else None))
            assert len(seen)==340
    return rows

if __name__=='__main__':
    if len(sys.argv)>=2:
        raw=json.loads(Path(sys.argv[1]).read_text()); pack(raw)
        index=lambda z: tuple(z[k] for k in ['id','mode','rep','swap','ask'])
        lookup={index(z):z for z in raw}
        for z in unpack(): equivalent(z,lookup[index(z)],0)
        if len(sys.argv)>2:
            fresh=json.loads(Path(sys.argv[2]).read_text())
            discrepancy=0
            for z in fresh:
                base=lookup[index(z)]
                equivalent(z,base,float("inf"))
                discrepancy=max([discrepancy]+[abs(z[k]-base[k]) for k in ('logp_a','logp_b') if z[k] is not None])
            print('Rechecked rows:',len(fresh),'max absolute log probability difference:',discrepancy,file=sys.stderr)
    print(json.dumps(stats(unpack()),indent=2))
