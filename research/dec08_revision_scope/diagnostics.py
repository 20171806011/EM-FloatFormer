"""Shortcut checks and replay diagnostics, without a new inference intervention."""
from collections import Counter
from pathlib import Path
import json,sys,csv
from pack import unpack
from run import VARIANTS, load, scores, win, IDS

def forced(r):
    a,b=r['logp_a'],r['logp_b']
    if a is None or b is None or a==b: return None
    return 'A' if a>b else 'B'

def idx(r):return tuple(r[k] for k in ['id','ask','swap','mode','rep'])

def diagnose(rows):
    out={}
    cases=load()
    by_id={r['id']:i for i,r in enumerate(cases)}
    for mode,rep in VARIANTS:
        data=[r for r in rows if (r['mode'],r['rep'])==(mode,rep)]
        for r in data:
            z=by_id[r['id']]
            p,q=cases[z],cases[(z+37)%len(cases)]
            initial={r['target']:win(scores(p,'target',r['swap'])),
                     IDS[1-(z%2)]:win(scores(q,'target',r['swap']))}
            assert set(initial)==set(IDS)
            patch={r['target']:win(scores(p,'contrast',r['swap']))}
            assert (initial|patch)[r['ask']]==r['truth']
        g=Counter(r['greedy'] for r in data)
        d=Counter(f"{r['ask']}->{forced(r)}" for r in data)
        opp=[r for r in data if r['opposition'] and not r['updated']]
        out[f'{mode}_{rep}']=dict(greedy_tokens=g,field_to_forced_label=d,
                unchanged_conflict_rows=len(opp),
                unchanged_conflict_matches_patch=sum(forced(r)==r['patch_winner'] for r in opp),
                direct_keyed_answers_correct=len(data))
    return out

def repeat_summary(rows,spec):
    lookup={idx(r):r for r in rows}
    match=Counter()
    err=[]
    for r in spec:
        z=lookup[idx(r)]
        match['queries']+=1
        match['greedy_agreement']+=r['greedy']==z['greedy']
        match['forced_agreement']+=forced(r)==forced(z)
        err.extend(abs(r[k]-z[k]) for k in ('logp_a','logp_b') if r[k] is not None and z[k] is not None)
    return dict(match)|dict(maximum_token_logprob_difference=max(err))

if __name__=='__main__':
    rows=unpack()
    if len(sys.argv)==4:
        replays={k:json.loads(Path(f).read_text()) for k,f in zip(('concurrent_subset','serial_subset','serial_repeat'),sys.argv[1:])}
        m={z['id']:i for i,z in enumerate(load())}
        with Path('subset-logits.csv').open('w',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['replay','index','mode','rep','swap','field','greedy','A','B'])
            for k,a in replays.items():
                for r in a: w.writerow([k,m[r['id']],r['mode'],r['rep'],r['swap'],r['ask'],r['greedy'],r['logp_a'],r['logp_b']])
    elif Path('subset-logits.csv').exists():
        a=load()
        replays={}
        for r in csv.DictReader(Path('subset-logits.csv').open()):
            d=dict(id=a[int(r['index'])]['id'],mode=r['mode'],rep=r['rep'],swap=int(r['swap']),ask=r['field'],
                   greedy=r['greedy'],logp_a=float(r['A']) if r['A'] else None,logp_b=float(r['B']) if r['B'] else None)
            replays.setdefault(r['replay'],[]).append(d)
    else:
        replays={}
    print(json.dumps(dict(shortcuts=diagnose(rows),replays={k:repeat_summary(rows,v) for k,v in replays.items()},
         serial_two_runs=repeat_summary(replays['serial_subset'],replays['serial_repeat']) if replays else None),indent=2))
