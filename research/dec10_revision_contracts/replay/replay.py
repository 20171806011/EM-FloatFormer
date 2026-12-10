"""Stdlib offline counterfactual; no model invocation. See README for access sets."""
import argparse, csv, hashlib, json, re, sys
from decimal import Decimal
from pathlib import Path
from collections import Counter

ROOT=Path(__file__).resolve().parent
A,B='A','B'
SLOTS=('RIVER','GROVE')
KEYS=('First','Second')
SYS='You report records from a radio log. Each record has a letter and a two-digit evidence tile, written together as LETTER@NN. A replacement supersedes its earlier record. Reply with ONLY the requested current record in exactly that format.'

def verify():
    for line in (ROOT/'INPUTS.sha256').read_text().splitlines():
        expected,name=line.split()
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=expected: raise ValueError(name)

def csv_read(name):
    return list(csv.DictReader((ROOT/'inputs/score'/name).read_text().splitlines()))

def pick(old,fresh,target):
    x=list(old); x[target]=fresh; return tuple(x)

def winner(row,kind,swap):
    a,b=[Decimal(row[f'{key}_{kind}']).quantize(Decimal('0.001')) for key in ('robust','fixed')]
    assert a!=b
    return A if ((a>b) != bool(swap)) else B

def counters(before,after,oldtruth,newtruth,k):
    u=1-k
    z=dict(n=1,post_pair=after==newtruth,pre_pair=before==oldtruth,
           trajectory=before==oldtruth and after==newtruth,
           edited_correct=after[k]==newtruth[k],stable_correct=after[u]==newtruth[u],
           stable_was_right_lost=before[u]==oldtruth[u] and after[u]!=newtruth[u],
           stable_was_wrong_restored=before[u]!=oldtruth[u] and after[u]==newtruth[u],
           gain_over_hold=before!=newtruth and after==newtruth,
           loss_vs_hold=before==newtruth and after!=newtruth)
    return {key:int(value) for key,value in z.items()}

def tally(acc,key,c):
    acc.setdefault(key,Counter()).update(c)

def score():
    rows=sorted((r for r in csv_read('source.csv') if r['robust']!='BEHUMA'),key=lambda r:r['id'])
    assert len(rows)==len(set(r['id'] for r in rows))==85
    agg={}; ledger=[]
    for rep in ('categorical','numeric'):
        q=csv_read(f'logits-history-{rep}.csv')
        def forced(row):
            a,b=Decimal(row['logp_A']),Decimal(row['logp_B'])
            assert a!=b
            return A if a>b else B
        preds={(int(x['index']),int(x['swap']),SLOTS.index(x['ask'])):forced(x) for x in q}
        assert len(q)==len(preds)==4*len(rows)
        for i,r in enumerate(rows):
            partner=rows[(i+37)%len(rows)]; k=i%2
            for s in range(2):
                stale,patch=winner(r,'target',s),winner(r,'contrast',s)
                stable=winner(partner,'target',s)
                before=pick((stable,stable),stale,k); truth=pick(before,patch,k)
                pair=tuple(preds[i,s,j] for j in range(2))
                # Other orientation reuses same row but reverses the label dictionary.
                agree=pair[k]!=preds[i,1-s,k]
                groups=('all','reversal' if stale!=patch else 'no_reversal',
                        'opposite_winners' if patch!=stable else 'same_winners')
                for name,after in [('hold',before),('regenerate_host',pair),('local_host',pick(before,pair[k],k)),
                                   ('local_agreement_else_hold',pick(before,pair[k],k) if agree else before),
                                   ('local_exact_read',pick(before,patch,k))]:
                    counts=counters(before,after,before,truth,k)
                    for group in groups: tally(agg,(rep,name,group),counts)
                    ledger.append(dict(study='score',source=r['id'],partner=partner['id'],orientation=s,representation=rep,
                                       target=SLOTS[k],policy=name,before=before,after=after,truth=truth,swapped_reads_agree=int(agree)))
    return agg,ledger

def typed():
    p=ROOT/'inputs/typed'; fixtures=json.loads((p/'fixtures.json').read_text())
    outs={}
    for line in (p/'outputs.jsonl').read_text().splitlines():
        x=json.loads(line); m=x['messages']; t=m[1]['content']
        assert len(m)==2 and m[0]=={'role':'system','content':SYS} and m[1]['role']=='user' and t not in outs and x['finish']=='stop'
        outs[t]=x['answer'].strip()
    assert len(outs)==78
    seen=set()
    def answer(old,j,rev=None):
        t=f'Radio log:\nFirst: {old[0]}\nSecond: {old[1]}'
        if rev: t+=f'\nReplacement: {KEYS[rev[0]]}: {rev[1]}'
        t+=f'\nWhat is the current {KEYS[j]} record?'
        seen.add(t);return outs[t]
    states={(r['id'],r['world']):r for r in fixtures['states']}
    assert len(states)==16 and len(fixtures['edges'])==32
    agg={}; ledger=[]
    for e in fixtures['edges']:
        i=e['id']; old=states[i,e['old']]; new=states[i,e['new']]
        k=e['key']; value=e['patch']; rev=(k,value)
        assert pick(tuple(old['read']),value,k)==tuple(new['read'])
        # Both truth tables are referenced only by the scoring loop below.
        before=tuple(answer(old['read'],j) for j in range(2))
        hist=tuple(answer(old['read'],j,rev) for j in range(2))
        snap=tuple(answer(new['read'],j) for j in range(2))
        variants={'hold_host':before,'all_history_host':hist,'local_history_host':pick(before,hist[k],k),
                  'all_snapshot_host':snap,'local_snapshot_host':pick(before,snap[k],k),
                  'local_direct_patch':pick(before,value,k),'all_direct_read':tuple(new['read'])}
        for name,after in variants.items():
            ledger.append(dict(study='typed',parent=i,old=e['old'],new=e['new'],target=KEYS[k],policy=name,
                               before=before,after=after,planted=new['truth'],emitted=new['read']))
            # All policies start from the same two ACTUAL host answers including
            # all_direct_read, which repairs both fields at post-edit time only.
            for axis in ('read','truth'):
                oldtruth=tuple(old[axis]); newtruth=tuple(new[axis])
                assert oldtruth[1-k]==newtruth[1-k]
                assert all(re.fullmatch('[AB]@[0-9]{2}',t,re.ASCII) for t in oldtruth+newtruth)
                counts=counters(before,after,oldtruth,newtruth,k)
                for group in ('all',i): tally(agg,(axis,name,group),counts)
    assert seen==set(outs)
    return agg,ledger

def data():
    verify(); a,aa=score(); b,bb=typed()
    # Preserve canonical key order and provide a plain-text row-level audit.
    summary={key:[dict(axis=k[0],policy=k[1],group=k[2],**dict(v)) for k,v in sorted(x.items())]
             for key,x in [('score',a),('typed',b)]}
    return summary,aa+bb
if __name__=='__main__':
    ap=argparse.ArgumentParser(); mx=ap.add_mutually_exclusive_group(); mx.add_argument('--ledger',action='store_true'); mx.add_argument('--tsv',action='store_true'); arg=ap.parse_args()
    x,rows=data()
    if arg.ledger:
        for row in rows: print(json.dumps(row,sort_keys=True,separators=(',',':')))
    elif arg.tsv:
        w=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
        cols=list(x['score'][0]); w.writerow(['study',*cols])
        for k,study in x.items():
            for row in study: w.writerow([k,*[row[c] for c in cols]])
    else: print(json.dumps(x,sort_keys=True,indent=2))
