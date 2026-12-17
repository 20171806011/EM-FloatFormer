#!/usr/bin/env python3
"""Independently score the logged candidate order and an already-published two-call contrast."""
import csv, json, sys
from pathlib import Path
from collections import defaultdict
d=Path(sys.argv[1] if len(sys.argv)>1 else '.')
rows=list(csv.DictReader((d/'rows.csv').open()))
raw=[json.loads(s) for s in (d/'raw.jsonl').read_text().splitlines()]
flip=str.maketrans('AB','BA')
def lookup(arm,episode,queried):
    return next(x for x in rows if (x['arm'],x['episode'],x['queried'])==(arm,episode,queried))
def score(x):
    a,b=sorted(raw[int(x['index'])]['probs']['top_logprobs'],key=lambda t:t['token'])
    assert a['token']=='A' and b['token']=='B'
    return a['logprob']-b['logprob']
report={}
for arm in ('history','snapshot','routed'):
  target=[x for x in rows if x['arm']==arm]
  for reader in ('native','paired'):
    point=[]
    for x in target:
        old,key,new=x['episode'].split('-')
        values=list(old)
        if x['queried']==key: truth=new
        else: truth=values[['Lark','Moss'].index(x['queried'])]
        assert truth==x['truth']
        v=score(x)
        if reader=='paired':
            flipped=old.translate(flip)+'-'+key+'-'+new.translate(flip)
            v-=score(lookup(arm,flipped,x['queried']))
        assert v!=0
        pred='A' if v>0 else 'B'
        if reader=='native': assert pred==x['pred']
        point.append((x['episode'],x['truth']==pred,x['unequal']=='True',x['edited']=='True',pred))
    groups=defaultdict(list)
    for e,hit,unequal,edited,pred in point: groups[e].append((hit,unequal))
    joined=[(all(x[0] for x in xs),xs[0][1]) for xs in groups.values()]
    report[arm+'/'+reader]={'fields':sum(x[1] for x in point),'joint':sum(t for t,u in joined),'unequal_joint':sum(t and u for t,u in joined),'edited':sum(hit and edit for _,hit,_,edit,_ in point),'retained':sum(hit and not edit for _,hit,_,edit,_ in point),'chose_A':sum(pred=='A' for *_,pred in point)}
print(json.dumps(report,indent=2,sort_keys=True))
