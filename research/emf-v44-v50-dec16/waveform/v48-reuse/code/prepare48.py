"""Prepare only V48 isolated branch roster; all observation tensors stay as old V47 bytes."""
from pathlib import Path
from collections import Counter,defaultdict
import json,secrets,sys
import numpy as np
def need(x,msg='V48 frozen reuse'):
    if not x:raise ValueError(msg)
def read(p):return [json.loads(line) for line in p.read_text().splitlines()]
def write(p,seq):
    with p.open('x') as f:
        for x in seq:f.write(json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':'))+'\n')
def run(v47,v46,out):
    # Do not read V47 blind_maps.jsonl at all before the independently audited
    # main gate. It is a deferred address-only dependency, not a feature.
    original=('uid','main_x','main_w','ref_x','ref_w')
    with np.load(v47/'address_blind.npz',allow_pickle=False) as q:
        need(set(q.files)==set(original))
        old={a:q[a] for a in original}
    with np.load(v46/'inputs.npz',allow_pickle=False) as raw:
        need(set(raw.files)==set(original))
        p={str(k):i for i,k in enumerate(raw['uid'])}
        for a in original:
            if a=='uid':continue
            z=raw[a]
            indices=[p[str(x)] for x in old['uid']]
            need(old[a].dtype==z.dtype and old[a].tobytes()==z[indices].tobytes(),'old V46 input mismatch')
    y=read(v47/'evaluator/blind_truth.jsonl')
    need(len(y)==len(old['uid'])==len(set(old['uid']))==6 and old['uid'].tolist()==[p['uid'] for p in y])
    need(len({p['root'] for p in y})==1)
    need(Counter(p['binding'] for p in y)==dict.fromkeys(('P','Q','ABSENT'),2))
    pairs={(tuple(p['history']),p['ref_symbol']):i for i,p in enumerate(y)}
    histories=[(0,1),(1,0)]
    need(set(pairs)=={(a,b) for a in histories for b in (0,1,2)})
    H=[old['main_x'][i].tobytes()+old['main_w'][i].tobytes() for i in range(6)]
    R=[old['ref_x'][i].tobytes()+old['ref_w'][i].tobytes() for i in range(6)]
    need(len(set(H))==2 and len(set(R))==3)
    for history in histories:
        need(len({H[pairs[history,v]] for v in (0,1,2)})==1)
    for v in (0,1,2):
        a,b=[pairs[z,v] for z in histories]
        need(R[a]==R[b] and y[a]['binding']==('ABSENT' if v==2 else 'PQ'[histories[0].index(v)])
             and y[b]['binding']==('ABSENT' if v==2 else 'PQ'[histories[1].index(v)]))
    # One true late ref in each occupied slot, 4 absent queried slots with
    # the same globally-present ref, and 4 absent queried slots from the two
    # truly absent V47 late probes. No outcome can affect case order.
    branch=[]
    for p in y:
        for side in ('P','Q'):
            public=dict(pair_uid=p['uid'],branch_uid=secrets.token_hex(16),query_slot=side)
            target='YES' if p['binding']==side else 'NO'
            private=dict(**public,expected=target,binding=p['binding'],history=p['history'],ref_symbol=p['ref_symbol'])
            branch.append((public,private))
    secrets.SystemRandom().shuffle(branch)
    need(len({x[0]['branch_uid'] for x in branch})==12)
    need(Counter(x[1]['expected'] for x in branch)=={'YES':4,'NO':8})
    need(Counter(x[1]['expected'] for x in branch if x[1]['binding']!='ABSENT')=={'YES':4,'NO':4})
    write(out/'questions.jsonl',(x[0] for x in branch))
    write(out/'evaluator/truth.jsonl',(x[1] for x in branch))
    write(out/'READY.json',[dict(main_branches=12,source_HR_pairs=6,physically_unique_H=2,physically_unique_R=3,
       exact_old_V46_and_V47_observations=True,new_waveform_samples=0,new_projections=0,read_address_table=False,
       prelocked='V48 paired binary readiness only; address conditional')])
    print('V48 ready: 12 branches from 6 identical old H/R pairs; no address access.')
if __name__=='__main__':run(*(Path(p) for p in sys.argv[1:]))

