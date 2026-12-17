#!/usr/bin/env python3
"""Secondary native unconstrained greedy response control. No raw-token bias or A/B grammar."""
import csv,json,os
from pathlib import Path
from run import req,sample
out=Path(os.environ.get('OUT','.'))
out.mkdir(exist_ok=True,parents=True)
rows=list(sample())
uniques=sorted({r['prompt'] for r in rows})
text={}
with (out/'greedy_raw.jsonl').open('w') as f:
    for i,p in enumerate(uniques):
        messages=[]
        for x in p.split('<|im_start|>')[1:-1]:
            role,msg=x.split('\n',1);messages.append(dict(role=role,content=msg.split('<|im_end|>')[0]))
        resp=req('/v1/chat/completions',dict(messages=messages,max_tokens=12,temperature=0,seed=72819,cache_prompt=False))
        c=resp['choices'][0]; answer=c['message']['content'];text[p]=answer.strip()
        f.write(json.dumps(dict(index=i,messages=messages,answer=answer,finish=c['finish_reason']))+'\n');f.flush()
rpt={}
for a in ['history','snapshot','routed']:
    ar=[r for r in rows if r['arm']==a]
    def joint(g):
        eps={r['episode'] for r in g}
        return sum(all(text[r['prompt']]==r['truth'] for r in g if r['episode']==ep) for ep in eps)
    rpt[a]={'exact_fields':sum(text[r['prompt']]==r['truth'] for r in ar),
            'exact_joint':joint(ar),'unequal_joint':joint([r for r in ar if r['unequal']]),
            'invalid_fields':sum(text[r['prompt']] not in ('A','B') for r in ar)}
(out/'greedy_summary.json').write_text(json.dumps(rpt,indent=2,sort_keys=True)+'\n');print(rpt)
