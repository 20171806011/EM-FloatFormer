#!/usr/bin/env python3
"""Generate all cases and measure a running pinned local llama-server."""
import csv, hashlib, itertools, json, os, urllib.request
from pathlib import Path
B = os.environ.get('LLAMA_URL','http://127.0.0.1:18749')
O = Path(os.environ.get('OUT','.'))
O.mkdir(exist_ok=True,parents=True)
def req(endpoint,body):
    r=urllib.request.Request(B+endpoint,data=json.dumps(body).encode(),headers={'Content-Type':'application/json'})
    return json.load(urllib.request.urlopen(r,timeout=180))
SYS="You answer questions about labeled records. Reply with exactly A or B, with no explanation."
K=("Lark","Moss")
def sample():
    for v,w,t,new in itertools.product("AB","AB",range(2),"AB"):
        before=[v,w]; after=before.copy(); after[t]=new
        for q in range(2):
            facts=lambda vals,ids:"\n".join(f"{K[i]}: {vals[i]}" for i in ids)
            for arm,case in (
                ('history',"Initial records:\n"+facts(before,range(2))+f"\nReplacement: set {K[t]} to {new}. Leave the other record unchanged."),
                ('snapshot',"Current records:\n"+facts(after,range(2))),
                ('routed',"Current records:\n"+facts(after,[q]))):
                user=case+f"\nWhat is the current label of {K[q]}?"
                prompt=f"<|im_start|>system\n{SYS}<|im_end|>\n<|im_start|>user\n{user}<|im_end|>\n<|im_start|>assistant\n"
                yield dict(episode=f"{v}{w}-{K[t]}-{new}",arm=arm,queried=K[q],changed=before[t]!=new,edited=q==t,unequal=after[0]!=after[1],truth=after[q],prompt=prompt)
def main():
    ids={label:req("/tokenize",dict(content=label,add_special=False))["tokens"] for label in "AB"}
    assert all(len(x)==1 for x in ids.values()) and ids["A"]!=ids["B"]
    rows=list(sample())
    inputs=sorted(set(r["prompt"] for r in rows))
    settings=dict(n_predict=1,n_probs=2,temperature=1.0,top_k=0,top_p=1.0,min_p=0.0,seed=72819,cache_prompt=False,logit_bias=[[x[0],100.0] for x in ids.values()])
    (O/"inputs.json").write_text(json.dumps(dict(protocol_sha256=hashlib.sha256(Path(__file__).with_name("protocol.md").read_bytes()).hexdigest(),ids=ids,settings=settings,prompts=inputs),indent=2)+"\n")
    score={}
    with (O/"raw.jsonl").open("w") as f:
        for i,prompt in enumerate(inputs):
            out=req("/completion",dict(prompt=prompt,**settings))
            rec=dict(index=i,prompt=prompt,probs=out["completion_probabilities"][0],sampled_content=out["content"])
            f.write(json.dumps(rec)+"\n"); f.flush()
            cand=rec["probs"]["top_logprobs"] if "top_logprobs" in rec["probs"] else rec["probs"]["top_probs"]
            probs={v.get("id",v.get("tok_id")):v for v in cand}
            assert all(x[0] in probs for x in ids.values()), (probs,ids)
            vals={label:probs[x[0]][next(k for k in ("logprob","prob") if k in probs[x[0]])] for label,x in ids.items()}
            assert vals['A']!=vals['B'], vals
            score[prompt]=dict(index=i,pred=max(vals,key=vals.get),**{'score_'+k:v for k,v in vals.items()})
            if (i+1)%8==0: print(i+1,len(inputs),flush=True)
    for r in rows: r.update(score[r['prompt']]); del r['prompt']
    with (O/"rows.csv").open("w",newline="") as f:
        wr=csv.DictWriter(f,fieldnames=rows[0]);wr.writeheader();wr.writerows(rows)
    summa={}
    for arm in ('history','snapshot','routed'):
        ar=[r for r in rows if r['arm']==arm]
        def count(rows):
            yes=sum(r['pred']==r['truth'] for r in rows)
            ep={e:all(r['pred']==r['truth'] for r in rows if r['episode']==e) for e in {r['episode'] for r in rows}}
            return {"field":[yes,len(rows)],"joint":[sum(ep.values()),len(ep)]}
        summa[arm]={'unique_prompts':len({r['index'] for r in ar}),'total':count(ar)}
        for x in ('changed','unequal'):
            for z in (True,False): summa[arm][x+'_'+str(z)]=count([r for r in ar if r[x]==z])
        for x in (True,False): summa[arm]['edited_'+str(x)]=count([r for r in ar if r['edited']==x])['field']
        for name in K: summa[arm][name]=count([r for r in ar if r['queried']==name])['field']
    (O/"summary.json").write_text(json.dumps(summa,indent=2)+"\n"); print(json.dumps(summa))
if __name__=="__main__": main()
