"""Local frozen-host paired comparison on acquisition-derived coordinates."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import json
from math import isfinite
import sys
from urllib.parse import urlsplit
from urllib.request import Request,urlopen

ARMS=('full','target_swap','irrelevant_swap','status','erased')

def post(url,path,data):
    req=Request(url+path,json.dumps(data).encode(),{'Content-Type':'application/json'})
    with urlopen(req,timeout=60) as r: return json.load(r)

def prompt(x,pair,rev,low,arm):
    a,b=(pair[::-1] if rev else pair)
    x=list(x)
    if arm=='target_swap':
        x[a],x[b]=x[b],x[a]
    if arm=='irrelevant_swap':
        u,v=[i for i in range(4) if i not in pair]; x[u],x[v]=x[v],x[u]
    lab='A' if (x[a]<x[b] if low else x[a]>x[b]) else 'B'
    s='; '.join(f'R{i+1} = {v}' for i,v in enumerate(x))
    if arm=='status':
        s='; '.join(f'R{i+1} = present (value hidden)' for i in range(4))
    if arm=='erased': s='[all receiver data removed]'
    task=f'Record of signed relative strength levels: {s}.\nWhich option has the {"lower" if low else "higher"} signed strength level? A: R{a+1}. B: R{b+1}.\nAnswer with A or B only.'
    return '<|im_start|>system\nYou are a careful assistant.<|im_end|>\n<|im_start|>user\n'+task+'<|im_end|>\n<|im_start|>assistant\n',lab

def run(fixture,url):
    if urlsplit(url).hostname not in ('127.0.0.1','localhost'): raise ValueError('local only')
    with urlopen(url+'/props',timeout=15) as r:
        props=json.load(r)
    chat=props['chat_template']
    assert '<|im_start|>' in chat and '<|im_end|>' in chat
    groups=json.load(open(fixture))
    rows={}
    for g,k,rev,low,arm in product(range(len(groups)),range(2),(0,1),(0,1),ARMS):
        r=groups[g]
        x,pair=r['coords'],r['pairing'][k]
        assert x[pair[0]]!=x[pair[1]]
        rows[g,k,rev,low,arm]=prompt(x,pair,rev,low,arm)
    prompts=sorted({p for p,_ in rows.values()},key=lambda p:sha256(p.encode()).digest())
    def tok(p): return post(url,'/tokenize',dict(content=p,add_special=False,parse_special=True))['tokens']
    scores={}; allids=set()
    for p in prompts:
        pref=tok(p); aa,bb=tok(p+'A'),tok(p+'B')
        assert aa[:-1]==bb[:-1]==pref and aa[-1]!=bb[-1]
        allids.add((aa[-1],bb[-1]))
        r=post(url,'/completion',dict(prompt=p,n_predict=1,temperature=-1,n_probs=1024,
            post_sampling_probs=False,cache_prompt=False,seed=0))
        assert not r.get('truncated',False)
        table={x['id']:x for x in r['completion_probabilities'][0]['top_logprobs']}
        A,B=table[aa[-1]],table[bb[-1]]
        assert A['token']=='A' and B['token']=='B' and all(isfinite(x['logprob']) for x in (A,B))
        delta=A['logprob']-B['logprob']
        scores[p]=('A' if delta>0 else 'B' if delta<0 else '?',delta,r['content'])
    assert len(allids)==1
    arms={}
    for arm in ARMS:
        rr=[v for k,v in rows.items() if k[-1]==arm]
        assert len(rr)==96 and sum(y=='A' for _,y in rr)==48
        if arm in ('status','erased'):
            # Drop the coordinates from both the original and the
            # exchanged-target member: same input, opposite hidden answer.
            rr += [(p,'B' if y=='A' else 'A') for p,y in rr]
        coll=defaultdict(set)
        for p,y in rr: coll[p].add(y)
        arms[arm]=dict(total=len(rr),correct=sum(scores[p][0]==y for p,y in rr),
            content_exact_AB=sum(scores[p][2] in ('A','B') for p,y in rr),
            ambiguous_prompt_rows=sum(len(coll[p])==2 for p,y in rr),
            signed_mean_log_odds=round(sum((1 if y=='A' else -1)*scores[p][1] for p,y in rr)/len(rr),8))
    pairs={}
    for arm in ['target_swap','irrelevant_swap']:
        tally={'prediction_changed':0,'joint_correct':0,'label_changed':0}
        for k in rows:
            if k[-1]!='full':continue
            p,y=rows[k]; q,z=rows[(*k[:-1],arm)]
            tally['label_changed']+=y!=z
            tally['prediction_changed']+=scores[p][0]!=scores[q][0]
            tally['joint_correct']+=(scores[p][0]==y and scores[q][0]==z)
        assert tally['label_changed']==(96 if arm=='target_swap' else 0)
        pairs[arm]=tally
    for arm in ('status','erased'):
        assert arms[arm]['ambiguous_prompt_rows']==192 and arms[arm]['signed_mean_log_odds']==0
    print(json.dumps(dict(groups=len(groups),unique_prompts=len(prompts),paired=pairs,arms=arms,
        ab_token_ids=list(next(iter(allids))),direct_integer_correct={k:96 for k in ARMS[:3]}),
        sort_keys=True,indent=2))
if __name__=='__main__': run(*sys.argv[1:])
