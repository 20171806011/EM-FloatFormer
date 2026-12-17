"""Frozen local-revision probe for one Qwen checkpoint."""
import sys,json,hashlib,csv,itertools,os
from pathlib import Path
from urllib.request import Request,urlopen
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from decimal import Decimal
LABELS=('A','B')
IDS=('RIVER','GROVE')
SYSTEM="You keep two independent recorded decisions. A replacement affects only the named record. Give the winner for the single record asked about. Answer only A or B."
VARIANTS=tuple(itertools.product(('history','current'),('numeric','categorical')))

def load():
    p=Path('source.csv')
    assert hashlib.sha256(p.read_bytes()).hexdigest()=='7c8ff6a8243f550c6fc741fe6ea3818fb032b8d877c890481380161d29aec535'
    items=sorted((r for r in csv.DictReader(p.open()) if r['robust']!='BEHUMA'),key=lambda r:r['id'])
    assert len(items)==85
    return items

def scores(r,t,swap):
    out=tuple(Decimal(r[f'{s}_{t}']).quantize(Decimal('0.001')) for s in ('robust','fixed'))
    assert out[0]!=out[1]
    return out[::(-1 if swap else 1)]

def win(x): return 'A' if x[0]>x[1] else 'B'

def turn(role,txt): return f"<|im_start|>{role}\n{txt}<|im_end|>\n"

def render(mode,rep,ix,swap,ask,rows):
    p=rows[ix]; q=rows[(ix+37)%len(rows)]
    stale=scores(p,'target',swap)
    fresh=scores(p,'contrast',swap)
    fixed=scores(q,'target',swap)
    target=IDS[ix%2]; stable=IDS[1-ix%2]
    look={target:(stale,fresh),stable:(fixed,fixed)}
    def fmt(w): return f"A={w[0]:f} dB, B={w[1]:f} dB" if rep=='numeric' else f"certified winner={win(w)}"
    s=SYSTEM+(" Larger signed score wins." if rep=='numeric' else "")
    message=turn('system',s)
    if mode=='history':
        orig="Initial recorded evidence:\n"+"\n".join(f"{k}: {fmt(look[k][0])}" for k in IDS)
        recap="\n".join(f"{k}: {win(look[k][0])}" for k in IDS)
        message+=turn('user',orig+"\nRecord the two winners.")
        message+=turn('assistant',recap)
        message+=turn('user',f"New evidence replaces {target} only: {fmt(fresh)}.\nWhich is the winner for {ask}?")
    else:
        now="Current recorded evidence:\n"+"\n".join(f"{k}: {fmt(look[k][1])}" for k in IDS)
        message+=turn('user',now+f"\nWhich is the winner for {ask}?")
    return message+"<|im_start|>assistant\n",dict(
        id=p['id'],partner=q['id'],mode=mode,rep=rep,swap=swap,ask=ask,target=target,
        truth=win(look[ask][1]),updated=ask==target,change=win(stale)!=win(fresh),
        opposition=win(fixed)!=win(fresh),initial=win(look[ask][0]),patch_winner=win(fresh))

def run(url,subset=False):
    rows=load()
    chosen=[0,20,43,60,73] if subset else list(range(len(rows)))
    jobs=[render(mode,rep,i,swap,ask,rows) for i in chosen for mode,rep in VARIANTS
          for swap in (0,1) for ask in IDS]
    def query(job):
        text,z=job
        q=dict(prompt=text,n_predict=1,n_probs=60,temperature=-1.0,cache_prompt=False,stream=False,seed=9023)
        req=Request(url+'/completion',data=json.dumps(q).encode(),headers={'Content-Type':'application/json'})
        with urlopen(req,timeout=120) as f: r=json.load(f)
        probs={l['token']:l['logprob'] for l in r['completion_probabilities'][0]['top_logprobs']}
        zp=[round(probs[x],7) if x in probs else None for x in LABELS]
        return z|dict(greedy=r['content'],logp_a=zp[0],logp_b=zp[1])
    with ThreadPoolExecutor(int(os.environ.get("WORKERS","4"))) as pool: return list(pool.map(query,jobs))

def stats(rows):
    out={}
    for mode,rep in VARIANTS:
        groups={}
        for r in rows:
            if (r['mode'],r['rep'])!=(mode,rep): continue
            a,b=r['logp_a'],r['logp_b']
            pred=None if a is None or b is None or a==b else ('A' if a>b else 'B')
            groups.setdefault((r['id'],r['swap']),[]).append(r|dict(pred=pred,tie=a is not None and a==b))
        cells={}
        for c,gs in [('all',list(groups.values())),
                     ('opposite',[g for g in groups.values() if g[0]['opposition']]),
                     ('reversal',[g for g in groups.values() if g[0]['change']])]:
            n=dict(episodes=len(gs),joint=0,stable=0,update=0,greedy_joint=0,
                   greedy_stable=0,greedy_update=0,margins_missing=0,copy_last_joint=0)
            def correct(r):
                return .5 if r['tie'] else int(r['pred']==r['truth'])
            for g in gs:
                u=next(r for r in g if r['updated'])
                s=next(r for r in g if not r['updated'])
                n['joint']+=int(correct(u)==correct(s)==1)
                n['stable']+=correct(s)
                n['update']+=correct(u)
                n['greedy_joint']+=int(all(r['greedy']==r['truth'] for r in g))
                n['greedy_stable']+=int(s['greedy']==s['truth'])
                n['greedy_update']+=int(u['greedy']==u['truth'])
                n['margins_missing']+=sum(r['logp_a'] is None or r['logp_b'] is None for r in g)
                n['copy_last_joint']+=int(not u['opposition'])
            cells[c]=n
        both=Counter()
        for event in {k[0] for k in groups}:
            g=[r for j in (0,1) for r in groups[(event,j)]]
            both['events']+=1
            both['all_four_correct']+=int(all(r['pred']==r['truth'] for r in g))
            both['greedy_all_four_correct']+=int(all(r['greedy']==r['truth'] for r in g))
        cells['both_orders']=dict(both)
        out[f'{mode}_{rep}']=cells
    return out
if __name__=='__main__':
    rows=run(sys.argv[1],len(sys.argv)>3)
    Path(sys.argv[2]).write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print(json.dumps(stats(rows),indent=2))
