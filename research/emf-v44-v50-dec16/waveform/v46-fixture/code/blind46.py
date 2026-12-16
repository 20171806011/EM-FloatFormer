"""Blind V46 fixture scanner. UIDs are receipt keys only; never reads evaluator or address tables."""
import argparse,os,sys
from pathlib import Path
from collections import Counter
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
if hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
import numpy as np
BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE/'vendor/v39'/k) for k in ('clock','impl')]
import dataset42 as d,features40 as f,soft39 as soft,codec39 as c,representation39 as r
import preprojection_v39_witness42 as w
def require(x,s='V46 reader contract'):
    if not x:raise ValueError(s)
def arrhash(x):return d.sha(x.tobytes())
def dump(p,z):
    with p.open('x') as f0:
        for y in z:f0.write(d.canon(y)+'\n')
def take_main(a):
    a.setflags(write=False);q=r.prepare_main(a)
    require(q.raw==a.tobytes() and q.oracle is None and len(q.compact)==14024)
    return q,f.main_features(q.compact,c.decode),c.digest(q.compact)
def main_arrays(cache):
    return dict(main_x=np.stack([e[1].x for e in cache]),main_w=np.stack([e[1].w for e in cache]))
def lookup(raw,address=False):
    n=6 if address else 36
    with np.load(raw,allow_pickle=False) as z:
        require(set(z.files)==({'uid','main'} if address else {'uid','main','ref'}))
        uid=z['uid'];main=z['main']
        require(len(set(uid))==len(uid)==n and main.shape==(n,8192) and main.dtype=='<c8')
        memo={};q=[]
        for a in main:
            g=arrhash(a)
            if g not in memo:memo[g]=take_main(a)
            q.append(memo[g])
        if address:return uid,q
        late=z['ref'];require(late.shape==(n,768) and late.dtype=='<c8')
        memo={};refs=[]
        for b in late:
            u=arrhash(b)
            if u not in memo:
                b.setflags(write=False);hp,side=r.prepare_refs([b])
                require(len(hp)==1 and side is None)
                memo[u]=hp[0],f.ref_features(hp[0])
            refs.append(memo[u])
    return uid,q,refs
def safe_npz(p,**data):
    require(not p.exists(),'duplicate inputs')
    temp=p.with_suffix('.tmp')
    with temp.open('xb') as g:np.savez(g,**data)
    temp.rename(p)
def row(uid,z):
    action=z['decision']
    if action=='A':
        require(z['diag'].get('event') in (0,1) and z['interval'] is not None)
        answer='PQ'[z['diag']['event']]
    elif action=='R':answer='ABSENT'
    else:require(action=='U');answer='UNRESOLVED'
    return dict(uid=str(uid),answer=answer,decision=action,interval=z['interval'],score=z['score'])
def read_content(panel,kind,file):
    uid,main,refs=lookup(panel/file)
    safe_npz(panel/('inputs.npz' if kind=='content' else kind+'_inputs.npz'),
             uid=uid,**main_arrays(main),ref_x=np.stack([v[1].x for v in refs]),ref_w=np.stack([v[1].w for v in refs]))
    if kind=='content':
        dump(panel/'content_parents.jsonl',(dict(uid=str(u),parent_sha=a[2]) for u,a in zip(uid,main,strict=True)))
        print('CONTENT INPUTS READY',d.fsha(panel/'inputs.npz'),flush=True)
    tapes={v:[] for v in ('raw','compact','pre')};counters=Counter()
    for u,a,b in zip(uid,main,refs,strict=True):
        p,y,seal=a;h,z=b
        selected=(soft.match(p.raw_events,[h])[0],soft.match(p.compact_events,[h])[0],
                  w.decide(y,[z],tally=counters,np=np,soft=soft)[0][0])
        require(c.digest(p.compact)==seal)
        for k,v in zip(tapes,selected,strict=True):tapes[k].append(row(u,v))
    for k,v in tapes.items():dump(panel/(k+'.'+kind+'.jsonl'),v)
def read_address(panel):
    uid,main=lookup(panel/'address_raw.npz',address=True)
    safe_npz(panel/'address_inputs.npz',uid=uid,**main_arrays(main))
    dump(panel/'address_parents.jsonl',(dict(uid=str(u),parent_sha=a[2]) for u,a in zip(uid,main,strict=True)))
    print('ADDRESS INPUTS READY',d.fsha(panel/'address_inputs.npz'),flush=True)
    tapes={k:[] for k in ('raw','compact','pre')};counters=Counter()
    for u,a in zip(uid,main,strict=True):
        p,y,seal=a
        # Each distinct estimate comes strictly from this waveform; no table, reference, or forced slot is read.
        ev=(p.raw_events,p.compact_events,w.reconstruct(y,main=True,tally=counters,np=np,soft=soft))
        for label,q in zip(tapes,ev,strict=True):
            resp=[]
            for e in q:
                if not e:resp.append(None)
                else:
                    mass=float(sum(np.exp(h.logw) for h in e))
                    t=sum(float(np.exp(h.logw))*h.start for h in e)/mass
                    resp.append(f'R{soft.interval(t)[0]//128:02d}')
            tapes[label].append(dict(uid=str(u),chronological_bins=resp))
        require(c.digest(p.compact)==seal)
    for k,v in tapes.items():dump(panel/(k+'.address.jsonl'),v)
def run(panel):
    lock=d.rd(panel/'locked/commitment.json')
    for path,sha in lock['files'].items():require(d.fsha(panel/path)==sha,path)
    d.accepted()
    read_address(panel)
    read_content(panel,'content','raw.npz')
    read_content(panel,'wrong_mother','wrong_mother_raw.npz')
    read_content(panel,'noise_main','noise_main_raw.npz')
    print('V46 BLIND TAPES SEALED',flush=True)
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('panel',type=Path);run(q.parse_args().panel)

