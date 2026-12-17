"""Post-hoc ablation of V39 noise-window coupling. No fit or change to the original tapes.
Run blind() first: no condition, truth, clean signal or other reference.
Score outputs separately. The local guard is panel-specific, not a guarantee.
"""
from pathlib import Path
import os,sys,hashlib,json,math
from collections import Counter,defaultdict
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
if hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
import numpy as np
from generate44 import validate_sources,check,write_lines,digest
import dataset42 as d
validate_sources()
for f in ('clock','impl'):sys.path.insert(0,str(d.V39/f))
import clock39 as clock,soft39 as s,codec39 as codec
import features40 as feat,preprojection_v39_witness42 as pre
MODES=('refined_global','local_per_event')
def nv(x):return float(max(np.median(clock._p(x))/np.log(2),1e-6))
def packet(y):
    return [d.sha(y.x[t].tobytes()+y.w[t].tobytes()) for t in (0,1)]
def transform(x,mode):
    coarse=clock._rows(x)
    centers=[clock._onset(x,k) for k in coarse]
    if mode=='refined_global':
        # Substitute the measured refined center for each 128*k mask center.
        keep=np.ones(8192,bool)
        for a in centers:keep[max(0,a-144):min(len(x),a+768+144)]=False
        nvs=[nv(x[keep])]*2
    elif mode=='local_per_event':
        # 192 observations on either side, beyond the 144-sample guard.
        nvs=[]
        for a in centers:
            v=np.r_[x[max(0,a-336):max(0,a-144)],x[min(8192,a+768+144):min(8192,a+768+336)]]
            check(len(v)>0,'local estimator has no support')
            nvs.append(nv(v))
    else:raise ValueError('unknown mode')
    events=s.events_of([clock._extract(x,c,n)[0] for c,n in zip(centers,nvs)])
    parent=codec.encode(events,[int((k+2)*128) for k in coarse])
    return feat.main_features(parent,codec.decode),nvs,centers
def blind(base,out):
    out.mkdir(exist_ok=True)
    with np.load(base/'raw.npz',allow_pickle=False) as z:
        uid=z['uid'];xs=z['main']
    benchmark={};links=[]
    # No late evidence until *all* revised histories have been sealed.
    for x in xs:
        key=digest(x);links.append(key)
        if key not in benchmark:benchmark[key]={mode:transform(x,mode) for mode in MODES}
    check(len(benchmark)==576)
    del xs
    with np.load(base/'inputs.npz',allow_pickle=False) as z:
        check(np.array_equal(z['uid'],uid))
        rx=z['ref_x'];rw=z['ref_w']
    for mode in MODES:
        tape=[];tally=Counter()
        for i,key in enumerate(links):
            y,estimates,centers=benchmark[key][mode]
            ref=feat.Continuous(rx[i],rw[i])
            z=pre.decide(y,[ref],tally=tally,np=np,soft=s)[0][0]
            tape.append(dict(uid=str(uid[i]),slot_sha=packet(y),noise=estimates,centers=centers,
                             decision=z['decision'],interval=z['interval'],score=z['score']))
        write_lines(out/(mode+'.jsonl'),tape)
    d.emit(out/'sealed.json',{m:d.fsha(out/(m+'.jsonl')) for m in MODES}|{'source':d.fsha(Path(__file__))})
    print('retroactive ablation outputs sealed, ready to assess',flush=True)
def rate(base,out):
    seal=d.rd(out/'sealed.json')
    check(seal['source']==d.fsha(Path(__file__)))
    with np.load(base/'inputs.npz',allow_pickle=False) as f:
        uid=f['uid'];mx=f['main_x'];mw=f['main_w'];rx=f['ref_x'];rw=f['ref_w']
    req=list(d.lines(base/'evaluator/truth.jsonl'))
    check([v['uid'] for v in req]==list(uid))
    original=list(d.lines(base/'pre.primary.jsonl'))
    for i,y in enumerate(original):
        y['slot_sha']=packet(feat.Continuous(mx[i],mw[i]))
    refs=[d.sha(x.tobytes()+w.tobytes()) for x,w in zip(rx,rw)]
    result={}
    for mode in ('original',)+MODES:
        if mode=='original':tape=original
        else:
            path=out/(mode+'.jsonl')
            check(seal[mode]==d.fsha(path))
            tape=list(d.lines(path))
        cnt=Counter();roots=defaultdict(list);slots={};best=[defaultdict(Counter),defaultdict(Counter)]
        slack=[];bad=[]
        for j,(y,z) in enumerate(zip(req,tape,strict=True)):
            check(y['uid']==z['uid'])
            key=(y['root'],y['layout'])
            for t in (0,1):
                pos=sorted(y['at']).index(y['at'][t])
                ident=key+(t,y['world'][t],pos)
                slots.setdefault(ident,defaultdict(set))[y['world'][1-t]].add(z['slot_sha'][pos])
            iv=z['interval'];start=y['at'][y['target']];yes=y['family']=='true'
            possible=[r for r in range(64) if min(128*(r+1),start+768)-max(128*r,start)>=96] if yes else ['R']
            for t in (0,1):best[t][z['slot_sha'][t],refs[j]].update(possible)
            ok=(iv is not None and iv[0]//128 in possible) if yes else z['decision']=='R'
            if not ok:bad.append(dict(condition=y['condition'],family=y['family'],decision=z['decision']))
            roots[y['root']].append(ok)
            cnt['n']+=1;cnt['ok']+=int(ok)
            cnt['located']+=int(yes and ok);cnt['rejected']+=int(not yes and ok)
            cnt['false_admit']+=int(not yes and z['decision']=='A')
            cnt['unresolved']+=int(z['decision']=='U')
            cnt['decision_or_bin_changed']+=int((iv,z['decision'])!=(original[j]['interval'],original[j]['decision']))
            if z['score'] is not None:slack.append((1 if yes else -1)*z['score']-math.log(3))
        check(len(slots)==576 and all(len(v)==2 and len(v[0])==1 and len(v[1])==1 for v in slots.values()))
        diff=[k for k,v in slots.items() if v[0]!=v[1]]
        cnt['strict_roots']=sum(all(v) for v in roots.values())
        cnt['nonlocal_changed_pairs']=len(diff);cnt['nonlocal_changed_roots']=len({k[0] for k in diff})
        result[mode]=dict(counts=cnt,max_one_slot_plus_reference_correct=[sum(max(g.values()) for g in v.values()) for v in best],
                          min_finite_log_slack=min(slack),failures=bad)
    report=dict(scope='Retrospective, no host. Frozen 2304 crossed rows, 576 fixed-slot pairs, 72 roots. No new acceptance.',
                definitions='upper counts: exact 83D FP32 slot tensors plus weights and all reference features, deterministic isolated input only',
                interventions='refined_global: guard both measured fine starts; local_per_event: 192 samples per side outside 144 guard at own fine start',
                limitations='Observed invariance on one panel is not a proof. Shared coarse detection remains. Local guards assume sparse isolated events.',
                diagnostics=result)
    d.emit(out/'RESULT.json',report);print(d.canon(report))
if __name__=='__main__':
    op,base,out=sys.argv[1:]
    {'blind':blind,'rate':rate}[op](Path(base),Path(out))

