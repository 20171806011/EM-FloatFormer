"""V45 private custodian only. Each reader receives one cropped scene and one late capture."""
from pathlib import Path
import argparse,hashlib,itertools,json,sys
from collections import Counter
import numpy as np
import dataset42 as d
HERE=Path(__file__).resolve().parent.parent
NS='EMF/V45/margin-translation/20261216/v1'
N=8192; D=768; M=11520
CROPS=(3328,1664,0); CENT=(4928,6592)
def req(yes,why='contract'):
    if not yes:raise ValueError(why)
def obj(x):return d.objsha(x)
def sha(x):return d.sha(np.ascontiguousarray(x).tobytes())
def dump(path,values):
    with path.open('x') as f:
        for row in values:f.write(d.canon(row)+'\n')
def seeds(w,secret,cell,i):
    root_seed=obj([NS,secret,cell,i,'root'])
    return lambda what:w._rng(root_seed,'v45-custodian',i,cell,what)
def schedule(ci,i):
    kind=(ci%4)^((3 if ci%2==0 else 1)*i)
    return tuple(divmod(kind,2))
def condition_receipt(s):
    rec=d.rd(HERE/'locked/commitment.json')
    req(rec['namespace']==NS and d.sha(s.encode('ascii'))==rec['seed_commitment'],'seed not locked')
    for f,h in rec['files'].items():req(d.fsha(HERE/f)==h,'source drift: '+f)
    d.accepted()
    return rec
def legacy(old,extra):
    hist={k:set() for k in ('wave','ref','codes','root')}
    if old is not None:
        raise ValueError('Archived private V44 data are not part of this release; supply your own declared digest-only ledger.')
    receipts={}
    for a in extra:
        p,h=a.rsplit('=',1);path=Path(p)
        req(len(h)==64 and d.fsha(path)==h,'extra historical ledger mismatch')
        z=d.rd(path);receipts[path.name]={}
        for k in hist:
            field=z.get(k,[])
            req(isinstance(field,list) and all(isinstance(v,str) for v in field),'bad archival keys')
            hist[k].update(field);receipts[path.name][k]=len(field)
    return hist,receipts
def one(w,secret,c,ci,m):
    rf=seeds(w,secret,c,m)
    k=schedule(ci,m);p=w.CLOCKS.get(c,4)
    db=20 if c=='flat20' else 8
    sigma=10.**(-db/20)
    z,names=w._messages(rf('payload'),k,p)
    # Randomly orient each two-edit pair. Both variants and iid negative
    # references are resynthesized through the exact same late-capture routine.
    flip=rf('orient two-edit pairs').integers(0,2,2)
    choice=np.stack([np.array([t+4*int(flip[t]),t+4*(1-int(flip[t])),t+2]) for t in (0,1)])
    names=[[names[j] for j in r] for r in choice]
    for t in (0,1):
        q=z[choice[t,0]];r=z[choice[t,1]]
        req(min(np.count_nonzero(q!=v*r) for v in w.PH)==2,'not two edits after quotient')
    req(len({r for s in names for r in s})==6,'intra-root collision')
    def clean(j,t,phase,n):
        return w._channel(np.repeat(z[choice[j,t]],p)[:D]*phase,n)
    def carrier(rr):
        return np.exp(2j*np.pi*float(rr.random())) if c in w.HELD_ONLY else w.PH[int(rr.integers(4))]
    main_args=[(carrier(rf(f'main carrier-{j}')),w._nuisance(rf(f'main path-{j}'),c,True)) for j in (0,1)]
    packet=[[clean(j,t,*main_args[j]) for t in (0,1)] for j in (0,1)]
    late={}
    for j,t in itertools.product((0,1),(0,1,2)):
        # Independent acquisitions; no main noise samples or phases reused.
        theta=carrier(rf(f'late carrier-{j}-{t}')); n=w._nuisance(rf(f'late path-{j}-{t}'),c,False)
        h=clean(j,t,theta,n)
        late[j,t]=(h+sigma*w._cn(rf(f'late noise-{j}-{t}'),(D,))).astype('<c8')
    jb=int(rf('one root jitter').integers(-128,129))
    cc=[a+jb for a in CENT]
    fixture=rf('iid foil history').integers(0,2,3).tolist()
    # One absolute-time 11,520-sample background. Signal physically exchanges
    # positions; noise does NOT move with it. Cropping cannot reset CFO/noise.
    g=sigma*w._cn(rf('continuous parent noise'),(M,))
    rawbg=g.astype('<c8')
    routes=[];seal=[]
    root=obj([NS,secret,c,m,'opaque root'])[:24]
    for v0,v1,l in itertools.product((0,1),repeat=3):
        world=[v0,v1];centers=cc[::-1] if l else cc[:]
        at=[q-D//2 for q in centers]
        master=g.copy()
        for j,u in enumerate(at):master[u:u+D]+=packet[j][world[j]]
        master=master.astype('<c8')
        outside=np.ones(M,bool)
        for a in at:outside[a:a+D]=False
        req(master[outside].tobytes()==rawbg[outside].tobytes(),'background leakage')
        windows=tuple(np.ascontiguousarray(master[a:a+N]) for a in CROPS)
        for p0,p1 in ((0,1),(1,2),(0,2)):
            dx=1664*(p1-p0)
            req(windows[p0][:N-dx].tobytes()==windows[p1][dx:].tobytes(),'crop overlap')
        seal.append(dict(root=root,main_layout=l,world=world,jitter=jb,master_sha=sha(master),noise_sha=sha(rawbg),
                         windows=[sha(a) for a in windows],outside_samples=int(outside.sum())))
        for s,trace in enumerate(windows):
            a=CROPS[s];pos=[u-a for u in at];dist=abs(pos[1]-pos[0])
            req(min(pos)>=1088 and max(pos)+D<=7104 and dist==1664,'crop footprint')
            for j in (0,1):
                req(trace[pos[j]:pos[j]+D].tobytes()==master[at[j]:at[j]+D].tobytes(),'packet transport')
            js=list(itertools.product((0,1),(0,1)))
            if [v0,v1,l]==fixture:js.extend([(0,2),(1,2)])
            for j,t in js:
                r=late[j,t]
                key=(c,m,v0,v1,l,s,j,t)
                uid=obj([NS,secret,'opaque question',*key])[:32]
                row=dict(uid=uid,root=root,condition=c,layout=l,shift=s,crop_start=a,jitter=jb,
                         world=world,family='iid' if t==2 else ('true' if t==world[j] else 'edit2'),
                         target=j,ref_variant=t,at=pos,centers=[u+D//2 for u in pos],k=list(k),
                         main_sha=sha(trace),ref_sha=sha(r),code_sha=names[j][t])
                routes.append((key,row,trace,r))
    return routes,seal
def build(out,secret,old,more):
    lock=condition_receipt(secret)
    hist,extras=legacy(old,more)
    ss={k:set() for k in hist}
    sys.path.insert(0,str(d.V39/'world'))
    import world39 as w
    records=[];seals=[]
    for ci,c in enumerate(d.CONDITIONS):
        for m in range(2):
            result,debug=one(w,secret,c,ci,m)
            req(len(result)==102 and len(debug)==8)
            local={key:{r[1][f] for r in result} for key,f in [('wave','main_sha'),('ref','ref_sha'),('codes','code_sha'),('root','root')]}
            req(tuple(len(local[x]) for x in local)==(24,6,6,1),'invalid root count')
            for a,v in local.items():
                req(not v&(hist[a]|ss[a]),'historical or internal collision; no redraw')
                ss[a].update(v)
            records.extend(result);seals.extend(debug)
    req(tuple(len(x) for x in ss.values())==(432,108,108,18))
    req(not (ss['wave']|hist['wave'])&ss['ref'] and not ss['wave']&hist['ref'])
    records.sort(key=lambda r:obj([NS,secret,'shuffle',*r[0]]))
    rows=[a[1] for a in records]
    ids=np.array([r['uid'] for r in rows],dtype='<U32')
    family=Counter(r['family'] for r in rows);mix=Counter(tuple(t['k']) for t in rows if t['layout']==0 and t['shift']==0 and t['ref_variant']==0 and t['target']==0 and t['world']==[0,0])
    req(len(ids)==len(set(ids))==1836 and family=={'true':864,'edit2':864,'iid':108})
    req(sum(mix.values())==18 and all(n in (4,5) for n in mix.values()))
    req(len({(r['main_sha'],r['ref_sha']) for r in rows})==1836)
    out.mkdir(exist_ok=True,parents=True);(out/'evaluator').mkdir(exist_ok=True)
    with (out/'raw.npz').open('xb') as f:np.savez(f,uid=ids,main=np.stack([r[2] for r in records]),ref=np.stack([r[3] for r in records]))
    dump(out/'evaluator/base.jsonl',rows)
    dump(out/'evaluator/master_receipts.jsonl',seals)
    seen_by={'V44':{k:len(v) for k,v in hist.items()} if old and not extras else None,'additional_legacy_sources':extras}
    d.emit(out/'evaluator/generation.json',dict(namespace=NS,numpy=np.__version__,n=len(rows),
               raw_sha=d.fsha(out/'raw.npz'),base_sha=d.fsha(out/'evaluator/base.jsonl'),
               master_receipt_sha=d.fsha(out/'evaluator/master_receipts.jsonl'),
               independent_roots=18,counts=family,k_counts={'/'.join(map(str,k)):v for k,v in mix.items()},
               eligible_collision_domains=seen_by,history_limit='no per-capture V42 legacy collision claim unless ledger restored',
               mod='One fixed continuous absolute-time noise per root, originals/edit synthesized with same channel, no retries',
               support={'min_outside_window_margin':1088,'inter_packet_gap':896,'regional_margin_336_per_side':752,
                        'between_336_local_windows':224,'exact_overlaps':[6528,4864]}))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True);p.add_argument('--seed-file',type=Path,required=True)
    p.add_argument('--v44',type=Path);p.add_argument('--history',action='append',default=[])
    q=p.parse_args();build(q.out,q.seed_file.read_text().strip(),q.v44,q.history)

