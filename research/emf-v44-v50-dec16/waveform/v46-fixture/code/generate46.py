"""V46 private custodian. No reader imports this module."""
from pathlib import Path
import argparse,itertools,sys,hashlib,json
from collections import Counter
import numpy as np
import dataset42 as d
HERE=Path(__file__).resolve().parent.parent
CONDITION='flat8'; NS='EMF/V46/two-bottlenecks/20261216/v1'
ACQ=((12,38),(19,38),(12,51)); FIX=(14,40)
N=8192; D=768
SIGMA=10.**(-8/20)
def need(q,why='V46 generation'):
    if not q:raise ValueError(why)
def sha(a):return d.sha(np.ascontiguousarray(a).tobytes())
def write(p,xs):
    with p.open('x') as f:
        for x in xs:f.write(d.canon(x)+'\n')
def check_seed(seed):
    lock=d.rd(HERE/'locked/commitment.json')
    need(lock['seed_commitment']==d.sha(seed.encode('ascii')) and lock['namespace']==NS)
    for name,key in lock['files'].items():need(d.fsha(HERE/name)==key,name)
    need(d.accepted())
    return lock
def make_rng(w,seed,kind,i):
    key=d.objsha([NS,seed,kind,i,'acquisition'])
    return lambda purpose:w._rng(key,NS,i,CONDITION,purpose)
def seq(w,rr):
    return rr.integers(0,4,D//4,dtype=np.int16)
def tri(w,rr):
    u=seq(w,rr);words=np.tile(u,(3,1))
    m=rr.choice(len(u),2,replace=False)
    for k in m:words[:,k]=rr.choice(4,3,replace=False)
    for a,b in itertools.combinations(words,2):need(min(np.count_nonzero(a!=(b+g)%4) for g in range(4))==2,'not pairwise two edit')
    return words
def observe(w,u,phase,path):
    return w._channel(np.repeat(w.PH[u]*phase,4),path)
def spec(w,rf,kind,key,main):
    return (w.PH[int(rf(f'{kind}/{key}/carrier').integers(4))],
            w._nuisance(rf(f'{kind}/{key}/channel'),CONDITION,main))
def observed(w,u,rf,key):
    x=observe(w,u,*spec(w,rf,'ref',key,False))+SIGMA*w._cn(rf(f'ref/{key}/noise'),(D,))
    return x.astype('<c8')
def world(bg,starts,packets):
    p=bg.copy()
    for at,s in zip(starts,packets,strict=True):
        need(0<=at and at+D<=N);p[at:at+D]+=s
    return p.astype('<c8')
def ledger(paths):
    keys=('wave','ref','code','root');known={k:set() for k in keys};shas={}
    for item in paths:
        file,checksum=item.rsplit('=',1);p=Path(file)
        need(d.fsha(p)==checksum,'history digest')
        for r in d.lines(p):
            for k,name in [('wave','main_sha'),('ref','ref_sha'),('code','code_sha'),('root','root')]:
                if name in r:known[k].add(r[name])
        shas[p.name]=checksum
    return known,shas
def build(out,seed,old):
    lock=check_seed(seed)
    sys.path.insert(0,str(d.V39/'world'))
    import world39 as w
    past,hashes=ledger(old)
    root_hash={};content={};background={};address={};old_codes=set();master_ids=set();ref_ids=set()
    for i in (0,1):
        rf=make_rng(w,seed,'content',i)
        root=d.objsha([NS,seed,'opaque content root',i])[:24]
        need(root not in past['root'])
        root_hash[i]=root
        payload=tri(w,rf('three messages and two spots'))
        codes=[w._code(z) for z in payload]
        need(len(set(codes))==3 and not set(codes)&(old_codes|past['code']))
        old_codes.update(codes)
        late=[observed(w,u,rf,k) for k,u in enumerate(payload)]
        hash_late={sha(v) for v in late}
        need(len(hash_late)==3 and not hash_late&(ref_ids|past['ref']|past['wave']))
        ref_ids.update(hash_late)
        specs=[spec(w,rf,'main slot',k,True) for k in (0,1)]
        chunks=[[observe(w,word,*g) for word in payload] for g in specs]
        bg=SIGMA*w._cn(rf('continuous main noise'),(N,))
        background[i]=bg.astype('<c8')
        starts=[128*b+64-384 for b in FIX]
        for p,q in itertools.permutations(range(3),2):
            hist=[p,q]
            x=world(bg,starts,[chunks[0][p],chunks[1][q]])
            mh=sha(x)
            need(mh not in master_ids|past['wave']|past['ref'])
            master_ids.add(mh)
            for k,r in enumerate(late):
                key=(i,p,q,k)
                u=d.objsha([NS,seed,'opaque content asked',*key])[:32]
                y='P' if k==p else 'Q' if k==q else 'ABSENT'
                row=dict(uid=u,root=root,condition=CONDITION,at=starts,history=hist,ref_symbol=k,answer=y,
                         main_sha=mh,ref_sha=sha(r),code_sha=codes[k],word_sha=codes[k])
                content[key]=row,x,r
    order=sorted(content,key=lambda k:d.objsha([NS,seed,'content order',*k]))
    cases=[content[k] for k in order];rows=[a[0] for a in cases]
    uid=np.array([r['uid'] for r in rows],dtype='<U32')
    need(len(uid)==len(set(uid))==36 and Counter(r['answer'] for r in rows)==dict.fromkeys(('P','Q','ABSENT'),12))
    for i in (0,1):
        rf=make_rng(w,seed,'address-only',i)
        root=d.objsha([NS,seed,'opaque address root',i])[:24]
        need(root not in set(root_hash.values())|past['root'])
        payload=seq(w,rf('two independent messages')).reshape(1,-1)
        second=seq(w,rf('late independent payload'))
        codes=[w._code(v) for v in (payload[0],second)]
        need(len(set(codes))==2 and not set(codes)&(old_codes|past['code']))
        old_codes.update(codes)
        chunks=[observe(w,v,*spec(w,rf,'main identity',a,True)) for a,v in enumerate((payload[0],second))]
        # Transport captured packet and its own sample-local noise exactly in
        # the address-only study. The other capture is bitwise fixed.
        packets=[(c+SIGMA*w._cn(rf(f'packet noise-{a}'),(D,))).astype('<c8') for a,c in enumerate(chunks)]
        bg=(SIGMA*w._cn(rf('background noise'),(N,))).astype('<c8')
        mapping=['P','Q'][::(1 if i==0 else -1)]
        for j,rv in enumerate(ACQ):
            at=[128*b+64-384 for b in rv];x=bg.copy()
            for a,p in zip(at,packets,strict=True):x[a:a+D]=p
            u=d.objsha([NS,seed,'opaque address history',i,j])[:32]
            mh=sha(x)
            need(mh not in master_ids|past['wave']|past['ref'])
            master_ids.add(mh)
            table=dict(zip(mapping,(f'R{b:02d}' for b in rv),strict=True))
            row=dict(uid=u,root=root,condition=CONDITION,layout=j,at=at,slot_order=mapping,clock=table,main_sha=mh)
            address[i,j]=row,x
    keys=sorted(address,key=lambda k:d.objsha([NS,seed,'address order',*k]))
    ad=[address[k] for k in keys];at=[r[0] for r in ad]
    au=np.array([r['uid'] for r in at],dtype='<U32')
    need(len(au)==len(set(au))==6 and not set(au)&set(uid))
    out.mkdir(exist_ok=True,parents=True);(out/'evaluator').mkdir(exist_ok=True)
    def array(file,**data):
        with (out/file).open('xb') as b:np.savez(b,**data)
    M=np.stack([r[1] for r in cases]);R=np.stack([r[2] for r in cases])
    array('raw.npz',uid=uid,main=M,ref=R)
    array('address_raw.npz',uid=au,main=np.stack([r[1] for r in ad]))
    for kind in ('wrong_mother','noise_main'):
        a=[]
        for key in order:
            i,p,q,k=key
            a.append(content[1-i,p,q,k][1] if kind=='wrong_mother' else background[i])
        array(kind+'_raw.npz',uid=uid,main=np.stack(a),ref=R)
    with (out/'helper_u.npy').open('xb') as fp:np.save(fp,np.zeros((24,896),'<f4'),allow_pickle=False)
    write(out/'address_slots.jsonl',(dict(uid=r['uid'],slot_order=r['slot_order']) for r in at))
    write(out/'address_clock.jsonl',(dict(uid=r['uid'],**r['clock']) for r in at))
    write(out/'evaluator/content_raw.jsonl',rows)
    write(out/'evaluator/address_raw.jsonl',at)
    need(not master_ids&ref_ids and len(master_ids)==18 and len(ref_ids)==6)
    d.emit(out/'evaluator/fixture_receipt.json',dict(physical_roots={'content':2,'address':2},code_novelty=len(old_codes),
           content={'rows':len(rows),'per_class':Counter(v['answer'] for v in rows),'unique_main':12,'unique_refs':6},
           address={'physical_histories':6,'forced_slot_each':['P','Q','ABSENT'],'clock_variants':2,'total_calls':36,
                    'coordinate_provenance':'preselected acquisition windows only'},
           no_redraw=True,wrong_mother={'retains_ref':True,'same_condition':True,'n':36},noise_main={'retains_ref':True,'n':36},
           matched_history_sha=hashes,earlier_unique_counts={k:len(v) for k,v in past.items()},numpy=np.__version__))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--seed-file',type=Path,required=True)
    p.add_argument('--history',action='append',default=[]);a=p.parse_args()
    build(a.out,a.seed_file.read_text().strip(),a.history)

