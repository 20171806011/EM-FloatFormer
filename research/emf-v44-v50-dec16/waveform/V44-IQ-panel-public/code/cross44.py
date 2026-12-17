"""Separate matched 2×2×2 counterfactual. Never changes the core 864 rows."""
import json,sys,argparse
from pathlib import Path
import numpy as np
import dataset42 as d
from generate44 import NS,salt0,validate_sources,digest,check,one,write_lines
CNS='EMF/V44/counterfactual/v1'
DESIGN='1a8f0ff16b6825482a36efb38d71afc19e0998471eec7ec827f07b87996e3b9d'
def alternates(w,seed,c,m,orig,k):
    salt=salt0(seed,c,m,'world')
    rng=lambda purpose:w._rng(salt,'repblind',m,c,purpose)
    p=w.CLOCKS.get(c,4);z,cs=w._messages(rng('messages'),k,p)
    rp=rng('phase');rn=rng('channel')
    nuisances=[w._nuisance(rn,c,i<2) for i in range(12)]
    phases=(np.exp((2j*np.pi)*rp.random(12)) if c in w.HELD_ONLY else w.PH[rp.integers(0,4,12)])
    sd=10.**(-({ 'flat20':20 }.get(c,8))/20)
    noise=sd*w._cn(rng('main_noise'),(2,w.D))
    check(noise.shape==(2,768))
    # Alternate packet changes only the clean message at the same channel.
    # Channel normalization, including pulse taps, is per unmodified V39 physics.
    x=np.empty((2,2,w.D),dtype='<c8')
    for variant in range(2):
        for target in range(2):
            word=np.repeat(z[4*variant+target],p)[:w.D]
            clean=w._channel(word*phases[target],nuisances[target])
            x[variant,target]=(clean+noise[target]).astype('<c8')
            if variant==0:check(x[variant,target].tobytes()==orig[target].tobytes(),'identity resynthesis drift')
    check(len(set(digest(a) for a in x.reshape(4,w.D)))==4,'same packet')
    return x,cs
def build(core,dest,seed):
    rec=validate_sources();check(d.sha(seed.encode('ascii'))==rec['seed_commitment'])
    check(d.fsha(Path(__file__).resolve().parent.parent/'cross/locked/design.txt')==DESIGN,'different crossed design')
    sys.path.insert(0,str(d.V39/'world'))
    import world39 as w
    with np.load(core/'raw.npz',allow_pickle=False) as f:
        coremap={(digest(y),digest(r)) for y,r in zip(f['main'],f['ref'])}
    check(len(coremap)==864)
    records={};desired={};targets=set()
    for c in d.CONDITIONS:
        for m in range(8):
            base,ref,places,k,codes,pack=one(w,seed,m,c)
            packet,cs=alternates(w,seed,c,m,pack,k)
            check(cs[:6]==codes)
            for q in packet.reshape(4,w.D):
                check(digest(q) not in targets,'main packet collision')
                targets.add(digest(q))
            for u,v in ((0,0),(0,1),(1,0),(1,1)):
                world=[u,v]
                for l,(a,b) in enumerate(places):
                    perm=w._rng(seed,'repblind',m,c,CNS+'/wrongref/'+str((u,v,l))).permutation(4)
                    y=base[l].copy();y[a:a+w.D]=packet[u,0];y[b:b+w.D]=packet[v,1]
                    if not u and not v:check(y.tobytes()==base[l].tobytes(),'unmatched base')
                    for j in (0,1,2,3):
                        t=j%2;variant=j//2;ref_idx=4*variant+t
                        key=c,m,u,v,l,j
                        uid=salt0(seed,CNS,'uid',*key)[:32]
                        row=dict(uid=uid,root=salt0(seed,'root',c,m)[:24],condition=c,layout=l,
                                 family='true' if world[t]==variant else 'edit2',target=t,
                                 at=places[l],k=list(k),main_sha=digest(y),ref_sha=digest(ref[ref_idx]),
                                 code_sha=codes[ref_idx],world=world,ref_variant=variant)
                        check(((row['main_sha'],row['ref_sha']) in coremap)==(not u and not v),'wrong reuse')
                        records[key]=(row,y,ref[ref_idx]);desired[key]=(c,m^4,u,v,l,int(perm[j]))
    keys=sorted(records,key=lambda key:salt0(seed,CNS,'order',*key))
    rows=[records[k] for k in keys]
    uids=np.array([r[0]['uid'] for r in rows],dtype='<U32')
    pairs={(r[0]['main_sha'],r[0]['ref_sha']) for r in rows}
    check(len(set(uids))==len(pairs)==len(rows)==2304)
    check(len({x for x,y in pairs})==576 and len({y for x,y in pairs})==288)
    check(len(targets)==288 and not targets.intersection(y for x,y in pairs))
    check(len(coremap & pairs)==576 and len(coremap | pairs)==2592)
    index={k:i for i,k in enumerate(keys)}
    wrong=np.asarray([index[desired[k]] for k in keys],dtype='<i8')
    check(set(wrong)==set(range(len(wrong))))
    dest.mkdir(exist_ok=True,parents=True);(dest/'evaluator').mkdir(exist_ok=True)
    with (dest/'raw.npz').open('xb') as f:
        np.savez(f,uid=uids,main=np.stack([r[1] for r in rows]),ref=np.stack([r[2] for r in rows]))
    with (dest/'control_idx.npy').open('xb') as f:np.save(f,wrong,allow_pickle=False)
    d.emit(dest/'control_map.json',dict(zip(uids,uids[wrong])))
    write_lines(dest/'evaluator/base.jsonl',(r[0] for r in rows))
    d.emit(dest/'evaluator/generation.json',dict(np=np.__version__,seed_commitment=rec['seed_commitment'],
       n=len(rows),design='matched counterfactual; no redraws',reused_exact_raw_pairs=len(pairs&coremap),
       union_raw_pairs=len(pairs|coremap),independent_mothers=72,
       raw_sha256=d.fsha(dest/'raw.npz'),control_sha256=d.fsha(dest/'control_idx.npy')))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--core',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True);ap.add_argument('--seed-file',type=Path,required=True)
    x=ap.parse_args();build(x.core,x.out,x.seed_file.read_text().strip())

