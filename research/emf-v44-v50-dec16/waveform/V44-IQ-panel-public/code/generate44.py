"""V44 independent scene steward. Never invoked by a predictor; no labels in model inputs."""
import os, sys, json, hashlib, argparse
from pathlib import Path
import numpy as np
import dataset42 as d
HERE=Path(__file__).resolve().parent
NS='EMF/V44/references/v1'
SOURCES=dict.fromkeys(('legacy','train','held')) # no original private ledgers bundled
def check(x,why='invalid'):
    if not x: raise ValueError(why)
def digest(x):return d.sha(np.ascontiguousarray(x).tobytes())
def write_lines(path,rr):
    with path.open('x') as g:
        for r in rr:g.write(d.canon(r)+'\n')
def validate_sources():
    d.accepted()
    commitment=d.rd(HERE.parent/'locked/commitment.json')
    for f,h in commitment['files'].items():check(d.fsha(HERE.parent/f)==h,f)
    check(commitment['version']==NS);return commitment
def old_hashes(paths):
    keys=('codes','ref','wave')
    prev={k:set() for k in keys};receipts={}
    for name,path in paths.items():
        check(False,'No private evaluation ledger in this public bundle; use one() or your own split audit.')
        fp=d.rd(path);receipts[name]={k:len(fp[k]) for k in keys}
        for k in keys:prev[k].update(fp[k])
    return prev,receipts
def salt0(seed,*meta):
    return d.objsha([NS,seed,*meta])
def place(w,salt,m,c):
    # Draw from all ordered pairs with 10-bin minimum nominal separation;
    # neither event is preferred early or late. In-bin offsets independent.
    pairs=[(i,j) for i in range(3,55) for j in range(3,55) if abs(i-j)>=10]
    g=w._rng(salt,'repblind',m,c,NS+'/placement')
    a,b=pairs[int(g.integers(len(pairs)))]
    step=1 if c in w.CLOCKS else 4
    places=[128*j+step*int(g.integers(128//step)) for j in (a,b)]
    return (places,places[::-1])
def one(w,seed,m,c):
    salt=salt0(seed,c,m,'world')
    z=w.mother('repblind',m,c,salt)
    # Only synthetic generation uses source coordinates, never a receiver.
    source=z['waves'][0];packet=[source[i:i+w.D].copy() for i in z['truth'][0]['at']]
    db=20 if c=='flat20' else 8
    bg=(10.**(-db/20)*w._cn(w._rng(salt,'repblind',m,c,'background_noise'),w.N)).astype('<c8')
    verify=bg.copy()
    for x,i in zip(packet,z['truth'][0]['at']):verify[i:i+w.D]=x
    check(verify.tobytes()==source.tobytes(),'original background mismatch')
    # Reconstruct and confirm two-symbol edits modulo quarter-turn rotation.
    k=divmod(m%4,2);p=w.CLOCKS.get(c,4)
    symbols,codes=w._messages(w._rng(salt,'repblind',m,c,'messages'),k,p)
    check(codes==z['codes'])
    for t in (0,1):
        check(min(np.count_nonzero(symbols[4+t]!=ph*symbols[t]) for ph in w.PH)==2,'foil')
        check(all(min(np.count_nonzero(symbols[j]!=ph*symbols[t]) for ph in w.PH)>0 for j in (2,3,4,5)))
    positions=place(w,salt,m,c)
    waves=[]
    for a,b in positions:
        check(abs(a-b)>=w.D and min(a,b)>=0 and max(a,b)+w.D<=w.N)
        y=bg.copy();y[a:a+w.D]=packet[0];y[b:b+w.D]=packet[1];waves.append(y)
    return np.stack(waves),z['refs'][:6],positions,k,codes[:6],packet
def build(dest,seed,paths):
    commitment=validate_sources()
    check(d.sha(seed.encode('ascii'))==commitment['seed_commitment'],'different seed')
    sys.path.insert(0,str(d.V39/'world'))
    import world39 as w
    prev,old=old_hashes(paths)
    seen={k:set() for k in prev}; packets=set()
    records={};desired={}
    for c in d.CONDITIONS:
        for m in range(8):
            y,ref,places,k,codes,pack=one(w,seed,m,c)
            hashes={'codes':codes,'ref':list(map(digest,ref)),'wave':list(map(digest,y))}
            for a,v in hashes.items():
                check(len(v)==len(set(v)) and not (set(v)&(prev[a]|seen[a])),'historical or internal collision; NO REDRAW')
                seen[a].update(v)
            for q in pack:
                check(digest(q) not in packets,'repeat packet')
                packets.add(digest(q))
            for l in (0,1):
                wrong_perm=w._rng(seed,'repblind',m,c,NS+'/wrongref/'+str(l)).permutation(6)
                for j in range(6):
                    key=(c,m,l,j)
                    # IDs and shuffle use disjoint keys, no string labels.
                    uid=salt0(seed,'uid',*key)[:32]
                    meta=dict(uid=uid,root=salt0(seed,'root',c,m)[:24],condition=c,layout=l,
                              family=d.FAMILIES[j//2],target=j%2,at=places[l],k=list(k),
                              main_sha=hashes['wave'][l],ref_sha=hashes['ref'][j],code_sha=codes[j])
                    records[key]=(meta,y[l],ref[j]);desired[key]=(c,m^4,l,int(wrong_perm[j]))
    check(not packets.intersection(seen['ref']|prev['ref']),'main is directly copied from reference')
    keys=sorted(records,key=lambda key:salt0(seed,'order',*key))
    index={key:i for i,key in enumerate(keys)}
    rows=[records[k] for k in keys]
    uid=np.array([r[0]['uid'] for r in rows],dtype='<U32')
    check(len(rows)==len(set(uid))==864)
    wrong=np.asarray([index[desired[k]] for k in keys],dtype='<i8')
    check(set(wrong)==set(range(len(wrong))))
    dest.mkdir(exist_ok=True,parents=True);(dest/'evaluator').mkdir(exist_ok=True)
    with (dest/'raw.npz').open('xb') as f:
        np.savez(f,uid=uid,main=np.stack([r[1] for r in rows]),ref=np.stack([r[2] for r in rows]))
    with (dest/'control_idx.npy').open('xb') as f:np.save(f,wrong,allow_pickle=False)
    d.emit(dest/'control_map.json',dict(zip(uid,uid[wrong])))
    write_lines(dest/'evaluator/base.jsonl',(r[0] for r in rows))
    d.emit(dest/'evaluator/generation.json',dict(
       n=len(keys),np=np.__version__,legacy=old,legacy_hashes={k:SOURCES[k] for k in paths},
       historical_uniques={k:len(v) for k,v in prev.items()},new_uniques={k:len(v) for k,v in seen.items()},
       historical_check='verified' if set(paths)==set(SOURCES) else 'not rechecked; no history ledgers supplied',
       main_packets=len(packets),sampling='no retries; V39 mothers with fresh salt, randomized complete packet relocation',
       raw_sha256=d.fsha(dest/'raw.npz'),control_sha256=d.fsha(dest/'control_idx.npy')))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--seed-file',type=Path,required=True)
    for k in SOURCES:ap.add_argument('--'+k,type=Path)
    x=ap.parse_args();files={k:getattr(x,k) for k in SOURCES if getattr(x,k)}
    check(not files or len(files)==len(SOURCES),'must specify all historical ledgers or none for replay')
    build(x.out,x.seed_file.read_text().strip(),files)

