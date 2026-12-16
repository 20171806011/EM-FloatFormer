"""Byte-level validation of complete V44-cross and core. Uses no response tapes."""
from pathlib import Path
from collections import Counter,defaultdict
import sys,hashlib
import numpy as np
import dataset42 as d
from generate44 import check,digest
def arrbytes(archive,names):
    with np.load(archive,allow_pickle=False) as z:
        check(set(z.files)==set(names)|{'uid'},'unexpected side-channel fields')
        ids=list(z['uid'])
        parts={k:z[k] for k in names}
    check(len(ids)==len(set(ids)))
    for key,v in parts.items():
        check(v.shape==(len(ids),*names[key][1]) and v.dtype==names[key][0] and np.isfinite(v).all(),key)
    return ids,parts
def run_panel(p,cross):
    uid,obs=arrbytes(p/'raw.npz',dict(main=('<c8',(8192,)),ref=('<c8',(768,))))
    uid2,fe=arrbytes(p/'inputs.npz',dict(main_x=('<f4',(2,3,12,83)),main_w=('<f4',(2,3)),
                                             ref_x=('<f4',(1,3,12,83)),ref_w=('<f4',(1,3))))
    check(uid==uid2)
    for k in ('main_w','ref_w'):
        check(np.all(fe[k]>=0) and np.allclose(fe[k].sum(-1),1,rtol=0,atol=2.e-7))
    n=len(uid);check(n==(2304 if cross else 864))
    truth=list(d.lines(p/'evaluator/truth.jsonl'));check(uid==[v['uid'] for v in truth])
    wrong=np.load(p/'control_idx.npy',allow_pickle=False)
    ctrl=d.rd(p/'control_map.json')
    check(sorted(wrong.tolist())==list(range(n)) and ctrl=={j:uid[wrong[i]] for i,j in enumerate(uid)})
    groups=defaultdict(list);mains=defaultdict(set);refs=defaultdict(set)
    rawfx={};fingerprints=set();roots=defaultdict(list)
    for i,y in enumerate(truth):
        root=y['root'];world=tuple(y.get('world',[0,0]))
        groups[root,world,y['layout']].append(i)
        roots[root].append(i)
        hm,hr=digest(obs['main'][i]),digest(obs['ref'][i])
        check((hm,hr)==(y['main_sha'],y['ref_sha']),'mismatched raw input')
        check((hm,hr) not in rawfx)
        twin=[]
        for kind,key in [('main',hm),('ref',hr)]:
            h=hashlib.sha256(fe[kind+'_x'][i].tobytes()+fe[kind+'_w'][i].tobytes()).hexdigest()
            twin.append(h)
            (mains if kind=='main' else refs)[key].add(h)
        rawfx[hm,hr]=tuple(twin);fingerprints.add(tuple(twin))
        z=truth[wrong[i]]
        check(y['condition']==z['condition'] and y['k']==z['k'] and y['root']!=z['root'] and
              y['layout']==z['layout'] and world==tuple(z.get('world',[0,0])),'bad control')
    check(len(fingerprints)==n)
    check(all(len(v)==1 for v in list(mains.values())+list(refs.values())))
    check(len(mains)==len(groups)==(576 if cross else 144) and len(refs)==(288 if cross else 432))
    for a in groups.values():
        check(len(a)==(4 if cross else 6))
        check(len({truth[i]['main_sha'] for i in a})==1)
        check(len({truth[wrong[i]]['main_sha'] for i in a})==1)
        check(len({truth[i]['ref_sha'] for i in a})==len(a))
    hist=Counter()
    for root,idx in roots.items():
        y=truth[idx[0]];group=groups[root,(0,0),0]
        at=truth[group[0]]['at'];a,b=sorted(at)
        check(len(idx)==(32 if cross else 12))
        check(a>=0 and b+768<=8192 and b-a>=768)
        hist.update([a//128,b//128])
        keep=np.ones(8192,bool);keep[a:a+768]=False;keep[b:b+768]=False
        blank=set();segments=defaultdict(set);captures=defaultdict(set)
        for i in idx:
            r=truth[i];w=r.get('world',[0,0]);l=r['layout']
            check(r['at']==(at[::-1] if l else at))
            check(r['k']==y['k'] and r['condition']==y['condition'])
            main=obs['main'][i];blank.add(digest(main[keep]))
            for t0,pos in enumerate(r['at']):segments[t0,w[t0]].add(digest(main[pos:pos+768]))
            t=r['target'];v=r.get('ref_variant',{'true':0,'edit2':1,'iid':2}[r['family']])
            captures[t,v].add((r['ref_sha'],r['code_sha']))
            check((r['family']=='true')==(v==w[t]))
        check(len(blank)==1 and len(segments)==(4 if cross else 2))
        check(len(set.union(*segments.values()))==len(segments) and all(len(v)==1 for v in segments.values()))
        check(len(captures)==(4 if cross else 6) and all(len(v)==1 for v in captures.values()))
    return dict(roots=len(roots),n=n,raw_main=len(mains),raw_reference=len(refs),
                unique_preprojection_input_pairs=len(fingerprints),distinct_onset_bins=len(hist),
                max_occupancy_bin=max(hist.values()),background_samples_identical=8192-2*768,
                control_is_permutation=True),rawfx
def run(home):
    a,x=run_panel(home,False);b,y=run_panel(home/'cross',True)
    keys=x.keys()&y.keys()
    check(len(keys)==576 and all(x[k]==y[k] for k in keys))
    check(len(set(x.values())&set(y.values()))==576)
    check(len(set(x.values())|set(y.values()))==2592)
    out=dict(core=a,cross=b,same_raw_and_features=576,joint_unique_branch_inputs=2592,
             independent_mothers=72,meaning='pre-projection FP32 tensors, not host embeddings')
    d.emit(home/'evaluator/validation.json',out);print(d.canon(out))
if __name__=='__main__':run(Path(sys.argv[1]))

