"""V45 verification and truth-tape join, separate permission and never imported by a reader."""
import itertools,json,sys,hashlib
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
import dataset42 as d
def req(x,msg='V45 validation'):
    if not x:raise ValueError(msg)
def sha(x):return hashlib.sha256(x.tobytes()).hexdigest()
def check_manifest(base,manifest):
    for line in (base/'locked'/manifest).read_text().splitlines():
        a,b=line.split(None,1);req(d.fsha(base/b)==a,b)
def verify(base):
    for name in ('generated.sha256','inputs.sha256','tapes.sha256'):
        check_manifest(base,name)
    with np.load(base/'raw.npz',allow_pickle=False) as z:
        req(set(z.files)=={'uid','main','ref'})
        uu=z['uid'];X=z['main'];R=z['ref']
    with np.load(base/'inputs.npz',allow_pickle=False) as z:
        names=('main_x','main_w','ref_x','ref_w')
        req(set(z.files)=={'uid',*names} and np.array_equal(z['uid'],uu))
        F={k:z[k] for k in names}
    n=1836
    req(len(uu)==len(set(uu))==n and X.shape==(n,8192) and X.dtype=='<c8' and R.shape==(n,768) and R.dtype=='<c8')
    shapes=((n,2,3,12,83),(n,2,3),(n,1,3,12,83),(n,1,3))
    for k,s in zip(names,shapes,strict=True):req(F[k].shape==s and F[k].dtype=='<f4' and np.isfinite(F[k]).all(),k)
    for k in ('main_w','ref_w'):req(np.all(F[k]>=0.) and np.allclose(F[k].sum(-1),1.,rtol=0,atol=2e-7),k)
    truth=list(d.lines(base/'evaluator/base.jsonl'));parents=list(d.lines(base/'parent.jsonl'))
    for f in ('raw','compact','pre'):
        prediction=list(d.lines(base/(f+'.primary.jsonl')))
        req(len(prediction)==len(uu) and [v['uid'] for v in prediction]==list(uu) and all(v['wording']==0 for v in prediction),'prediction tape mismatch')
    req(len(truth)==len(parents)==n and [t['uid'] for t in truth]==[t['uid'] for t in parents]==list(uu))
    by_root=defaultdict(list);by_capture=defaultdict(set);by_packet=defaultdict(set)
    seen_pairs=set();visible_pairs=set();fxtop=0;delays=[]
    for i,r in enumerate(truth):
        req(d.cleanhash(parents[i]['parent_sha']));r['parent_sha']=parents[i]['parent_sha']
        h,q=sha(X[i]),sha(R[i]);req(h==r['main_sha'] and q==r['ref_sha'])
        req((h,q) not in seen_pairs);seen_pairs.add((h,q));by_root[r['root']].append(i)
        mh=d.sha(F['main_x'][i].tobytes()+F['main_w'][i].tobytes())
        rh=d.sha(F['ref_x'][i].tobytes()+F['ref_w'][i].tobytes())
        visible_pairs.add((mh,rh))
        by_capture['main',h].add((mh,r['parent_sha']))
        by_capture['ref',q].add((rh,))
        # Each payload interval lies inside [1088,7104] and translation changes it by exactly +1664.
        req(r['shift'] in (0,1,2) and r['crop_start']==3328-1664*r['shift'])
        req(r['layout'] in (0,1) and -128<=r['jitter']<=128 and len(r['world'])==2 and set(r['world'])<=set((0,1)))
        sorted_centers=[1600+r['jitter']+1664*r['shift'],3264+r['jitter']+1664*r['shift']]
        centers=sorted_centers if r['layout']==0 else sorted_centers[::-1]
        req(r['centers']==centers and r['at']==[g-384 for g in centers])
        yes=r['ref_variant']<2 and r['world'][r['target']]==r['ref_variant']
        req(r['family']==('true' if yes else ('iid' if r['ref_variant']==2 else 'edit2')))
        fxtop+=int(np.max(F['main_w'][i],axis=-1).min()<.999)
    req(all(len(z)==1 for z in by_capture.values()) and len(by_capture)==432+108 and len(visible_pairs)==1836)
    counts=Counter()
    old=set();med=[]
    for root,rows in by_root.items():
        req(len(rows)==102);g=truth[rows[0]]
        req(all(truth[i]['condition']==g['condition'] and truth[i]['k']==g['k'] and truth[i]['jitter']==g['jitter'] for i in rows))
        counts[g['condition']]+=1
        group=defaultdict(dict);refs=defaultdict(set);extras=set()
        for i in rows:
            r=truth[i]; key=tuple(r['world'])+(r['layout'],); query=(r['target'],r['ref_variant'])
            refs[query].add((r['ref_sha'],r['code_sha']))
            if r['ref_variant']==2:extras.add(key)
            h=group[key].setdefault(r['shift'],{})
            req(query not in h)
            h[query]=i
        req(len(group)==8 and len(refs)==6 and len(extras)==1 and all(len(v)==1 for v in refs.values()) and len(set.union(*refs.values()))==6)
        req(not old.intersection(z[0] for z in set.union(*refs.values())))
        old.update(z[0] for z in set.union(*refs.values()))
        noise=[]
        for key,world in group.items():
            req(set(world)=={0,1,2})
            crops=[]
            for s,loc in sorted(world.items()):
                want={(a,b) for a in (0,1) for b in (0,1,2) if b<2 or key in extras}
                req(set(loc)==want)
                i=next(iter(loc.values()))
                p=X[i];r=truth[i]
                req(all(X[j].tobytes()==p.tobytes() for j in loc.values()))
                crops.append(p)
                for t,at in enumerate(r['at']):
                    by_packet[root,t,r['world'][t],r['layout']].add(sha(p[at:at+768]))
            for a,b in [(0,1),(1,2),(0,2)]:
                delta=1664*(b-a);length=8192-delta
                req(crops[a][:length].tobytes()==crops[b][delta:].tobytes(),'window overlap bytes')
                med.append(length)
            master=np.r_[crops[2],crops[0][4864:]]
            expected=d.rd(base/'evaluator/generation.json')['independent_roots']
            req(len(master)==11520 and expected==18)
            noise.append((key,master))
        # Coincident absolute positions, unchanged outside the two designated packets.
        j=g['jitter']
        keep=np.ones(11520,bool)
        for at in (4928+j-384,6592+j-384):keep[at:at+768]=False
        req(len({sha(y[keep]) for _,y in noise})==1,'dependent long background')
        for key,y in noise:
            head={tuple(z['world'])+(z['main_layout'],):z for z in d.lines(base/'evaluator/master_receipts.jsonl') if z['root']==root}
            req(head[key]['master_sha']==sha(y),'master receipt mismatch')
    req(counts==dict.fromkeys(d.CONDITIONS,2) and len(by_root)==18 and all(len(v)==1 for v in by_packet.values()))
    d.emit(base/'evaluator/validation.json',dict(n=n,raw_pairs=len(seen_pairs),feature_pairs=len(visible_pairs),independent_roots=len(by_root),conditions=counts,
           overlap_checks=Counter(med),shared_background_per_root=True,non_top_dominant_main_rows=fxtop,
           sample_unit='one root; all counterfactuals paired',source='independent post-construction verification before scoring'))
    with (base/'evaluator/truth.jsonl').open('x') as out:
        for row in truth:out.write(d.canon(row)+'\n')
if __name__=='__main__':verify(Path(sys.argv[1]))

