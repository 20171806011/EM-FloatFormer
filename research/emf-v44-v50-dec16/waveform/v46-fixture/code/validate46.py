"""V46 post-seal structural audit and truth join. Not a producer dependency."""
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
import sys,itertools
import dataset42 as d
def need(x,msg='V46 structural check'):
    if not x:raise ValueError(msg)
def sh(a):return d.sha(a.tobytes())
def rows(p):return list(d.lines(p))
def dump(p,seq):
    with p.open('x') as f:
        for t in seq:f.write(d.canon(t)+'\n')
def ns(p,n):
    with np.load(p,allow_pickle=False) as x:
        need(set(x.files)==set(n))
        return [x[a] for a in n]
def upper(count):
    return sum(max(z.values()) for z in count.values())
def verify(base):
    manifests=('data.sha256','inputs.sha256','tapes.sha256')
    for s in manifests:
        for line in (base/'locked'/s).read_text().splitlines():
            h,n=line.split(None,1);need(d.fsha(base/n)==h,n)
    good=np.load(base/'helper_u.npy',allow_pickle=False)
    need(good.dtype=='<f4' and good.shape==(24,896) and good.tobytes()==bytes(24*896*4),'U is not zero')
    y=rows(base/'evaluator/content_raw.jsonl')
    z=rows(base/'evaluator/address_raw.jsonl')
    parents=rows(base/'content_parents.jsonl');app=rows(base/'address_parents.jsonl')
    uid,H,R=ns(base/'raw.npz',('uid','main','ref'))
    ids,h,hw,r,rw=ns(base/'inputs.npz',('uid','main_x','main_w','ref_x','ref_w'))
    need(np.array_equal(ids,uid) and H.shape==(36,8192) and R.shape==(36,768) and len(set(uid))==36)
    need([v['uid'] for v in y]==[v['uid'] for v in parents]==list(uid))
    need(all(a.dtype=='<f4' and np.isfinite(a).all() for a in (h,hw,r,rw)))
    need(h.shape==(36,2,3,12,83) and hw.shape==(36,2,3) and r.shape==(36,1,3,12,83) and rw.shape==(36,1,3))
    roots=defaultdict(list);groups=defaultdict(dict)
    for i,a in enumerate(y):
        need(sh(H[i])==a['main_sha'] and sh(R[i])==a['ref_sha'])
        a['parent_sha']=parents[i]['parent_sha'];need(d.cleanhash(a['parent_sha']) and d.cleanhash(a['word_sha']))
        roots[a['root']].append(i);need(a['ref_symbol'] not in groups[a['root'],tuple(a['history'])])
        groups[a['root'],tuple(a['history'])][a['ref_symbol']]=i
        pp,qq=a['history'];x=a['ref_symbol']
        need(a['answer']==('P' if x==pp else 'Q' if x==qq else 'ABSENT'))
    need(len(groups)==12 and len(roots)==2 and all(len(x)==18 for x in roots.values()))
    bounds=[];same_probe=[]
    for key,L in roots.items():
        need({tuple(y[i]['history']) for i in L}==set(itertools.permutations(range(3),2)))
        need(Counter(y[i]['answer'] for i in L)==dict.fromkeys(('P','Q','ABSENT'),6))
        f0=[Counter() for _ in range(4)]; f0=[defaultdict(Counter) for _ in f0]
        fixed_refs=defaultdict(set); fixed_slots=defaultdict(set); old_slots=defaultdict(set); blank=set()
        at=y[L[0]]['at'];need(at==[1472,4800]) # bin 14,40 centered: start=128b−320
        keep=np.ones(8192,bool)
        for q in at:keep[q:q+768]=False
        for i in L:
            a=y[i];hist=tuple(a['history']);k=a['ref_symbol'];ans=a['answer']
            need(a['at']==at)
            f1=d.sha(h[i].tobytes()+hw[i].tobytes())
            fr=d.sha(r[i].tobytes()+rw[i].tobytes())
            fixed_refs[k].add((a['ref_sha'],a['word_sha'],fr));blank.add(sh(H[i][keep]))
            f0[0][f1][ans]+=1;f0[1][fr][ans]+=1
            for t in (0,1):
                ft=d.sha(h[i,t].tobytes()+hw[i,t].tobytes())
                f0[t+2][ft,fr][ans]+=1
                fixed_slots[t,hist[t]].add(ft)
                old_slots[t,hist[t]].add(sh(H[i][at[t]:at[t]+768]))
        need(len(blank)==1 and len(fixed_refs)==3 and all(len(s)==1 for s in fixed_refs.values()))
        need(all(len(s)==1 for s in old_slots.values()))
        for u,p in itertools.permutations(range(3),2):
            v=groups[key,(u,p)]
            need(set(v)=={0,1,2})
            g=list(v.values())
            need(all(H[i].tobytes()==H[g[0]].tobytes() and h[i].tobytes()==h[g[0]].tobytes() and hw[i].tobytes()==hw[g[0]].tobytes() for i in g))
        need([upper(z0) for z0 in f0[:2]]==[6,6])
        bounds.append(dict(history_only=upper(f0[0]),ref_only=upper(f0[1]),slot_plus_ref=[upper(q) for q in f0[2:]],
                           local_feature_groups_changed=sum(len(v)>1 for v in fixed_slots.values())))
    for k in ('wrong_mother','noise_main'):
        uc,xc,rc=ns(base/(k+'_raw.npz'),('uid','main','ref'))
        need(np.array_equal(uid,uc) and R.tobytes()==rc.tobytes())
        refset=set()
        for i,j in enumerate(y):
            q=sh(xc[i]);refset.add(q)
            if k=='wrong_mother':
                opposite=next(v for v in roots if v!=j['root'])
                m=groups[opposite,tuple(j['history'])][j['ref_symbol']]
                need(xc[i].tobytes()==H[m].tobytes() and not {y[p]['ref_sha'] for p in roots[opposite]}.intersection({j['ref_sha']}),'wrong mother')
            else:
                mask=np.ones(8192,bool)
                for t in j['at']:mask[t:t+768]=False
                need(xc[i][mask].tobytes()==H[i][mask].tobytes(),'background control still has a nuisance shift')
        need(len(refset)==(12 if k=='wrong_mother' else 2))
    v,X=ns(base/'address_raw.npz',('uid','main'))
    u,ax,aw=ns(base/'address_inputs.npz',('uid','main_x','main_w'))
    need(len(set(u))==6 and np.array_equal(u,v) and set(u).isdisjoint(uid))
    need(ax.shape==(6,2,3,12,83) and aw.shape==(6,2,3))
    need([a['uid'] for a in z]==[b['uid'] for b in app]==list(u))
    rt=defaultdict(dict)
    tabs=rows(base/'address_clock.jsonl');slots=rows(base/'address_slots.jsonl')
    candidate_order=[];moves=0
    for i,p in enumerate(z):
        p['parent_sha']=app[i]['parent_sha'];need(d.cleanhash(p['parent_sha']))
        need(p['main_sha']==sh(X[i]) and tabs[i]==dict(uid=p['uid'],**p['clock']) and slots[i]==dict(uid=p['uid'],slot_order=p['slot_order']))
        at=p['at'];orders=p['slot_order']
        target=((12,38),(19,38),(12,51))[p['layout']]
        expect=dict(zip(orders,(f'R{k:02d}' for k in target),strict=True))
        need(expect==p['clock'] and at==[128*b-320 for b in target])
        need(p['layout'] not in rt[p['root']]);rt[p['root']][p['layout']]=i
    need(len(rt)==2)
    for b in rt.values():
        need(set(b)=={0,1,2});j=b[0];core=z[j];candidate_order.append(tuple(core['slot_order']))
        for layout,move in ((1,0),(2,1)):
            k=b[layout];p=z[k];need(p['slot_order']==core['slot_order'])
            need(p['at'][1-move]==core['at'][1-move] and p['at'][move]!=core['at'][move])
            a,m=core['at'][move],p['at'][move]
            keep=np.ones(8192,bool);keep[a:a+768]=False;keep[m:m+768]=False
            need(X[j][a:a+768].tobytes()==X[k][m:m+768].tobytes(),'moving packet changed')
            need(X[j][keep].tobytes()==X[k][keep].tobytes(),'nonmoving packet or other samples changed')
            moves+=1
    need(sorted(candidate_order)==[('P','Q'),('Q','P')] and moves==4)
    for band,page in [('content',uid),('wrong_mother',uid),('noise_main',uid),('address',u)]:
        for layer in ('raw','compact','pre'):
            need([a['uid'] for a in rows(base/(layer+'.'+band+'.jsonl'))]==list(page),'blind receipts not immutable')
    dump(base/'evaluator/content.jsonl',y);dump(base/'evaluator/address.jsonl',z)
    d.emit(base/'evaluator/validation.json',dict(core_queries=36,content_roots=2,address_roots=2,address_captures=6,
           word_order_balance='exact A/B/C crossing, no oracle',u_zero_bytes=good.nbytes,one_sided_empirical_ceilings=bounds,
           uniform_slot_raw_bytes=True,controls={'wrong_mother':36,'noise_main':36},
           intact_single_target_moves=moves,address_label_orders=sorted(candidate_order),
           exclusions='U/FNC exact assembled-input parity still requires runner-level verification before model claim'))
if __name__=='__main__':verify(Path(sys.argv[1]))

