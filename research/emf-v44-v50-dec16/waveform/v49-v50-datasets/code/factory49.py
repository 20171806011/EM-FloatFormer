"""V49 NumPy-only split planning and on-demand data construction. No fitting/model imports."""
from __future__ import annotations
import argparse,collections,hashlib,itertools,json,math,os,resource,sys,time
from pathlib import Path
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ.setdefault(k,'1')
import numpy as np
C=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')
N=8192;D=768;NS='EMF/V49/binding-data/20261216/v1'; FIX=(1472,4800)
SPLIT_N={'train':32,'dev':2,'held':8};NAMES=('P','Q','ABSENT')
# Public, permanently disjoint smoke key; never derive enrolled roots from it.
SMOKE='NOT-AN-ENROLLED-SEED/EMF/V49/prep-fixture/v1'
def req(q,msg='V49 contract'):
    if not q:raise ValueError(msg)
def j(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
def h(s):return hashlib.sha256(s).hexdigest()
def obj(x):return h(j(x).encode())
def sh(x):return h(np.ascontiguousarray(x).tobytes())
def put(path,values):
    with path.open('x') as f:
        for x in values:f.write(j(x)+'\n')
def files(src):
    sys.path.insert(0,str(src/'code'))
    import generate46 as g,dataset42 as d,features40 as feature
    for z in ('world','clock','impl'):sys.path.insert(0,str(d.V39/z))
    import world39 as w,representation39 as rep,codec39 as codec,soft39 as soft
    import preprojection_v39_witness42 as witness
    req(d.accepted() and tuple(d.CONDITIONS)==C and tuple(g.FIX)==(14,40))
    return w,g,rep,codec,feature,soft,witness
def roster():
    return [{'partition':role,'condition':c,'ordinal':k} for role,n in SPLIT_N.items() for c in C for k in range(n)]
def index_plan(path):
    plan=roster()
    keys=[tuple(a[k] for k in ('partition','condition','ordinal')) for a in plan]
    req(len(keys)==len(set(keys))==378)
    put(path,plan);print('Stage A enrollment plan, not executed:',dict(collections.Counter(p['partition'] for p in plan)))
def seed_for(secret,role,cell,i):
    # Role-specific secrets are required in addition to disjoint hash domains.
    # No enrolled secret is generated or emitted by this preparatory script.
    if role=='smoke':req(secret==SMOKE and i in (0,1))
    else:req(role in SPLIT_N and 0<=i<SPLIT_N[role] and len(secret)==64 and all(x in 'abcdef0123456789' for x in secret))
    req(cell in C)
    return obj([NS,role,secret,cell,i,'mother'])
def words(w,g,rr,period):
    if period==4:
        z=g.tri(w,rr) # exact V46 function, not an approximate rewrite
    else:
        n=(D+period-1)//period
        # V46 tri generalized only to number of symbol positions required by
        # this condition; preserve source calls, dtype, ordering, and rule.
        u=rr.integers(0,4,n,dtype=np.int16);z=np.tile(u,(3,1))
        for k in rr.choice(n,2,replace=False):z[:,k]=rr.choice(4,3,replace=False)
    for a,b in itertools.combinations(z,2):
        req(min(int(np.count_nonzero(a!=(b+phase)%4)) for phase in range(4))==2,'code must be exactly edit2 modulo rotation')
    req(len({w._code(x) for x in z})==3)
    return z
def capture(root,cond,role,i,modules):
    w,g,rep,c,feature,soft,witness=modules
    rf=lambda label:w._rng(root,NS,i,cond,label)
    p=w.CLOCKS.get(cond,4);payload=words(w,g,rf('coded triplet'),p)
    codes=[w._code(v) for v in payload]
    noise=10.**(-({'flat20':20}.get(cond,8))/20)
    def spec(tag,main):
        rr=rf(tag+'/carrier')
        phase=np.exp(2j*np.pi*float(rr.random())) if cond in w.HELD_ONLY else w.PH[int(rr.integers(4))]
        return phase,w._nuisance(rf(tag+'/channel'),cond,main)
    def clean(a,k):
        phi,channel=k
        if p==4:
            req(a.size==192);return g.observe(w,a,phi,channel) # same V46 clean pipeline
        return w._channel(np.repeat(w.PH[a]*phi,p)[:D],channel)
    bg=noise*w._cn(rf('continuous history noise'),(N,))
    configs=[spec(f'physical slot/{t}',True) for t in (0,1)]
    packets=[[clean(a,v) for a in payload] for v in configs]
    ref=[(clean(v,spec(f'late reference/{i}',False))+noise*w._cn(rf(f'late reference/{i}/noise'),D)).astype('<c8')
         for i,v in enumerate(payload)]
    # Independent, root-specific permutations for storage H, storage R,
    # and the 18 branch UID order. No storage index itself enters the model.
    histories=list(itertools.permutations(range(3),2))
    histories=[histories[k] for k in rf('opaque H order').permutation(6)]
    ref_order=rf('opaque R order').permutation(3).tolist()
    wave=[g.world(bg,FIX,[packets[0][a],packets[1][b]]) for a,b in histories]
    by_r={v:k for k,v in enumerate(ref_order)}
    main_fp=list(map(sh,wave));ref_fp=list(map(sh,ref));packet_fp={t:{} for t in (0,1)}
    need=len(set(main_fp))==6 and len(set(ref_fp))==3 and not set(main_fp)&set(ref_fp)
    seen_background=set();alloutside=np.ones(N,bool)
    for q in FIX:alloutside[q:q+D]=False
    for H,values in zip(wave,histories,strict=True):
        seen_background.add(sh(H[alloutside]))
        for t,(start,cid) in enumerate(zip(FIX,values,strict=True)):
            packet_fp[t].setdefault(cid,set()).add(sh(H[start:start+D]))
    req(len(seen_background)==1 and all(len(v)==1 for t in packet_fp.values() for v in t.values()),
        'only edited content, never other packet/noise, may change')
    tr=[]
    k0=obj([NS,root,'opaque mother label'])[:24]
    for hh,hist in enumerate(histories):
        for rr in range(3):
            q='P' if rr==hist[0] else 'Q' if rr==hist[1] else 'ABSENT'
            uid=obj([NS,root,'opaque question',hh,rr])[:32]
            tr.append(dict(uid=uid,root=k0,partition=role,condition=cond,ordinal=i,hi=hh,ri=by_r[rr],
                           history=list(hist),ref_content=rr,answer=q,class_id=NAMES.index(q),
                           main_sha=main_fp[hh],ref_sha=ref_fp[rr],code_sha=codes[rr]))
    tr=[tr[k] for k in rf('opaque branch order').permutation(18)]
    req(collections.Counter(x['answer'] for x in tr)==dict.fromkeys(NAMES,6))
    req(len({(t['hi'],t['ri']) for t in tr})==18 and len({t['uid'] for t in tr})==18)
    # Assert the signed interventions rather than merely trusting the class totals.
    truth={(tuple(a['history']),a['ref_content']):a['answer'] for a in tr}
    for tag in (0,1,2):
        a,b=[v for v in (0,1,2) if v!=tag]
        for other,last in ((a,b),(b,a)):
            req([truth[(other,tag),tag],truth[(tag,other),tag],truth[(other,last),tag],truth[(last,other),tag]]==['Q','P','ABSENT','ABSENT'])
    src=(wave,[ref[v] for v in ref_order],tr)
    fp=dict(root=k0,code=codes,wave=main_fp,ref=ref_fp)
    return src,fp
def features(raw,modules):
    w,g,rep,codec,feature,s,pre=modules
    h,r,tr=raw
    parent=[rep.prepare_main(p) for p in h]
    store=[codec.digest(p.compact) for p in parent]
    hh=[feature.main_features(z.compact,codec.decode) for z in parent]
    refs=[rep.prepare_refs([z])[0][0] for z in r]
    rr=[feature.ref_features(v) for v in refs]
    req(store==[codec.digest(p.compact) for p in parent])
    arrays=dict(main_x=np.stack([z.x for z in hh]),main_w=np.stack([z.w for z in hh]),
                ref_x=np.stack([z.x for z in rr]),ref_w=np.stack([z.w for z in rr]),
                uid=np.array([v['uid'] for v in tr],'<U32'),
                hi=np.array([v['hi'] for v in tr],'<u1'),ri=np.array([v['ri'] for v in tr],'<u1'))
    spectra=(parent,refs)
    return arrays,spectra
def emit_root(p,e,raw,fp,arr):
    # Physical directory segregation. No predictor API reads the private
    # scorer path. Real held isolation requires a separate custodian context.
    p.mkdir(mode=0o700,parents=False,exist_ok=False)
    e.mkdir(mode=0o700,parents=False,exist_ok=False)
    req(p.resolve()!=e.resolve() and not p.resolve().is_relative_to(e.resolve()) and not e.resolve().is_relative_to(p.resolve()))
    with (p/'inputs.npz').open('xb') as f:np.savez(f,**arr)
    put(e/'answers.jsonl',raw[2])
    put(e/'fingerprints.json',[fp])
def one(secret,role,cell,i,modules,inputs,truth,do_smoke=False):
    st=time.monotonic();cpu=time.process_time()
    token=seed_for(secret,role,cell,i)
    raw,fp=capture(token,cell,role,i,modules)
    arr,reading=features(raw,modules)
    emit_root(inputs,truth,raw,fp,arr)
    if do_smoke:
        n=collections.Counter()
        s=modules[-2]
        p,r=reading
        for z in raw[2]:
            v=s.match(p[z['hi']].raw_events,[r[z['ri']]])[0]
            answer='PQ'[v['diag']['event']] if v['decision']=='A' else 'ABSENT' if v['decision']=='R' else 'UNRESOLVED'
            n.update(scored=1,correct=int(answer==z['answer']))
        result=dict(scope='non-enrolled mechanics only',condition=cell,n=18,counts=n,rows=6+3,
            arrays_bytes=sum(v.nbytes for v in arr.values()),unique_observation_shapes={z:list(q.shape) for z,q in arr.items()},
            seconds=time.monotonic()-st,cpu_s=time.process_time()-cpu,peak_rss_bytes=1024*resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        put(truth/'smoke-receipt.json',[result]);print(j(result))
if __name__=='__main__':
    os.umask(0o077);p=argparse.ArgumentParser();p.add_argument('--source',type=Path)
    sub=p.add_subparsers(dest='command',required=True)
    q=sub.add_parser('plan');q.add_argument('--out',type=Path,required=True)
    q=sub.add_parser('smoke');q.add_argument('--public-root',type=Path,required=True);q.add_argument('--private-root',type=Path,required=True)
    q=sub.add_parser('materialize-one');q.add_argument('--public-root',type=Path,required=True);q.add_argument('--private-root',type=Path,required=True)
    q.add_argument('--role',choices=tuple(SPLIT_N),required=True);q.add_argument('--condition',choices=C,required=True)
    q.add_argument('--ordinal',type=int,required=True);q.add_argument('--custody',type=Path,required=True,
      help='Own-role private committed key (do not distribute across roles)')
    q.add_argument('--release',type=Path,required=True,help='Root/auditor release receipt; not created by this program')
    opt=p.parse_args()
    if opt.command=='plan':index_plan(opt.out);raise SystemExit(0)
    req(opt.source is not None,'Source V46 tree required')
    src=files(opt.source.resolve())
    if opt.command=='smoke':
        # Only two predeclared isolated fixtures, permanently ineligible for training or validation.
        for i,cell in enumerate(('flat8','clock10')):
            one(SMOKE,'smoke',cell,i,src,opt.public_root/f'smoke-{i}',opt.private_root/f'smoke-{i}',True)
        raise SystemExit(0)
    # These receipts are internal coordination guards, not substitutes for
    # owner instructions; no release file exists in a preparation package.
    release=json.loads(opt.release.read_text())
    role=opt.role
    expected={'train':'owner-authorized-stage-a','dev':'owner-authorized-stage-a','held':'independent-custodian-after-freeze'}[role]
    req(release.get('basis')==expected and release.get('partition')==role and release.get('namespace')==NS)
    if role=='held':
        req(release.get('stage')=='C' and release.get('comparator_frozen') is True and release.get('soft_interface_frozen') is True
            and release.get('external_to_training') is True,'no held before checkpoint isolation')
    cust=json.loads(opt.custody.read_text())
    req(cust.get('partition')==role and cust.get('namespace')==NS,'custody key/partition mismatch')
    req(obj([NS,role,cust['key']])==release.get('key_commitment'),'uncommitted seed')
    # Unique planned root name is a storage/audit path only (never a model token).
    name=f'{role}-{opt.condition}-{opt.ordinal:02d}'
    one(cust['key'],role,opt.condition,opt.ordinal,src,opt.public_root/name,opt.private_root/name)

