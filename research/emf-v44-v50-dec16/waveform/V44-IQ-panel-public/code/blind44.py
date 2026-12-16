"""Frozen raw-to-V42 witness. No seed, generator, evaluator, scoring or labels.
Runs main estimation before late evidence, once per unique raw capture.
Model arrays are one shuffled query per row; no IDs enter the receivers.
"""
import os,sys,argparse,hashlib,json
from pathlib import Path
from collections import Counter
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[key]='1'
import numpy as np
HERE=Path(__file__).resolve().parent
if os.name=='posix' and hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
for folder in ('clock','impl'):sys.path.insert(0,str(HERE/'vendor/v39'/folder))
def require(q,s):
    if not q:raise ValueError(s)
def fhash(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def arhash(a):return hashlib.sha256(a.tobytes()).hexdigest()
def write_lines(p,rr):
    with p.open('x') as f:
        for row in rr:f.write(json.dumps(row,sort_keys=True,allow_nan=False,separators=(',',':'))+'\n')
def verify():
    z=json.loads((HERE.parent/'locked/commitment.json').read_text())
    for file,h in z['files'].items():require(fhash(HERE.parent/file)==h,file)
verify()
import features40 as f
import soft39 as s
import representation39 as rep
import codec39 as codec
import preprojection_v39_witness42 as pre
def show(z):
    decision=z['decision'];iv=z['interval']
    if decision=='A':
        require(iv[0]%128==0 and iv[1]==iv[0]+128,'invalid region')
        ans='PRESENT R%02d'%(iv[0]//128)
    elif decision=='R':ans='ABSENT NONE'
    elif decision=='U':ans='UNRESOLVED'
    else:raise ValueError('invalid decision')
    return dict(wording=0,answer=ans,decision=decision,interval=iv,score=z['score'])
def main_cache(x):
    x.setflags(write=False)
    p=rep.prepare_main(x)
    require(len(p.raw)==65536 and len(p.compact)==14024,'wrong parent')
    require(p.raw==x.tobytes() and p.oracle is None,'unpermitted transformation')
    y=f.main_features(p.compact,codec.decode)
    return p,y,codec.digest(p.compact)
def ref_cache(ref):
    ref.setflags(write=False)
    rh,side=rep.prepare_refs([ref])
    require(len(rh)==1 and side is None,'oracle or multi-query')
    return rh[0],f.ref_features(rh[0])
def one(a,b,tally):
    # Feed exactly one pair; never compare scores across different questions.
    p,y,h=a;rh,v=b
    raw=s.match(p.raw_events,[rh])[0]
    cp=s.match(p.compact_events,[rh])[0]
    pp=pre.decide(y,[v],tally=tally,np=np,soft=s)[0][0]
    require(codec.digest(p.compact)==h,'mutable parent')
    return show(raw),show(cp),show(pp)
def run(raw_file,wrong_file,out,extension=False):
    out.mkdir(parents=True,exist_ok=True)
    with np.load(raw_file,allow_pickle=False) as z:
        require(set(z.files)=={'uid','main','ref'},'unrecognized data channel')
        uid=z['uid'];x=z['main']
        n=len(x);require(n>0 and len(set(uid))==len(uid)==n and x.shape==(n,8192) and x.dtype=='<c8','raw')
        # Main cache is populated and sealed before even loading the reference array.
        bank={};a=[]
        for m in x:
            hm=arhash(m)
            if hm not in bank:bank[hm]=main_cache(m)
            a.append(bank[hm])
        q=z['ref'];require(q.shape==(n,768) and q.dtype=='<c8','ref')
        late={};b=[]
        for ref in q:
            hr=arhash(ref)
            if hr not in late:late[hr]=ref_cache(ref)
            b.append(late[hr])
    x.setflags(write=False);q.setflags(write=False)
    path=out/'inputs.npz'
    require(not path.exists(),'never overwrite previous inputs')
    with (out/'inputs.part').open('xb') as fp:
        np.savez(fp,uid=uid,main_x=np.stack([y[1].x for y in a]),main_w=np.stack([y[1].w for y in a]),
                 ref_x=np.stack([y[1].x for y in b]),ref_w=np.stack([y[1].w for y in b]))
    (out/'inputs.part').rename(path)
    print('model inputs ready',n,len(bank),len(late),fhash(path),flush=True)
    if not extension:require((n,len(bank),len(late))==(864,144,432),'core cardinality')
    write_lines(out/'parent.jsonl',(dict(uid=str(u),parent_sha=p[2]) for u,p in zip(uid,a)))
    tally=Counter()
    # Primary raw, compact and preprojection. UIDs attached only after inference.
    for tag,source in [('primary',range(n)),('wrong',np.load(wrong_file,allow_pickle=False))]:
        require(sorted(source)==list(range(n)),'control is not a permutation')
        rows=[[],[],[]]
        for i,j in enumerate(source):
            result=one(a[j],b[i],tally)
            for r,z in zip(rows,result):r.append(dict(uid=str(uid[i]),**z))
        for k,label in enumerate(('raw','compact','pre')):
            write_lines(out/(label+'.'+tag+'.jsonl'),rows[k])
    print('arithmetic complete',flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--raw',required=True,type=Path);ap.add_argument('--control',required=True,type=Path)
    ap.add_argument('--out',required=True,type=Path)
    ap.add_argument('--extension',action='store_true')
    args=ap.parse_args();run(args.raw,args.control,args.out,args.extension)

