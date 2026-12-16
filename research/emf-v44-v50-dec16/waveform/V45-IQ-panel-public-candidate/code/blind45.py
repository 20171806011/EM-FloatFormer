"""V45 opaque byte-only readers. Receives no evaluator directory, label or generator metadata."""
from pathlib import Path
import os,sys,json,argparse,hashlib
from collections import Counter
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
if hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
import numpy as np
HERE=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(HERE/'code/vendor/v39'/s) for s in ('clock','impl')]
import dataset42 as d,features40 as f,preprojection_v39_witness42 as pre
import soft39 as s,representation39 as rep,codec39 as codec
def require(x,msg='input contract'):
    if not x:raise ValueError(msg)
def h(x):return hashlib.sha256(x.tobytes()).hexdigest()
def export(p,rows):
    with p.open('x') as out:
        for x in rows:out.write(d.canon(x)+'\n')
def rec(z):
    tag=z['decision'];ival=z['interval']
    membership={'A':'YES','R':'NO','U':'UNRESOLVED'}[tag]
    if tag=='A':
        require(0<=ival[0]<8192 and ival[0]%128==0 and ival[1]==ival[0]+128)
        ans=f'PRESENT R{ival[0]//128:02d}'
    elif tag=='R':ans='ABSENT NONE'
    else:ans='UNRESOLVED'
    return dict(wording=0,membership=membership,answer=ans,decision=tag,interval=ival,score=z['score'])
def build(p,raw,out):
    lock=d.rd(p)
    for name,g in lock['files'].items():require(d.fsha(HERE/name)==g,name)
    require(d.accepted())
    out.mkdir(exist_ok=True)
    parents={};references={}
    with np.load(raw,allow_pickle=False) as arc:
        require(set(arc.files)=={'uid','main','ref'},'side channel')
        uid=arc['uid']; main=arc['main']
        N=len(uid)
        require(N==1836 and len(set(uid))==N and main.dtype=='<c8' and main.shape==(N,8192))
        mh=[h(x) for x in main]
        for g,x in zip(mh,main,strict=True):
            if g in parents:continue
            x.setflags(write=False)
            q=rep.prepare_main(x)
            require(q.raw==x.tobytes() and q.oracle is None and len(q.compact)==14024)
            y=f.main_features(q.compact,codec.decode)
            parents[g]=(q,y,codec.digest(q.compact))
        require(len(parents)==432)
        # The parent bank must finish and its bytes are sealed before late refs are even loaded.
        anchors=[parents[g][2] for g in mh]
        export(out/'parent.jsonl',(dict(uid=str(u),parent_sha=g) for u,g in zip(uid,anchors,strict=True)))
        refs=arc['ref'];require(refs.shape==(N,768) and refs.dtype=='<c8')
        rh=[h(x) for x in refs]
        for g,x in zip(rh,refs,strict=True):
            if g in references:continue
            x.setflags(write=False)
            q,no=rep.prepare_refs([x])
            require(len(q)==1 and no is None)
            references[g]=q[0],f.ref_features(q[0])
        require(len(references)==108)
    del main,refs
    require(len(set(zip(mh,rh)))==N)
    with (out/'inputs.part').open('xb') as fp:
        np.savez(fp,uid=uid,main_x=np.stack([parents[g][1].x for g in mh]),main_w=np.stack([parents[g][1].w for g in mh]),
                          ref_x=np.stack([references[g][1].x for g in rh]),ref_w=np.stack([references[g][1].w for g in rh]))
    (out/'inputs.part').rename(out/'inputs.npz')
    print('INPUTS',N,d.fsha(out/'inputs.npz'),flush=True)
    tally=Counter()
    rows={k:[] for k in ('raw','compact','pre')}
    for u,g,j in zip(uid,mh,rh,strict=True):
        q,y,a=parents[g];ref,v=references[j]
        # Allow one independent question only. No function sees other observations of this root.
        zs=(s.match(q.raw_events,[ref])[0],s.match(q.compact_events,[ref])[0],pre.decide(y,[v],tally=tally,np=np,soft=s)[0][0])
        require(codec.digest(q.compact)==a,'mutable compact parent')
        for k,z in zip(rows,zs,strict=True):rows[k].append(dict(uid=str(u),**rec(z)))
    for key,value in rows.items():export(out/(key+'.primary.jsonl'),value)
    d.emit(out/'representation_counts.json',dict(total=N,main_captures=len(parents),ref_captures=len(references),
                                                preprojection_metadata=tally,algorithm='frozen v39 raw/compact/83D',numpy=np.__version__))
    print('ALL PREDICTIONS SEALED',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--raw',required=True,type=Path);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--lock',required=True,type=Path);op=p.parse_args()
    build(op.lock,op.raw,op.out)

