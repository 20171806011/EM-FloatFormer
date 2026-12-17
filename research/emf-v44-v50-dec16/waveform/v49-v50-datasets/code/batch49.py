"""Future Stage-A materialization only. Never trains or projects model weights.
Not invoked during V49 preparation. One role, <=4 CPU workers, separate dirs.
"""
from __future__ import annotations
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[k]='1'
os.environ['CUDA_VISIBLE_DEVICES']=''
import argparse,concurrent.futures as f, multiprocessing,sys,time,json
from pathlib import Path
import factory49 as data
import audit49
cache=None
def start(source):
    global cache
    cache=data.files(source)
def job(args):
    role,cond,i,key,reader,custody=args
    name=f'{role}-{cond}-{i:02d}'
    data.one(key,role,cond,i,cache,reader/name,custody/name)
    return name
def release(args):
    data.req(args.role in ('train','dev'),'never materialize held in Stage A')
    passed=json.loads(args.release.read_text())
    key=json.loads(args.key.read_text())
    data.req(passed.get('basis')=='owner-authorized-stage-a' and passed.get('partition')==args.role
             and passed.get('namespace')==data.NS and key.get('namespace')==data.NS and
             key.get('partition')==args.role,'no approved role release')
    secret=key.get('key');data.seed_for(secret,args.role,data.C[0],0)
    data.req(data.obj([data.NS,args.role,secret])==passed.get('key_commitment'),'invalid role commitment')
    return secret
def run(args):
    os.umask(0o077)
    data.req(1<=args.workers<=4,'cpu budget')
    counts=audit49.verify_plan(args.plan)
    key=release(args);p=args.public_root.resolve();e=args.private_root.resolve()
    data.req(p!=e and not p.is_relative_to(e) and not e.is_relative_to(p),'reader & custodian paths overlap')
    if args.role=='dev':
        data.req(json.loads(args.release.read_text()).get('dev_independent_from_trainer') is True,
                 'dev requires separate custody and an aggregate-only reporting commitment')
    p.mkdir(mode=0o700,parents=False,exist_ok=False)
    e.mkdir(mode=0o700,parents=False,exist_ok=False)
    tasks=[(q['partition'],q['condition'],q['ordinal'],key,p,e) for q in audit49.dr(args.plan) if q['partition']==args.role]
    data.req(len(tasks)==counts[args.role])
    started=time.monotonic()
    n=0
    with f.ProcessPoolExecutor(max_workers=args.workers,mp_context=multiprocessing.get_context('spawn'),
                               initializer=start,initargs=(args.source.resolve(),)) as pool:
        for name in pool.map(job,tasks,chunksize=1):
            n+=1
            if n==len(tasks) or n%16==0:print(f'{args.role}: {n}/{len(tasks)} completed roots',flush=True)
    data.req(n==len(tasks))
    # This receipt happens only after all planned rows. It is not the final
    # novelty/provenance check; separate custodian must run audit49 over the
    # exact whole set, all prior eligible ledgers, and all earlier partitions.
    data.put(e/'batch-receipt.json',[dict(role=args.role,n=n,workers=args.workers,elapsed_s=time.monotonic()-started,unit='independent mother')])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for x in ('source','plan','release','key','public-root','private-root'):p.add_argument('--'+x,required=True,type=Path)
    p.add_argument('--role',choices=['train','dev'],required=True);p.add_argument('--workers',type=int,default=4)
    run(p.parse_args())

