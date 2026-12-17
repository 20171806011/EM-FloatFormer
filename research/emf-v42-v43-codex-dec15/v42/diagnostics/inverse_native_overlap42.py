"""Join the proven single-active slice to frozen native tapes without weights."""
import argparse
from collections import Counter,defaultdict
import hashlib
import json
import os
from pathlib import Path

def h(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def rd(p):return json.loads(Path(p).read_text())
def rows(p):
    with Path(p).open() as f:
        for z in f:yield json.loads(z)
def eligible(z):
    return all((w!=0.).sum()==1 and (w==1.).sum()==1 for w in z.w)
def main():
    a=argparse.ArgumentParser()
    for q in ('scalar-dir','custodian-held','inverse-report'):a.add_argument('--'+q,type=Path,required=True)
    a=a.parse_args();p=a.scalar_dir;b=a.custodian_held
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='')
    import dataset42 as d,audit42_gpu as audit
    z=rd(a.inverse_report)
    assert z['checked']['FP32/layouts_scored']==z['checked']['direct_BF16_rounding/layouts_scored']==29
    assert not any(k.endswith('_saturation') and v for k,v in z['checked'].items())
    for mode in ('FP32','direct_BF16_rounding'):
        assert all(z['totals'][mode+'/'+f]['right']==z['totals'][mode+'/'+f]['n']==58 for f in d.FAMILIES)
    m=rd(b/'bank.json')
    assert m['files']['features.bin']==z['receipts']['feature_bank_sha']
    for q in ('features.bin','input.jsonl','truth.jsonl'):assert h(b/q)==m['files'][q]
    l=rd(p/'provider-return.json')['ledger']
    for q in ('intake.jsonl','before.jsonl','after.jsonl','AUDIT-CONTRACT.json'):assert h(p/q)==l[q]['sha256']
    assert rd(p/'AUDIT-CONTRACT.json')['audit_source']['dataset42.py']==h(Path(d.__file__))
    R={v['id']:v for v in rows(b/'input.jsonl') if v['domain']=='wave' and v['mother']<4}
    G={v['id']:v for v in rows(b/'truth.jsonl') if v['id'] in R}
    assert len(R)==len(G)==36
    C=defaultdict(Counter);rep0=Counter(); den=set()
    for i,x,y in zip(rows(p/'intake.jsonl'),rows(p/'before.jsonl'),rows(p/'after.jsonl'),strict=True):
        k=i['id']; assert k==x['id']==y['id']
        if k not in R:continue
        r=R[k];q=G[k]; cell=r['condition']
        valid={l for l in range(4) if eligible(d.feature_read(b/'features.bin',r['main'][str(l)]['features']))}
        if not valid:continue
        den.add(k);rep0['physical_layouts']+=len(valid)
        ref={j for j in range(10) if eligible(d.feature_read(b/'features.bin',r['refs'][str(j)]))}
        for l0 in valid:
         for j in ref:
          rep0['logical_queries']+=1
          root0=q['layouts'][l0]['at'][j%2]
          for w in (0,1):
            id=f'L:{d.LAYOUTS[l0]}/W:{w}/A2:{j}'; row=i['trials'][id]
            assert row['main_sha']==r['main'][str(l0)]['parent']['sha'] and row['ref_sha']==q['refs'][j]['capture_sha']
            for mode,pred in [('before',x),('after',y)]:
                pp=pred['trials'][id]; assert pp['input_sha']==row['input_sha']
                u=audit.native(pp['raw'],'A2')
                z0=C[mode,cell,d.FAMILIES[j//2]];z0['n']+=1
                z0['valid']+=int(u is not None)
                admit=u is not None and u[1] is not None
                z0['admit']+=int(admit)
                ok=((admit and audit.overlap(audit.window(u[1]),[root0,root0+768])>=96)
                     if j<2 else u==('location',None))
                z0['correct']+=int(ok)
    assert len(den)==8 and rep0['physical_layouts']==29 and rep0['logical_queries']==290
    print(json.dumps(dict(meaning='same inverse-decodable single-active subset, native replies only from frozen tapes; two stems are paired, not independent',
       seal_hashes={q:l[q]['sha256'] for q in ('intake.jsonl','before.jsonl','after.jsonl')},
       independent_mothers=len(den),**rep0,cells={'/'.join(k):v for k,v in C.items()}),sort_keys=True,indent=2))
if __name__=='__main__':main()

