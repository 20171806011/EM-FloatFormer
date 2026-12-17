"""Fixed-budget replay of the cached frequency shape; same RF snippets."""
import csv,json,sys,hashlib
from collections import Counter,defaultdict
from pathlib import Path
import numpy as np
from score import power
from parent_wav import wav

METHODS=('full','zero_shape','blocks16','sparse16','nibbles','shifted_nibbles')
MODELS=('zero_shape','blocks16','sparse16','nibbles','shifted_nibbles')
REF_SHA='7c8ff6a8243f550c6fc741fe6ea3818fb032b8d877c890481380161d29aec535'

def codecs(med):
    n=len(med)
    assert 16<n<256
    d=10*np.log10(med)
    common=float(np.median(d))
    d=d-common
    q=lambda z:np.rint(2*np.asarray(z)).clip(-128,127).astype(np.int8)
    groups=np.array_split(np.arange(n),16)
    qb=q([np.median(d[g]) for g in groups])
    block=np.empty(n)
    for g,v in zip(groups,qb): block[g]=float(v)/2
    assert qb.nbytes==16
    idx=np.argsort(-abs(d),kind='stable')[:8].astype(np.uint8)
    v=q(d[idx])
    sparse=np.zeros(n)
    sparse[idx]=v.astype(float)/2
    assert idx.nbytes+v.nbytes==16
    nib=np.rint(d/3+8).clip(0,15).astype(np.uint8)
    padded=np.pad(nib,(0,n%2))
    packed=padded[::2]|(padded[1::2]<<4)
    decode=np.column_stack([packed&15,packed>>4]).ravel()[:n]
    assert np.array_equal(decode,nib)
    nib=3*(decode.astype(float)-8)
    shapes=dict(full=d,zero_shape=np.zeros(n),blocks16=block,sparse16=sparse,nibbles=nib,shifted_nibbles=np.roll(nib,7))
    sizes=dict(full=med.nbytes,zero_shape=0,blocks16=qb.nbytes,sparse16=idx.nbytes+v.nbytes,
               nibbles=packed.nbytes,shifted_nibbles=packed.nbytes)
    return shapes,sizes,common

def dbscore(p,baseline):
    z=p/baseline
    return 10*np.log10(np.maximum(1e-12,np.partition(z,-4,axis=1)[:,-4:].mean(1)))

def contrast(z):
    k=z.reshape(3,9).max(1)
    return np.array([k[0],k[0]-(k[1]+k[2])/2])

def fixed_inputs(root):
    routes=json.loads((root/'routes-local.json').read_text())
    ref=root/'scores.csv'
    assert hashlib.sha256(ref.read_bytes()).hexdigest()==REF_SHA
    references={r['id']:r for r in csv.DictReader(ref.open())}
    kept=[r for r in routes if r['id'] in references]
    assert len(kept)==len(references)==101
    return kept,references

def execute(root):
    kept,refs=fixed_inputs(root)
    trace=json.loads((root/'trace.json').read_text())
    times=defaultdict(set)
    for r in kept:
        for s in {r['robust'],'BEHUMA'}: times[r['files'][s]].add(r['us'])
    outcomes={}
    bases={}
    max_scale=0.
    cert_ceiling_max=0.
    max_reference=0.
    for f in sorted(times):
        x,pps,rate,bc,sha=wav(root/'wav'/f)
        assert sha==trace[f]['sha256']
        start=pps[0,1]
        centers=np.arange(start+250000,start+29750001,125000)
        med=np.maximum(1,np.median(power(x,pps,rate,bc,centers),axis=0))
        shape,sizes,common=codecs(med)
        rec={c:float(max(abs(d-shape['full']))) for c,d in shape.items()}
        cert={c:int(np.ceil(2*v)) for c,v in rec.items()}
        assert max(cert.values())<=255
        cert_ceiling_max=max(cert_ceiling_max,max(cert.values()))
        bases[f]=dict(sizes=sizes,residual=rec,cert=cert)
        base={c:10**(d/10) for c,d in shape.items()}
        for t in sorted(times[f]):
            xx=t+np.array([0,-8,8])[:,None]*1_000_000+np.arange(-4,5)*125000
            assert xx.min()-250000>=centers[-1] and xx.max()+250000<=pps[-1,1]
            p=power(x,pps,rate,bc,xx.ravel())
            r={k:contrast(dbscore(p,b)) for k,b in base.items()}
            exact=contrast(dbscore(p,med))
            max_scale=max(max_scale,abs(exact[1]-r['full'][1]))
            r['full'][0]=exact[0]
            outcomes[f,t]=r
    records=[]
    for r in kept:
        t=r['us']; f,g=[r['files'][s] for s in (r['robust'],'BEHUMA')]
        left=outcomes[f,t]
        right=outcomes[g,t]
        ref=refs[r['id']]
        for side,x in [('robust',left),('fixed',right)]:
            for i,q in enumerate(('target','contrast')):
                max_reference=max(max_reference,abs(float(ref[side+'_'+q])-x['full'][i]))
        row=dict(id=r['id'],station=r['robust'],both_certified=ref['fixed_eligible']=='True')
        for k in METHODS:
            row[k]=float(left[k][1]-right[k][1])
        for k in MODELS:
            row[k+'_ceiling']=2*(bases[f]['residual'][k]+bases[g]['residual'][k])
            row[k+'_u8_cert_bound']=bases[f]['cert'][k]+bases[g]['cert'][k]
            assert abs(row[k]-row['full'])<=row[k+'_ceiling']+1e-8
            assert row[k+'_ceiling']<=row[k+'_u8_cert_bound']+1e-10
        records.append(row)
    assert max_reference<=5.1e-7 and max_scale<=1e-10
    return records,bases,max_reference,max_scale,cert_ceiling_max

def statistics(rows):
    z=np.array([r['full'] for r in rows])
    return {k:dict(n=len(rows),mean_abs_error_db=round(float(np.mean(abs(a-z))),6),
                  median_abs_error_db=round(float(np.median(abs(a-z))),6),
                  paired_median_db=round(float(np.median(a)),6),
                  ranking_agreement=int(np.sum(np.sign(a)==np.sign(z))),
                  full_positive=int(sum(z>0)),compressed_positive=int(sum(a>0)),
                  rank_certificate=int(sum(abs(r[k])>r[k+'_ceiling'] for r in rows)),
                  rank_certificate_with_one_byte_per_file=int(sum(abs(r[k])>r[k+'_u8_cert_bound'] for r in rows)))
            for k in MODELS if len(a:=np.array([r[k] for r in rows]))>0}

if __name__=='__main__':
    rows,bases,e,h,maxcert=execute(Path(sys.argv[1]))
    with Path('replay.csv').open('w',newline='') as f:
        d=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        d.writeheader()
        for r in rows:d.writerow({k:round(v,7) if isinstance(v,float) else v for k,v in r.items()})
    different=[r for r in rows if r['station']!='BEHUMA']
    out=dict(max_source_discrepancy=e,max_scale_contrast_discrepancy=h,wav_files=len(bases),maximum_residual_byte=maxcert,
             codec_bytes={k:sorted(set(b['sizes'][k] for b in bases.values())) for k in METHODS},
             all=statistics(rows),changed=statistics(different),
             changed_both_certified=statistics([r for r in different if r['both_certified']]),
             changed_by_station={s:statistics([r for r in different if r['station']==s])
                                 for s in sorted(set(r['station'] for r in different))})
    print(json.dumps(out,indent=2))
