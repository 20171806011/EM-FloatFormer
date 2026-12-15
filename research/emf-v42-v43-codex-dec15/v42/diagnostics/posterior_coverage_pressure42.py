"""V42 posterior coverage first, then same-bank artificial reweighting.

No native prediction or model/Qwen/connector/raw RF file is opened. The
coverage stage also never opens truth. The stress stage verifies coverage
SHA and re-selects the same roots before opening truth for scalar scoring.
"""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
import hashlib
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

LEVEL=(.5,.75,.9,.95,.99,.999)
ALPHA=(.10,.25,.50,.75)
N_PER_CELL=2
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def rd(p):return json.loads(Path(p).read_text())
def rows(p):
    with Path(p).open() as f:
        for s in f:yield json.loads(s)
def cj(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
def h(x):return hashlib.sha256(cj(x).encode()).hexdigest()
def qstat(np,a):
    b=np.asarray(a,dtype=np.float64)
    return dict(n=len(b),min=float(b.min()),p25=float(np.quantile(b,.25)),median=float(np.median(b)),p75=float(np.quantile(b,.75)),max=float(b.max()))
def counts(r,vals):
    a=list(vals);r['observations']+=len(a)
    for mx,num,s2 in a:
        r['has_two_positive']+=int(num>=2)
        r['runnerup_atleast_0.05']+=int(s2>=.05)
        r['runnerup_atleast_0.10']+=int(s2>=.10)
        for cut in LEVEL:r[f'max_le_{cut}']+=int(mx<=cut)
def post(z):
    for w in z.w:
        a=sorted(map(float,w),reverse=True)
        assert a[0]>0 and abs(sum(a)-1.)<2e-6
        yield a[0],sum(x>0 for x in a),a[1]

def scan(d,np,bank,raw):
    out=defaultdict(Counter);ranks=defaultdict(list);cl=defaultdict(Counter);am={}
    for r in raw.values():
        cell=r['condition'];path=bank/'features.bin';p=[]
        for l in range(4):
            z=d.feature_read(path,r['main'][str(l)]['features']);v=list(post(z))
            counts(out[cell,'main_slots'],v);p.extend(v)
            n=(d.V39/'world/world39.py').is_file();assert n
            # Source-fixed simulator nominal SPS is descriptive, not used in pmin or decision.
            expected={'clock6':6,'clock8':8,'clock10':10,'clock12':12}.get(cell,4)
            for z0,w in zip(z.x,z.w,strict=True):
                k=int(np.argmax(w));mask=z0[k,:,:80].reshape(12,16,5)[...,4]>0
                symbols=int(mask.sum());sps={(768+t-1)//t:t for t in range(4,13)}[symbols]
                cl[cell]['main_top_nominal']+=int(sps==expected);cl[cell]['main_slots']+=1
        for j in range(10):
            z=d.feature_read(path,r['refs'][str(j)]); v=list(post(z))
            counts(out[cell,'reference_capture'],v);p.extend(v)
            k=int(np.argmax(z.w[0]));mask=z.x[0,k,:,:80].reshape(12,16,5)[...,4]>0
            sps={(768+t-1)//t:t for t in range(4,13)}[int(mask.sum())]
            cl[cell]['ref_top_nominal']+=int(sps==expected);cl[cell]['ref_captures']+=1
        for a in r['additions'].values():
            z=d.feature_read(path,a);counts(out[cell,'append_capture_excluded_from_selection'],post(z))
        assert len(p)==18
        pmin=min(s[0] for s in p)
        key=r['id'];ranks[cell].append((pmin,r['mother'],key))
        am[key]=pmin
        rsum=out[cell,'mother_minimum_across_ordinary']
        rsum['independent_roots']+=1
        rsum['any_two_positive']+=int(any(q>=2 for _,q,_ in p))
        rsum['any_runnerup_atleast_0.05']+=int(any(z>=.05 for _,_,z in p))
        rsum['any_runnerup_atleast_0.10']+=int(any(z>=.10 for _,_,z in p))
        for cut in LEVEL:rsum[f'minmax_le_{cut}']+=int(pmin<=cut)
    chosen=[]
    for c in d.CONDITIONS:
        assert len(ranks[c])==32
        chosen.extend(sorted(ranks[c],key=lambda r:(r[0],r[1]))[:N_PER_CELL])
    res=dict(meaning='coverage only; no truth, score or native outputs read before exact selection',
       ordinary_selection='minimum across 8 observed main slots + 10 independent late references of max saved posterior, two lowest unique mothers per condition, tie by locked ordinal; exclude all 4 appended captures',
       thresholds=list(LEVEL),actual_independent_wave_roots=len(raw),selected_roots=len(chosen),
       selected_root_digest=h(chosen),selected_minmax=qstat(np,[z[0] for z in chosen]),
       selected_confidence_by_condition={k:[y[0] for y in sorted(v)[:N_PER_CELL]] for k,v in ranks.items()},
       all_root_minmax=qstat(np,list(am.values())),independent_root_minmax_by_condition={k:qstat(np,[y[0] for y in v]) for k,v in ranks.items()},
       coverage={'/'.join(k):dict(v) for k,v in out.items()},
       nominal_simulator_SPS_summary=cl,
       limitations=['physical layouts share an independent root and are not new roots',
                    'a posterior concentrated at one is not itself demonstrated external calibration',
                    'nominal SPS used only in a separate descriptive runner check; not used in selection or fixed matcher',
                    'high-confidence selected roots are not claimed to be a new low-confidence world'])
    return res,[k for _,_,k in chosen]

def edit_weights(z,alpha,np,ctr):
    w=np.array(z.w,dtype='<f4',copy=True)
    for e,v in enumerate(w):
        order=sorted(range(len(v)),key=lambda i:(-float(v[i]),i))
        i,j=order[:2]
        if v[j]<=0:
            ctr['one_support_unchanged']+=1;continue
        old=[float(v[i]),float(v[j])]
        if alpha is None:
            wi,wj=[x/sum(old) for x in old]
        else:wi,wj=1-alpha,alpha
        ctr['positive_runnerup_selected']+=1
        v[:]=0.;v[i]=wi;v[j]=wj
    return SimpleNamespace(x=z.x,w=w)

def stress(d,np,soft,b,raw,chosen,info,truth):
    from preprojection_v39_witness42 import decide,overlap
    interventions=[('original',None,None)]
    for arm in ('main_only','late_only','both'):
        interventions.append((arm+'/observed_TOP2_renormalized',arm,None))
        interventions.extend((arm+f'/artificial_runnerup_{a:.2f}',arm,a) for a in ALPHA)
    counts0=defaultdict(Counter);eff=defaultdict(Counter); flips=defaultdict(Counter)
    for k in chosen:
        r=raw[k];t=truth[k];cell=r['condition'];path=b/'features.bin'
        late=[d.feature_read(path,r['refs'][str(j)]) for j in range(10)]
        byarm={}
        for k0,side,a in interventions:
            zlate=late
            if side in ('late_only','both'):zlate=[edit_weights(q,a,np,eff[k0+'/late']) for q in late]
            byarm[k0]=zlate
        for layout in range(4):
            z=d.feature_read(path,r['main'][str(layout)]['features'])
            for arm,side,a in interventions:
                zm=z if side not in ('main_only','both') else edit_weights(z,a,np,eff[arm+'/main'])
                out,slots=decide(zm,byarm[arm],tally=Counter(),np=np,soft=soft)
                if arm=='original':base=out
                for j,q in enumerate(out):
                    role=d.FAMILIES[j//2]
                    bb=counts0[arm,cell,role]
                    istrue=j<2;at=t['layouts'][layout]['at'][j%2];d0=q['decision']
                    right=(d0=='A' and overlap(q['interval'],[at,at+768])>=96) if istrue else d0=='R'
                    for k0,n in [('n',1),('right',int(right)),('admit',int(d0=='A')),
                                 ('reject',int(d0=='R')),('abstain',int(d0=='U')),
                                 ('incompatible',int(slots[j]==0)),('decision_flip',int(d0!=base[j]['decision'])),
                                 ('interval_flip',int(q['interval']!=base[j]['interval']))]:
                        bb[k0]+=n
                    flips[arm,role][base[j]['decision']+'->'+d0]+=1
    totals=defaultdict(Counter)
    for (a,c,f),x in counts0.items():totals[a,f].update(x)
    assert all(totals[z,'true']['n']==144 for z,_,_ in interventions)
    return dict(meaning='controlled weights on already existing positive-posterior candidates; changes are NOT new RF captures or calibrated posterior estimates',
                coverage_selection_digest=info['selected_root_digest'],selected_roots=len(chosen),paired_layouts=len(chosen)*4,
                grid=list(ALPHA),unchanged_detector='V39 original +/-log3 and two candidate slots',
                eligibility='existing positive measured second hypothesis only; never resurrect zero-weight or absent candidates',
                interventions=[z for z,_,_ in interventions],totals={'/'.join(k):v for k,v in totals.items()},
                by_condition={'/'.join(k):v for k,v in counts0.items()},effects=eff,decision_transition_tally={'/'.join(k):v for k,v in flips.items()},
                limitations=['selection frozen from arrays/condition/ordinals before truth read',
                             'pmin-order study roots are existing paired data, no new independent world',
                             'positive labels from held truth only scored after decisions, never into winner or perturbation',
                             'only numerical V39 reader; no learned connector, Qwen or native pathways measured'])

def main():
    p=argparse.ArgumentParser();p.add_argument('stage',choices=('coverage','stress'))
    p.add_argument('--custodian-held',type=Path,required=True);p.add_argument('--coverage',type=Path);p.add_argument('--coverage-sha')
    opt=p.parse_args()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='')
    import dataset42 as d,numpy as np
    assert d.accepted()
    sys.path.insert(0,str(d.V39/'impl'));import soft39 as soft
    b=opt.custodian_held;bank=rd(b/'bank.json')
    assert all(sha(b/k)==bank['files'][k] for k in ('input.jsonl','features.bin'))
    assert bank['inputs_src']['dataset']==sha(Path(d.__file__))
    raw={x['id']:x for x in rows(b/'input.jsonl') if x['domain']=='wave'}
    assert len(raw)==288
    cov,chosen=scan(d,np,b,raw)
    cov['source_receipts']=dict(bank_features=bank['files']['features.bin'],dataset=sha(Path(d.__file__)),soft39=sha(Path(soft.__file__)))
    if opt.stage=='coverage':
        assert opt.coverage is None and opt.coverage_sha is None
        print(json.dumps(cov,sort_keys=True,indent=2,allow_nan=False));return
    assert opt.coverage and sha(opt.coverage)==opt.coverage_sha and rd(opt.coverage)==cov
    assert sha(b/'truth.jsonl')==bank['files']['truth.jsonl']
    tr={x['id']:x for x in rows(b/'truth.jsonl') if x['id'] in chosen}
    assert len(tr)==18
    z=stress(d,np,soft,b,raw,chosen,cov,tr);z['verified_coverage_sha']=opt.coverage_sha
    print(json.dumps(z,sort_keys=True,indent=2,allow_nan=False))
if __name__=='__main__':main()

