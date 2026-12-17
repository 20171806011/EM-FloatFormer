#!/usr/bin/env python3
"""Prospective three-phase x two-physical-CFO C5 input panel; staged blind CPU run."""
from __future__ import annotations
import argparse, ast, hashlib, itertools, json, math, runpy, sys
from pathlib import Path

import numpy as np

UPSTREAM = "eff5d5f08f3f39185478efd8acab157f76599fcd"
CRITERIA = "0433fdd18fc3e64a9cc122f88d7ea85c924811cb"
BLOB_TEMPLATES = "32823524b37cd2310bf510755850c8842b791363"
RECORDS = 16
PAGE_SIZE = 8192
TOL = math.pi/6
KINDS = ("donor_angle", "recipient_only", "best_pi_toggle", "cfo_tag_toggle")
ROOT = Path(__file__).resolve().parent

def dump(path, payload):
    with path.open("x", encoding="utf8") as f:
        f.write(json.dumps(payload, sort_keys=True, indent=2, allow_nan=False)+"\n")

def load_criteria(path):
    assert sha(path)=='ead4e9ebb9303e32d6a1ca03d3535070ed6382a56e1816ecbbfa1fc42d2770b1'
    return runpy.run_path(str(path))['score_panel']

def get(path):
    return json.loads(path.read_text())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def wrapped(x):
    return float(math.remainder(float(x), 2*math.pi))

def templates(source):
    b=(source/"phase2_eval.py").read_bytes()
    assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==BLOB_TEMPLATES
    tree=ast.parse(b)
    f=next(z for z in tree.body if isinstance(z,ast.FunctionDef) and z.name=='_build_phase2_c5_templates')
    module=ast.Module([f],type_ignores=[])
    env={}
    exec(compile(module,"pinned C5 templates","exec"),env)
    return [tuple(t) for split in ('phase2_promotion','phase2_heldout_tpl') for t in env[f.name](split)]

def rf_page(ivs,amp,f,origin,dphi,reverse):
    t=np.arange(PAGE_SIZE)
    carr=amp*np.exp(1j*(2*np.pi*f*t+origin))
    p=np.zeros(PAGE_SIZE,dtype=np.complex128)
    for j,(a,b) in enumerate(ivs):
        if reverse:
            rise=min(128,(b-a)//4)
            u=np.ones(b-a,dtype=np.float64)
            u[:rise]=0.5-0.5*np.cos(np.pi*(np.arange(rise)+0.5)/float(rise))
            u[-rise:]=u[:rise][::-1]
        else:
            # Native _hann_pulse on its interval (the endpoint sample has zero envelope).
            u=0.5-0.5*np.cos(2*np.pi*np.arange(b-a,dtype=np.float64)/(b-a))
        p[a:b]=u*carr[a:b]*np.exp(1j*dphi*j)
    return p.astype(np.complex64)

def prepare(a):
    """Custodian only: run once before releasing input. Separate dirs, independent shuffle."""
    a.out.mkdir(parents=True,exist_ok=False)
    pub=a.out/'reader'; sec=a.out/'custodian'
    pub.mkdir();sec.mkdir()
    if len(a.seed)<12: raise ValueError("Use an independent secret seed for a genuinely blind run")
    digest=hashlib.sha256(a.seed.encode()).digest()
    rx,rperm = [np.random.default_rng(s) for s in np.random.SeedSequence(int.from_bytes(digest,'big')).spawn(2)]
    objects=[];truths=[];parents={}
    for p,tpl in enumerate(templates(a.source_dir)):
        reverse=p>=RECORDS//2
        ivs=((tpl[0],tpl[1]),(tpl[2],tpl[3]))
        assert ((ivs[0][0]>ivs[1][0])==reverse)
        base=float(rx.uniform(-np.pi,np.pi))
        fmag=float(rx.uniform(0.2401,0.3499))
        lphi,hphi=map(float,rx.uniform(-np.pi,np.pi,2))
        lamp,hamp=map(float,rx.uniform(0.25,1.3,2))
        metadata=(float(rx.choice([290000.,1150000.,3700000.])),float(rx.choice([452700000.,934500000.,2471600000.])))
        l=rf_page(ivs,lamp,+fmag,lphi,base,reverse)
        parent_id=f"p{p:03d}"
        yp={name:wrapped(base+(0.,math.pi,math.pi/2)[i]) for i,name in enumerate(('p0','p1','p2'))}
        parents[parent_id]={'angles_rad':yp,'reverse_query_order':reverse}
        # Cross all phase and carrier-sign levels. Donor amplitude and absolute phase
        # are independently drawn once per panel, then fixed throughout the six cells.
        for q,n in itertools.product(yp,('neg','pos')):
            f=fmag*(1 if n=='pos' else -1)
            d=rf_page(ivs,hamp,f,hphi,yp[q],reverse)
            key=rperm.bytes(16).hex()
            objects.append((key,l,d,ivs,metadata))
            truths.append(dict(id=key,panel=parent_id,phase=q,cfo=n,recipient=yp['p0'],target=yp[q],frequency_cycles_per_sample=f))
    order=rperm.permutation(len(objects))
    rows=[objects[i] for i in order]
    ids,l,d,ivs,meta=zip(*rows)
    assert len(set(ids))==RECORDS*6
    data=pub/'inputs.npz'
    with data.open('xb') as handle:
        np.savez(handle, ids=np.asarray(ids,dtype='U32'), recipient=np.stack(l), donor=np.stack(d),
                 intervals=np.asarray(ivs,dtype=np.int64), metadata_fs_fc=np.asarray(meta,dtype=np.float64))
    # Truth sorted by opaque ID, unlike row-order array; no truth, roles or seed in public input.
    truth=sec/'truth.json'
    dump(truth,dict(schema='c5-truth-v1',criteria=CRITERIA,input_sha256=sha(data),truth_blind_nonce=rperm.bytes(32).hex(),
                    tolerance_rad=TOL,panel_parents=parents,trials=sorted(truths,key=lambda x:x['id'])))
    dump(a.out/'commitment.json',dict(schema='c5-commitment-v1',criteria=CRITERIA,native=UPSTREAM,rows=len(ids),input_sha256=sha(data),truth_sha256=sha(truth)))
    print(json.dumps(get(a.out/'commitment.json'),sort_keys=True))

def read_inputs(path):
    with np.load(path,allow_pickle=False) as data:
        assert set(data.files)=={'ids','recipient','donor','intervals','metadata_fs_fc'}
        ids,l,d,ivs,meta=(data[k] for k in ('ids','recipient','donor','intervals','metadata_fs_fc'))
    n=len(ids)
    assert len(set(ids))==n and l.dtype==d.dtype==np.complex64 and l.shape==d.shape==(n,PAGE_SIZE)
    assert ivs.shape==(n,2,2) and meta.shape==(n,2)
    return ids,l,d,ivs,meta

def dsp(x,ivs):
    x=x.astype(np.complex128)
    seg=[x[a:b] for a,b in ivs]
    w=float(np.angle(sum(np.vdot(s[:-1],s[1:]) for s in seg)))
    c=[np.sum(s*np.exp(-1j*w*np.arange(a,b))) for s,(a,b) in zip(seg,ivs)]
    return float(np.angle(c[1]*np.conj(c[0]))), w/(2*np.pi)

def predict(a):
    # Public reader process. It accepts no seed, truth, phase indices, or nuisance tags.
    ids,l,d,ivs,_=read_inputs(a.input)
    scores={}
    for ident,x,z,p in zip(ids,l,d,ivs):
        alpha,_=dsp(x,p)
        beta,nu=dsp(z,p)
        options=(alpha,wrapped(alpha+math.pi))
        scores[str(ident)] = dict(
            donor_angle=beta, recipient_only=alpha,
            best_pi_toggle=min(options,key=lambda u:abs(wrapped(u-beta))),
            cfo_tag_toggle=options[int(nu<0)],dsp_donor_cfo=nu)
    dump(a.pred,dict(schema='c5-blind-dsp-v1',input_sha256=sha(a.input),ordered_fields=KINDS,predictions=scores))

def score(a):
    commit=get(a.commitment); truth=get(a.truth); reader=get(a.pred)
    assert truth['criteria']==commit['criteria']==CRITERIA and sha(a.truth)==commit['truth_sha256']
    assert sha(a.input)==reader['input_sha256']==truth['input_sha256']==commit['input_sha256']
    panels = truth['panel_parents']
    ids,x,z,ivs,meta=read_inputs(a.input)
    records=truth['trials']; pred=reader['predictions']
    assert len(records)==commit['rows'] and len(pred)==len(records)==len(ids)
    assert set(ids)==set(pred)=={x['id'] for x in records}
    f=load_criteria(a.criteria_file)
    cells={p:{} for p in panels}
    idx={s:i for i,s in enumerate(ids)}
    for row in records:
        pid,q,n=row['panel'],row['phase'],row['cfo']
        assert (q,n) not in cells[pid]
        cells[pid][q,n]=row
    result={method:{'rectangle_hits':0,'third_hits':0,'complete_rectangle':0,'complete_panel':0,
                    'third_reversed_order_hits':0,'max_angle_error_rad':0.} for method in KINDS}
    cfo_gap=[];cfo_error=[];changed_donor_samples=[];recipient_identical=True
    for pid,grid in cells.items():
        p=panels[pid]; y=p['angles_rad']
        assert set(grid)==set(itertools.product(y,('pos','neg')))
        pos,neg=[idx[grid['p0',n]['id']] for n in ('pos','neg')]
        for k,r in grid.items():
            i=idx[r['id']]
            recipient_identical &= np.array_equal(x[pos].view(np.uint32),x[i].view(np.uint32)) and np.array_equal(ivs[pos],ivs[i]) and np.array_equal(meta[pos],meta[i])
            cfo_error.append(abs(pred[r['id']]['dsp_donor_cfo']-r['frequency_cycles_per_sample']))
        for q in y:
            pp,nn=(grid[q,n] for n in ('pos','neg'))
            ip,ineg=(idx[r['id']] for r in (pp,nn))
            cfo_gap.append(abs(pred[pp['id']]['dsp_donor_cfo']-pred[nn['id']]['dsp_donor_cfo']))
            changed_donor_samples.append(int(np.count_nonzero(z[ip]!=z[ineg])))
            assert pp['target']==nn['target']==y[q]
        for method in KINDS:
            angles={k:pred[row['id']][method] for k,row in grid.items()}
            ok=f(angles,y,tol=truth['tolerance_rad'])
            rect=sum(int(v) for (q,_),v in ok.items() if q!='p2')
            third=sum(int(v) for (q,_),v in ok.items() if q=='p2')
            r=result[method]
            r['rectangle_hits']+=rect;r['third_hits']+=third
            r['complete_rectangle']+=int(rect==4);r['complete_panel']+=int(rect+third==6)
            r['third_reversed_order_hits']+=third*int(p['reverse_query_order'])
            errs=[abs(wrapped(angles[k]-y[k[0]])) for k in grid]
            r['max_angle_error_rad']=max(r['max_angle_error_rad'],max(errs))
    assert recipient_identical
    assert [(r['rectangle_hits'],r['third_hits']) for r in result.values()]==[(64,32),(32,0),(64,0),(32,0)]
    for r in result.values():r['max_angle_error_rad']=round(r['max_angle_error_rad'],9)
    out=dict(artifact='blind synthetic controls; no trained C5 result',separate_input_and_truth_commitment=True,
             frozen_inputs=commit,reader_predictions_sha256=sha(a.pred),angle_tolerance_rad=TOL,
             independent_panels=len(cells),reversed_query_order_panels=sum(p['reverse_query_order'] for p in panels.values()),
             rectangle_cases=64,third_phase_cases=32,complete_cases=96,recipient_and_context_bitwise_fixed=bool(recipient_identical),
             min_same_truth_signed_cfo_gap_cycles_per_sample=round(min(cfo_gap),9),
             min_same_truth_periodic_cfo_distance_cycles_per_sample=round(min(min(g,1-g) for g in cfo_gap),9),
             max_carrier_estimation_error_cycles_per_sample=round(max(cfo_error),12),
             min_iq_samples_changed_by_matched_truth_cfo_toggle=min(changed_donor_samples),
             scores=result)
    dump(a.out,out)
    print(json.dumps(out,sort_keys=True))

def judge(a):
    """Score an arbitrary frozen reader JSON with target-free, opaque-ID predictions."""
    commit=get(a.commitment); truth=get(a.truth); data=get(a.pred)
    assert truth['criteria']==commit['criteria']==CRITERIA and sha(a.truth)==commit['truth_sha256']
    assert sha(a.input)==data['input_sha256']==truth['input_sha256']==commit['input_sha256']
    assert data['schema']=='c5-angle-predictions-v1'
    payload=data['predictions']
    assert set(payload)=={r['id'] for r in truth['trials']}
    f=load_criteria(a.criteria_file)
    grids={p:{} for p in truth['panel_parents']}
    for r in truth['trials']:
        raw=payload[r['id']]
        if raw is not None and (type(raw) not in (int,float) or not math.isfinite(raw)):
            raise ValueError("prediction must be a finite radian angle, or null for abstention/invalid")
        grids[r['panel']][r['phase'],r['cfo']]=raw
    stats={}
    for k,angles in grids.items():
        p=truth['panel_parents'][k]
        hits=f(angles,p['angles_rad'],tol=truth['tolerance_rad'])
        stats[k]=dict(rectangle_correct=sum(int(v) for (q,_),v in hits.items() if q!='p2'),
                      third_correct=sum(int(v) for (q,_),v in hits.items() if q=='p2'),
                      invalid_or_abstained=sum(a is None for a in angles.values()),
                      matched_truth_both_cfo_correct=sum(all(hits[q,n] for n in ('pos','neg')) for q in p['angles_rad']),
                      reverse_query_order=p['reverse_query_order'])
    n=len(stats)
    dump(a.out,dict(schema='c5-blind-candidate-score-v1',frozen_inputs=commit,predictions_sha256=sha(a.pred),
                    tolerance_rad=truth['tolerance_rad'],independent_panels=n,rectangle_cases=4*n,third_phase_cases=2*n,
                    complete_rectangle=sum(r['rectangle_correct']==4 for r in stats.values()),
                    complete_panel=sum(r['rectangle_correct']==4 and r['third_correct']==2 for r in stats.values()),
                    rectangle_hits=sum(r['rectangle_correct'] for r in stats.values()),
                    third_hits=sum(r['third_correct'] for r in stats.values()),
                    invalid_or_abstained=sum(r['invalid_or_abstained'] for r in stats.values()),records_by_panel=stats))

def parser():
    p=argparse.ArgumentParser(description=__doc__);c=p.add_subparsers(dest='cmd',required=True)
    def opts(command,fn,files,extra=None):
        a=c.add_parser(command);a.set_defaults(run=fn)
        for f in files:a.add_argument('--'+f,required=True,type=Path)
        if extra:a.add_argument('--'+extra,required=True)
    opts('prepare',prepare,['source-dir','out'],'seed')
    opts('predict',predict,['input','pred'])
    opts('score',score,['input','truth','pred','commitment','criteria-file','out'])
    opts('judge',judge,['input','truth','pred','commitment','criteria-file','out'])
    return p
if __name__=='__main__':
    a=parser().parse_args();a.run(a)
