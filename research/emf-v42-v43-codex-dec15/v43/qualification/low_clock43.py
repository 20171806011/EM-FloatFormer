"""New V43 clock-ambiguity mini-lab: independent simulated I/Q only, no model."""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
import hashlib
import json
import math
import os
from pathlib import Path
import signal
import sys
import time

HERE=Path(__file__).resolve().parent
V=Path('/tmp/emf-v42-gpu-prep/vendor/v39')
VLOCK='791af721bf00cffa1ca96c875e7421e7f66f11c15309c478d747c846e5f90d03'
FROZEN=('world/world39.py','clock/clock39.py','impl/codec39.py','impl/representation39.py','impl/soft39.py')
SEED='EMF/V43/phys-clock-low/20261215/new-only/frozen-grid/FIXTURE-1'
N,D,W=8192,768,128
P,Q=10,12
BP,BQ,LCM=8,12,24
# Layout independence is by specimen root. The factorial cells and every
# ordinal will be attempted once, with no score/coverage-based redraw.
CELLS=(tuple(('orthogonal_mix',j,s,8) for s in (32,45) for j in range(2,9))+
       tuple(('common_grid_dual_pilot',j,s,4) for s in (25,35,45,55) for j in range(11)))
GROUP_TOP=.90
SPEC='LOW-CLOCK-PROTOCOL.md'
ARMS=('R_CLOCKMIX','HARD_MAP','RAW_MATCHED')
MAX_S=180

def require(x,msg):
    if not x:raise ValueError(msg)
def sh(b):return hashlib.sha256(b).hexdigest()
def hf(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def rd(p):return json.loads(Path(p).read_text())
def c(x):return json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':'))
def jd(p,x):
    with Path(p).open('x') as f:
        json.dump(x,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())
def sources():
    require(hf(V/'LOCK.json')==VLOCK,'original V39 lock drift')
    z=rd(V/'LOCK.json')['files'];s={k:hf(V/k) for k in FROZEN}
    require(all(s[k]==z[k] for k in s),'frozen front-end changed')
    return s
def make_lock():
    d=dict(schema='V43-lowclock-CPU-1',source=hf(HERE/'low_clock43.py'),protocol=hf(HERE/SPEC),
           pinned_v39=sources(),seed_commit=sh(SEED.encode()),cells=CELLS,
           num_mothers=sum(q[3] for q in CELLS),clock_pairs={'orthogonal_mix':[P,Q],'common_grid_dual_pilot':[BP,BQ]},threshold=GROUP_TOP,
           admission='max grouped distinct-period posterior mass <=0.90 with at least two periods carrying positive mass; same-period code alternatives do not qualify',
           membership='actual generated packet payload, not a V39 hypothesis label',
           enrolled_before_readout=True,max_s=MAX_S,no_qwen_gpu_training_raw_export=True)
    jd(HERE/'LOW-CLOCK-LOCK.json',d);print(hf(HERE/'LOW-CLOCK-LOCK.json'))

def _imports():
    for k in ('world','clock','impl'):sys.path.insert(0,str(V/k))
    import numpy as np
    import world39 as w,representation39 as r
    return np,w,r
def rng(w,tag,m,purpose):
    return w._rng(SEED,'clock-low-v43',m,tag,purpose)
def bits(r,n):
    return 2*r.integers(0,2,size=n,dtype='i1')-1
def mutate(word,k,r):
    a=word.copy();i=r.choice(len(a),size=k,replace=False);a[i]*=-1
    require(k==int((a!=word).sum()),'wrong fixed edit distance')
    return a
def canon_word(u):return bytes(((u>0)^(u[0]>0)).astype('u1'))
def sig_word(u):return sh(canon_word(u))
def repeat(np,u,k,length=D):return np.repeat(u,k)[:length]
def pilot(np,phase):
    block=np.ones(LCM,dtype='c16')
    block[BP:BQ]=np.exp(1j*np.pi*phase)
    block[BQ:]=-1.
    return np.concatenate((block,-block))

def generate(np,w,mechanism,j,s,m):
    key=f'{mechanism}/setting_{j:02d}/sigma_{s:02d}'
    draw=lambda k:rng(w,key,m,k)
    frac=j/10.;sd=s/100.
    words={}
    clocks=(P,Q) if mechanism=='orthogonal_mix' else (LCM,)
    for e in (0,1):
        for lane,p in enumerate(clocks):
            nn=(D+(p-1))//p if mechanism=='orthogonal_mix' else (D-2*LCM+(LCM-1))//LCM
            words[e,lane]=bits(draw(f'payload-{e}-{lane}'),nn)
    codes=[sig_word(u) for u in words.values()];require(len(set(codes))==len(codes),'duplicate code; no redraw')
    pos=(int(draw('onset-early').integers(1408,3072)),
         int(draw('onset-late').integers(4736,6528)))
    phase=float(draw('recording-carrier').uniform(-np.pi,np.pi))
    main=(sd*w._cn(draw('background'),N)).astype('<c8')
    amp=(math.sqrt(frac),math.sqrt(1.-frac))
    clean_mags=[]
    for e in (0,1):
        if mechanism=='orthogonal_mix':
            a=repeat(np,words[e,0],P)
            b=repeat(np,words[e,1],Q)
            s0=amp[0]*a+1j*amp[1]*b
        else:s0=np.r_[pilot(np,frac),repeat(np,words[e,0],LCM,D-2*LCM)]
        require(len(s0)==D,'unsupported new synthetic waveform')
        clean_mags.append(float(np.max(np.abs(np.abs(s0)**2-1.))))
        main[pos[e]:pos[e]+D]=(s0*np.exp(1j*phase)+sd*w._cn(draw(f'main-noise-{e}'),D)).astype('<c8')
    ref=[]
    for e in (0,1):
        for l,p in enumerate(clocks):
            base=words[e,l]
            # Orthogonal streams: two actual P- or Q-clock data symbols.
            # Shared grid: one clock-ambiguous logical payload group.
            k=2 if mechanism=='orthogonal_mix' else 1
            near=mutate(base,k,draw(f'foil-code-{e}-{l}'))
            require(sig_word(near) not in codes,'foil is another true event')
            codes.append(sig_word(near))
            for variant,word in enumerate((base,near)):
                rphase=float(draw(f'late-carrier-{e}-{l}-{variant}').uniform(-np.pi,np.pi))
                z=(repeat(np,word,p) if mechanism=='orthogonal_mix' else
                   np.r_[pilot(np,frac),repeat(np,word,LCM,D-2*LCM)])
                clean_mags.append(float(np.max(np.abs(np.abs(z)**2-1.))))
                a=(z*np.exp(1j*rphase)+sd*w._cn(draw(f'late-noise-{e}-{l}-{variant}'),D))
                a=(a/np.sqrt(np.mean(abs(a)**2))).astype('<c8')
                ref.append(dict(observed=a,actual_phase=rphase,observed_clock=p,lane=l,
                                intended_event=e,truth_is_present=variant==0,
                                heat=f'one-{k}' if variant else 'true',
                                capture_sha=sh(a.tobytes())))
    ix=draw('blind-query-order').permutation(len(ref)).tolist()
    refs=[ref[i] for i in ix]
    require(len({r['capture_sha'] for r in refs})==len(refs),'duplicate late acquisition')
    require(max(clean_mags)<5e-14,'clean power/energy would reveal payload')
    obs_rms=max(abs(float(np.mean(np.abs(q['observed'].astype('c16'))**2))-1.) for q in refs)
    require(obs_rms<1e-6,'measured RMS match failed')
    return dict(mechanism=mechanism,key=key,ord=m,positions=pos,main_phase=phase,main=main,refs=refs,
                machine_cell=[j,s],max_ref_RMS_power_deviation=obs_rms,max_clean_magnitude_deviation=max(clean_mags),codes=codes)

def find_raw_windows(np,x):
    # Independent full sliding energy; unlike V39 no 128-block lattice
    # and no supplied true onset or region. Calibration below gives clock
    # and carrier axes, never packet code, selected target, label or location.
    e=np.r_[0.,np.cumsum(abs(x.astype('c16'))**2)]
    z=e[D:]-e[:-D];i=int(np.argmax(z))
    q=z.copy();q[max(0,i-D+1):min(len(q),i+D)]=-np.inf
    return sorted((i,int(np.argmax(q))))
def clock_word(np,z,p,beg,imag=False):
    a=z[beg:].imag if imag else z[beg:].real
    start=np.arange(0,len(a),p);end=np.minimum(start+p,len(a))
    x=np.r_[0.,np.cumsum(a)]
    return np.where(x[end]-x[start]>=0,1,-1).astype('i1')
def raw_calibrated(np,main,phase,descriptors,mechanism):
    # descriptors: observed late sample, calibrated late phase, its
    # configured component/clock only. Not role, answer, ID, slot or seed.
    w0=find_raw_windows(np,main)
    zz=[main[t:t+D].astype('c16')*np.exp(-1j*phase) for t in w0]
    out=[]
    beg=(0 if mechanism=='orthogonal_mix' else 2*LCM)
    for ref,rphase,p,l in descriptors:
        qq=ref.astype('c16')*np.exp(-1j*rphase)
        v=clock_word(np,qq,p,beg)
        may=[]
        for i,z in enumerate(zz):
            u=clock_word(np,z,p,beg,l==1 and mechanism=='orthogonal_mix')
            if np.array_equal(v,u) or np.array_equal(v,-u):may.append(i)
        found=may[0] if len(may)==1 else None
        k=((w0[found]+384)//128 if found is not None else None)
        out.append(dict(decision='A' if len(may)==1 else 'R' if not may else 'U',
                        interval=None if k is None else [128*k,128*(k+1)]))
    return out,w0
def posterior(e):
    d=defaultdict(float);top=0.
    for h in e:
        w=math.exp(h.logw);top=max(top,w);d[h.period]+=w
    if not d:return dict(groups=[],top_period_mass=1.,top_hyp_mass=1.,qualified=False)
    out=sorted(d.items(),key=lambda p:(-p[1],p[0]))
    return dict(groups=[[int(a),b] for a,b in out],top_hyp_mass=top,top_period_mass=out[0][1],
                qualified=out[0][1]<=GROUP_TOP and len([v for _,v in out if v>0])>=2)
def ov(r,z):
    return 0 if r is None else max(0,min(r[1],z[1])-max(r[0],z[0]))
def decide_quality(q,p,role):
    true=role['truth_is_present']; at=p[role['intended_event']]; window=[at,at+D]
    return dict(role='true' if true else 'near_negative',n=1,
                correct=int((q['decision']=='A' and ov(q['interval'],window)>=96) if true else q['decision']=='R'),
                false=int(not true and q['decision']=='A'),abstain=int(q['decision']=='U'),
                admit=int(q['decision']=='A'),reject=int(q['decision']=='R'))
def run(h0,seconds):
    p=HERE/'LOW-CLOCK-LOCK.json'
    require(hf(p)==h0 and rd(p)['source']==hf(HERE/'low_clock43.py') and rd(p)['protocol']==hf(HERE/SPEC),'wrong prelock')
    require(rd(p)['pinned_v39']==sources() and rd(p)['seed_commit']==sh(SEED.encode()),'sources or seed changed')
    out=HERE/'run';out.mkdir(mode=0o700)
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    os.environ['CUDA_VISIBLE_DEVICES']=''
    require(0<seconds<=MAX_S,'one bounded CPU producer')
    signal.alarm(seconds);begin=time.monotonic()
    np,w,r=_imports()
    cells=defaultdict(Counter); grouped=defaultdict(Counter); ticks=defaultdict(Counter); enrolled=defaultdict(list); xcodes=set()
    power=0.;clean=0.;total=0;count=0
    # Only scalar audit tape is retained; no private pulse amplitudes or reference data.
    with (out/'coverage.jsonl').open('x') as ledger:
      for mechanism,j,s,n in CELLS:
       for m in range(n):
        a=generate(np,w,mechanism,j,s,m);total+=1
        require(not set(a['codes'])&xcodes,'payload collision; no re-draw');xcodes.update(a['codes'])
        power=max(power,a['max_ref_RMS_power_deviation']);clean=max(clean,a['max_clean_magnitude_deviation'])
        p0=r.prepare_main(a['main'])
        rec=[posterior(q) for q in p0.compact_events]
        eligible=[e for e,q in enumerate(rec) if q['qualified']]
        b0=cells[a['key']];b1=grouped[mechanism]
        for v in (b0,b1):
            v['mothers']+=1;v['root_clock_admitted']+=int(bool(eligible));v['admitted_slots']+=len(eligible)
            v['single_hyp_appears_ambiguous_any']+=int(any(v0['top_hyp_mass']<=GROUP_TOP for v0 in rec))
            v['distinct_clock_runnerup_group_mass_atleast_0.05_any']+=int(any(len(v0['groups'])>1 and v0['groups'][1][1]>=.05 for v0 in rec))
            v['position_window_ready']+=int(len(rec)==2)
        private=[(q['observed'],q['actual_phase'],q['observed_clock'],q['lane']) for q in a['refs']]
        raw,raw_starts=raw_calibrated(np,a['main'],a['main_phase'],private,mechanism)
        rr=[decide_quality(q,a['positions'],role) for q,role in zip(raw,a['refs'],strict=True)]
        for v in (b0,b1):
            v['any_raw_slot_readable']+=int(any(all(x['correct'] for x,ar in zip(rr,a['refs']) if ar['intended_event']==e) for e in (0,1)))
            v['raw_all_slots_readable']+=int(all(x['correct'] for x in rr))
            v['blind_raw_window_within8_both']+=int(all(abs(u-vv)<=8 for u,vv in zip(raw_starts,a['positions'])))
        if not eligible:
            ledger.write(c(dict(cell=a['key'],ordinal=m,grouped_clock=rec,admitted_slots=[],raw_quality=rr))+'\n')
            continue
        count+=1
        # Persist enrollment and only its independent raw qualifiers before
        # late estimation or any V39 membership/location outcome is computed.
        eligible=[int(i) for i in eligible]
        rawok={e:all(rr[j]['correct'] for j,v in enumerate(a['refs']) if v['intended_event']==e) for e in eligible}
        for v in (b0,b1):
            v['admitted_raw_readable_root']+=int(any(rawok.values()))
            v['admitted_raw_unreadable_root']+=int(not any(rawok.values()))
            v['admitted_readable_slots']+=sum(rawok.values())
            v['admitted_unreadable_slots']+=len(eligible)-sum(rawok.values())
        ledger.write(c(dict(cell=a['key'],ordinal=m,grouped_clock=rec,admitted_slots=eligible,
                            independent_raw_slot_readable=rawok,raw_quality=rr))+'\n')
        ledger.flush();os.fsync(ledger.fileno())
        late=r.prepare_refs([q['observed'] for q in a['refs']])
        a0=r.score_prepared(p0,late)
        for arm in ARMS+('RAW_NUISANCE_CALIBRATED',):
            outputs=raw if arm not in a0 else a0[arm]['refs']
            for q,case in zip(outputs,a['refs'],strict=True):
                e=case['intended_event']
                if e not in eligible:continue
                w0=decide_quality(q,a['positions'],case)
                tag=('raw_readable' if rawok[e] else 'raw_unreadable')
                kn=(mechanism,tag,arm,w0.pop('role'))
                ticks[kn].update(w0)
        enrolled[mechanism].append(dict(root_tag=a['key'],ordinal=m,slot_count=len(eligible),
                        lowest_grouped_top_mass=min(rec[e]['top_period_mass'] for e in eligible),
                        raw_readable=sum(rawok.values())))
      ledger.flush();os.fsync(ledger.fileno())
    signal.alarm(0)
    require(total==sum(z[3] for z in CELLS),'incomplete specified grid')
    report=dict(schema='V43-lowclock-result-1',source_lock=h0,coverage_sha=hf(out/'coverage.jsonl'),
        roots=total,admitted_roots=count,main_cells=cells,mechanisms=grouped,
        results={'/'.join(k):v for k,v in ticks.items()},enrolled=enrolled,
        geometry_checks=dict(parent_common_to_all_refs=True,max_clean_sample_power_deviation=clean,
          max_observed_ref_record_RMS_power_deviation=power,all_ref_lengths=768,
          true_false_per_slot_equal_counts=True,shuffled_reference_order=True,independent_CW_noise=True),
        limitations=['small prospectively fixed stress library, not benchmark performance or a physical capture',
                     'mechanism-level sample unit mother; several references are dependent',
                     'raw comparator is supplied calibrated carrier and clock/axes, not target time, code or role',
                     'mechanism A foil uses two fine symbols; B foil uses one shared logical group, distinct severities',
                     'no new run on selected seed, no posterior overriding for enrollment'],
        CPU_threads=1,actual_elapsed_s=time.monotonic()-begin,no_model_gpu_training_or_raw_export=True)
    jd(out/'RESULT.json',report)
    print(c(dict(roots=total,admitted_roots=count,mechanisms=grouped,CPU_seconds=report['actual_elapsed_s'])),flush=True)
def main():
    p=argparse.ArgumentParser();p.add_argument('mode',choices=('make_lock','run'));p.add_argument('--lock-sha');p.add_argument('--seconds',type=int,default=180)
    a=p.parse_args()
    if a.mode=='make_lock':return make_lock()
    require(a.lock_sha is not None,'prelock SHA required')
    return run(a.lock_sha,a.seconds)
if __name__=='__main__':main()

