"""Pure CPU, prospective V43 weak-clock two-mechanism qualification only."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import secrets
import signal
import sys
import time

import low_clock43 as a

HERE=Path(__file__).resolve().parent
DIR=HERE/'slot-intake'
DOC='V43-SLOT-INTAKE-PREREG.md'
SEEDS='.SLOT-INTAKE-SEEDS.private.json'
LOCK='V43-SLOT-INTAKE-LOCK.json'
TAPE='INTAKE-COVERAGE.jsonl'
RESULT='V43-SLOT-INTAKE-RESULT.json'
PREV={
    'V43-CANDIDATE-SLOT-COLD-LOCK.json':'bf06a57390ea12e5a76101c71835b7d0428a5e380463a76ec0d4f4b9dbe9114f',
    'V43-CANDIDATE-SLOT-PROTOCOL.md':'a3b336bd0af7f47f6b3e77bec14e96b8a7f5abaa20569b82d151dd4e8a9acfc3',
    'V43-LOW-CLOCK-FREEZE.json':'91f3dd111808a703e8b142f5a7c56bfa47579ed73a6dc97b050171cd696ca94c',
    'low_clock43.py':'0f6281b92c4b61fc5f1c0d860bf387b9d23a4a5bf1814946586075edc5a211c2',
    'slot_contract43.py':'5adba974b7cc43f95f4672772732ef85946dae7481cc0384002828265d363bad',
}
LEG={
    'v39_codes':Path('private-inputs/legacy-canonical-hashes.json'),
    'v42_train':Path('./fingerprints.json'),
    'v42_held':Path('./fingerprints.json'),
}
NS='EMF/V43/new-packet-intake/two-tag-causal-v1'
MECH={
    'boundary_dual_tags':{'pilot_pair_starts':[0,30],'deltas':[0.]},
    'fractional_interior_dual_tags':{'pilot_pair_starts':[1,28],'deltas':[.25,.55]},
}
N=8192; D=768; EPOCH=24; SIGMA=.45; N_MOTHERS=192; MIN_RAW=16; MAX_SECONDS=150
ROLES=('true0','true1','one_edit','wrong_mother')
PHASES=(.55,.65)

def require(b,msg): a.require(b,msg)

def lock_inputs():
    require(all(a.hf(HERE/k)==v for k,v in PREV.items()),'past locks/sources changed')
    return {k:a.hf(v) for k,v in LEG.items()}

def seed_hash(tag,salt):return a.sh(a.c([NS,tag,salt]).encode('ascii'))

def make_lock():
    os.umask(0o077)
    require(not DIR.exists(),'already attempted; no additional salts')
    legacy=lock_inputs()
    DIR.mkdir(mode=0o700)
    salts={tag:secrets.token_hex(32) for tag in MECH}
    require(len(set(salts.values()))==len(MECH),'repeated private salt')
    a.jd(DIR/SEEDS,salts)
    lock=dict(schema='V43-slot-intake-prelock-v1',source=a.hf(Path(__file__)),protocol=a.hf(HERE/DOC),
              upstream=PREV,pinned_blind_clock=a.sources(),legacy_digest_only=legacy,
              seed_commitments={tag:seed_hash(tag,salts[tag]) for tag in MECH},ns=NS,studies=MECH,
              phases=PHASES,sigma=SIGMA,independent_mothers_per_mechanism=N_MOTHERS,
              min_full_raw_qualified_roots=MIN_RAW,four_branches=ROLES,
              physical_shape=[N,D,2],bit_epochs=[EPOCH,D//EPOCH-4],max_seconds=MAX_SECONDS,cpu_threads=1,
              criteria='Any frozen compact event with max aggregated period posterior <=0.90 and two leading distinct periods 8&12; raw additionally both target references located and both independent wrong references strictly rejected.',
              no_retry='All roots, other pair/harmonic and raw failures retained, no replacements, no resizing; no model/training/GPU or comparative candidate representation run.')
    a.jd(DIR/LOCK,lock);print(a.hf(DIR/LOCK))

def admission(h):
    lp=DIR/LOCK
    require(h==a.hf(lp),'official prelock hash required')
    z=a.rd(lp);s=a.rd(DIR/SEEDS)
    require(z['source']==a.hf(Path(__file__)) and z['protocol']==a.hf(HERE/DOC),'locked source modified')
    require(z['upstream']==PREV and z['pinned_blind_clock']==a.sources() and z['legacy_digest_only']==lock_inputs(),'upstream verification failed')
    require(z['seed_commitments']=={m:seed_hash(m,s[m]) for m in MECH} and s.keys()==MECH.keys() and len(set(s.values()))==2,'private seed receipt mismatch')
    return s

def purpose(w,salt,tag,root,what):
    return w._rng(salt,NS,root,tag,what)

def data_epochs(tag):
    blocked={x+y for x in MECH[tag]['pilot_pair_starts'] for y in (0,1)}
    return tuple(x for x in range(D//EPOCH) if x not in blocked)

def canonical(w,u):
    # Absolute waveform rotations are identified as in V39/V42. Validate
    # differences against the prior canonical hashes in exactly their alphabet.
    return w._code((u<0).astype('i2')*2)

def recipes(np,w,tag,salt):
    perm=purpose(w,salt,tag,-1,'independent balanced nuisance panel schedule').permutation(N_MOTHERS//2)
    out=[]
    for m in range(N_MOTHERS):
        draw=lambda k:purpose(w,salt,tag,m,k)
        panel=int(perm[m//2])%(2*len(MECH[tag]['deltas']))
        phase_bit=panel%2
        delta=MECH[tag]['deltas'][panel//2]
        near_target=m%2
        wrong_donor=m^1
        wrong_target=1-near_target
        words=tuple(a.bits(draw(f'payload-{e}'),len(data_epochs(tag))) for e in (0,1))
        near=a.mutate(words[near_target],1,draw('one logical epoch foil'))
        gid=a.sh(a.c([NS,tag,seed_hash(tag,salt),m]).encode('ascii'))
        out.append(dict(m=m,root=gid,panel=panel,phase_bit=phase_bit,delta=delta,words=words,near=near,
                        near_target=near_target,wrong_donor=wrong_donor,wrong_target=wrong_target,
                        codes=[canonical(w,x) for x in words+(near,)]))
    return out

def clean(np,tag,z,word):
    q=np.empty(D,dtype='c16')
    for e,bit in zip(data_epochs(tag),word,strict=True):
        q[EPOCH*e:EPOCH*(e+1)]=bit
    for ep,frac in zip(MECH[tag]['pilot_pair_starts'],PHASES[::(1-2*z['phase_bit'])],strict=True):
        q[EPOCH*ep:EPOCH*(ep+2)]=a.pilot(np,frac)
    source=q.copy()
    d=z['delta']
    if d:
        q=(1-d)*source
        q[1:]+=d*source[:-1]
    q/=np.sqrt(np.mean(abs(q)**2))
    require(len(q)==D and abs(float(np.mean(abs(q)**2))-1)<1e-12,'clean RMS mismatch')
    return q

def record(np,w,tag,salt,z,donor):
    draw=lambda k:purpose(w,salt,tag,z['m'],k)
    pp=(int(draw('onset-early').integers(1408,3072)),int(draw('onset-late').integers(4736,6528)))
    phi=float(draw('carrier-main').uniform(-np.pi,np.pi))
    main=(SIGMA*w._cn(draw('noise-background'),N)).astype('<c8')
    clean_main=[]
    for e,at in enumerate(pp):
        p=clean(np,tag,z,z['words'][e])
        main[at:at+D]=(p*np.exp(1j*phi)+SIGMA*w._cn(draw(f'noise-main-{e}'),D)).astype('<c8')
        clean_main.append(p)
    require(donor['panel']==z['panel'] and donor['root']!=z['root'],'wrong donor not an independent matched-panel root')
    spec=(('true0',z['words'][0],0,z['codes'][0]),
          ('true1',z['words'][1],1,z['codes'][1]),
          ('one_edit',z['near'],z['near_target'],z['codes'][2]),
          ('wrong_mother',donor['words'][z['wrong_target']],z['wrong_target'],donor['codes'][z['wrong_target']]))
    ref=[]
    for k,(role,word,target,code) in enumerate(spec):
        angle=float(draw(f'carrier-independent-ref-{k}').uniform(-np.pi,np.pi))
        ref_clean=clean(np,tag,z,word)
        v0=ref_clean*np.exp(1j*angle)+SIGMA*w._cn(draw(f'noise-independent-ref-{k}'),D)
        v=(v0/np.sqrt(np.mean(abs(v0)**2))).astype('<c8')
        ref.append(dict(role=role,truth_is_present=role.startswith('true'),intended_event=target,
                        observed=v,phase=angle,capture_sha=a.sh(v.tobytes()),code=code,
                        clean_mag_sha=a.sh(np.round(np.abs(ref_clean),12).tobytes()),
                        clean_power_range=float(np.ptp(abs(ref_clean)**2))))
    return main,tuple(ref[i] for i in draw('isolated branch permutation').permutation(4)),pp,phi,clean_main

def chooser(np,x,phase,refs,tag,delta,amplitude=False):
    # Same independent full sliding power window, carrier rotation, global sign
    # equivalence and exact two-slot word match as the existing V43 comparator.
    # New element is only the preregistered known 28 payload-epoch mask.
    st=a.find_raw_windows(np,x)
    ids=np.array(data_epochs(tag),dtype='i8')
    def symbols(q,angle):
        q=q.astype('c16')
        if amplitude:
            # Exact predeclared transition-power threshold, fixed from
            # interpolation and nominal standard deviation; never fit.
            boundaries=ids[1:][np.diff(ids)==1]*EPOCH
            thresh=(1.+(1.-2.*delta)**2)/2+SIGMA**2
            power=abs(q)**2
            power=power/max(float(power.mean()),1e-12)*(1+SIGMA**2)
            return (power[boundaries]<thresh)
        core=(q*np.exp(-1j*angle)).real.reshape(-1,EPOCH)
        return (core[ids].sum(axis=1)>=0)
    parents=[symbols(x[j:j+D],phase) for j in st]
    out=[]
    for q,angle in refs:
        v=symbols(q,angle)
        may=[i for i,u in enumerate(parents) if np.array_equal(v,u) or (not amplitude and np.array_equal(v,~u))]
        k=((st[may[0]]+384)//128 if len(may)==1 else None)
        out.append(dict(decision='A' if len(may)==1 else 'R' if not may else 'U',
                        interval=None if k is None else [128*k,128*(k+1)]))
    return out,st

def clocks(p):
    kind=[]
    for q in p:
        if not q['qualified']:kind.append('not_weak');continue
        top2={z[0] for z in q['groups'][:2]}
        kind.append('direct_8_12' if top2=={8,12} else 'harmonic_8_4' if top2=={4,8} else 'other')
    return kind

def as_count(x):
    clock=x['clock_types']
    c=Counter(roots=1)
    ready=x['unique_code_precheck']
    d='direct_8_12' in clock
    weak=any(k!='not_weak' for k in clock)
    full=x['raw_fully_readable']
    c['duplicate_code_precheck_failed_roots']+=int(not ready)
    c['any_weak_period_root']+=int(weak)
    c['any_weak_period_with_raw_readable_root']+=int(weak and full)
    c['any_weak_period_raw_not_readable_root']+=int(weak and not full)
    c['direct_8_12_root']+=int(d)
    c['root_any_harmonic_8_4']+=int('harmonic_8_4' in clock)
    c['root_any_other_competitor']+=int('other' in clock)
    c['direct_8_12_raw_readable_root']+=int(d and full and ready)
    c['direct_8_12_raw_not_readable_root']+=int(d and not full)
    c['direct_8_12_invalid_precheck_root']+=int(d and not ready)
    c['raw_readable_root_all_192']+=int(full)
    c['raw_not_readable_root_all_192']+=int(not full)
    c['raw_window_both_within_8_samples']+=int(x.get('raw_window_both_within_8',False))
    c['same_period_illusion_only_root']+=int(not weak and x.get('single_hyp_top_le__90',False))
    c['max_group_le_090_but_not_8_12']+=int(weak and not d)
    c['raw_waveform_both_true_located']+=int(x.get('raw_both_true_located',False))
    c['amp_only_full_mother']+=int(x.get('amp_full',False))
    c['amp_only_both_true_located']+=int(x.get('amp_both_true_located',False))
    c['amp_only_false_admit_branches']+=len(x.get('amp_false_admissions',()))
    c['clean_power_profile_separates_all_four']+=int(x.get('clean_power_profile_separates_all_four',False))
    for k in clock:c['slot_'+k]+=1
    for role,r in x.get('raw',{}).items():
        c['raw_'+role+'_correct']+=r['correct']
        c['raw_'+role+'_false']+=r['false']
        c['raw_'+role+'_unresolved']+=r['abstain']
    return c

def aggregate(tape):
    z={m:Counter() for m in MECH}
    panels={m:defaultdict(Counter) for m in MECH}
    ids=defaultdict(set)
    mins={m:None for m in MECH}
    for line in tape.read_text().splitlines():
        q=json.loads(line);m=q['mechanism']
        require(q['ordinal'] not in ids[m],'repeated archived mother')
        ids[m].add(q['ordinal'])
        c=as_count(q);z[m].update(c);panels[m][q['panel']].update(c)
        for x in q['main_clock']:
            mn=mins[m];v=x['top_period_mass']
            mins[m]=v if mn is None else min(mn,v)
    require(all(ids[m]==set(range(N_MOTHERS)) for m in MECH),'partial official denominator')
    status={m:bool(z[m]['direct_8_12_raw_readable_root']>=MIN_RAW) for m in MECH}
    return dict(by_mechanism=z,by_panel=panels,minimum_grouped_top_mass=mins,meets_prospective_reader_entry=status,
                claims='qualifying synthetic generation only; neither trained host nor MIX/SLOT compared')

def run(h):
    s=admission(h)
    os.umask(0o077)
    require(not (DIR/TAPE).exists() and not (DIR/RESULT).exists(),'one official run only, keep failures')
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS'):os.environ[k]='1'
    os.environ['CUDA_VISIBLE_DEVICES']=''
    start=time.monotonic();signal.alarm(MAX_SECONDS)
    np,w,rep=a._imports()
    rows={m:recipes(np,w,m,s[m]) for m in MECH}
    old={'codes':set(),'wave':set(),'ref':set(),'root':set()}
    for f in LEG.values():
        z=a.rd(f)
        for k in old:
            v=z.get(k,[])
            require(all(type(t) is str and len(t)==64 for t in v),'not a digest-only ledger')
            old[k].update(v)
    code_owner=defaultdict(list)
    for m,z in rows.items():
        for r in z:
            for v in r['codes']:code_owner[v].append((m,r['m']))
    reject={u for v,owners in code_owner.items() if len(owners)>1 or v in old['codes'] for u in owners}
    require(not set(t['root'] for z in rows.values() for t in z)&old['root'],'seed namespace unexpectedly reused')
    old_raw=old['wave']|old['ref']
    seen=set();power_err=0.;clean_range=0.;all_parents_immutable=0;records=0;declared_root_ids=set()
    with (DIR/TAPE).open('x') as out:
      for m,tab in rows.items():
       for z in tab:
        i=z['m']; panel=str(z['panel'])
        require(z['root'] not in declared_root_ids,'duplicate planned root')
        declared_root_ids.add(z['root'])
        if (m,i) in reject or (m,z['wrong_donor']) in reject:
            out.write(a.c(dict(mechanism=m,ordinal=i,panel=panel,main_clock=[],clock_types=[],unique_code_precheck=False,raw_fully_readable=False,
                               fail='own or matched donor duplicate; no redraw'))+'\n')
            continue
        m0,refs,pp,angle,cl=record(np,w,m,s[m],z,tab[z['wrong_donor']])
        pre=a.sh(m0.tobytes());caps=[v['capture_sha'] for v in refs]
        require(len(set(caps+[pre]))==5 and all(g not in seen and g not in old_raw for g in caps+[pre]),
                'replayed historical/current actual I/Q; no redraw')
        seen.update(caps+[pre]);records+=5
        # Clock admission formed before the readers, and deliberately cannot
        # see role, packet generation truth, carrier calibration or references.
        p=rep.prepare_main(m0)
        require(len(p.compact)==14024,'exact frozen clock compact envelope')
        post=a.sh(p.compact)
        grouped=[a.posterior(x) for x in p.compact_events]
        kind=clocks(grouped)
        rv=[(v['observed'],v['phase']) for v in refs]
        raw,st=chooser(np,m0,angle,rv,m,z['delta'])
        amp,_=chooser(np,m0,0.,[(v['observed'],0.) for v in refs],m,z['delta'],amplitude=True)
        quality={v['role']:a.decide_quality(o,pp,v) for o,v in zip(raw,refs,strict=True)}
        amps={v['role']:a.decide_quality(o,pp,v) for o,v in zip(amp,refs,strict=True)}
        assert a.sh(m0.tobytes())==pre and a.sh(p.compact)==post
        all_parents_immutable+=1
        require(all(v['observed'].shape==(D,) and v['observed'].dtype==np.dtype('<c8') for v in refs),'shape leaked branch role')
        e0=max(abs(float(np.mean(np.abs(v['observed'].astype('c16'))**2))-1.) for v in refs)
        require(e0<1e-6,'branch power mismatch')
        power_err=max(e0,power_err);clean_range=max(clean_range,max(v['clean_power_range'] for v in refs))
        clean_codes=[a.sh(np.round(np.abs(q),12).tobytes()) for q in cl]
        clean_true=(len(set(clean_codes))==2 and all(clean_codes[v['intended_event']]==v['clean_mag_sha'] for v in refs if v['truth_is_present']))
        clean_wrong=all(v['clean_mag_sha'] not in clean_codes for v in refs if not v['truth_is_present'])
        row=dict(mechanism=m,ordinal=i,panel=panel,main_clock=grouped,clock_types=kind,unique_code_precheck=True,
                 raw_fully_readable=all(v['correct'] for v in quality.values()),raw=quality,
                 raw_both_true_located=all(quality[t]['correct'] for t in ROLES[:2]),
                 raw_window_both_within_8=all(abs(x-y)<=8 for x,y in zip(st,pp,strict=True)),
                 single_hyp_top_le__90=any(x['top_hyp_mass']<=.90 for x in grouped),
                 amp_full=all(v['correct'] for v in amps.values()),
                 amp_both_true_located=all(amps[t]['correct'] for t in ROLES[:2]),
                 amp_false_admissions=[k for k,v in amps.items() if v['false']],
                 clean_power_profile_separates_all_four=bool(clean_true and clean_wrong),
                 same_main_four_unique_captures=True)
        out.write(a.c(row)+'\n')
      out.flush();os.fsync(out.fileno())
    agg=aggregate(DIR/TAPE)
    actual=round(time.monotonic()-start,6);signal.alarm(0)
    a.jd(DIR/RESULT,dict(source_lock=h,tape_sha=a.hf(DIR/TAPE),aggregation=agg,independent_mothers=384,raw_digests_compared=records,
       versions={'python':sys.version.split()[0],'numpy':np.__version__},cpu_threads=1,actual_elapsed_s=actual,
       checks=dict(old_legacy_digest_only_counts={k:len(v) for k,v in old.items()},
         earlier_V43_disjoint_private_namespaces_and_code_lengths={'left_earlier':[30,64,77],'right_new':[28]},
         new_latent_code_count=len(code_owner),new_logical_code_reject_roots=len(reject),
         no_current_or_legacy_exact_wave_reuse=True,parent_invariant_roots=all_parents_immutable,
         max_ref_observed_power_deviation=power_err,max_clean_sample_power_range=clean_range,
         metadata_calibration_no_label_time_slot_payload=True,clean_rms_only_does_not_prevent_magnitude_leak=True),
       no_model_GPU_training_reweighting_or_candidate_comparison=True))
    print(a.c(dict(result_sha=a.hf(DIR/RESULT),elapsed=actual,**agg)),flush=True)

def verify(h):
    admission(h)
    z=a.rd(DIR/RESULT)
    require(z['source_lock']==h and z['tape_sha']==a.hf(DIR/TAPE),'broken result archive')
    require(a.c(aggregate(DIR/TAPE))==a.c(z['aggregation']),'recount mismatch')
    print(a.c(dict(status='PASS_VERIFIED_TAPE_RECOUNT',result_sha=a.hf(DIR/RESULT),
                   canonical_counts_sha=a.sh(a.c(z['aggregation']).encode('ascii')))))

def main():
    p=argparse.ArgumentParser();p.add_argument('stage',choices=('make_lock','run','verify'));p.add_argument('--lock-sha')
    q=p.parse_args()
    if q.stage=='make_lock':return make_lock()
    require(q.lock_sha is not None,'prelock SHA required')
    return {'run':run,'verify':verify}[q.stage](q.lock_sha)

if __name__=='__main__':main()
