"""Independent-seed confirmation of locked V43 common-grid recipe only."""
from __future__ import annotations
import argparse
from collections import Counter,defaultdict
import json
import os
from pathlib import Path
import secrets
import time

import low_clock43 as a

ROOT=Path(__file__).resolve().parent
DIR=ROOT/'confirm'
OLD_SOURCE='0f6281b92c4b61fc5f1c0d860bf387b9d23a4a5bf1814946586075edc5a211c2'
OLD_LOCK='81f61a37d474203b9b2c008377d62a65a8d889deb4538e8a40a255eb79003323'
CELLS=tuple(('common_grid_dual_pilot',6,s,32) for s in (25,35,45))
SEED_F='.CONFIRM-SEED.private.json'
SPEC='LOW-CLOCK-CONFIRM-PROTOCOL.md'

def bind_seed():
    src=ROOT/'low_clock43.py'
    assert a.hf(src)==a.hf(DIR/'low_clock43.py')==OLD_SOURCE
    assert a.hf(ROOT/'LOW-CLOCK-LOCK.json')==OLD_LOCK
    seed=a.rd(DIR/SEED_F)['seed']
    assert seed!=a.SEED and len(seed)>64
    a.SEED=seed
    a.HERE=DIR;a.SPEC=SPEC;a.CELLS=CELLS

def make_lock():
    os.umask(0o077)
    DIR.mkdir(mode=0o700)
    assert a.hf(ROOT/'low_clock43.py')==OLD_SOURCE
    with (DIR/'low_clock43.py').open('xb') as f:f.write((ROOT/'low_clock43.py').read_bytes())
    with (DIR/SPEC).open('xb') as f:f.write((ROOT/SPEC).read_bytes())
    a.jd(DIR/SEED_F,dict(seed='EMF/V43/common-grid/independent-confirmation/'+secrets.token_hex(32)))
    bind_seed()
    a.make_lock()
    meta=dict(schema='V43-lowclock-independent-confirm-1',wrapper=a.hf(Path(__file__)),
      source=OLD_SOURCE,exploratory_lock=OLD_LOCK,internal_lock=a.hf(DIR/'LOW-CLOCK-LOCK.json'),
      fixed_recipe=dict(mechanism='common_grid_dual_pilot',pilot_fraction=.6,sigma=[.25,.35,.45],roots_per_sigma=32),
      success='at least one newly drawn root with two distinct aggregated periods, max<=0.90, top2 exactly 8/12 and independently calibrated raw correct on BOTH original physical event slots; coverage and counts exact, no minimum reliable rate implied',
      categories=['direct_8_12','harmonic_8_4','other_competing_periods'],
      invisible_to_enrollment=['V39 matcher outcome','clock truth labels','final result'])
    a.jd(DIR/'CONFIRM-LOCK.json',meta)
    print(a.hf(DIR/'CONFIRM-LOCK.json'))

def classified_readback():
    original=a.rd(DIR/'run/RESULT.json');cp=a.rd(DIR/'CONFIRM-LOCK.json')
    coverage=DIR/'run/coverage.jsonl'
    assert a.hf(coverage)==original['coverage_sha'] and original['roots']==96
    np,w,r=a._imports()
    summaries=defaultdict(Counter);tables=defaultdict(Counter);all_roots=0;details=[]
    for line in coverage.read_text().splitlines():
        old=json.loads(line);slot=old['admitted_slots'];c0=old['cell']
        mech,j,s=c0.split('/');j=int(j[8:]);s=int(s[6:])
        assert mech=='common_grid_dual_pilot' and j==6 and s in (25,35,45)
        tt=summaries[str(s)];tt['all_new_roots']+=1;all_roots+=1
        raw_two=all(x['correct'] for x in old['raw_quality'])
        tt['calibrated_raw_both_slots_entire_root']+=int(raw_two)
        tt['same_period_false_ambiguity_roots']+=int(not slot and any(g['top_hyp_mass']<=.9 for g in old['grouped_clock']))
        if not slot:continue
        tt['enrolled_roots']+=1;tt['enrolled_slots']+=len(slot)
        tt['enrolled_raw_readable_both_root']+=int(raw_two);tt['enrolled_raw_not_both_root']+=int(not raw_two)
        direct=False
        for e in slot:
            p0={x[0] for x in old['grouped_clock'][e]['groups'][:2]}
            kind=('direct_8_12' if p0=={8,12} else 'harmonic_8_4' if p0=={8,4} else 'other_competing_periods')
            tt[kind+'_slots']+=1;tt[kind+'_raw_both_slots']+=int(raw_two)
            direct=direct or (p0=={8,12} and raw_two)
        tt['direct_confirmed_new_roots']+=int(direct)
        # Replay only the originally selected data, with same deterministic
        # recipe and frozen seed. This fills the per-condition score table;
        # it neither generates a new root nor acts as a selection criterion.
        b=a.generate(np,w,mech,j,s,old['ordinal'])
        par=r.prepare_main(b['main'])
        assert [a.posterior(g) for g in par.compact_events]==old['grouped_clock']
        src=[(x['observed'],x['actual_phase'],x['observed_clock'],x['lane']) for x in b['refs']]
        raw,_=a.raw_calibrated(np,b['main'],b['main_phase'],src,mech)
        assert [a.decide_quality(x,b['positions'],v) for x,v in zip(raw,b['refs'],strict=True)]==old['raw_quality']
        labels=r.score_prepared(par,r.prepare_refs([q['observed'] for q in b['refs']]))
        for arm in a.ARMS+('RAW_NUISANCE_CALIBRATED',):
            zz=labels[arm]['refs'] if arm in labels else raw
            for o,q in zip(zz,b['refs'],strict=True):
                e=q['intended_event']
                if e not in slot:continue
                pg={x[0] for x in old['grouped_clock'][e]['groups'][:2]}
                k=('direct_8_12' if pg=={8,12} else 'harmonic_8_4' if pg=={8,4} else 'other_competing_periods')
                q0=a.decide_quality(o,b['positions'],q)
                role=q0.pop('role')
                tables[str(s),k,'raw_both_readable' if raw_two else 'one_or_both_raw_unreadable',arm,role].update(q0)
        details.append(dict(sigma=s/100,ordinal=old['ordinal'],enrolled_slots=slot,calibrated_raw_both_slots=raw_two,
                            direct_confirmed=direct,
                            competing_period_mass=[old['grouped_clock'][e]['groups'] for e in slot]))
    assert all_roots==96 and all(x['all_new_roots']==32 for x in summaries.values())
    report=dict(scope='fixed recipe independent seed verification; no retuning or model',
        confirm_lock=a.hf(DIR/'CONFIRM-LOCK.json'),locked_base_result=a.hf(DIR/'run/RESULT.json'),
        coverage=a.hf(coverage),complete_roots=all_roots,groups=summaries,
        tables={'/'.join(k):v for k,v in tables.items()},enrolled=details,
        success_any_direct=any(x['direct_confirmed_new_roots']>0 for x in summaries.values()),
        direct_new_roots=sum(x['direct_confirmed_new_roots'] for x in summaries.values()),
        limitations=['calibrated raw test knows configured axes/clock and phase, blind location/payload otherwise',
                     'one independent mother per root, paired references/clock slots are not additional mothers',
                     'qualifying rates apply only to exact tuned exploratory recipe on new seeds',
                     'does not reuse or modify V39/V42 baseline or prove native-host results'])
    a.jd(DIR/'CONFIRM-RESULT.json',report)
    print(a.c(dict(independent_roots=all_roots,counts=summaries,direct_new_roots=report['direct_new_roots'],
                   outfile_sha=a.hf(DIR/'CONFIRM-RESULT.json'))))

def main():
    p=argparse.ArgumentParser();p.add_argument('operation',choices=('make_lock','run','readback'))
    p.add_argument('--expect-confirm-sha');opt=p.parse_args()
    if opt.operation=='make_lock':return make_lock()
    f=DIR/'CONFIRM-LOCK.json'
    assert opt.expect_confirm_sha==a.hf(f)
    z=a.rd(f);assert z['wrapper']==a.hf(Path(__file__)) and z['internal_lock']==a.hf(DIR/'LOW-CLOCK-LOCK.json')
    bind_seed()
    if opt.operation=='run':a.run(z['internal_lock'],180)
    classified_readback()
if __name__=='__main__':main()

