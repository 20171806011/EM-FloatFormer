#!/usr/bin/env python3
"""Exact CPU two-block read-budget fixture. Optional VNA record-scope check."""
from __future__ import annotations
import argparse, hashlib, itertools, json, math, runpy, zipfile
from fractions import Fraction as F
from pathlib import Path

BASE_SHA="baa5b443f49655dc63886921dfd17abcf9ad61bc9a17267515e261598f2c5403"
PROTOCOL_SHA="363c94f3f06dcfbeff9098d9d66a26648a0fa0c61ca0aa65b7d17ad2164b6a9a"
HERE=Path(__file__).resolve().parent
def check_sha(path,h):
    assert hashlib.sha256(path.read_bytes()).hexdigest()==h,path
def fmt(x): return str(x)
def vector(z): return list(map(fmt,z))

def centers(L,menu,mixer,world):
    ca,cb,rot,p,add,sub=(L[k] for k in ('cscale','cmul','J','pwr','cadd','csub'))
    u=F(1,1000)
    A,B=[L['world'](1 if s=='+' else -1,u)[0][0][2] for s in world]
    if mixer=='none':
        # Incoming waves each use E_i=1/2. Direct detector outputs never mix the RF phases.
        return ca(F(1,2),(p(A),p(B)))
    assert mixer=='half_coherent'
    if menu=='separate':
        # One scalar from each of two slots; half of a single RF path's incident
        # output power is directed to the designated half-hybrid detector.
        return ca(F(1,4),(p(A),p(B)))
    if menu=='joint_quadrature':
        B=cb(B,rot)
    else:
        assert menu=='joint_in_phase'
    # Each input amplitude is 1/sqrt(2); the 50/50 hybrid adds another 1/sqrt(2).
    return ca(F(1,4),(p(add(A,B)),p(sub(A,B))))

def midpoint_if_ambiguous(a,b,err,bias):
    """A shared baseline may differ across compatible worlds; same within each."""
    err,bias=F(err),F(bias)
    d=[x-y for x,y in zip(a,b)]
    lo=max(-2*bias, *(v-2*err for v in d))
    hi=min(2*bias, *(v+2*err for v in d))
    if lo>hi: return None
    shift=(lo+hi)/2
    sa,sb=-shift/2,shift/2
    receipt=[(x+sa+y+sb)/2 for x,y in zip(a,b)]
    assert abs(sa)<=bias and abs(sb)<=bias and all(abs(z-x-sa)<=err and abs(z-y-sb)<=err for x,y,z in zip(a,b,receipt))
    return dict(observed=vector(receipt),baseline_by_world=vector([sa,sb]),
                residuals_by_world=[vector([z-x-sa for x,z in zip(a,receipt)]),vector([z-y-sb for y,z in zip(b,receipt)])])

def audit(users,err,bias):
    collisions={}
    for wa,wb in itertools.combinations(users,2):
        r=midpoint_if_ambiguous(users[wa],users[wb],err,bias)
        if r is not None: collisions[wa+'/'+wb]=r
    return dict(per_scalar_error=fmt(err),shared_baseline_radius=fmt(bias),
                both_bits_uniformly_identifiable=not collisions,
                number_distinct_confusable_pairs=len(collisions),
                witnesses=collisions)
def run_sim(L,plan):
    out={}
    for mix in plan['mixers']:
        out[mix]={}
        for menu in plan['recipes']:
            values={state:centers(L,menu,mix,state) for state in plan['two_bits']}
            gap=min(max(abs(a-b) for a,b in zip(x,y)) for x,y in itertools.combinations(values.values(),2))
            tests=[audit(values,F(e),0) for e in plan['per_scalar_box_errors']]
            assert [t['both_bits_uniformly_identifiable'] for t in tests]==plan['preregistered_expected'][mix][menu]
            b=plan['shared_bias_control']
            joint_gain=audit(values,F(b['independent_residual_radius']),F(b['radius']))
            out[mix][menu]=dict(
                shots=2 if menu=='separate' else 1, total_input_energy='1', power_readings=2,
                noiseless_reports={w:vector(v) for w,v in values.items()},min_max_coordinate_gap=fmt(gap),
                independent_per_output_box_error_boundary=fmt(gap/2),fixed_error_tests=tests,shared_bias_control=joint_gain)
    q=out['half_coherent']['joint_quadrature']
    assert q['min_max_coordinate_gap']=='6/25'
    assert q['shared_bias_control']['number_distinct_confusable_pairs']==1
    assert set(q['shared_bias_control']['witnesses'])=={'--/++'}
    assert out['half_coherent']['joint_in_phase']['fixed_error_tests'][0]['witnesses']['-+/+-']['observed']==['41/100','9/100']
    return out

def measured_scope(L,zfile):
    result=L['replay_measured'](zfile)
    with zipfile.ZipFile(zfile) as zf:
        measured=sorted(x for x in zf.namelist() if x.startswith('measured/') and x.endswith('.csv'))
    assert len(measured)==6 and all(any(tag in x for tag in ('_sum_port_drive','_difference_port_drive')) for x in measured)
    envelopes={}
    for r in result['rows']:
        a,b=r['port2_linear_power_from_separate_port1_port4_drives']
        r0,r1=math.sqrt(a),math.sqrt(b)
        envelopes[r['design']]=[round((r0-r1)**2/2,9),round((r0+r1)**2/2,9)]
    return dict(license='CC BY 4.0',archive_doi=result['archive_doi'],archive_md5=result['archive_md5'],
                actual_individually_excited_file_count=len(measured),dual_drive_coherent_experiment_files=0,
                conservative_scope='only existing publisher-supplied single-drive measurements, no new experiment; unknown cross-source phase and uncertainty',
                data_computed_from_measurements='nearest-10-GHz output-2 magnitudes from separate sum and difference source drives',
                hypothetical_equal_weight_simultaneous_coherent_power_range_not_measured=envelopes,
                hardware_truth_missing=['two physical four-port blocks connected to the same hybrid', 'alternating separate/in-phase/quadrature runs under same clock',
                                        'relative complex phase at the same output across source drives','independent meter baseline and cross-shot error bounds',
                                        'both indexed edit ground truths'],
                assessment='not an external validation of the coupled two-block result; no large data sought')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base-fixture',type=Path,required=True)
    ap.add_argument('--measured-zip',type=Path); a=ap.parse_args()
    check_sha(a.base_fixture,BASE_SHA)
    protocol_path=HERE/'protocol.json'
    check_sha(protocol_path,PROTOCOL_SHA)
    L=runpy.run_path(str(a.base_fixture))
    plan=json.loads(protocol_path.read_text())
    res=dict(artifact='exact rational simulation of registered two-block receiver; not measured',
             protocol_sha256=PROTOCOL_SHA,upstream=plan['upstream'],results=run_sim(L,plan),
             public_record_scope=measured_scope(L,a.measured_zip) if a.measured_zip else None)
    print(json.dumps(res,sort_keys=True,indent=2))
if __name__=='__main__':main()
