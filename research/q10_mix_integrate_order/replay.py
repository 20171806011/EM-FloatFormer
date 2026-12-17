#!/usr/bin/env python3
"""Fixed CC BY BRAMS PCM replay, exact Gaussian-integer arithmetic."""
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import struct
import wave

HERE=Path(__file__).resolve().parent
N=8192
START=4096
MENU={'identity':(1,0,1),'quarter':(0,1,1),'small':(255,32,257)}
TOLS=(0,1,4,16,64)


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def calc(row, phase):
    """True execution: multiply each original sample by its time-tagged rotation, then sum."""
    a,b,d=phase
    den=3*d*d
    w=[(d*d,0),(d*a,d*b),mul((a,b),(a,b))]
    u,v = (sum(x*z[i] for x,z in zip(row,w,strict=True)) for i in range(2))
    after=(sum(row)*d*d,0)  # accumulate at time 0, then multiply by z^0
    return (u,v),after,den


def decode(sample0, total, saved_mid, phase):
    """Separate closed formula: reconstruct terminal directly from the declared field."""
    a,b,d=phase
    aa,bb=a*a-b*b,2*a*b
    u=sample0*d*d+(total-sample0)*aa+saved_mid*(a*d-aa)
    v=(total-sample0)*bb+saved_mid*(b*d-bb)
    return u,v


def gain(phase):
    a,b,d=phase
    return Fraction(max(abs(a*d-a*a+b*b),abs(b*d-2*a*b)),3*d*d)


def cover(S, width):
    n=0
    roof=None
    for x in sorted(S):
        if roof is None or x>roof:
            n+=1
            roof=x+width
    return n


def rms_as_float(s,den,n):
    return round(math.sqrt(s/n)/den,8)


def q(s):
    return str(s) if s.denominator != 1 else s.numerator


def analyze(parent,path):
    sha=hashlib.sha256(path.read_bytes()).hexdigest()
    assert sha==parent['sha256'],f"hash failed: {path.name}"
    with wave.open(str(path),'rb') as f:
        assert (f.getnchannels(),f.getsampwidth(),f.getframerate())==(1,2,parent['sample_rate_hz'])
        f.setpos(START)
        raw=f.readframes(3*N)
    assert len(raw)==6*N
    rows=tuple(struct.iter_unpack('<hhh',raw))
    sig=defaultdict(dict)
    for j,r in enumerate(rows):
        sig[(r[0],sum(r))].setdefault(r[1],j)
    spanning=[((max(f)-min(f)), key) for key,f in sig.items() if len(f)>1]
    ambiguous={k for d,k in spanning}
    D=max((d for d,k in spanning),default=0)
    if D:
        key=min(k for d,k in spanning if d==D)
        fiber=sig[key]
        indices=(fiber[min(fiber)],fiber[max(fiber)])
        witness={'atom_first_sample_sum':key,
                 'original_zero_based_block_indices':indices,
                 'actual_samples':tuple(rows[j] for j in indices)}
    else:
        witness=None
    out={'day':parent['day'],'blocks':N,'distinct_exact_atomic_keys':len(sig),
         'ambiguous_keys':len(ambiguous),
         'blocks_in_their_parent_with_an_ambiguous_key':sum((r[0],sum(r)) in ambiguous for r in rows),
         'largest_hidden_midpoint_span_pcm':D,'extremal_witness':witness,'rotation':{}}
    for name,phase in MENU.items():
        den=3*phase[2]**2
        worst_gap=0
        order_changes=0
        sum_wrong2=0
        power_changes=0
        for r in rows:
            y,z,n=calc(r,phase)
            assert n==den
            assert y==decode(r[0],sum(r),r[1],phase)
            assert z==(sum(r)*phase[2]**2,0)
            delta=(y[0]-z[0],y[1]-z[1])
            err=max(map(abs,delta))
            worst_gap=max(worst_gap,err)
            order_changes+=(err>0)
            power_changes+=(y[0]**2+y[1]**2!=z[0]**2+z[1]**2)
            sum_wrong2+=err**2
        g=gain(phase)
        one = {'phasor_real_imag_denominator':phase,
               'gain_per_unit_hidden_x1_component_linf':q(g),
               'number_different_numeric_order_results':order_changes,
               'number_distinct_power_after_reversing_order':power_changes,
               'atom_only_best_finite_support_worst_radius_linf':q(D*g/2),
               'wrong_order_max_component_error':q(Fraction(worst_gap,den)),
               'wrong_order_rms_of_component_maximum':rms_as_float(sum_wrong2,den,N)}
        if witness:
            conv=[calc(r,phase)[0] for r in witness['actual_samples']]
            assert Fraction(max(abs(x-y) for x,y in zip(*conv)),den)==D*g
            one['actual_witness_mixer_first_complex']=[
                [q(Fraction(re,den)),q(Fraction(im,den))] for re,im in conv]
        out['rotation'][name]=one
    G=max(map(gain,MENU.values()))
    out['whole_locked_menu_minimum_extra_labels_finite_support']={}
    for e in TOLS:
        m=max(cover(s,Fraction(2*e)/G) for s in sig.values())
        out['whole_locked_menu_minimum_extra_labels_finite_support'][str(e)]={
            'max_over_fibers_labels':m,'peak_fixed_side_bits':(m-1).bit_length()}
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('wav_dir',type=Path)
    args=p.parse_args()
    inputs=json.loads((HERE/'INPUTS.json').read_text(encoding='utf-8'))['inputs']
    a=[analyze(n,args.wav_dir/f"{n['day']}-{n['station']}.wav") for n in inputs]
    assert [r['day'] for r in a]==[10,11,14,15]
    print(json.dumps({'parents':a,'shared_station':'BELIEG','public_real_audio':True,
        'synthetic_digital_transform_on_archived_pcm':True,'native_iq_or_hardware_check':False,
        'total_non_overlapping_three_sample_blocks':len(a)*N},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
