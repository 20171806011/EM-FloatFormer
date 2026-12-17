#!/usr/bin/env python3
"""Run exact controlled-civil raw truth and adversarial checks, no RF/model access."""
from hashlib import sha256
import json
import math
from pathlib import Path
import random
import struct
import sys
from stimulus import ACQUIRED,GAINS,METADATA,N,PAGE,REFS,STARTS,WINDOWS,build,truth_table_only_for_audit
from truth import answer,derive,inner,iq_sha,modulus,physical_power
from collision import evaluate as collide

FROZEN="91598cc491eca4df4d1fb34acee8fd3fa425ed915b06deb2e843aa76c742de9d"


def need(ok,why):
    if not ok:
        raise ValueError(why)


def rj(fn,scope,checks):
    try:
        fn()
    except (TypeError,ValueError,KeyError,IndexError):
        checks.append(scope)
    else:
        raise AssertionError("unexpected acceptance "+scope)


def determined(iq,p,flip,shift=0):
    got=derive(iq,ACQUIRED)
    expected=truth_table_only_for_audit(p,flip)
    need(list(got["reference"])==[expected["reference"]+shift,expected["reference"]+shift+N],
         "raw reference support")
    b={}
    for sign in ("same","inverted"):
        gs=expected[sign]+shift
        result=answer(got,sign)
        need(result["signed_offset"]==expected[sign]-expected["reference"] and
             result["window"]==[gs,gs+N] and
             result["order"]==("EARLIER" if expected[sign]<expected["reference"] else "LATER"),
             "independent raw truth differs from intended public stimulus")
        clock=[answer(got,sign,ref=r)["absolute_tick"] for r in REFS]
        need(clock==[gs+1048576,gs+1048833,gs+1048576],"different clock reference truth")
        contains=[answer(got,sign,window=w)["fully_inside"] for w in WINDOWS]
        need(contains==[w0<=gs and gs+N<=w1 for w0,w1 in WINDOWS],"half-open window")
        b[sign]=dict(**result,absolute_ticks=clock,contained=contains)
    return b


def main():
    need(sha256(Path(__file__).with_name("PREDECLARE.md").read_bytes()).hexdigest()==FROZEN,
         "changed frozen scopes")
    mains=[]
    diagnostic_cells=0
    power_count=0
    certificates=[]
    for p in range(len(STARTS)):
        for gain_id,gain in enumerate(GAINS):
            wave = [build(p,gain,flip) for flip in (False,True)]
            observations = [determined(w,p,bool(i)) for i,w in enumerate(wave)]
            power=physical_power(*wave,ACQUIRED,ACQUIRED,METADATA,dict(METADATA))
            need(sum(sum(v.values()) for v in power["frame_cover"].values())==663,"frame coverage")
            raw_ids=[iq_sha(w) for w in wave]
            need(raw_ids[0]!=raw_ids[1],"not an actual paired challenge")
            powers=[b"".join(struct.pack("<Q",modulus(z)) for z in w) for w in wave]
            for sign in ("same","inverted"):
                a,b=(o[sign] for o in observations)
                need(a["order"]!=b["order"] and a["signed_offset"]!=b["signed_offset"] and
                     a["window"]!=b["window"],"different truth must be present")
                query=dict(want="signed_offset_samples",phase=sign)
                scope=dict(kind="integer_point_power_only",sample_count=PAGE,all_acquired=True,
                           metadata=METADATA)
                checked=collide(*powers,scope,scope,query,query,a["signed_offset"],b["signed_offset"],
                                complete_view=True)
                need(checked["exact_collision"],"point-power-only impossibility")
                certificates.append(dict(profile=p,gain=gain_id,phase=sign,**checked))
            diagnostic_cells += 44  # 2 waves * 2 queries * (3 physical+3 clock+5 window)
            power_count += 663
            mains.append(dict(profile=p,gain=gain_id,wave_sha256=raw_ids,truth=observations,**power))
    need(len(mains)==6 and len(certificates)==12 and power_count==3978 and diagnostic_cells==264,
         "frozen main report size")

    # Separate raw-only cases. No expansion of the 12-wave sealed scoring universe.
    rng=random.Random(364015)
    noises=[]
    for p in range(3):
        gain=(640,-1152) if p%2==0 else (-512,256)
        jitter=tuple((rng.randint(-20,20),rng.randint(-20,20)) for _ in range(N))
        first,second=(build(p,gain,swap,matching_perturbation=jitter) for swap in (False,True))
        certificate=physical_power(first,second,ACQUIRED,ACQUIRED,METADATA,METADATA)
        need(certificate["exact_stft_power_algebraic"],"co-rotated noise should retain paired power")
        for flag,clean in enumerate((first,second)):
            # Add unrotating receiver disturbances also outside the signal support.
            disturbed=tuple((x+rng.randint(-10,10),y+rng.randint(-10,10)) for x,y in clean)
            determined(disturbed,p,bool(flag))
            for k,(sample,ideal) in enumerate(zip(disturbed,build(p,gain,bool(flag)),strict=True)):
                a,b=(sample[i]-ideal[i] for i in (0,1))
                need(64*(a*a+b*b)<=modulus(gain),"disturbance violates relative amplitude proof")
            noises.append(disturbed)
    need(len(noises)==6,"disturbance scope")
    rejects=[]
    rj(lambda:physical_power(noises[0],noises[1],ACQUIRED,ACQUIRED,METADATA,METADATA),
       "ordinary_noise_not_exact_power_control",rejects)

    left,mid,right=STARTS[0]
    base=build(0,GAINS[0],False)
    alternate=build(0,GAINS[0],True)
    altered=tuple(tuple(65*w if left<=i<left+N else 64*w for w in z) for i,z in enumerate(base))
    shift=((0,0),)+base[:-1]
    strengthen=determined(altered,0,False)
    off_grid=determined(shift,0,False,1)
    need(strengthen==determined(base,0,False) and off_grid["same"]["window"]==[1409,1537] and
         not off_grid["same"]["contained"][3],"out-of-class real timing")
    need(tuple((-x,-y) if (left<=j<left+N or right<=j<right+N) else (x,y)
               for j,(x,y) in enumerate(alternate))==base,"per-burst unknown phase equivalence")
    data_expected=derive(base,ACQUIRED)
    dark=base[:left]+((0,0),)*N+base[left+N:]
    same=base[:right]+tuple((-x,-y) for x,y in base[right:right+N])+base[right+N:]
    orth=base[:right]+tuple((-y,x) for x,y in base[right:right+N])+base[right+N:]
    for altered_data,name in ((dark,"missing_burst"),(same,"both_phase_signs_equal"),(orth,"orthogonal_phase"),
                               (((0,0),)*PAGE,"all_dark")):
        rj(lambda:derive(altered_data,ACQUIRED),name,rejects)
    valid=list(ACQUIRED); valid[mid]=False
    rj(lambda:derive(base,valid),"masked_reference",rejects)
    rj(lambda:physical_power(base,alternate,ACQUIRED,ACQUIRED,METADATA,dict(METADATA,gap=1)),
       "different_metadata",rejects)
    rj(lambda:answer(data_expected,"same",ref=(0,True)),"reference_tick_type",rejects)
    rj(lambda:answer(data_expected,"inverted",window=(3,3)),"empty_window",rejects)
    rj(lambda:physical_power(base,altered,ACQUIRED,ACQUIRED,METADATA,METADATA),"amplitude_drift_control",rejects)
    rj(lambda:build(0,(0,0),False),"zero_gain",rejects)

    # 64-Hann DC counterexample independent of the fixture above. Window sees
    # both chips; a pointwise power collision alone is NOT a spectral collision.
    pa=[(0,0)]*PAGE; pb=pa.copy()
    pa[16],pa[32]=(1,0),(1,0)
    pb[16],pb[32]=(1,0),(-1,0)
    need(list(map(modulus,pa))==list(map(modulus,pb)),"pointwise control")
    dc=(sum(.5*(1-math.cos(2*math.pi*i/64))*page[i][0] for i in (16,32))**2 for page in (pa,pb))
    p0,p1=dc
    need(abs(p0-2.25)<1e-15 and abs(p1-.25)<1e-15,"actual DC contradiction")
    rj(lambda:physical_power(pa,pb,ACQUIRED,ACQUIRED,METADATA,METADATA),"pointwise_only_not_STFT",rejects)
    pword=b"stable observation"
    s=dict(abi="opaque")
    q=dict(ref=REFS[0])
    q2=dict(ref=REFS[1])
    need(collide(pword,pword,s,s,q,q,0,1,complete_view=False)["status"]=="UNPROVEN_VIEW_SCOPE",
         "inadmissible hidden sideband")
    need(collide(pword,pword,s,s,q,q2,0,1,complete_view=True)["status"]=="DIFFERENT_SCOPE_OR_LATE_QUERY",
         "late calibration changed is not collision")
    need(collide(pword,pword+b"",s,s,q,q,1,1,complete_view=True)["status"]=="SAME_VIEW_SAME_ANSWER",
         "wrong collision for identical answer")
    need(collide(b"\0\0",b"\0\x80",s,s,q,q,0,1,complete_view=True)["status"]=="DIFFERENT_VIEW_NO_RECOVERY_CLAIM",
         "signed zeros must not collapse to numeric equality")
    return dict(status="RAW_CIVIL_CONTROLLED_DEVELOPMENT_ONLY",predeclared_sha256=FROZEN,synthetic_waveform=True,
         actual_RF=False,front_end_invocations=0,training_steps=0,fresh_inputs=False,host_evaluated=False,
         actual_bf16_packet_collisions=None,actual_g2_power_only_bytes_equal=None,main_waveforms=12,
         matched_pairs=6,math_power_frames=power_count,independent_scalar_answer_cells=diagnostic_cells,
         exact_point_power_task_collisions=len(certificates),point_power_collision_certificates=certificates,
         groups=mains,refs=REFS,window_queries=WINDOWS,noise=dict(co_rotated_pairs=3,
            independently_perturbed_waves_truth_correct=6,amplitude_bound_fraction="1/8",
            coherent_dot_error_bound_ratio="17/64",arbitrary_independent_burst_phase_unidentifiable=True),
         out_of_class=dict(relative_amplitude_65_64= strengthen,translate_plus_one=off_grid,
            outside_main=True,raw_identifiable=True,packet_decoder_evaluated=False),
         counterexamples=dict(ordered_64_Hann_DC_powers=[p0,p1],
             pure_absolute_without_clock="UNIDENTIFIABLE_UNDER_ARBITRARY_ORIGIN_SHIFT",
             shifted_calibration_is_query_change_not_collision=True,
             byte_signed_zero_not_numeric_equality=True),
         negative_rejections=rejects)


if __name__=="__main__":
    if len(sys.argv)!=1:
        raise SystemExit("run.py (no inputs needed)")
    print(json.dumps(main(),allow_nan=False,sort_keys=True,indent=2))
