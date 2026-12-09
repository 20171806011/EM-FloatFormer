"""Synthetic coherent baseband coordinate controls; no RF input."""
import argparse,cmath,hashlib,json,math,struct,sys
from fractions import Fraction as Q

N,CUT=8,4
CLOCK_FLAGS=("known_ref_frequencies_hz","ordered_alias_free_normalized_phases",
             "same_rate_epoch","shared_constant_lo","credible_phase_error_bounds")

def phases(f_hz,fs_hz,lo_hz=0,turns=0,step=0):
    return tuple(Q(turns)+Q(f_hz-lo_hz,fs_hz)*n+(Q(step) if n>=CUT else 0) for n in range(N))

def make(p,amplitude=1):
    return tuple(amplitude*cmath.exp(2j*math.pi*float(v%1)) for v in p)

def sample_bytes(z):
    return b"".join(struct.pack("<dd",x.real,x.imag) for x in z)

def wrap(p):return (p+Q(1,2))%1-Q(1,2)

def circular_turn(z):return cmath.phase(z)/(2*math.pi)

def exact_read(p,fs_declared):
    d=wrap(p[1]-p[0])
    d2=wrap(p[CUT+1]-p[CUT])
    jump=wrap(p[CUT]-p[0]-CUT*d)
    return {"first_intra_cycles_per_sample":str(d),"second_intra_cycles_per_sample":str(d2),
        "corrected_boundary_jump_turns":str(jump),"first_phase_turns":str(wrap(p[0])),
        "first_declared_Hz":str(d*fs_declared),"elapsed_index0_to_4_s":str(Q(CUT,fs_declared))}

def evaluate_samples(p,fs_declared,amplitude=1):
    z=make(p,amplitude); d=exact_read(p,fs_declared)
    z0=z[1]*z[0].conjugate()
    z1=z[CUT+1]*z[CUT].conjugate()
    jump=(z[CUT]*z[0].conjugate())/(z0**CUT)
    for val,key in ((z0,"first_intra_cycles_per_sample"),(z1,"second_intra_cycles_per_sample"),
                    (jump,"corrected_boundary_jump_turns"),(z[0],"first_phase_turns")):
        assert abs(float(wrap(Q(circular_turn(val))-Q(d[key]))))<1e-12
    mean=sum(abs(x)**2 for x in z)/len(z)
    assert abs(mean-amplitude**2)<1e-12
    d["mean_power"]=amplitude**2
    d["exact_phase_amplitude_signature"]=hashlib.sha256(json.dumps([amplitude,[str(v%1) for v in p]]).encode()).hexdigest()
    return d

def rate_contract(x):
    missing=[k for k in CLOCK_FLAGS if x.get("provenance",{}).get(k) is not True]
    if missing:return {"status":"unverified","missing":missing}
    f1,f2=map(Q,x["reference_hz"])
    d1,d2=map(Q,x["normalized_cycles_per_sample"])
    e1,e2=map(Q,x["errors_cycles_per_sample"])
    if not f1<f2 or min(e1,e2)<0 or d1-e1<=-Q(1,2) or d2-e2<=-Q(1,2) or d1+e1>=Q(1,2) or d2+e2>=Q(1,2):
        raise ValueError("positive spacing, nonnegative errors, certified no-around-Nyquist bounds required")
    E=e1+e2; obs=d2-d1; lo,hi=obs-E,obs+E
    if hi<=0:return {"status":"incompatible_positive_rate"}
    f=f2-f1
    return {"status":"bounded_rate" if lo>0 else "unbounded_above",
            "sample_rate_hz":[str(f/hi),None if lo<=0 else str(f/lo)]}

def fixture():
    base=phases(125,1000)
    whole=phases(125,1000,turns=Q(1,4))
    local=phases(125,1000,step=Q(1,4))
    fast=phases(125,1250)
    d={"base":evaluate_samples(base,1000),
       "global_phase":evaluate_samples(whole,1000),
       "local_phase_step":evaluate_samples(local,1000),
       "uniform_gain2":evaluate_samples(base,1000,2),
       "metadata_only_double_clock":evaluate_samples(base,2000),
       "actual_faster_sampling_correct_clock":evaluate_samples(fast,1250),
       "actual_faster_sampling_wrong_nominal_clock":evaluate_samples(fast,1000)}
    assert d["base"]["exact_phase_amplitude_signature"]==d["metadata_only_double_clock"]["exact_phase_amplitude_signature"]
    assert d["actual_faster_sampling_correct_clock"]["exact_phase_amplitude_signature"]==d["actual_faster_sampling_wrong_nominal_clock"]["exact_phase_amplitude_signature"]
    assert sample_bytes(make(base))!=sample_bytes(make(fast))
    assert d["local_phase_step"]["first_intra_cycles_per_sample"]==d["base"]["first_intra_cycles_per_sample"]
    # Same signal bytes in both explanations; changing receiver reference affects
    # both signal and the independently stable reference, while path affects only signal.
    stable=phases(250,1000); swref=phases(250,1000,step=Q(1,4))
    relative=lambda x,y:tuple(u-v for u,v in zip(x,y,strict=True))
    r0=exact_read(relative(local,stable),1000)["corrected_boundary_jump_turns"]
    r1=exact_read(relative(local,swref),1000)["corrected_boundary_jump_turns"]
    assert (r0,r1)==("1/4","0")
    worlds=((1000,0,200),(1200,-20,220))
    IQ=[]
    for fs,lo,f in worlds:IQ.append((sample_bytes(make(phases(100,fs,lo))),sample_bytes(make(phases(f,fs,lo)))))
    assert IQ[0]==IQ[1]
    assert sample_bytes(make(phases(300,1000,0)))!=sample_bytes(make(phases(300,1200,-20)))
    receiver={"reference_hz":[100,300],"normalized_cycles_per_sample":["1/10","3/10"],
              "errors_cycles_per_sample":["1/200","1/200"],"provenance":{k:True for k in CLOCK_FLAGS}}
    bounded=rate_contract(receiver)
    assert bounded["sample_rate_hz"]==["20000/21","20000/19"]
    receiver["normalized_cycles_per_sample"]=["1/10","21/200"]
    degenerate=rate_contract(receiver)
    assert degenerate["sample_rate_hz"][1] is None
    return {"records":d,"isolated_window_step":{
              "signal_bytes_identical_between_hypotheses":True,
              "with_trusted_reference_signal_only_jump_turns":r0,
              "with_trusted_reference_shared_jump_turns":r1},
            "one_known_tone_clock_worlds":{"fields":["actual_Fs_Hz","actual_LO_Hz","actual_target_Hz"],
              "values":worlds,"joint_IQ_of_ref100_and_target_byte_identical":True,
              "ref300_breaks_the_equivalence":True},
            "two_tone_clock_receipts":{"well_separated":bounded,"could_have_zero_spacing":degenerate}}

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--rate-contract",action="store_true");a=p.parse_args()
    if a.rate_contract:
        for l in sys.stdin:
            if l.strip():print(json.dumps(rate_contract(json.loads(l)),sort_keys=True))
    else:print(json.dumps(fixture(),indent=2,sort_keys=True))
