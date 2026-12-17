"""Small crossed Q2/Q10 analytic benchmark, no physical/model runs."""
import cmath,json,math,struct
from fractions import Fraction as Q
from itertools import product

REFERENCE=(100,300)
ACTIVE_EPOCH="new_epoch_requested"
QUERY="A"

def rate(f,F,L):
    return Q(f-L,F)

def signal_bytes(norm,n=12):
    m=[cmath.exp(2j*math.pi*float((k*norm)%1)) for k in range(n)]
    assert abs(cmath.phase(m[1]*m[0].conjugate())/(2*math.pi)-float(norm))<1e-12
    return b"".join(struct.pack("<dd",z.real,z.imag) for z in m)

def calibrated(ref,target):
    if len(ref)!=2: return None
    d1,d2=ref
    if not -Q(1,2)<d1<d2<Q(1,2) or not -Q(1,2)<target<Q(1,2):
        raise ValueError("nonaliased ordered reference rates required")
    F=Q(REFERENCE[1]-REFERENCE[0],d2-d1)
    L=REFERENCE[0]-F*d1
    return F,L,L+F*target

def interval(received,eps,ref_hz=REFERENCE):
    intervals=[(z-e,z+e) for z,e in zip(received,eps,strict=True)]
    if len(intervals)!=3 or any(a>b for a,b in intervals):raise ValueError("error bounds")
    (a1,b1),(a2,b2),(aa,bb)=intervals
    if not (-Q(1,2)<a1<=b1<a2<=b2<Q(1,2) and -Q(1,2)<aa<=bb<Q(1,2)):return None
    vals=[ref_hz[0]+Q(ref_hz[1]-ref_hz[0])*(t-p)/(q-p) for p,q,t in product(*intervals)]
    return min(vals),max(vals)

def freeze(old):
    # Trusted individually calibrated values; independent old raw reads are inaccessible after this point.
    return dict(old)

def solve(cache,q,receipt):
    source=receipt["measured_source"]; epoch=receipt["acquisition_epoch"]
    blockers=[]
    if q not in cache:blockers.append("missing_retained_old_value")
    if not receipt["independently_bound_to_source_and_epoch"]:blockers.append("unverified_provenance")
    if source!=q:blockers.append("wrong_source")
    if epoch!=ACTIVE_EPOCH:blockers.append("stale_or_wrong_epoch")
    lock=calibrated(receipt["reference_rates"],receipt["target_rate"])
    if lock is None:blockers.append("missing_second_reference")
    diagnostic=None if lock is None else {"received_F_samples_per_s":str(lock[0]),
                 "received_LO_Hz":str(lock[1]),"received_measured_carrier_Hz":str(lock[2])}
    return {"answer_Hz_change":None if blockers else str(lock[2]-cache[q]),
            "status":"abstain" if blockers else "report","reasons":blockers,
            "diagnostic_not_requested_truth":diagnostic}

def scenario(F,L,v,source,epoch,refbudget):
    ref=[rate(f,F,L) for f in REFERENCE[:refbudget]]
    return {"measured_source":source,"acquisition_epoch":epoch,
            "independently_bound_to_source_and_epoch":True,
            "reference_rates":ref,"target_rate":rate(v,F,L)}

def run():
    old=freeze({"A":200,"B":220})
    states={"matched":("A",ACTIVE_EPOCH),"mismatched":("B",ACTIVE_EPOCH),"stale":("A","prior_epoch")}
    scores=[]
    for q,memory,cal,scope in product(("A","B"),("full_before_query","empty_before_query"),(1,2),states):
        source,epoch=states[scope]
        if q=="B":source={"A":"B","B":"A"}[source]
        r=scenario(1200,-20,220,source,epoch,cal)
        z=solve(old if memory=="full_before_query" else {},q,r)
        eligible=memory=="full_before_query" and cal==2 and scope=="matched"
        assert z["answer_Hz_change"]==(str(220-old[q]) if eligible else None)
        scores.append({"query":q,"cache":memory,"new_reference_tones":cal,"new_target_tones":1,"receipt_kind":scope,**z})
    # Ref100 plus target sample strings are exactly equal under incompatible physical-clock worlds.
    w0=scenario(1000,0,200,"A",ACTIVE_EPOCH,1);w1=scenario(1200,-20,220,"A",ACTIVE_EPOCH,1)
    assert w0==w1
    for r0,r1 in zip(w0["reference_rates"]+[w0["target_rate"]],w1["reference_rates"]+[w1["target_rate"]]):
        assert signal_bytes(r0)==signal_bytes(r1)
    good0=scenario(1000,0,200,"A",ACTIVE_EPOCH,2);good1=scenario(1200,-20,220,"A",ACTIVE_EPOCH,2)
    assert signal_bytes(good0["reference_rates"][1])!=signal_bytes(good1["reference_rates"][1])
    assert [solve(old,"A",w)["answer_Hz_change"] for w in (good0,good1)]==["0","20"]
    # A tempting wrong operation, subtracting raw rates across the clocks, sees zero.
    assert rate(old["A"],1000,0)==good1["target_rate"]==Q(1,5)
    # Neither an exact shared calibrated receipt nor prior A history implies missing current A.
    aliased={}
    for name,(src,epoch) in states.items():
        if name=="matched":continue
        r=scenario(1200,-20,220,src,epoch,2)
        expected=[v-old["A"] for v in (200,220)]
        aliased[name]={"exact_received_value_Hz":str(calibrated(r["reference_rates"],r["target_rate"])[2]),
                       "two_compatible_requested_changes_Hz":expected,"typed_decision":solve(old,"A",r)}
    # A cache of only the old frequency difference fails despite exact future calibration.
    top=({"A":200,"B":200},{"A":220,"B":220})
    assert top[0]["B"]-top[0]["A"]==top[1]["B"]-top[1]["A"]
    assert [solve(q,"A",good1)["answer_Hz_change"] for q in top]==["20","0"]
    rates=good1["reference_rates"]+[good1["target_rate"]]
    bounds=interval(rates,[Q(1,1000)]*3); assert bounds and bounds[0]<=220<=bounds[1]
    return {"crossed_cases":scores,"single_reference_identical_receipt":{
          "reference_and_target_analytic_IQ_bytes_equal":True,
          "with_second_reference_correct_answers_Hz":[0,20]},
          "exact_frame_cannot_repair_wrong_source_or_epoch":aliased,
          "raw_rate_subtraction_negative_control":{"old_and_new_cycles_per_sample":"1/5","actual_change_Hz":20},
          "difference_only_old_cache_collision":{"old_difference_Hz":0,"true_requested_changes_Hz":[20,0]},
          "new_value_interval_with_three_1_over_1000_cycle_errors_Hz":[str(w) for w in bounds]}
if __name__=="__main__":print(json.dumps(run(),sort_keys=True,indent=2))
