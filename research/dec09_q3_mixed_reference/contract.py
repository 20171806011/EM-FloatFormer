"""Exact geometry of the single-factor mixed-power check. No RF inputs."""
from fractions import Fraction as Q
import argparse,json,sys

REQUIRED=("mix_calibration_verified","orthogonal_tone_powers","tx_tracking_bypass_stable",
          "local_reference_power_stable","same_state_support","common_rx_gain_verified",
          "single_change_model_justified","ratio_errors_include_baseline")

def intervals(m,s,w,e):
    if m-s<=0 or s<0 or e<0 or not 0<=w<=1:raise ValueError("bounds")
    L,U=m-s,m+s
    return {"path":(1-e,1+e),
            "transmitter":(1+w*(L-1)-e,1+w*(U-1)+e),
            "receiver_gain":(L-e,U+e)}

def abs_distance(m,s):
    L,U=m-s,m+s
    if L<=1<=U:return None
    d=sorted((abs(L-1),abs(U-1)))
    return tuple(d)

def design(m,s,w=None):
    ab=abs_distance(m,s)
    if ab is None:return None
    a,b=ab
    return {"near":a,"far":b,"optimal_tx_fraction":a/(a+b),
            "optimal_unexpanded_gap":a*a/(a+b),
            "actual_unexpanded_gap":None if w is None else min(w*a,a-w*b)}

def classify(x):
    p=x.get("provenance",{})
    missing=[k for k in REQUIRED if p.get(k) is not True]
    if missing:return {"status":"unverified_assumptions","missing":missing}
    m,s,w,r,e=(Q(x[k]) for k in ("main_ratio","main_error","tx_fraction","mixed_ratio","mixed_error"))
    R=intervals(m,s,w,e)
    if r<0:raise ValueError("negative reported power ratio")
    plan=design(m,s,w)
    d={k:[str(t) for t in v] for k,v in R.items()}
    if plan is None:return {"status":"unresolved_near_no_change","compatibility_bands":d}
    possible=[k for k,(a,b) in R.items() if a<=r<=b]
    return {"status":"certified_under_model" if len(possible)==1 else ("ambiguous" if possible else "incompatible"),
            "compatible_causes":possible,"compatibility_bands":d,
            "uniform_separation_at_reported_main":plan["actual_unexpanded_gap"]>2*e,
            "design":{k:str(v) for k,v in plan.items()}}

def pure(t,h,g,w):
    return t*h*g,g*(w*t+1-w)

def two_mix(r1,r2,w1,w2):
    if not 0<=w1<w2<=1:raise ValueError("ordered distinct mixtures")
    d=w2-w1
    return (w2*r1-w1*r2)/d, ((1-w1)*r2-(1-w2)*r1)/d

def selftest():
    cases=0
    for a in (Q(1,10),Q(1,4),Q(3,8),Q(1,2)):
        for b in (a,(1+a)/2,Q(3,4)):
            g=a*a/(a+b)
            for sign in (-1,1):
                m=1+sign*(b+a)/2;s=(b-a)/2
                best=a/(a+b)
                assert design(m,s,best)["actual_unexpanded_gap"]==g
                for j in range(33):
                    w=Q(j,32)
                    for e in (Q(0),g/2,g*Q(3,4)):
                        I=intervals(m,s,w,e)
                        sr=sorted(I.values())
                        exactly=all(y[0]>x[1] for x,y in zip(sr,sr[1:]))
                        assert exactly==(min(w*a,a-w*b)>2*e)
                        assert min(w*a,a-w*b)<=g
                        cases+=1
    kw={"main_ratio":"2","main_error":"1/2","tx_fraction":"1/2","mixed_ratio":"3/2","mixed_error":"0",
        "provenance":{k:True for k in REQUIRED}}
    a=classify(kw)
    assert a["compatible_causes"]==["transmitter","receiver_gain"]
    kw.update(tx_fraction="1/4",mixed_ratio="5/4",mixed_error="1/32")
    b=classify(kw)
    assert b["compatible_causes"]==["transmitter"] and b["uniform_separation_at_reported_main"]
    assert pure(2,1,1,Q(1,2))==pure(Q(1,2),2,2,Q(1,2))==(Q(2),Q(3,2))
    for i in range(8):
        for j in range(i+1,9):
            w1,w2=Q(i,8),Q(j,8)
            m,r1=pure(Q(3,2),Q(7,4),Q(4,5),w1)
            _,r2=pure(Q(3,2),Q(7,4),Q(4,5),w2)
            g,gt=two_mix(r1,r2,w1,w2)
            assert (g,gt,m/gt)==(Q(4,5),Q(6,5),Q(7,4))
    kw["provenance"]["common_rx_gain_verified"]=False
    assert classify(kw)["status"]=="unverified_assumptions"
    print("exact interval/optimal-weight checks:",cases)
    print("balanced mix compatible at (main 2±1/2, mixed 3/2):",*a["compatible_causes"])
    print("1/4 mix case compatible at mixed 5/4±1/32:",*b["compatible_causes"])
    print("two distinct mixes resolve general case: 36 exact checks")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--self-test",action="store_true");a=p.parse_args()
    if a.self_test:selftest()
    else:
        for line in sys.stdin:
            if line.strip():print(json.dumps(classify(json.loads(line)),sort_keys=True))
