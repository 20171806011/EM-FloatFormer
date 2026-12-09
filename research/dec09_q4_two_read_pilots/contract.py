"""Prospective phase-pair planning. Exact rational phases in turns (one turn=2*pi)."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
import argparse,json,sys

FLAGS=("common_complex_gain","same_clock_and_state_epoch","known_relative_tone_grid",
       "three_non_null_phase_reads","certified_phase_error_bounds","rival_signatures_prespecified")
def cd(x):
    x=x%1
    return min(x,1-x)
def coefficients(a,b):
    if type(a) is not int or type(b) is not int or not a or not b or a==b:
        raise ValueError("distinct nonanchor integer tone offsets")
    d=gcd(a,b)
    A,B=a//d,b//d
    return (A-B,B,-A)
def L(c,phase):return sum(x*y for x,y in zip(c,phase,strict=True))%1

def plan(a,b,h0,h1,errors):
    c=coefficients(a,b)
    if any(e<0 for e in errors):raise ValueError("phase error bounds")
    R=sum(abs(x)*e for x,e in zip(c,errors,strict=True))
    gap=cd(L(c,h0)-L(c,h1))
    return c,R,gap
def assess(x):
    unverified=[k for k in FLAGS if x.get("provenance",{}).get(k) is not True]
    if unverified:return {"status":"unverified","reason":unverified}
    a,b=x["candidate_offsets"]
    err=list(map(Q,x["phase_error_bounds_turns"]))
    r0,r1=(tuple(map(Q,w)) for w in x["rival_phases_turns"])
    c,R,gap=plan(a,b,r0,r1,err)
    out={"quotient_coefficients":c,"radius_turns":str(R),"rival_gap_turns":str(gap),
         "separation_margin_turns":str(gap-2*R),"guaranteed_two_read_distinction":gap>2*R}
    if "measured_phases_turns" in x:
        v=L(c,tuple(map(Q,x["measured_phases_turns"])))
        possible=[j for j,H in enumerate((r0,r1)) if cd(v-L(c,H))<=R]
        out["compatible_rivals"]=possible
        out["status"]={0:"incompatible",1:"unique_under_assumptions",2:"abstain"}[len(possible)]
    else:out["status"]="prospective_plan"
    return out

def one_read_phase(k,phase_gap,B,eta0,etak):
    if not k or min(B,eta0,etak)<0:raise ValueError("clock prior and errors")
    return cd(phase_gap)>2*(abs(k)*B+eta0+etak)

def selftest():
    geoms=((-1,1),(1,2),(1,12),(2,4),(3,6),(-6,4))
    modulus=8
    count=0
    for a,b in geoms:
        c=coefficients(a,b)
        A,B=a//gcd(a,b),b//gcd(a,b)
        # Integer phase unit paths realize the full projected fiber on this grid.
        # d=gcd(a,b), so the discrete variable here is d*theta, not theta.
        for h in product(range(modulus),repeat=3):
            orbit={((h[0]+u)%modulus,(h[1]+u+A*l)%modulus,(h[2]+u+B*l)%modulus)
                   for u,l in product(range(modulus),repeat=2)}
            want=sum(x*y for x,y in zip(c,h))%modulus
            fiber={z for z in product(range(modulus),repeat=3)
                   if sum(x*y for x,y in zip(c,z))%modulus==want}
            assert orbit==fiber
            count+=1
    def H(k):return Q(-1,8) if k%2 else Q(0)
    def C(a,b,e0=Q(0),e=Q(0)):return plan(a,b,(0,0,0),(0,H(a),H(b)),(e0,e,e))
    c,R,g=C(-1,1,0,Q(1,16)); assert g==Q(1,4) and g==2*R
    c,R,g=C(1,12,0,Q(1,52)); assert g==Q(1,2) and g==2*R
    c,R,g=C(1,2,0,Q(1,24)); assert g==Q(1,4) and g==2*R
    assert C(2,4)[2]==0
    assert C(-1,1,Q(1,32),Q(1,32))[1:]==C(1,2,Q(1,32),Q(1,32))[1:]
    assert one_read_phase(1,H(1),Q(1,32),0,Q(1,64))
    assert not one_read_phase(1,H(1),Q(1,8),0,0)
    pair={"provenance":{s:True for s in FLAGS},"candidate_offsets":[-1,1],
          "phase_error_bounds_turns":["0","1/32","1/32"],"rival_phases_turns":[[0,0,0],[0,"-1/8","-1/8"]],
          "measured_phases_turns":[0,"-1/8","-1/8"]}
    assert assess(pair)["compatible_rivals"]==[1] and assess(pair)["guaranteed_two_read_distinction"]
    print("exact discrete orbit/projected-fiber checks:",count)
    print("calibrated-anchor largest common pilot-error bound (strict): symmetric pi/8, one-sided pi/12, wide pi/26")
    print("equal anchor and pilot errors: symmetric and nearest one-sided tolerance both pi/16")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--self-test",action="store_true");a=p.parse_args()
    if a.self_test:selftest()
    else:
        for line in sys.stdin:
            if line.strip():print(json.dumps(assess(json.loads(line)),sort_keys=True))
