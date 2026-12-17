"""Whole-window energy break-even with paired request IDs; no meter emulation."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

PIN="a129d2a880877aeb3e976baa2318133cd8d7488c13bf8279ac7b51284d0b767f"

def frac(x):
    return None if x is None else str(x)

def counts(n,c,t):
    if not (0<=c<=n and 0<=t<=n):
        raise ValueError("marginal count out of range")
    return max(0,c+t-n),min(c,t)

def pct(x):
    return round(float(100*x),5)

def replay(path):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:
        raise ValueError("prior results JSON hash mismatch")
    data=json.loads(raw)
    out={}
    for lag,s in data["results"].items():
        for who,row in s.items():
            n=29*data["counts"][who]["opportunities"]
            nr,common,shape=(row[i]["panels_correct"] for i in
                ("learned_no_read","learned_common_direction","shaped_real"))
            late=(n+99)//100
            out[who+"/"+lag]=dict(n=n,no_read=nr,common=common,shaped=shape,
                common_over_no_read_nondeadline_headroom_pct=pct(F(common,nr)-1),
                shaped_over_no_read_nondeadline_headroom_pct=pct(F(shape,nr)-1),
                shaped_over_common_nondeadline_headroom_pct=pct(F(shape,common)-1),
                shaped_over_common_robust_headroom_pct_if_at_most_ceil_1pct_late=
                    pct(F(max(0,shape-late),common)-1),
                equal_energy_max_shaped_late_panels_for_guaranteed_strict_win=shape-common-1)
    return out

def trace(d,require_evidence):
    def run(policy):
        if F(str(policy["whole_window_joules"]))<=0:
            raise ValueError("whole measurement window energy must be positive")
        rows={}
        for q in policy["requests"]:
            i=q["id"]
            if i in rows:
                raise ValueError("duplicate request ID")
            offered,deadline=q["offered_ns"],q["deadline_ns"]
            finished=q["finish_ns"]
            if deadline<offered or (finished is not None and finished<offered):
                raise ValueError("time ordering error")
            correct=q["correct"] is True
            attributed=q.get("evidence_correct") is True or not require_evidence
            if require_evidence and finished is not None and type(q.get("evidence_correct")) is not bool:
                raise ValueError("evidence correctness must be labeled on every completion")
            rows[i]=((offered,deadline), finished is not None,
                finished is not None and correct, finished is not None and finished<=deadline,
                finished is not None and correct and attributed and finished<=deadline)
        return F(str(policy["whole_window_joules"])),rows
    e0,a=run(d["baseline"]); e1,b=run(d["candidate"])
    if not a or {k:v[0] for k,v in a.items()}!={k:v[0] for k,v in b.items()}:
        raise ValueError("nonempty identical offered IDs and schedule required")
    vals=[]
    for energy,r in ((e0,a),(e1,b)):
        c,correct,t,j=[sum(x[k] for x in r.values()) for k in range(1,5)]
        vals.append(dict(offered=len(r),completed=c,correct=correct,on_time=t,qualifying=j,
            joules_per_qualifying=frac(energy/j if j else None)))
    j0,j1=[v["qualifying"] for v in vals]
    wins=sum(b[i][4] and not a[i][4] for i in a)
    losses=sum(a[i][4] and not b[i][4] for i in a)
    return dict(baseline=vals[0],candidate=vals[1],qualifying_gains=wins,qualifying_losses=losses,
                strictly_improves=e1*j0<e0*j1 if (j0 and j1) else None)

def selftest():
    # Same marginals; reverse only the correctness/deadline overlap.
    def arm(energy, overlap):
        return dict(whole_window_joules=energy,requests=[
            dict(id=str(i),offered_ns=i*100,deadline_ns=i*100+10,
                 finish_ns=i*100+(20 if (i<5 if overlap else 5<=i<10) else 5),
                 correct=i>=5,evidence_correct=i>=5)
            for i in range(100)])
    a=trace(dict(baseline=arm(100,True),candidate=arm(97,False)),True)
    b=trace(dict(baseline=arm(100,False),candidate=arm(97,True)),True)
    assert a["strictly_improves"] is False and b["strictly_improves"] is True
    assert (a["baseline"]["correct"],a["baseline"]["on_time"])==(95,95)
    assert (a["candidate"]["correct"],a["candidate"]["on_time"])==(95,95)
    checked=0
    for n in range(1,31):
        for c in range(n+1):
            for t in range(n+1):
                lo,hi=counts(n,c,t)
                for j in range(n+1):
                    assert (lo<=j<=hi)==(min(j,c-j,t-j,n-c-t+j)>=0)
                    checked+=1
    return dict(finite_overlap_cases=checked,
        three_pct_less_energy_worst_ratio=str(F(97*95,100*90)),
        three_pct_less_energy_best_ratio=str(F(97*90,100*95)))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument("--prior"); g.add_argument("--trace")
    p.add_argument("--require-evidence",action="store_true")
    args=p.parse_args()
    print(json.dumps(dict(replay=replay(args.prior),self_test=selftest()) if args.prior else
        trace(json.loads(Path(args.trace).read_text()),args.require_evidence),indent=2,sort_keys=True))
