#!/usr/bin/env python3
from collections import Counter
from fractions import Fraction as F
from itertools import product
from json import dumps

T=8
m=4
cap=5
lower=F(1,2)
upper=F(2)
inc={0:F(1,2),1:F(3,2)}
records=list(product((0,1),repeat=T))

def monitor(read, adaptive, enforce_cap):
    paid=[]
    stopped=False
    alarm=None
    kind=None
    for start in range(0,T,m):
        lr=F(1)
        for i in range(start,start+m):
            v=read(i)
            paid.append((i,v))
            lr*=inc[v]
            if lr>=upper:
                alarm=i
                kind="cross_up"
                stopped=True
                break
            if enforce_cap and len(paid)==cap:
                alarm=i
                kind="cap"
                stopped=True
                break
            if adaptive and lr<=lower:
                break
        if stopped:
            break
    return tuple(paid),alarm,kind

def law(taus, adaptive, enforce_cap):
    out=Counter()
    for word in records:
        path=monitor(word.__getitem__,adaptive,enforce_cap)
        p=F(1)
        for i,v in enumerate(word):
            r=F(3,4) if i>=taus else F(1,2)
            p*=r if v else 1-r
        out[path]+=p
    assert sum(out.values())==1
    return out

def bounds(Tau, adaptive, enforce_cap):
    c0,c1=(law(t,adaptive,enforce_cap) for t in (T,Tau))
    assert c0.keys()==c1.keys()
    for (reads,alarm,kind),p0 in c0.items():
        p1=c1[reads,alarm,kind]
        predicted=F(1)
        for t,v in reads:
            if t>=Tau: predicted*=inc[v]
        assert p1==p0*predicted
        # Flipping every unbought potential score cannot change a realized path.
        word=[0]*T
        used=set()
        for pos,v in reads:
            word[pos]=v
            used.add(pos)
        assert monitor(word.__getitem__,adaptive,enforce_cap)==(reads,alarm,kind)
        word=[v if pos in used else 1-v for pos,v in enumerate(word)]
        assert monitor(word.__getitem__,adaptive,enforce_cap)==(reads,alarm,kind)
    measure=lambda c,criterion: sum((p for record,p in c.items() if criterion(*record)),F(0))
    mean0=sum((len(r[0])*p for r,p in c0.items()),F(0))
    return {"history_count":len(c0),"mean_paid_under_null":str(mean0),
      "null_alarm":str(measure(c0,lambda r,a,k:a is not None)),
      "null_budget_cap_alarm":str(measure(c0,lambda r,a,k:k=="cap")),
      "timely_window_alarm":str(measure(c1,lambda r,a,k:a is not None and Tau<=a<Tau+m)),
      "max_paid":max(len(r[0]) for r in c0)}

if __name__=="__main__":
    result={ "capped_adaptive":bounds(4,True,True),
             "uncapped_adaptive":bounds(4,True,False),
             "fixed_calendar":bounds(4,False,False)}
    assert result["capped_adaptive"]["max_paid"]==cap
    assert F(result["capped_adaptive"]["null_budget_cap_alarm"])>0
    assert F(result["uncapped_adaptive"]["mean_paid_under_null"]) < F(result["fixed_calendar"]["mean_paid_under_null"])
    assert result["fixed_calendar"]["max_paid"]==T
    print(dumps(result,indent=2))
