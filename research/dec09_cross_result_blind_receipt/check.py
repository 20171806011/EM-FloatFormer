#!/usr/bin/env python3
"""Synthetic semantic support check. Does not read native packets or train/run a host."""
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
import json


def digest(x):
    return sha256(json.dumps(x,sort_keys=True,separators=(",",":")).encode()).hexdigest()


@dataclass(frozen=True)
class Probe:
    role: str
    boundary: str
    locator: str
    scope: tuple


@dataclass(frozen=True)
class World:
    target: str
    reports: dict


# Worlds carry audited finite fixture truth, never the chosen world's truth
# inside the predictor's visible old packet. Locations are synthetic.
plans={
    "gain":{
        "edit": Probe("referee","parent","W1:[0,4)",("power_gain","1/6","1/8","W2 unchanged")),
        "clamp": Probe("referee","parent","W1:[0,4)",("power_gain","1/6","1/6","W2 unchanged")),
    },
    "route":{
        "disagree": Probe("calibration","cohort","A=-B,C!=D",("population","independent Y","paired epoch")),
        "agree": Probe("calibration","cohort","A=-B,C=D",("population","independent Y","paired epoch")),
    },
    "coherent":{
        "even": Probe("calibration","parent","interface:upper/lower",("complex relative only","carrier held")),
        "real": Probe("calibration","parent","interface:upper/carrier",("real first harmonic","carrier held")),
        "imag": Probe("calibration","parent","interface:upper/carrier",("imag first harmonic","carrier held")),
    },
}
worlds={
    "gain":[World("direct",{"edit":"1/56","clamp":"1/56"}),
            World("gain_only",{"edit":"1/56","clamp":"0"})],
    "route":[World("right",{"disagree":"-1/4","agree":"+1/4"}),
             World("left",{"disagree":"-1/4","agree":"-1/4"})],
    "coherent":[World(f"{value}/36",{"even":even,"real":r,"imag":i})
                for value,even,r,i in [(10,"+1","+1","0"), (2,"+1","-1","0"),
                                       (8,"-1","0","+1"), (4,"-1","0","-1")]]
}


def condition(domain, selected):
    table=defaultdict(set)
    for w in worlds[domain]:
        table[tuple(w.reports[k] for k in selected)].add(w.target)
    return dict(table)


def serialized(table):
    return [[list(k),sorted(v)] for k,v in sorted(table.items())]


def refusal(msg):
    raise ValueError(msg)


class Episode:
    def __init__(self, domain, actual):
        self.domain=domain
        self.actual=actual  # Synthetic referee-private; prepare() never uses it.
        self.epoch="SYNTH-old-epoch"
        self.parent="SYNTH-parent"
        self.cohort="SYNTH-matched-population"
        self.packet=digest(["synthetic-sealed-old-record",domain])
        # No world label, gain triplet, candidate sign or audit outcome.
        self.visible={"packet":self.packet,"question":domain,"status":"locked"}

    def prepare(self, selected):
        forecast=serialized(condition(self.domain,selected))
        return {"visible":dict(self.visible),"selected":list(selected),
                "forecast":forecast}

    def synthetic_reveal(self, key):
        p=plans[self.domain][key]
        return {"key":key,"role":p.role,"boundary":p.boundary,"locator":p.locator,
                "scope":list(p.scope),"packet":self.packet,"when":3,
                "binding":(self.parent+":"+self.epoch if p.boundary=="parent" else self.cohort),
                "value":self.actual.reports[key]}

    def validate(self, declaration, seal, receipts):
        # Seal must be locked before any read in this fixture. This is a
        # conformance check, not a timestamp authority or authentication API.
        if set(declaration)!={"visible","selected","forecast"}:
            refusal("UNDECLARED_PRE_REVEAL_FIELD")
        if seal!={"tick":2,"digest":digest(declaration)} or declaration["visible"]!=self.visible:
            refusal("UNBOUND_PRE_REVEAL")
        keys=declaration["selected"]
        if len(keys)!=len(set(keys)) or not keys or any(k not in plans[self.domain] for k in keys):
            refusal("UNKNOWN_OR_REPEATED_PROBE")
        for p in receipts:
            if not isinstance(p,dict) or set(p)!={"key","role","boundary","locator","scope",
                                                 "packet","when","binding","value"}:
                refusal("MALFORMED_RECEIPT")
        if tuple(v["key"] for v in receipts)!=tuple(keys):
            refusal("MISSING_OR_UNPLANNED_OBSERVATION")
        reference=condition(self.domain,keys)
        if declaration["forecast"]!=serialized(reference):
            refusal("UNSUPPORTED_PRE_REVEAL_FORECAST")
        for p in receipts:
            expected=self.synthetic_reveal(p["key"])
            if p["when"]<=seal["tick"] or p["packet"]!=self.packet:
                refusal("READ_BEFORE_SEAL_OR_WRONG_PACKET")
            if p["boundary"]!=expected["boundary"] or p["binding"]!=expected["binding"]:
                refusal("PARENT_OR_COHORT_MISMATCH")
            if p["role"]!=expected["role"]:
                refusal("REFERENCE_AS_BUSINESS_READ")
            if p["scope"]!=expected["scope"] or p["locator"]!=expected["locator"]:
                refusal("WRONG_PHYSICAL_SCOPE_OR_LOCATOR")
            if p["value"]!=expected["value"]:
                refusal("RECEIPT_VALUE_NOT_REPRODUCED")
            if p != expected:
                refusal("UNATTESTED_RECEIPT_FIELD")
        remaining=reference[tuple(v["value"] for v in receipts)]
        return remaining


def seal(plan):
    return {"tick":2,"digest":digest(plan)}


missing={
    "gain":"same-parent fixed-gain replacement",
    "route":"independent agreement-branch population truth",
    "coherent":"paired first-harmonic quadratures",
}


def judge_label(domain, remaining, claim):
    """Referee only: a singleton must be forced, not merely match the actual world."""
    expected=({"answer":None,"need":missing[domain]} if len(remaining)>1
              else {"answer":next(iter(remaining)),"need":None})
    if claim!=expected:
        refusal("LUCKY_OR_UNSOURCED_LABEL")
    return "SUPPORTED_ABSTENTION" if expected["answer"] is None else "SUPPORTED_SINGLETON"


def check_panel(domain, old, upgraded):
    # Same old view for every hidden world, not a test of any real encoding.
    sessions=[Episode(domain,v) for v in worlds[domain]]
    assert len({digest(s.visible) for s in sessions})==1
    m,n={},{}
    for e in sessions:
        record=e.prepare(old)
        result=e.validate(record,seal(record),[e.synthetic_reveal(k) for k in old])
        assert len(result)>1
        first=tuple(sorted(result))
        assert judge_label(domain,result,{"answer":None,"need":missing[domain]})=="SUPPORTED_ABSTENTION"
        try:
            judge_label(domain,result,{"answer":e.actual.target,"need":None})
        except ValueError as err:
            assert str(err)=="LUCKY_OR_UNSOURCED_LABEL"
        else:
            raise AssertionError("lucky actual label escaped abstention")
        m[str(first)] = e.actual.target in result
        record=e.prepare(upgraded)
        result=e.validate(record,seal(record),[e.synthetic_reveal(k) for k in upgraded])
        assert result=={e.actual.target}
        assert judge_label(domain,result,{"answer":e.actual.target,"need":None})=="SUPPORTED_SINGLETON"
        n[e.actual.target]=True
    assert all(m.values()) and len(n)==len(sessions)
    print(f"{domain}: supported abstention {old} -> {sorted(m)}; resolving {upgraded} -> {sorted(n)}")


def rejected(label, e, plan, change, reason):
    s=seal(plan)
    rec=[e.synthetic_reveal(k) for k in plan["selected"]]
    change(plan,rec)
    try:
        e.validate(plan,s if label=="postseal-edit" else seal(plan),rec)
    except ValueError as ex:
        assert str(ex)==reason,(label,ex)
    else:
        raise AssertionError(f"false pass: {label}")


def attacks():
    e=Episode("gain",worlds["gain"][0])
    rejected("lucky",e,e.prepare(["edit"]),
             lambda p,r:p.update(forecast=[[["1/56"],["direct"]]]),
             "UNSUPPORTED_PRE_REVEAL_FORECAST")
    rejected("postseal-edit",e,e.prepare(["edit"]),
             lambda p,r:p.update(selected=["clamp"]),"UNBOUND_PRE_REVEAL")
    rejected("gain-pollution",e,e.prepare(["clamp"]),
             lambda p,r:r[0].update(scope=["power_gain","1/6","1/8","W2 unchanged"]),
             "WRONG_PHYSICAL_SCOPE_OR_LOCATOR")
    rejected("bad-epoch",e,e.prepare(["clamp"]),
             lambda p,r:r[0].update(binding=e.parent+":elsewhere"),"PARENT_OR_COHORT_MISMATCH")
    rejected("meta-peek",e,e.prepare(["clamp"]),
             lambda p,r:p.update(candidate_id=e.actual.target),"UNDECLARED_PRE_REVEAL_FIELD")
    e=Episode("route",worlds["route"][0])
    rejected("calibration-as-live",e,e.prepare(["agree"]),
             lambda p,r:r[0].update(role="business"),"REFERENCE_AS_BUSINESS_READ")
    e=Episode("coherent",worlds["coherent"][0])
    rejected("pair-as-complex-phase",e,e.prepare(["even"]),
             lambda p,r:r[0].update(locator="interface:upper/carrier"),"WRONG_PHYSICAL_SCOPE_OR_LOCATOR")
    rejected("before-freeze",e,e.prepare(["even"]),
             lambda p,r:r[0].update(when=1),"READ_BEFORE_SEAL_OR_WRONG_PACKET")
    rejected("missing",e,e.prepare(["real","imag"]),
             lambda p,r:r.pop(),"MISSING_OR_UNPLANNED_OBSERVATION")
    rejected("invalid",e,e.prepare(["real"]),
             lambda p,r:r[0].pop("role"),"MALFORMED_RECEIPT")
    print("10 false passes rejected: lucky specificity, altered seal, gain mismatch, epoch, cue, wrong role, wrong phase scope, early read, missing, malformed")


def score_business(e, plan, lock, received):
    if len(received)!=1:
        refusal("ONE_LIVE_READ_BUDGET")
    z=received[0]
    if (set(z)!={"arm","sign","tick","parent","epoch"} or z["arm"]!=plan["arm"]
        or z["tick"]<=plan["tick"] or z["parent"]!=e.parent or z["epoch"]!=e.epoch
        or z["sign"] not in (-1,1) or lock!=digest(plan) or plan["packet"]!=e.packet):
        refusal("UNBOUND_LIVE_READ")
    return plan["if_plus" if z["sign"]==1 else "if_minus"]


def chosen_one_read():
    # Audit results are now independently supplied calibration values,
    # not part of the ordinary parent input or a deployed sensor report.
    checks=0
    for w in worlds["route"]:
        e=Episode("route",w)
        pre=e.prepare(["disagree","agree"])
        certified=[e.synthetic_reveal(k) for k in pre["selected"]]
        decision=e.validate(pre,seal(pre),certified)
        assert len(decision)==1
        arm=next(iter(decision))
        q=next(r["value"] for r in certified if r["key"]=="agree")
        # From (/+1/4,-1/4) the right is positively reliable; for
        # (-1/4,-1/4) the left is negatively reliable (b293898).
        polarity=1 if q=="+1/4" else -1
        for old in [-1,1]:
            plan={"packet":e.packet,"arm":arm,"tick":4,
                  "if_minus":-polarity,"if_plus":polarity,"prior":old}
            commitment=digest(plan)
            for new in [-1,1]:
                received=[{"arm":arm,"sign":new,"tick":5,"parent":e.parent,"epoch":e.epoch}]
                result=score_business(e,plan,commitment,received)
                assert result==new*polarity
                assert (result!=old)==(new*polarity!=old)
                checks+=1
    for contaminated,reason in [(received+received,"ONE_LIVE_READ_BUDGET"),
                                ([dict(received[0],arm="unchosen")],"UNBOUND_LIVE_READ")]:
        try:
            score_business(e,plan,commitment,contaminated)
        except ValueError as err:
            assert str(err)==reason
        else:
            raise AssertionError("contaminated live input accepted")
    print(f"Q8: {checks} sealed conditional answers; duplicate/unchosen signs rejected; calibration not a live read")


if __name__=="__main__":
    check_panel("gain",["edit"],["clamp"])
    check_panel("route",["disagree"],["disagree","agree"])
    check_panel("coherent",["even"],["real","imag"])
    attacks()
    chosen_one_read()
    print("SIMULATION SEMANTICS ONLY; native Stage10: GATE1_STOP; actual reader evidence use: NOT_TESTED")
