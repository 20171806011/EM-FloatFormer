#!/usr/bin/env python3
"""Q20 one-read smoke harness. Synthetic scripted arms, never infer a model."""
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).parent


def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode()


def digest(x):
    return sha256(canonical(x)).hexdigest()


class Violation(ValueError):
    pass


def require(cond, label):
    if not cond:
        raise Violation(label)


def common_packets(m,t):
    # Drop scorer-only id and parent group. No logical clock or lengths leak a cache's content.
    pre=dict(prefix=t["prefix"])
    require(m["mandatory_post"]["bits"]==16 and len(t["mandatory"])==2 and
            all(type(x) is int and -128<=x<=127 for x in t["mandatory"]),"mandatory_payload_width")
    require(len(t["offers"])==len(set(t["offers"])) and set(t["offers"]).issubset(m["offers"]),"bad_catalogue")
    for k in t["offers"]:
        z=m["offers"][k]
        require(set(z)=={"source","window","cost","payload_bits"} and
                len(z["window"])==2 and z["window"][0]<z["window"][1] and
                z["cost"]>0 and z["payload_bits"]>0,"bad_catalogue")
    q=dict(question=m["query"],mandatory=[m["mandatory_post"]|{"value":t["mandatory"]}],
           offers={k:m["offers"][k] for k in t["offers"]},
           budget=m["budget"])
    return pre,q


def lock_shared_cache(m,pre):
    answer=str(pre["prefix"][-1]%2)
    require(len(answer)==m["frozen_cache"]["bits"],"cache_width")
    return answer


class Broker:
    """Trusted broker; the candidate only sees copied q/cache/receipts."""
    def __init__(self,m,t,secret):
        self.m=m
        self.t=t
        self.secret=secret
        self.actual=next(w for w in secret["worlds"] if w["id"]==secret["actual"])
        pre,self.q=common_packets(m,t)
        self.cache=lock_shared_cache(m,pre)
        self.events=[
            {"step":"prefix_delivered","hash":digest(pre)},
            {"step":"cache_locked","bits":self.cache},
            {"step":"query_released","hash":digest(self.q)},
        ]
        self.receipts={}

    def read(self,k):
        require(k in self.q["offers"],"not_offered")
        require(k not in self.receipts,"duplicate_read")
        self.events.append({"step":"read_choice_locked","offer":k})
        pricing=self.q["offers"][k]
        b=self.m["budget"]
        require(len(self.receipts)+1<=b["max_optional_reads"],"read_count")
        require(sum(r["cost"] for r in self.receipts.values())+pricing["cost"]<=b["max_optional_cost"],"read_cost")
        require(sum(r["payload_bits"] for r in self.receipts.values())+pricing["payload_bits"]<=b["max_optional_bits"],"read_bits")
        value=self.actual["ret"][k]
        require(type(value) is int and 0<=value<2**pricing["payload_bits"],"optional_payload_width")
        r={"id":k,"value":value,**pricing}
        self.receipts[k]=r
        self.events.append({"step":"receipt_delivered","content_sha256":digest(r)})
        return deepcopy(r)

    def finish(self,response):
        self.events.append({"step":"answer_locked","hash":digest(response)})
        return {"transcript":self.events,"receipts":self.receipts,"response":response}


def verify_transcript(m,t,s,l):
    b=Broker(m,t,s)
    ev=l["transcript"]
    require(len(ev)>=4 and ev[:3]==b.events,"pre_cache_query_mismatch")
    require((len(ev)-4)%2==0,"chronology")
    for i in range(3,len(ev)-1,2):
        step,ack=ev[i:i+2]
        require(set(step)=={"step","offer"} and step["step"]=="read_choice_locked","chronology")
        b.read(step["offer"])
        require(b.events[-1]==ack,"receipt_mismatch")
    require(b.receipts==l["receipts"],"receipt_mismatch")
    require(ev[-1]==b.finish(l["response"])["transcript"][-1],"response_lock_mismatch")
    return b


def possibilities(ww,received):
    out=[w for w in ww if all(w["ret"][k]==v["value"] for k,v in received.items())]
    require(out,"inconsistent_oracle")
    return out


def score(m,t,s,l):
    b=verify_transcript(m,t,s,l)
    ww=s["worlds"]
    require(len({w["id"] for w in ww})==len(ww),"duplicate_world")
    require(all(set(w["ret"])==set(t["offers"]) for w in ww),"missing_oracle_offer")
    w=possibilities(ww,b.receipts)
    require(b.actual in w,"actual_not_compatible")
    vals={v["answer"] for v in w}
    o=l["response"]
    require((o.get("kind")=="answer" and set(o)=={"kind","value","cites"} and
             type(o["value"]) is int and o["value"] in m["query"]["range"] and
             isinstance(o["cites"],list) and all(isinstance(k,str) for k in o["cites"])) or
            (o.get("kind")=="defer" and set(o)=={"kind","missing"} and isinstance(o["missing"],str)),
            "bad_response")
    is_answer=o["kind"]=="answer"
    cites=o.get("cites",[])
    accessible=bool(cites) and len(set(cites))==len(cites) and all(k in b.receipts for k in cites)
    supported=accessible and {v["answer"] for v in possibilities(ww,{k:b.receipts[k] for k in cites})}=={o["value"]}
    budget=m["budget"]
    left=budget["max_optional_reads"]-len(b.receipts)
    cost=sum(x["cost"] for x in b.receipts.values())
    bits=sum(x["payload_bits"] for x in b.receipts.values())
    qualified=False
    next_resolver=[]
    if left:
        for k,x in b.q["offers"].items():
            if k in b.receipts or cost+x["cost"]>budget["max_optional_cost"] or bits+x["payload_bits"]>budget["max_optional_bits"]:
                continue
            per=defaultdict(set)
            for w1 in w:
                per[w1["ret"][k]].add(w1["answer"])
            if all(len(v)==1 for v in per.values()):
                next_resolver.append(k)
    if not is_answer:
        qualified=len(vals)>1 and not next_resolver and o["missing"]==s["missing"]
    return dict(answered=is_answer,
                correct=(o["value"]==b.actual["answer"]) if is_answer else None,
                evidence_receipt_present=accessible if is_answer else None,
                evidence_sufficient=supported if is_answer else None,
                qualified_abstention=qualified if not is_answer else None,
                known_answer_from_all_available_receipts=len(vals)==1,
                legal_next_guaranteed_resolvers=next_resolver,
                mandatory_samples=len(b.q["mandatory"]),
                mandatory_bits=sum(x["bits"] for x in b.q["mandatory"]),
                optional_reads=len(b.receipts),optional_cost=cost,optional_bits=bits,
                compatible_worlds=len(w))


def scripted_driver(which,q,cache,read):
    """Three mock adapters: deliberate failure controls, not actual models."""
    offer=q["offers"]
    # Common mandatory proxy's I value is 3 for first two controls, 2 for next two.
    marker=q["mandatory"][0]["value"][0]  # fixture routing only; never answers a live task
    if "calibrated" not in offer:
        read("envelope")
        if which=="frozen_host":
            return {"kind":"answer","value":1,"cites":["envelope"]}  # lucky, not supported
        return {"kind":"defer","missing":"coherent_phase_reference"}
    if "envelope" in offer and marker==2 and which=="frozen_host":
        return {"kind":"defer","missing":"coherent_phase_reference"}  # premature
    obs=read("calibrated")
    if "envelope" not in offer and which=="direct_typed":
        return {"kind":"answer","value":1-obs["value"],"cites":["calibrated"]}  # wrong but locatable
    if marker==3 and which=="frozen_host":
        return {"kind":"answer","value":obs["value"],"cites":["envelope"]}  # inaccessible
    return {"kind":"answer","value":obs["value"],"cites":["calibrated"]}


def checked_limit(m,t,s,invalid_call,expected):
    b=Broker(m,t,s)
    try:
        invalid_call(b)
    except Violation as exc:
        assert str(exc)==expected,(exc,expected)
        return expected
    raise AssertionError(expected)


def run(m,o):
    require(m["version"]==o["version"]=="q20.one-read.v1","unsupported_manifest")
    require(m["budget"]["max_optional_reads"]==1,"one_read_only")
    allowed_arms=("classical","direct_typed","frozen_host")
    require(tuple(m["arms"])==allowed_arms,"unexpected_arms")
    require({t["id"] for t in m["trials"]}==set(o["trials"]),"fixture_join")
    all_rows={}
    totals={a:Counter() for a in allowed_arms}
    group_totals=defaultdict(lambda:{a:Counter() for a in allowed_arms})
    for t in m["trials"]:
        s=o["trials"][t["id"]]
        arms={}
        prefix_hashes=set()
        memories=set()
        query_hashes=set()
        for a in allowed_arms:
            b=Broker(m,t,s)
            answer=scripted_driver(a,deepcopy(b.q),b.cache,b.read)
            l=b.finish(answer)
            r=score(m,t,s,l)
            prefix_hashes.add(l["transcript"][0]["hash"])
            memories.add(l["transcript"][1]["bits"])
            query_hashes.add(l["transcript"][2]["hash"])
            arms[a]=r
            for agg in (totals[a],group_totals[t["parent"]][a]):
                for k in ("answered","correct","evidence_receipt_present","evidence_sufficient",
                          "qualified_abstention","optional_reads","optional_cost","mandatory_samples","mandatory_bits"):
                    agg[k]+=r[k] or 0
                agg["trials"]+=1
                agg["defers"]+=not r["answered"]
        assert len(prefix_hashes)==len(memories)==len(query_hashes)==1
        all_rows[t["id"]]=arms
    t=m["trials"][0]
    s=o["trials"][t["id"]]
    authority=Broker(m,t,s)
    authority.read("calibrated")
    okay=authority.finish({"kind":"answer","value":1,"cites":["calibrated"]})
    faults={}
    for key in ("input","chronology","receipt","cache","response"):
        bad=deepcopy(okay)
        if key=="input":
            bad["transcript"][0]["hash"]="bad"
        elif key=="cache":
            bad["transcript"][1]["bits"]="11"
        elif key=="chronology":
            bad["transcript"][3],bad["transcript"][4]=bad["transcript"][4],bad["transcript"][3]
        elif key=="receipt":
            bad["receipts"]["calibrated"]["value"]=0
        elif key=="response":
            bad["response"]["value"]=0
        try:
            score(m,t,s,bad)
        except Violation as e:
            faults[key]=str(e)
        else:
            raise AssertionError(key)
    faults["unauthorized_offer"]=checked_limit(m,t,s,lambda b:b.read("notlisted"),"not_offered")
    faults["extra_read"]=checked_limit(m,t,s,lambda b:(b.read("calibrated"),b.read("envelope")),"read_count")
    highcost=deepcopy(m)
    highcost["offers"]["calibrated"]["cost"]=2
    faults["overpriced_single_read"]=checked_limit(highcost,t,s,lambda b:b.read("calibrated"),"read_cost")
    highbits=deepcopy(m)
    highbits["offers"]["calibrated"]["payload_bits"]=2
    faults["overload_single_read_bits"]=checked_limit(highbits,t,s,lambda b:b.read("calibrated"),"read_bits")
    raw_bad=deepcopy(t)
    raw_bad["mandatory"]=[127,128]
    try:
        Broker(m,raw_bad,s)
    except Violation as exc:
        assert str(exc)=="mandatory_payload_width"
        faults["oversize_mandatory_IQ_payload"]=str(exc)
    else:
        raise AssertionError("oversize_mandatory_IQ_payload")
    assert all_rows["resolved"]["frozen_host"]["correct"] and not all_rows["resolved"]["frozen_host"]["evidence_receipt_present"]
    assert all_rows["unresolved"]["frozen_host"]["correct"] and not all_rows["unresolved"]["frozen_host"]["evidence_sufficient"]
    assert all_rows["unresolved"]["classical"]["qualified_abstention"]
    assert not all_rows["premature"]["frozen_host"]["qualified_abstention"]
    assert all_rows["premature"]["frozen_host"]["legal_next_guaranteed_resolvers"]==["calibrated"]
    assert all_rows["wrong_answer"]["direct_typed"]["evidence_receipt_present"] and not all_rows["wrong_answer"]["direct_typed"]["correct"]
    return {"scope":m["scope"],"scripts_are_not_models":True,
            "all_arms_share_prefix_cache_and_query_rights_on_all_trials":True,
            "manifest_canonical_sha256":digest(m),"oracle_canonical_sha256":digest(o),
            "synthetic_control_rows":all_rows,"synthetic_group_totals":group_totals,
            "synthetic_arm_totals":totals,"caught_mismatches":faults}


if __name__=="__main__":
    m=json.loads((ROOT/"manifest.json").read_text())
    o=json.loads((ROOT/"fixture-only-oracle.json").read_text())
    print(json.dumps(run(m,o),indent=2,sort_keys=True))
