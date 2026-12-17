"""Readout-independent scoring. No row selection, inferred durations are not measurements."""
from collections import Counter
from dataclasses import dataclass
import math, json, hashlib
from challenge import DEN, QUESTIONS, N,L,B,need,sha

ARMS=("old","dense")
@dataclass(frozen=True)
class Receipt:
    arm:str
    page:int
    order:int
    slot:int
    packet_hash:str
    reference_hash:str
    wire:bytes

def canon(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False)
def take_json(line,arm):
    need(type(line) is bytes and 0<len(line)<4096 and line.count(b'\n')==1
         and line.endswith(b'\n'),"FRAMING")
    def distinct(pairs):
        d={}
        for key,val in pairs:
            need(key not in d,"DUPLICATE_FIELD"); d[key]=val
        return d
    obj=json.loads(line,object_pairs_hook=distinct)
    need(type(obj) is dict and (canon(obj)+"\n").encode()==line,"NONCANONICAL")
    if obj.get("status")=="UNKNOWN":
        reasons={"EVENT_MATCH_MARGIN","SHIFT_MATCH_MARGIN"}
        if arm=="old":
            reasons|={"NO_STRICT_QUIET_MAJORITY","NO_TWO_LONG_RUNS","PHASE_GRID_INCONSISTENT"}
        need(set(obj)=={"status","reason"} and obj["reason"] in reasons,"UNKNOWN_SCHEMA")
        return obj
    expected={"status","sample","grid","score","event_gap","shift_gap"}
    if arm=="dense": expected.add("measured_stop")
    need(set(obj)==expected and obj["status"]=="ANSWERED","ANSWER_SCHEMA")
    for key in ("grid","sample"):
        v=obj[key]
        need(type(v) is list and len(v)==2 and all(type(a) is int for a in v)
             and 0<=v[0]<v[1]<=N,"INTERVAL")
    for key in ("score","event_gap","shift_gap"):
        need(type(obj[key]) in (int,float) and math.isfinite(obj[key]),"NUMERIC")
    s,e=obj["sample"]
    need(e-s==L and obj["grid"]==[s//B*B,(e+B-1)//B*B],"CLOCK")
    need(0<=obj["score"]<=.20 and obj["event_gap"]>=.25 and obj["shift_gap"]>=.10,"MARGIN")
    if arm=="dense":
        need(type(obj["measured_stop"]) is int and s<obj["measured_stop"]<=N,"MEASURED_END")
    return obj

def order(p,d): return p.order if d==0 else p.order[::-1]
def inventory(pages,main_hashes,banks,receipts):
    need(len(pages)==14 and set(main_hashes)==set(range(14)),"PAGE_COUNT")
    need(set(banks)=={(i,q) for i in range(14) for q in QUESTIONS},"REFERENCE_COUNT")
    need(all(banks[i,'A']==banks[i,'G'] and
             len(set(banks[i,q] for q in "ABC"))==3 for i in range(14)), "REFERENCE_COLLISION")
    need(all(len({banks[i,q] for i,p in enumerate(pages) if p.source==s})==1
             for s in range(9) for q in QUESTIONS),"TWIN_BANK_DISAGREES")
    expected={(arm,i,d,j) for arm in ARMS for i in range(14) for d in (0,1) for j in range(4)}
    out={}
    for r in receipts:
        key=r.arm,r.page,r.order,r.slot
        need(key in expected,"UNEXPECTED_OR_DUPLICATE")
        expected.remove(key)
        q=order(pages[r.page],r.order)[r.slot]
        need(r.packet_hash==main_hashes[r.page] and r.reference_hash==banks[r.page,q],
             "PACKET_OR_QUERY_MISALIGNED")
        out[r.arm,r.page,r.order,q]=take_json(r.wire,r.arm),r.wire
    need(not expected,"MISSING_ROW")
    return out

def unique_overlap(p,q,span,cover=False):
    s,e=span
    found=[(a,b) for a,b in p.windows.values() if max(s,a)<min(e,b)]
    target=p.target(q)
    return target is not None and found==[target] and (not cover or (s<=target[0] and e>=target[1]))

def summary(x):
    if not x: return None
    return {"n":len(x),"exact":x.count(0),"signed_min":min(x),"signed_max":max(x),
            "max_abs":max(map(abs,x)),"signed_sum":sum(x),"abs_sum":sum(map(abs,x)),
            "signed_mean":sum(x)/len(x),"mean_abs":sum(map(abs,x))/len(x)}

def buckets(x):
    return [sum(lo<=abs(v)<=hi for v in x)
            for lo,hi in [(0,0),(1,8),(9,32),(33,64),(65,N)]]

def score(arm,kind,pages,out):
    unit={"positive","absent","positive_answered","unknown_positive","unknown_absent",
          "absent_answered","correct_event","grid_coverage","onset_exact",
          "stop_exact_derived","both_exact_derived","both_within_64_derived",
          "measured_stop_available","measured_stop_exact","measured_both_exact",
          "measured_both_within_64"}
    C=Counter({k:0 for k in unit})
    C.update({k:0 for k in ("order_equal_pages","order_comparison_pages","order_equal_references",
             "gauge_stay_opportunities","correct_gauge_stay","switch_opportunities","correct_switch",
             "twin_opportunities","correct_twin_switch")})
    reasons=Counter()
    patterns=Counter()
    errors={k:[] for k in ("onset","stop_derived","stop_measured")}
    idx=[i for i,p in enumerate(pages) if p.family==kind]
    ans=lambda i,d,q:out[arm,i,d,q][0]
    def hit(i,d,q):
        r=ans(i,d,q)
        return r["status"]=="ANSWERED" and unique_overlap(pages[i],q,r["sample"])
    for i in idx:
        p=pages[i]
        u=Counter({k:0 for k in unit})
        errs={k:[] for k in errors}
        for d in (0,1):
            for q in QUESTIONS:
                a=ans(i,d,q); target=p.target(q); present=bool(target)
                u["positive" if present else "absent"]+=1
                if a["status"]=="UNKNOWN":
                    reasons[a["reason"]]+=1
                    u["unknown_positive" if present else "unknown_absent"]+=1
                    continue
                if not present:
                    u["absent_answered"]+=1
                    continue
                u["positive_answered"]+=1
                s,e=a["sample"]
                dx=s-target[0]; dy=e-target[1]
                errs["onset"].append(dx); errs["stop_derived"].append(dy)
                u["correct_event"]+=int(hit(i,d,q))
                u["grid_coverage"]+=int(unique_overlap(p,q,a["grid"],True))
                u["onset_exact"]+=int(dx==0)
                u["stop_exact_derived"]+=int(dy==0)
                u["both_exact_derived"]+=int(dx==dy==0)
                u["both_within_64_derived"]+=int(max(abs(dx),abs(dy))<=64)
                if "measured_stop" in a:
                    v=a["measured_stop"]-target[1]
                    errs["stop_measured"].append(v)
                    u["measured_stop_available"]+=1
                    u["measured_stop_exact"]+=int(v==0)
                    u["measured_both_exact"]+=int(dx==v==0)
                    u["measured_both_within_64"]+=int(max(abs(dx),abs(v))<=64)
            if p.target("A"):
                C["gauge_stay_opportunities"]+=1
                C["correct_gauge_stay"]+=int(hit(i,d,"A") and hit(i,d,"G") and
                      out[arm,i,d,"A"][1]==out[arm,i,d,"G"][1])
            if p.target("A") and p.target("B"):
                C["switch_opportunities"]+=1
                C["correct_switch"]+=int(hit(i,d,"A") and hit(i,d,"B") and
                      ans(i,d,"A")["sample"]!=ans(i,d,"B")["sample"])
        same=sum(out[arm,i,0,q][1]==out[arm,i,1,q][1] for q in QUESTIONS)
        C["order_comparison_pages"]+=1
        C["order_equal_pages"]+=int(same==4)
        C["order_equal_references"]+=same
        C.update(u)
        for k,vs in errs.items(): errors[k].extend(vs)
        patterns[canon(dict(counts=dict(u),abs_buckets={k:buckets(vs) for k,vs in errs.items()}))]+=1
    if kind=="twins":
        for source in range(5):
            a,b=[i for i in idx if pages[i].source==source]
            for d in (0,1):
                for q in ("A","G","B"):
                    C["twin_opportunities"]+=1
                    C["correct_twin_switch"]+=int(hit(a,d,q) and hit(b,d,q) and
                        ans(a,d,q)["sample"]!=ans(b,d,q)["sample"])
    n,h,z=DEN[kind]
    need(C["positive"]==h and C["absent"]==z and
         C["positive_answered"]+C["unknown_positive"]==h and
         C["absent_answered"]+C["unknown_absent"]==z and sum(patterns.values())==n,
         "ACCOUNTING")
    return {"counts":dict(C),"unknown_by_reason":dict(reasons),
            "error_on_answered_positives":{k:summary(vs) for k,vs in errors.items()},
            "anonymous_unordered_pages":[{"multiplicity":m,**json.loads(pat)}
                                           for pat,m in sorted(patterns.items())]}

def verdict(graded,old_max):
    main=graded["dense"]["twins"]["counts"]
    controls=graded["dense"]["duration_controls"]["counts"]
    old=graded["old"]["twins"]["counts"]
    raw64=old_max<=32 and old["unknown_positive"]==60
    exact=all(main[k]==60 for k in ("correct_event","grid_coverage","onset_exact",
                                   "both_exact_derived","both_within_64_derived"))
    reliability=(main["unknown_absent"]==20 and main["correct_gauge_stay"]==20 and
                 main["correct_switch"]==20 and main["correct_twin_switch"]==30 and
                 main["order_equal_pages"]==10)
    transport=(controls["correct_event"]==12 and controls["onset_exact"]==12 and
               controls["unknown_absent"]==20 and controls["order_equal_pages"]==4 and
               controls["correct_gauge_stay"]==4 and controls["correct_switch"]==2)
    return {"old_segmentation_falsified_on_twins":raw64,
            "fixed_length_synthetic_exact_and_controls":exact and reliability,
            "variable_count_length_synthetic_onset_and_abstention":transport,
            "unconstrained_end_exact_on_fixed":main["measured_both_exact"]==60,
            "unconstrained_end_exact_on_controls":controls["measured_both_exact"]==12,
            "unconstrained_end_within64_on_controls":controls["measured_both_within_64"]==12,
            "physical_or_G2_performance":"UNTESTED","nonpower_attribution":"CLOSED_UNTESTED",
            "training":"NONE","selection":"NONE","scientific_stage_change":False}
