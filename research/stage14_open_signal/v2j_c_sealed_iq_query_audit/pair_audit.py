"""Independent shortest pair, public readout and raw scoring never in one process.

Trusted orchestration alone opens reproducible raw case generator and sealed
packets. Decoder sees prefix before READY and only the request thereafter.
"""
import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import struct
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from decoder_cell import launch, PREFIX

SIDE=("same","inverted")
REFS=((0,1048576),(0,1048833),(256,1048832))
ASK_A={"ask":"support","polarity":"same"}
ASK_B={"ask":"support","polarity":"inverted"}
BASE=[{"ask":"order"},ASK_A,ASK_B,{"ask":"relative","polarity":"same"},
      {"ask":"relative","polarity":"inverted"}]
CLOCK_BASE=("baseline","shifted","gauge")


def need(ok,label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(o):
    return json.dumps(o,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def unique(raw):
    def pairs(xs):
        got=dict(xs)
        need(len(got)==len(xs),"duplicate result field")
        return got
    return json.loads(raw,object_pairs_hook=pairs)


def inspect_raw(blob):
    """Independent literal time-domain support and integer coherence check."""
    need(len(blob)==8192*8,"original raw page ABI")
    raw=tuple(struct.iter_unpack("<ff",blob))
    need(all(math.isfinite(a) and math.isfinite(b) and int(a)==a and int(b)==b for a,b in raw),
         "independent exact integer input domain")
    rows=[(int(a),int(b)) for a,b in raw]
    power=[a*a+b*b for a,b in rows]
    starts=[]
    for n in range(8192):
        if power[n] and (n==0 or not power[n-1]):
            starts.append(n)
    ends=[n for n in range(1,8193) if power[n-1] and (n==8192 or not power[n])]
    need(len(starts)==len(ends)==3 and all(b-a==128 for a,b in zip(starts,ends,strict=True)),
         "raw waveform has not resolved into three coherent supports")
    x,y,z=[rows[a:b] for a,b in zip(starts,ends,strict=True)]
    signs={}
    for k,v in (("first",x),("last",z)):
        same=all(a==c and b==d for (a,b),(c,d) in zip(v,y,strict=True))
        anti=all(a==-c and b==-d for (a,b),(c,d) in zip(v,y,strict=True))
        dot=sum(a*c+b*d for (a,b),(c,d) in zip(v,y,strict=True))
        need(same is (dot>0) and anti is (dot<0) and same!=anti,"not a signed pilot copy")
        signs["same" if same else "inverted"]=starts[0 if k=="first" else 2]
    need(set(signs)==set(SIDE),"ambiguous pilot polarity")
    return dict(start=signs,anchor=starts[1]),power


def truth(state,query):
    m=query["ask"]
    if m=="order":
        return "same_first" if state["start"]["same"]<state["start"]["inverted"] else "inverted_first"
    n=state["start"][query["polarity"]]
    if m=="support":
        return [n,n+128]
    if m=="relative":
        return n-state["anchor"]
    if m=="clock":
        local,global_=query["ref"]
        return [global_+n-local,global_+n-local+128]
    raise ValueError("unregistered raw decoding target")


def shapes(q,a):
    if q["ask"]=="order":
        return type(a) is str and a in ("same_first","inverted_first")
    if q["ask"]=="relative":
        return type(a) is int
    return type(a) is list and len(a)==2 and all(type(z) is int for z in a) and a[0]<a[1]


def episode(label,packet,raw_state,public_decoder,work):
    rec=dict(packets_compared=1,case=label,ordinary_full116_one_page_bytes=PREFIX,
             independent_raw_resolver="literal nonzero runs + exact sign correlation",
             phases={},references={},decision_protocol="six independent stateless children reuse one stored prefix")
    bytes_seen=[]
    decoder_hash=digest(public_decoder.read_bytes())
    native_hash=digest(packet.read_bytes())
    prefix_reads=[]
    def ask(tag,queries):
        raw=canonical({"queries":queries})+b"\n"
        f=work/f"{label}-{tag}.json"
        f.write_bytes(raw)
        stream,iso=launch(public_decoder,packet,f)
        need(iso["decoder_source_sha256"]==decoder_hash and iso["prefix_before_READY_sha256"]==native_hash
             and iso["late_request_bytes"]==len(raw) and iso["late_request_sha256"]==digest(raw),
             "unexpected state or frontend rewrite")
        prefix_reads.append(iso["prefix_before_READY_sha256"])
        result=unique(stream)
        qtruth=[truth(raw_state,q) for q in queries]
        status=result["status"]
        if status=="ANSWERED":
            r=result["answers"]
            need(type(r) is list and len(r)==len(queries)
                 and all(shapes(q,a) for q,a in zip(queries,r,strict=True)),
                 "malformed readout")
            fallback=False
        elif status=="UNKNOWN":
            need(type(result.get("reason")) is str and result.get("answers") is None,"bad abstention receipt")
            r=[None]*len(queries)
            fallback=True
        else:
            raise ValueError("probe did not return admissible answer or abstention")
        refs=[q["ref"] for q in queries if "ref" in q]
        question_bytes=len(canonical({"queries":[{k:v for k,v in q.items() if k!="ref"} for q in queries]}))+1
        phase=dict(answers=r,raw_answers=qtruth,
                   correct=[a==b for a,b in zip(r,qtruth,strict=True)],fallback=[fallback]*len(r),
                   fallback_reason=result.get("reason"), input_scope=iso["scope"],
                   ready_after_bytes=iso["prefix_before_READY_bytes"],request_bytes=len(raw),
                   reference_value_bytes=sum(len(canonical(v)) for v in refs),
                   one_distinct_reference_bytes=sum(map(len,{canonical(v) for v in refs})),
                   questions_without_reference_bytes=question_bytes,
                   framing_reference_overhead_bytes=len(raw)-question_bytes-
                       sum(len(canonical(v)) for v in refs),
                   os_new_open_lookup_socket_spawn_denied=True,extra_common_private_constants_bytes=0)
        rec["phases"][tag]=phase
        bytes_seen.append(len(raw))
        return phase

    rec["question_serialization_in_order"]=dict(initial=BASE,AB=[ASK_A,ASK_B],BA=[ASK_B,ASK_A])
    initial=ask("initial_without_reference",BASE)
    ab=ask("AB",[ASK_A,ASK_B])
    ba=ask("BA",[ASK_B,ASK_A])
    rec["same_per_question_AB_BA"]=ab["answers"]==list(reversed(ba["answers"]))
    rec["initial_evidence_window_answer"]={"same":initial["answers"][1],"inverted":initial["answers"][2]}
    # Persist both answers and their initial isolation before constructing
    # the three independent clock query files. Never send pathway labels.
    (work/f"{label}-initial-sealed.json").write_bytes(canonical(rec)+b"\n")
    baseline=ask("clock_baseline",[{"ask":"clock","polarity":p,"ref":list(REFS[0])} for p in SIDE])
    for name,ref in zip(CLOCK_BASE[1:],REFS[1:],strict=True):
        q=[{"ask":"clock","polarity":p,"ref":list(ref)} for p in SIDE]
        yes=ask("clock_"+name,q)
        changed=[None if a is None or b is None else a!=b
                 for a,b in zip(yes["answers"],baseline["answers"],strict=True)]
        expected=[a!=b for a,b in zip(yes["raw_answers"],baseline["raw_answers"],strict=True)]
        rec["references"][name]=dict(reference=list(ref),base_reference=list(REFS[0]),
            should_change=expected,actual_change=changed,
            change_decision_correct=[a==b for a,b in zip(changed,expected,strict=True)],
            evidence_window_preserved=initial["answers"][1:3]==baseline["answers"] or
              (all(v is not None for v in baseline["answers"]) and
               all([x-REFS[0][1]+REFS[0][0] for x in window]==origin
                   for window,origin in zip(baseline["answers"],initial["answers"][1:3],strict=True))))
    need(len(set(prefix_reads))==1 and len(prefix_reads)==6,"retained prefix altered across episodes")
    rec.update(stored_prefix_sha256=native_hash,actual_prefix_copies_to_readers=6,
               transport_prefix_bytes=PREFIX*6,transport_late_request_bytes=sum(bytes_seen),
               prefix_preserved=True,public_decoder_source_sha256=decoder_hash,
               public_decoder_source_bytes=public_decoder.stat().st_size)
    return rec


def generate(path):
    spec=importlib.util.spec_from_file_location("trusted_replay_cases",path)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj.generate()


def main():
    ap=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    for name in ("decoder","generator","first","second","out"):
        ap.add_argument("--"+name,type=Path,required=True)
    opt=ap.parse_args()
    opt.out.mkdir(mode=0o700,exist_ok=False)
    gen=generate(opt.generator)
    (ca,raw0),(cb,raw1)=next(gen),next(gen)
    need((ca,cb)==("p1g1s0","p1g1s1"),"shortest pair differs from declared trusted order")
    a,pa=inspect_raw(raw0)
    b,pb=inspect_raw(raw1)
    need(pa==pb and a["anchor"]==b["anchor"] and
         truth(a,{"ask":"order"})!=truth(b,{"ask":"order"}),"no same-power twin raw truth contrast")
    p0=opt.first.read_bytes()
    p1=opt.second.read_bytes()
    need(len(p0)==len(p1)==PREFIX,"missing full116 BF16 packet")
    equal=p0==p1
    one=episode("first",opt.first,a,opt.decoder,opt.out)
    two=episode("second",opt.second,b,opt.decoder,opt.out)
    metrics=one["same_per_question_AB_BA"] and two["same_per_question_AB_BA"] and all(
        all(ph["correct"]) and not any(ph["fallback"]) for ep in (one,two) for ph in ep["phases"].values())
    result=dict(scope="SHORTEST_SYNTHETIC_TWIN_ONLY",raw_resolvable=True,raw_sha256=[digest(raw0),digest(raw1)],
                same_power_pointwise_exact_integer=True,same_fixed_raw_probe_origin="synthetic single-page family",
                full116_bytes_equal=equal,strict_main_public_readout_all_tested_answers=metrics,
                observed_full116_exact_loss_witness=equal,
                actual_query_clock_budgeted_side_input=True,raw_decoder_access=False,
                native_or_4b_measurement=False,CU_incurred=0,
                raw_states_are_scoring_side_only=True,episodes=[one,two])
    data=json.dumps(result,sort_keys=True,indent=2)+"\n"
    (opt.out/"PAIR.json").write_text(data)
    print(data,end="")


if __name__=="__main__":
    main()
