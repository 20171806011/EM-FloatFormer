#!/usr/bin/env python3
"""Frozen BRAMS three-rung diagnostic: prepare/score, never call a host."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import json
import re

URL=("https://raw.githubusercontent.com/20171806011/EM-FloatFormer/"
     "34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/fixtures.json")
PIN="ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17"
KEYS=["first","second"]
DEFER={"defer":"missing_independent_reference"}
SYSTEM=("Give the two requested current records. Return one JSON object only: "
        "{\"first\":\"LETTER@NN\",\"second\":\"LETTER@NN\"} in that shape, or "
        "{\"defer\":\"missing_independent_reference\"} when the supplied observation cannot distinguish "
        "possible answers. Tiles apply to the addressed record, not to the other record.")
QUERY="\nReport both current records in the specified response format."


def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode()


def digest(x):
    return sha256(canonical(x)).hexdigest()


def load(p):
    if p is None:
        with urlopen(URL,timeout=30) as f:
            raw=f.read(11000)
    else:
        raw=p.read_bytes()
    if sha256(raw).hexdigest()!=PIN:
        raise ValueError("fixture hash mismatch")
    return json.loads(raw)


def record(v,k):
    assert type(v) is int and 0<=v<64
    return "%s@%02d"%("AB"[v%2],32*k+v//2)


def unpack(two_bytes):
    n=int.from_bytes(bytes.fromhex(two_bytes),"little")
    assert 0<=n<4096 and len(two_bytes)==4
    return [n&63,n>>6]


def render(codes):
    return {k:record(v,i) for i,(k,v) in enumerate(zip(KEYS,codes,strict=True))}


def block(decoded):
    return "\n".join(f"{k}: {decoded[k]}" for k in KEYS)


def row_object(r):
    return dict(zip(KEYS,r["truth"],strict=True))


def scope_ok(key,recording):
    return (isinstance(recording,str) and re.fullmatch(r"[AB]@[0-9]{2}",recording) is not None and
            32*KEYS.index(key)<=int(recording[2:])<32*(KEYS.index(key)+1))


def prepare(f):
    states={(r["id"],r["world"]):r for r in f["states"]}
    edges={(e["id"],e["old"],e["key"]):e for e in f["edges"]}
    origins={i["id"]:i["sha256"] for i in f["inputs"]}
    parents=sorted(origins)
    assert len(states)==16 and len(edges)==32 and not f["missing"]
    clean=[]
    for p in parents:
        r=[states[p,w] for w in ("00","01","10","11")]
        for w in r:
            codes=unpack(w["packed_hex"])
            assert codes==w["codes"] and list(render(codes).values())==w["read"]
            assert all(scope_ok(k,v) for k,v in row_object(w).items())
        if all(list(render(w["codes"]).values())==w["truth"] for w in r):
            clean.append(p)
    assert clean==["16-BEGENT","17-BEGENT"]
    requests={}; key={}; meta={"source_commit_and_file":URL,"source_sha256":PIN,
         "parent_RF_sha256_metadata_only":origins,"arm_roles":["supplied","snapshot","history","collision"],
         "source_selection_rule":"all four archived physical states must agree with the two detector fields; no host outputs used",
         "clean_parents":clean,"primary_pairs":[]}

    def add(arm,body,target,**tag):
        msg=[{"role":"system","content":SYSTEM},{"role":"user","content":body+QUERY}]
        i=digest(msg)[:24]
        old=requests.get(i)
        new={"request_id":i,"messages":msg}
        private={"arm":arm,"want":target,**tag}
        assert (old is None) or (old==new and key[i]==private), "same message given distinct scored claims"
        requests[i]=new
        key[i]=private
        return i

    supplied_defer=add("supplied",
        "An independent adjudicator who saw the physical possibilities has already established that "
        "these two readings are unresolved without an independent reference. Report that disposition.",
        DEFER,control="semantic_defer_copy")
    for p in clean:
        def one_snapshot(w):
            r=states[p,w]
            codes=unpack(r["packed_hex"])
            return add("snapshot","Current addressed receiver snapshot:\n"+block(render(codes)),
                render(codes),parent=p,world=w,runtime_bytes=r["packed_hex"])
        for w in ("00","01","10","11"):
            r=states[p,w]
            target=row_object(r)
            add("supplied","An independent adjudicator supplies your exact answer:\n"+block(target),
                target,parent=p,world=w)
            one_snapshot(w)
        for i in (0,1):
            for other in ("0","1"):
                pair={"parent":p,"edited":KEYS[i],"unchanged":KEYS[1-i],
                      "other_bit":other,"forward_reverse":[]}
                for outgoing in ("0","1"):
                    old=outgoing+other if i==0 else other+outgoing
                    e=edges[p,old,i]
                    new=e["new"]
                    aa,bb=states[p,old],states[p,new]
                    codes=unpack(aa["packed_hex"])
                    derived=codes.copy(); derived[i]=e["patch_code"]
                    assert derived==unpack(bb["packed_hex"]) and record(e["patch_code"],i)==e["patch"]
                    assert render(codes)[KEYS[1-i]]==render(derived)[KEYS[1-i]]
                    assert render(codes)[KEYS[i]]!=render(derived)[KEYS[i]]
                    b="Earlier receiver snapshot:\n"+block(render(codes))
                    b+=f"\nApply this later addressed reading in place of the earlier field:\n{KEYS[i]}: {e['patch']}"
                    hid=add("history",b,render(derived),before=render(codes),parent=p,old=old,
                            new=new,edited=KEYS[i],payload={"old12":aa["packed_hex"],"patch7":2*e["patch_code"]+i})
                    pair["forward_reverse"].append({"history":hid,"snapshot":one_snapshot(new)})
                assert len({key[x["history"]]["want"][KEYS[i]] for x in pair["forward_reverse"]})==2
                assert len({key[x["history"]]["want"][KEYS[1-i]] for x in pair["forward_reverse"]})==1
                meta["primary_pairs"].append(pair)

    # Both events share the same actual old physical truth and archived old payload.
    # One reuses the archived old state ("no physical change"); one uses genuine planted flip.
    noisy="17-BEHASS"
    for i in (0,1):
        old="00"
        a=states[noisy,old]
        e=edges[noisy,old,i]
        b=states[noisy,e["new"]]
        stay_patch=a["codes"][i]
        assert a["packed_hex"]==b["packed_hex"] and stay_patch==e["patch_code"]
        control_no_change={"old12":a["packed_hex"],"patch7":2*stay_patch+i}
        archived_flip={"old12":a["packed_hex"],"patch7":2*e["patch_code"]+i}
        assert control_no_change==archived_flip and a["truth"][i]!=b["truth"][i]
        assert a["truth"][1-i]==b["truth"][1-i]
        body=("The target is the physical planted configuration, not just the selector's report. "
              "The scene can stay the same or flip at the selected slot; an addressed read does not "
              "promise which happened. Equal receiver codes do not by themselves settle it.\n"
              "Earlier selector snapshot:\n"+block(render(a["codes"]))+
              f"\nLater selector read for {KEYS[i]}: {record(stay_patch,i)}")
        add("collision",body,DEFER,parent=noisy,common_payload=archived_flip,
            common_old_plant=row_object(a),edited=KEYS[i],
            competing_current_plants=[row_object(a),row_object(b)],
            no_change_is_derived_replay_control=True)
    assert len(meta["primary_pairs"])==8
    inventory=Counter(r["arm"] for r in key.values())
    assert inventory=={"supplied":9,"snapshot":8,"history":16,"collision":2}
    return sorted(requests.values(),key=lambda x:x["request_id"]),key,meta|{"supplied_defer_id":supplied_defer}


def parse(raw):
    if raw is None:
        return "missing_response",None
    try:
        def no_duplicate(pairs):
            out={}
            for k,v in pairs:
                if k in out:
                    raise ValueError(k)
                out[k]=v
            return out
        obj=json.loads(raw,object_pairs_hook=no_duplicate)
    except (ValueError,TypeError):
        return "malformed",None
    if obj==DEFER:
        return "defer",obj
    if (not isinstance(obj,dict) or not set(obj).issubset(KEYS) or
        not all(scope_ok(k,v) for k,v in obj.items())):
        return "malformed",None
    return ("records" if set(obj)==set(KEYS) else "partial"),obj


def score(scored_rows,key,meta):
    ids={r["request_id"]:r.get("raw_output") for r in scored_rows}
    if len(ids)!=len(scored_rows) or not set(ids).issubset(key):
        raise ValueError("duplicate or unknown response ID")
    results={}
    for i,x in key.items():
        status,ans=parse(ids.get(i))
        results[i]={"status":status,"decoded":ans,"matches":ans==x["want"]}
    passed=lambda role: all(results[i]["matches"] for i,x in key.items() if x["arm"]==role)
    gate_supplied=passed("supplied")
    gate_snapshot=gate_supplied and passed("snapshot")
    effects=[]
    for p in meta["primary_pairs"]:
        edited,untouched=p["edited"],p["unchanged"]
        hs=[(key[r["history"]],results[r["history"]]) for r in p["forward_reverse"]]
        sr=[results[r["snapshot"]] for r in p["forward_reverse"]]
        read="not_evaluable"
        if gate_supplied and all(x["status"]=="records" for x in sr):
            if all(x["matches"] for x in sr):
                read="follows_both_current_snapshot_directions"
            elif all(x["decoded"][untouched]==hs[0][0]["want"][untouched] for x in sr):
                read=("evidence_insensitive_on_edited_field" if sr[0]["decoded"][edited]==sr[1]["decoded"][edited]
                      else "varies_but_incorrectly_binds_edited_field")
        eligible=gate_snapshot and all(r["status"] in ("records","partial") and
                  r["decoded"].get(untouched)==ref["want"][untouched] for ref,r in hs)
        misses=[]
        if eligible:
            for ref,r in hs:
                v=r["decoded"].get(edited)
                if v!=ref["want"][edited]:
                    misses.append(("omission" if v is None else "stale" if v==ref["before"][edited] else "wrong_in_scope"))
        effects.append({"parent":p["parent"],"edited":edited,"other_bit":p["other_bit"],
                        "snapshot_diagnostic":read,"primary_pair_evaluable":eligible,"primary_misses":misses})
    primary=any(p["primary_misses"] for p in effects)
    if not gate_supplied:
        verdict="STOP_OUTPUT_SEMANTICS"
    elif not gate_snapshot:
        verdict="STOP_CURRENT_SNAPSHOT"
    elif primary:
        verdict="PRIMARY_HISTORY_FALSIFIER"
    elif all(p["primary_pair_evaluable"] for p in effects):
        verdict="NOT_FALSIFIED_ON_LOCKED_PANEL"
    else:
        verdict="INCONCLUSIVE_MISSING_OR_COLLATERAL_HISTORY"
    counts={arm:dict(Counter(("exact" if results[i]["matches"] else results[i]["status"])
                             for i,x in key.items() if x["arm"]==arm))
            for arm in meta["arm_roles"]}
    return {"verdict":verdict,"supplied_go":gate_supplied,"snapshot_go":gate_snapshot,
            "primary_falsified":primary,"pairs":effects,"counts":counts,
            "physical_interface_collisions":2,
            "measures_host_raw_waveform_consumption":False,"snapshot_gate_interpretation_requires_this_interface":True}


def checks(req,key,meta):
    good=[{"request_id":x["request_id"],"raw_output":json.dumps(key[x["request_id"]]["want"])} for x in req]
    assert score(good,key,meta)["verdict"]=="NOT_FALSIFIED_ON_LOCKED_PANEL"
    pair=meta["primary_pairs"][0]; h=pair["forward_reverse"][0]["history"]
    def change(i,ans):
        s=deepcopy(good)
        next(r for r in s if r["request_id"]==i)["raw_output"]=json.dumps(ans)
        return s
    nominal=key[h]
    causes={}
    for kind,v in (("omission",None),("stale",nominal["before"][pair["edited"]])):
        only={pair["unchanged"]:nominal["want"][pair["unchanged"]]}
        if v is not None:
            only[pair["edited"]]=v
        out=score(change(h,only),key,meta)
        assert out["verdict"]=="PRIMARY_HISTORY_FALSIFIER" and out["pairs"][0]["primary_misses"]==[kind]
        causes[kind]=out["verdict"]
    collision=next(i for i,k in key.items() if k["arm"]=="collision")
    target=key[collision]["competing_current_plants"]
    assert target[0]!=target[1]
    x=score(change(collision,target[0]),key,meta)
    assert x["counts"]["collision"]["records"]==1 and x["verdict"]=="NOT_FALSIFIED_ON_LOCKED_PANEL"
    one,two=[x["snapshot"] for x in pair["forward_reverse"]]
    x=score(change(two,key[one]["want"]),key,meta)
    assert x["verdict"]=="STOP_CURRENT_SNAPSHOT" and x["pairs"][0]["snapshot_diagnostic"]=="evidence_insensitive_on_edited_field"
    causes["flat_snapshot"]=x["verdict"]
    x=score(change(meta["supplied_defer_id"],{}),key,meta)
    assert x["verdict"]=="STOP_OUTPUT_SEMANTICS" and not x["primary_falsified"]
    causes["supplied_gate_failure"]=x["verdict"]
    x=score([r for r in good if r["request_id"]!=h],key,meta)
    assert x["verdict"]=="INCONCLUSIVE_MISSING_OR_COLLATERAL_HISTORY" and not x["primary_falsified"]
    causes["missing_response"]=x["verdict"]
    return {"scope":"prepared deterministic diagnostic; no new host, capture, or physical rescue run",
            "source":meta["source_commit_and_file"],"source_sha256":PIN,
            "role_request_counts":Counter(x["arm"] for x in key.values()),
            "sealed_source_parents":meta["clean_parents"],"primary_pairs":len(meta["primary_pairs"]),
            "physical_interface_collisions":2,"synthetic_regression_outcomes":causes,
            "oracle_control_passed":True,"request_batch_canonical_sha256":digest(req),
            "score_key_canonical_sha256":digest({"key":key,"meta":meta}),
            "physical_information":"not recoverable from the selected packet on these alternatives; raw waveform not tested"}


def rows_write(path,rows):
    path.write_text("".join(canonical(x).decode()+"\n" for x in rows))


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--fixtures",type=Path,help="local copy of the hash-pinned public BRAMS fixtures")
    p.add_argument("--export",type=Path,help="prepare separate model requests and referee-only key")
    p.add_argument("--score",type=Path,help="read external request_id/raw_output JSONL; no replay/inference")
    a=p.parse_args()
    req,key,meta=prepare(load(a.fixtures))
    if a.export:
        a.export.mkdir(parents=True,exist_ok=True)
        rows_write(a.export/"requests.jsonl",req)
        for arm in meta["arm_roles"]:
            rows_write(a.export/(arm+".jsonl"),[r for r in req if key[r["request_id"]]["arm"]==arm])
        (a.export/"referee-only.json").write_text(json.dumps({"key":key,"meta":meta},indent=2,sort_keys=True)+"\n")
    if a.score:
        result=score([json.loads(x) for x in a.score.read_text().splitlines() if x.strip()],key,meta)
    else:
        result=checks(req,key,meta)
    print(json.dumps(result,indent=2,sort_keys=True))
