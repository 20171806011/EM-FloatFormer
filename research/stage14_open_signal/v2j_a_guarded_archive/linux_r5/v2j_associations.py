"""Cross-bind each newly emitted vector to its reader, ordering and precision.

Content hashes are consistency checks, not a signature or a proof that a
hypothetical malicious producer ran the intended model.
"""
from __future__ import annotations
import math
from v2j_contract import (A,P,T,F,TRAIN,FULL,FIRST,DIRECT,C25,SEEDS,SPLITS,PREC,HEX,
                          WIDTHS,must,fingerprint,canonical)


def integer(x):
    return type(x) is int


def check_digest(x):
    must(type(x) is str and HEX.fullmatch(x),"expected SHA-256")
    return x


def ordered_members(d):
    out=[]
    n=len(d.examples)
    must(n in (1024,4096),"wrong member count")
    for i,ex in enumerate(d.examples):
        mem=int(ex.member_index)
        must(mem==int(i>=n//2),"wrong member placement")
        out.append((i,str(ex.parent_group_id),str(ex.stratum_id),str(ex.template_id),mem))
    return fingerprint(out)


def direct_metadata(au,d,x,info):
    import torch
    def sha(t):
        # Explicit byte view: numpy does not expose a native BF16 dtype.
        import hashlib
        raw=t.detach().contiguous().view(torch.uint8).numpy()
        return hashlib.sha256(memoryview(raw).cast("B")).hexdigest()
    must(x.shape==(1024,24,192) and d.coords.shape==(1024,24,16)
         and d.mask.shape==(1024,24),"wrong direct instrument")
    info["direct_packet_sha256"]={"fp32":sha(x),"bf16":sha(x.bfloat16())}
    info["direct_coord_sha256"]=au.tensor_hash(d.coords)
    info["direct_mask_sha256"]=au.tensor_hash(d.mask)


def raw_outputs(ep,rec):
    """Rebuild the exact orientation/output family, rejecting number aliases."""
    out={}
    def bits(v):
        must(type(v) is list and len(v)==512 and all(integer(x) and x in (0,1) for x in v),
             "member-pair bits must be integer 0/1")
    def vector(name,part):
        for k in ("pair_count","member_count","both_correct_count"):
            must(integer(part[k]),"non-integer score count: "+k)
        bits(part["pair_pass"])
        values=part["outputs"]
        must(type(values) is list and len(values)==1024 and
             all(type(row) is list and len(row)==(2 if ep in (T,P) else 1)
                 and all(type(y) is float and math.isfinite(y) for y in row) for row in values),
             "wrong output vector shape or scalar type")
        out[name]=values
    if ep in (A,P):
        for name,row in (("paired",rec),("query_only",rec["query_only_baseline"]),
                         ("chronological",rec["chronological_baseline"])):
            for k in ("fwd_both_correct","rev_both_correct","worst_orientation_both_correct"):
                must(integer(row[k]),"non-integer role count: "+k)
            bits(row["worst_orientation_bits"])
            for d in ("fwd","rev"):
                vector(name+"/"+d,row[d])
        must(integer(rec["odd_bias"]["count_abs_a_ge_yd"]),"non-integer odd count")
    else:
        vector("paired",rec)
    return out


def strict_fit(f,run):
    fit=run["fit"]
    must(fit["probe_kind"]==("shallow" if f.view==DIRECT else "shallow_with_coords"),
         "unexpected probe implementation")
    for key in ("seed","total_steps","n_params"):
        must(integer(fit[key]),"noninteger fit field: "+key)
    must(integer(run["seed"]) and integer(run["input_rows"]) and
         integer(fit["calib"]["valid_token_count"]),"noninteger training inventory")
    if f.view!=DIRECT:
        must(integer(fit["out_dim"]) and integer(fit["compact_bytes"]) and
             all(integer(p["epoch"]) and integer(p["step"]) for p in fit["trajectory"]),
             "noninteger protocol count")
    must(run["seed"]==fit["seed"]==f.seed and run["input_rows"]==WIDTHS[f.view]
         and run["variant"]==C25 and fit["endpoint"]==f.endpoint and run["design"]==f.design,
         "reader identity mismatch")
    must(not any(k in run or k in fit for k in
         ("failure","failed","error","status","dropped","early_stop","early_stopped")),
         "unrecognized termination metadata")


def association(f,run,key,info,q):
    strict_fit(f,run)
    must(q in PREC and key in SPLITS[f.endpoint] and info["pairs"]==512
         and integer(info["pairs"]),"bad slice or precision")
    if f.view==DIRECT:
        signal=info["direct_packet_sha256"][q]
        cc,mm=info["direct_coord_sha256"],info["direct_mask_sha256"]
    else:
        signal=info["packet_sha256"][f.view][q]
        cc,mm=(info["coord_sha256"],info["mask_sha256"]) if f.view==FULL else (
               info["coord92_sha256"],info["mask92_sha256"])
    score=run["scores"][key][q]
    identity=dict(endpoint=f.endpoint,view=f.view,seed=f.seed,variant=C25,design=f.design,
                  reader_sha256=check_digest(run["reader_sha256"]),fit_sha256=fingerprint(run["fit"]),
                  split=key,precision=q,packet_sha256=check_digest(signal),coord_sha256=check_digest(cc),
                  mask_sha256=check_digest(mm),slice_sha256=fingerprint(info),
                  parent_member_order_sha256=check_digest(info["ordered_members_sha256"]),
                  targets_sha256=check_digest(info["targets_sha256"]),
                  raw_outputs_sha256=fingerprint(raw_outputs(f.endpoint,score)),score_sha256=fingerprint(score))
    return {**identity,"association_sha256":fingerprint(identity)}


def bind(f,run,key,info):
    must(tuple(run["scores"][key])==PREC,"missing precision")
    dest=run.setdefault("score_associations",{})
    must(key not in dest,"score already bound")
    dest[key]={q:association(f,run,key,info,q) for q in PREC}


def verify_associations(f,run,row):
    strict_fit(f,run)
    must(tuple(run["scores"])==tuple(run["score_associations"])==SPLITS[f.endpoint],
         "missing score or association")
    for key in SPLITS[f.endpoint]:
        info=row["slices"][key]
        must(tuple(run["scores"][key])==tuple(run["score_associations"][key])==PREC,
             "wrong association precision")
        for q in PREC:
            must(canonical(association(f,run,key,info,q))==
                 canonical(run["score_associations"][key][q]),"reader/packet/output association mismatch")


def worker_body(result):
    """Recreate exactly the last worker-owned JSON object from a sealed result."""
    must(result["status"]=="COMPLETE" and "execution_audit" in result,"not a sealed result")
    return {**{k:v for k,v in result.items() if k!="execution_audit"},"status":"WORKER_COMPLETE"}


def verify_body(result):
    must(fingerprint(worker_body(result))==
         check_digest(result["execution_audit"]["worker_body_sha256"]),"worker body changed")
