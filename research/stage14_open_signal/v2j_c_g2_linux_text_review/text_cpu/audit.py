"""Offline incident/receipt scope checks; no model execution or side effects."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from plan import REV, PROMPT, canonical, inventory, merged, need, unpack, valid_sha

def signatures(rows):
    return {k:dict(file=t.file,offsets=[t.start,t.end],source_sha256=t.src,runtime_bf16_sha256=t.dst,
                   dtype=t.dtype,shape=list(t.shape),bytes=t.nbytes) for k,t in rows.items()}


def verify_chain(report,chain,groups):
    need(chain and chain[-1]==dict(kind="final",**report),"exact final chain receipt")
    ordinary=chain[:-1]
    units=[r["unit"] for r in ordinary]
    if report["status"]=="AUTHENTIC_4B_TEXT_FORWARD_STREAMING_CPU_ONLY":
        need(units==[str(i) for i in range(32)]+["norm","tied"] and report["real_4b_text_forward"] is True
             and report["full_text"]["completed_layers"]==list(range(32))
             and report["full_text"]["head_tied_object"] is True and report["full_text"]["prompt_ids"]==list(PROMPT)
             and report["full_text"]["no_cache"] is True and report["full_text"]["vision_calls"]==0,
             "full scoped text schedule")
        last=ordinary[-1]
        need(last["tie_object"] is True and last["output"]==report["full_text"]["logits"] and
             last["embedding"]==ordinary[0]["input"] and last["head_input"]==ordinary[-2]["last"] and
             last["embedding_calls"]==last["head_calls"]==1, "exact tied embedding/head link")
    elif report["status"]=="AUTHENTIC_4B_DECODER_BLOCK_CPU_ONLY":
        need(units==["0"] and report["real_4b_text_forward"] is False and
             report["complete_decoder_probe"]["activation"]==ordinary[0]["output"] and
             report["complete_decoder_probe"]["completed_layers"]==[0],"isolated block0 scope")
    else:
        need(report["real_4b_text_forward"] is False and units in (
            [str(i) for i in range(n)] for n in range(33)), "partial serial scope")
    completed=set()
    prev=None
    for row in ordinary:
        unit=row["unit"]
        need(row["kind"]=="consumed" and unit not in completed and
             row["weights"]==signatures(groups[unit]),"authentic per-tensor route list")
        completed.add(unit)
        want=[1,1,248320] if unit=="tied" else [1,4,2560]
        require_frame(row["output"],want)
        if unit!="tied":
            require_frame(row["input"],[1,4,2560])
            need(prev is None or row["input"]==prev,"layer activation input does not join")
            prev=row["output"]
    if report.get("status") in ("AUTHENTIC_4B_TEXT_FORWARD_STREAMING_CPU_ONLY","AUTHENTIC_4B_DECODER_BLOCK_CPU_ONLY"):
        need(sum(len(groups[u]) for u in units)==report["actual_verified_source_keys"] and
             sum(sum(row.nbytes for row in groups[u].values()) for u in units)==report["actual_verified_source_bytes"],
             "reported consumer byte/key sum")
    return units


def require_frame(f,shape):
    need(f["shape"]==shape and f["dtype"]=="bfloat16" and f["finite"] is True and valid_sha(f["sha256"]),
         "invalid actual activation record")


def verify_probe(report,rows):
    consumed=set()
    for row in report["observations"]:
        k=row["key"]; t=rows[k]
        need(k not in consumed and row["offsets"]==[t.start,t.end] and row["source_file"]==t.file and
             t.src==row["source_sha256"] and t.dst==row["deployed_sha256"] and row["weight_shape"]==list(t.shape)
             and row["raw_bytes"]==t.nbytes and row["finite"] is True and row["device"]=="cpu" and
             row["dtype"]=="bfloat16" and row["text_operator_only"] is True and
             valid_sha(row["input"]) and valid_sha(row["output"]), "invalid probe source or output identity")
        consumed.add(k)
    need(len(consumed)==report["completed_real_tensors"] and report["exact_4b_text_forward"] is False and
         report["completed_real_decoder_layers"]==0 and report["actual_vocab_projection"] is False,"probe overclaim")
    return sorted(consumed)


def main(e1,stream,record,chain=None):
    lock,groups,rows,counts=inventory(e1,stream)
    raw=record.read_bytes()
    report=unpack(raw)
    need(report["revision"]==REV and report["device"]=="cpu" and report["stage_C"]=="NOT_EVALUATED"
         and report["loaded_723"] is False,"scope")
    if "network" in report:
        net=report["network"]
        limit=report.get("payload_limit",report.get("planned_network_cap_bytes"))
        requested=sum(x["expected_bytes"] for x in net)
        need(requested<=limit and all(x["end"]-x["start"]==x["expected_bytes"] and
             type(x["received_bytes"]) is int and x["received_bytes"]>=0 for x in net),"network payload scope")
        for x in net:
            if x["body_verified_to_transport"]:
                need(x["http"] in (200,206) and x["curl_exit"]==0 and
                     x["expected_bytes"]<=x["received_bytes"]<=x["expected_bytes"]+(x["attempts"]-1)*8192,
                     "range transport account")
        need(report["received_with_redirect_bodies"]==sum(x["received_bytes"] for x in net),"body accounting")
    if "observations" in report:
        validated=verify_probe(report,rows)
    elif chain is not None:
        events=[unpack(line) for line in chain.read_bytes().splitlines()]
        validated=verify_chain(report,events,groups)
    else:
        need(report["status"]=="PREFLIGHT_STOP" and report["actual_verified_source_keys"]==0,
             "missing chain")
        validated=[]
    return dict(status="AUDITED_RECORDED_STRUCTURE_ONLY", receipt_sha256=sha256(raw).hexdigest(),
                measured_claim=report["status"],validated_units=validated,ordinary_4B_loaded=False,
                stage_C="NOT_EVALUATED", claim_authenticated_by_this_script=False)


if __name__=="__main__":
    if len(sys.argv) not in (4,5):
        raise SystemExit("audit.py E1_DIR STREAM_DIR REPORT_JSON [CHAIN_JSONL]")
    print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2,sort_keys=True))
