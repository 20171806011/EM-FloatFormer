"""Adversarial journal tests. No genuine equipment input accepted or expected."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from challenge import freeze, reveal
from score import audit, EXPECTED, FILES
from theory import digest, encode, MODEL_ID, token, need


def flip(seq):
    return ("0" if seq[0]=="1" else "1")+seq[1:]


ERRORS={
    "dropped_vault":"ROW_COUNT","extra_read":"ROW_COUNT","missing_plan":"MISSING_STREAM_OR_BOOK",
    "spoof_seal":"EXTERNAL_SEAL","corrupt_unsealed":"STREAM_HASH","leaked_truth_key":"UNEXPECTED_CONTROLLER_FIELDS",
    "wrong_book":"TRUTH_OR_LINEAGE","meter_hops_bin":"UNSAFE_OR_WRONG_BIN",
    "meter_reversed":"UNSAFE_OR_WRONG_BIN","counter_is_bool":"ORDER_OR_STRATUM",
    "changed_actual":"SETTING_MISMATCH","reply_missing":"MISSING_OR_INVALID_REPLY",
    "leaked_view":"LEAKED_VIEW","wrong_cache":"CACHE","partial_arms":"ARM_COUNT",
    "duplicated_arm":"ARM_LINK_OR_ORDER","wrong_order":"ARM_LINK_OR_ORDER",
    "stale_command":"WRONG_BRANCH_OR_COMMAND","stale_density":"UNREGISTERED_OR_STALE_DENSITY",
    "early_reveal":"UNSEAL_TIMING","wrong_tick":"TIMING","vault_forged":"DITHER_COMMITMENT",
    "wrong_raw":"XOR_MISMATCH","wrong_arm_hold":"ARM_LINK_OR_ORDER",
    "foreign_vault":"MISALIGNED_LINEAGE","stale_line_hash":"ROW_HASH",
    "dup_id":"DUPLICATE_ID_OR_SHARED_LINEAGE","recycled_tape":"DUPLICATE_ID_OR_SHARED_LINEAGE",
    "batch_spoof":"DUPLICATE_ID_OR_SHARED_LINEAGE","duplicate_json_key":"NONCANONICAL_OR_DUPLICATE_KEY",
    "swapped_reads":"MISALIGNED_LINEAGE","duplicate_unit":"ORDER_OR_STRATUM",
    "catalog_changed":"CATALOG_CONTENT","absent_truth":"METER_ARITY",
    "unmatched_dither":"UNPAIRED_DITHER","noiseless_error":"IMPOSSIBLE_NOISELESS",
    "one_bin_calibration_reuse":"CALIBRATION_REUSE","wrong_prior_split":"CALIBRATION_DENOMINATOR",
}


def run(src,case,tmp,base):
    book=json.loads((src/"book.json").read_bytes())
    catalog=(src/"catalog.json").read_bytes()
    # Unless this case tests the transport itself, re-seal every changed line,
    # file and book. A content test must not merely discover an old checksum.
    changed={}
    index={"unmatched_dither":4096,"noiseless_error":24576,
           "dup_id":1,"recycled_tape":1,"batch_spoof":1}.get(case,0)
    if case=="one_bin_calibration_reuse":
        b=json.loads(base["plan"][0])["old"]
        index=next(i for i in range(1,2048) if json.loads(base["plan"][i])["old"]==b)
    p,r,v=(json.loads(base[x][index]) for x in FILES)
    t=r["arms"][0]
    if case=="wrong_book":
        book["truth_source"]="controller"
    elif case=="catalog_changed":
        catalog=catalog.replace(b'"1/2"',b'"1/3"',1)
    elif case=="leaked_truth_key":
        t["independent_meter"]=v["meter"]
    elif case=="meter_hops_bin":
        v["meter"]=[[999999999,1000000000]]
    elif case=="meter_reversed":
        v["meter"]=[[123,99]]
    elif case=="counter_is_bool":
        p["i"]=False
    elif case=="changed_actual":
        t["actual"][0]="1/4"
    elif case=="reply_missing":
        t["replies"]=t["replies"][:-1]
    elif case=="leaked_view":
        t["visible"].append("other_arm_receipts")
    elif case=="wrong_cache":
        t["cache"]^=1
    elif case=="partial_arms":
        r["arms"].pop()
    elif case=="duplicated_arm":
        r["arms"][1]=deepcopy(t)
    elif case=="wrong_order":
        r["arms"].reverse()
    elif case=="stale_command":
        t["commands"][-1]=t["actual"][-1]="1/3"
    elif case=="stale_density":
        t["density"]=MODEL_ID[t["arm"],t["cache"],flip(t["replies"]),"V"]
    elif case=="early_reveal":
        v["unseal"]=2
    elif case=="wrong_tick":
        t["ticks"][1][0]=t["ticks"][0][1]
    elif case=="vault_forged":
        v["dither"]["F"]=flip(v["dither"]["F"])
    elif case=="wrong_raw":
        v["raw"]["W"]=flip(v["raw"]["W"])
    elif case=="wrong_arm_hold":
        t["hold"]=p["cluster"]
    elif case=="foreign_vault":
        v["id"]=p["hold"]
    elif case=="stale_line_hash":
        r["plan"]="0"*64
    elif case in ("dup_id","recycled_tape","batch_spoof"):
        k={"dup_id":"id","recycled_tape":"tape","batch_spoof":"cluster"}[case]
        p[k]=json.loads(base["plan"][0])[k]
    elif case=="absent_truth":
        v["meter"]=[]
    elif case=="unmatched_dither":
        v["dither"]["W"]=flip(v["dither"]["W"])
        v["raw"]["W"]=flip(v["raw"]["W"])
        p["commitment"]=token({k:v[k] for k in ("id","tape","nonce","dither")})
    elif case=="noiseless_error":
        t["replies"]=flip(t["replies"])
        v["raw"][t["arm"]]=t["replies"]
        t["density"]=MODEL_ID[t["arm"],t["cache"],t["replies"],"N"]
    elif case=="one_bin_calibration_reuse":
        v["meter"]=json.loads(base["vault"][0])["meter"]
    elif case=="wrong_prior_split":
        p["old"][0]^=1
        for a in r["arms"]:
            a["cache"]^=1
            a["density"]=MODEL_ID[a["arm"],a["cache"],a["replies"],"V"]
        x=p["old"][0]*10**9+851
        v["meter"]=[[x,x]]
        v["standard"]=p["old"]
    if case!="stale_line_hash":
        r["plan"]=token(p)
    v["read"]=token(r)
    for k,o in zip(FILES,(p,r,v)):
        changed[k]=base[k].copy()
        changed[k][index]=encode(o)
    if case=="dropped_vault":
        del changed["vault"][1]
    elif case=="extra_read":
        changed["read"].append(base["read"][-1])
    elif case=="duplicate_json_key":
        changed["plan"][0]=b'{"stage":"H",'+changed["plan"][0][1:]
    elif case=="corrupt_unsealed":
        changed["plan"][0]=b" "+changed["plan"][0]
    elif case=="swapped_reads":
        changed["read"][0:2]=reversed(changed["read"][0:2])
    elif case=="duplicate_unit":
        for k in FILES:
            changed[k][1]=base[k][0]
    (tmp/"catalog.json").write_bytes(catalog)
    for k in FILES:
        if case=="missing_plan" and k=="plan":
            continue
        target=tmp/(k+".jsonl")
        if changed[k]==base[k]:
            target.hardlink_to(src/(k+".jsonl"))
        else:
            raw=b"".join(changed[k])
            target.write_bytes(raw)
            if case!="corrupt_unsealed":
                book[k]=digest(raw)
    (tmp/"book.json").write_bytes(encode(book))
    seal="0"*64 if case=="spoof_seal" else token(book)
    result=audit(tmp,seal)
    need(result["structural"]=="REJECT" and "metrics" not in result,case+": non-rejection")
    need(result["first_error"]==ERRORS[case],case+": "+result["first_error"])
    counts=result["observed"]
    if case=="dropped_vault":
        need(counts["vault"]==EXPECTED-1,"missing denominator")
    if case=="extra_read":
        need(counts["read"]==EXPECTED+1,"extra denominator")
    return {"reject":result["first_error"],"first":result["location"],
            "observed":counts,"validated":result["validated"],"expected_each":EXPECTED}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("scratch",type=Path)
    ap.add_argument("--receipt",required=True)
    args=ap.parse_args()
    root=args.scratch
    stamp=args.receipt
    summary=reveal(root,stamp)
    real=summary["scenarios"]["nominal"]["id"]
    src=root/real
    base={k:(src/(k+".jsonl")).read_bytes().splitlines(keepends=True) for k in FILES}
    output={}
    for case in ERRORS:
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            output[case]=run(src,case,Path(tmp),base)
    print(encode({"negative_count":len(output),"negative_controls":output}).decode("ascii"),end="")
