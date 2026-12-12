"""Local integrity and independent summary sanity checks, not a source replay."""
from hashlib import sha256
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent

def check(ok,why):
    if not ok:
        raise RuntimeError(why)

def run():
    for row in (BASE/"SHA256SUMS").read_text().splitlines():
        expected,name=row.split("  ",1)
        check(sha256((BASE/name).read_bytes()).hexdigest()==expected,name)
    data=json.loads((BASE/"RESULT.json").read_bytes())
    check(sha256((BASE/"LOCK.md").read_bytes()).hexdigest()==data["lock_sha256"],"lock")
    stamps=data["timing"]
    check(stamps["all_450_stamps_equal"] and stamps["export_clock_numeric_gate"],"export")
    check(len(set(s["vector_sha256"] for s in stamps["per_register"].values()))==1,"timestamps")
    check(len(stamps["pairwise_max_skew_ns"])==6 and
          max(stamps["pairwise_max_skew_ns"].values())==0,"skews")
    check(stamps["witness_to_truth_ns"][0]-60_000_000==73_099_771,"guard arithmetic")
    for r in ("R1","R2"):
        for s in data["support"][r].values():
            check(len(s["moving_bits"])==14 and s["moving"]==s["moving_bits"].count("1")
                  and s["quiet"]==s["moving_bits"].count("0"),"counts")
    a,b=[data["support"]["R1"][k] for k in ("prefix","suffix")]
    check(a["moving"]+b["moving"]==a["quiet"]+b["quiet"]==14,"balance")
    check(a["quiet"]==b["moving"]==2,"support")
    check(all(s["moving"]==0 for s in data["support"]["R2"].values()),"inactive")
    check(not data["primary_support_pass"] and not data["rf_fit_performed"]
          and data["rf_score"] is None,"stop")
    # Independent combinatorial certificate: earliest fit end, latest test start.
    # The two unscored blocks need not (and must not) be read.
    earliest_end=14 if a["quiet"]<3 else None
    latest_start=15 if b["moving"]<3 else None
    check(earliest_end+2>latest_start,"one empty block forces failure")
    order=data["post_gate_order_check"]
    check(order["attempts"]==4*29*28//2 and order["qualifying_splits_over_all_completions"]==0,
          "order certificate")
    print("Integrity and summary checks passed. Use audit.py for source replay.")

if __name__=="__main__":
    run()
