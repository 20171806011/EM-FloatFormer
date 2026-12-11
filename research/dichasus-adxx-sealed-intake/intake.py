import argparse
import csv
import json
from pathlib import Path

FLAGS = (
    "held_unseen_receipt", "cutoff_frozen_on_development",
    "clock_alignment_checked", "prefix_only_calibration",
    "scorer_fields_sealed", "prefix_and_choice_precommitted",
)

def manifest():
    with Path(__file__).with_name("catalog.csv").open(newline="") as f:
        return {r["file"]: (r["day"],r["lineage"]) for r in csv.DictReader(f)}

def decide(checks, development=("ad09",), hold=("ad18","ad19")):
    if not isinstance(checks, dict) or set(checks)-set(FLAGS):
        raise ValueError("unknown audit flags or non-object")
    table=manifest()
    if not development or not hold or any(i not in table for i in (*development,*hold)):
        raise ValueError("split is empty or unknown")
    dev_days,dev_runs = map(set,zip(*(table[i] for i in development)))
    hold_days,hold_runs = map(set,zip(*(table[i] for i in hold)))
    lineage_overlap=bool(dev_runs & hold_runs)
    day_overlap=bool(dev_days & hold_days)
    missing=[f for f in FLAGS if checks.get(f) is not True]
    if lineage_overlap or day_overlap:
        pilot="REJECT_SPLIT"
    else:
        pilot="PENDING_EVIDENCE" if missing else "DESCRIPTIVE_PILOT_ONLY"
    return dict(files=len(table), documented_days=len({day for day,_ in table.values()}),
                lineage_overlap=lineage_overlap,day_overlap=day_overlap,
                either_split_unverified=bool(missing),missing=missing,pilot=pilot,
                confirmatory="NO_GO_FOR_IID_20_QUERY_EXAMPLE_AT_ONE_QUERY_PER_FILE")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--checks",type=Path)
    args=parser.parse_args()
    checks=json.loads(args.checks.read_text()) if args.checks else {}
    print(json.dumps(decide(checks),sort_keys=True))
