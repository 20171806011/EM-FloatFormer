#!/usr/bin/env python3
"""Additional provenance audit, not used for fitting, selecting or scoring."""
import csv
from pathlib import Path
from statistics import median
import sys

from replay import PIN, check, jwrite, rf, truth

data, out = map(Path,sys.argv[1:])
all_meta={}
for group in ('grid','random'):
    points, info = rf(data,group)
    gt, _ = truth(data,group)
    spans=[max(rr[0] for rr in r.values())-min(rr[0] for rr in r.values())
           for r in points.values()]
    raw=check(data,group,'processed.csv')
    lab=check(data,group,'gt.csv')
    with raw.open(newline='') as f:
        read=csv.DictReader(f)
        rh=read.fieldnames
        header_nonempty={k:0 for k in ('header.seq','header.frame_id') if k in rh}
        for r in read:
            for k in header_nonempty:
                header_nonempty[k] += bool(r[k].strip())
    with lab.open(newline='') as f:
        gh=csv.DictReader(f).fieldnames
    all_meta[group]={
        "bag":info["name"],"rf_csv_headers":rh,"gt_csv_headers":gh,
        "weather_or_per_frame_hard_los_independently_certified":False,
        "header_nonempty_rows":header_nonempty,
        "all_anchor_logtime_spans_ns":{
            "median":median(spans),"max":max(spans),
            "p95_order_statistic":sorted(spans)[int(len(spans)*.95)],
        },
        "gt_unique_logtime_ns":len(gt),
        "gt_logtime_start_end_ns":[min(gt),max(gt)],
        "receipted_files":{name:{"bytes":check(data,group,name).stat().st_size, "sha256":sha}
                            for name,sha in PIN[group].items()
                            if name != "anchors.csv"},
    }
jwrite(out,all_meta)
