#!/usr/bin/env python3
"""Independently recompute primary timing ratios from raw block clocks."""
import json
import statistics
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
paths = [Path(p) for p in sys.argv[1:]] or [base / f"run{i}.json" for i in (1, 2)]
assert len(paths) == 2
runs = [json.loads(p.read_text()) for p in paths]
exact = json.loads((base / "exact-check.json").read_text())
for d in runs:
    assert all(d[k] == v for k, v in exact.items())
    assert len(d["machine"]["affinity"]) == 1
    assert set(d["machine"]["thread_limits"].values()) == {"1"}
    assert d["allocations"]["numpy_domain_sentinel_B"] >= 1024
assert exact["cost"]["common_output_arrays_payload_B"] == 784
qs = "1", "2", "4", "8", "32"
out = {}
for q in qs:
    row = []
    assert runs[0]["runs"][q]["fixed_checksum"] == runs[1]["runs"][q]["fixed_checksum"]
    for d in runs:
        case = d["runs"][q]
        assert len(case["blocks"]) == 9 and case["answers_per_block"] == 64 * int(q)
        check = {}
        for clock in ("thread_cpu_ns", "wall_ns"):
            check[clock] = {}
            for a, b in (("compact_online", "native_online"),
                         ("expanded_online", "compact_online"),
                         ("expanded_total", "compact_total")):
                ratios = []
                for x in case["blocks"]:
                    assert sorted(x["order"]) == sorted(x["cells"])
                    assert len(x["order"]) == len(x["cells"]) == 6
                    ca, cb = x["cells"][a][clock], x["cells"][b][clock]
                    assert ca > 0 and cb > 0
                    ratios.append(ca / cb)
                r = dict(min=min(ratios), median=statistics.median(ratios), max=max(ratios))
                key = a + "_over_" + b
                assert r == case["clocks"][clock]["paired_ratio"][key]
                check[clock][key] = r
        row.append(check)
    out[q] = row
passed = [int(q) for q in qs if all(x["thread_cpu_ns"]["expanded_total_over_compact_total"]
          ["median"] < 1 for x in out[q])]
print(json.dumps(dict(both_launches_lower_total_CPU_Q=passed,
                      first_tested_pass=min(passed) if passed else None,
                      not_a_guaranteed_break_even=True, ratio_by_Q_and_launch=out), indent=2))
