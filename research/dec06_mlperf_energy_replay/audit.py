"""Recompute power and derived energy rates from four pinned MLPerf entries."""
import ast
import csv
from datetime import datetime, timedelta
from decimal import Decimal, ROUND_HALF_EVEN
from pathlib import Path
import hashlib
import json
import re
import sys


def getnum(txt,key):
    m=re.search(r"^"+re.escape(key)+r"[ ]*:[ ]*([.0-9]+)[ ]*$", txt, re.M)
    if not m: raise ValueError(key)
    return Decimal(m[1])


def tm(x):
    return datetime.strptime(x,"%m-%d-%Y %H:%M:%S.%f")


def rounded(x,n=7):
    return float(Decimal(x).quantize(Decimal(1).scaleb(-n),rounding=ROUND_HALF_EVEN))


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def row(root,q,s):
    name=q+"-"+s+"-"
    files={f:root/(name+f+".txt") for f in ("accuracy","spl","mlperf_log_detail","mlperf_log_summary")}
    keyset={"power_begin","power_end","result_validity","effective_scenario","result_completed_samples_per_sec",
            "result_samples_per_second","result_tokens_per_second","result_completed_tokens_per_second"}
    keys={}
    for l in files["mlperf_log_detail"].read_text().splitlines():
        if not l.startswith(":::MLLOG "): continue
        a=json.loads(l.removeprefix(":::MLLOG "),parse_float=Decimal)
        if a["key"] in keyset:
            assert a["key"] not in keys
            keys[a["key"]]=a["value"]
    start,stop=tm(keys["power_begin"]),tm(keys["power_end"])
    log=files["mlperf_log_summary"].read_text()
    assert "Result is : VALID" in log and keys["result_validity"]=="VALID" and keys["effective_scenario"]==s
    assert stop>start
    with files["spl"].open() as rdr:
        ts=[(tm(r[1]),Decimal(r[3])) for r in csv.reader(rdr) if r and r[0]=="Time" and r[2]=="Watts" and Decimal(r[3])>0]
    assert all(a[0]<b[0] for a,b in zip(ts,ts[1:]))
    assert ts[0][0]<start<stop<ts[-1][0]
    def watts(shift=0):
        sl=timedelta(seconds=shift)
        vals=[w for t,w in ts if start+sl<t<stop+sl]
        return len(vals),sum(vals)/len(vals)
    n,w=watts()
    kind="Completed " if s=="Server" else ""
    sample=getnum(log,kind+("samples" if kind else "Samples")+" per second")
    token=getnum(log,kind+("tokens" if kind else "Tokens")+" per second")
    assert abs(sample-keys["result_completed_samples_per_sec" if kind else "result_samples_per_second"]) <= Decimal(".0051")
    assert abs(token-keys["result_completed_tokens_per_second" if kind else "result_tokens_per_second"]) <= Decimal(".05")
    raw_accuracy=files["accuracy"].read_text()
    acc=ast.literal_eval(next(l for l in raw_accuracy.splitlines() if l.startswith("{")))
    result=dict(scenario=s, tier=q, window_begin=keys["power_begin"],window_end=keys["power_end"],
        meter_samples=n, watts=rounded(w,4), samples_s=float(sample), output_tokens_s=float(token),
        joules_per_completed_sample=rounded(w/sample), joules_per_output_token=rounded(w/token),
        window_shift_max_watt_difference=rounded(max(abs(watts(k)[1]-w) for k in [-1,1]),5),
        accuracy={k:v for k,v in acc.items() if k.startswith("rouge")},hashes={k:sha(v) for k,v in files.items()})
    if s=="Server":
        result.update(p99_first_token_ms=rounded(getnum(log,"99.00 percentile first token latency (ns)")/1000000,4),
                      p99_per_output_token_ms=rounded(getnum(log,"99.00 percentile time to output token (ns)")/1000000,4))
    return result


def run(root):
    root=Path(root)
    system=json.loads((root/"system.json").read_bytes())
    assert system["accelerators_per_node"]==8 and system["division"]=="closed"
    rows=[row(root,q,s) for s in ("Offline","Server") for q in ("99","99.9")]
    basis=("spl","mlperf_log_detail","mlperf_log_summary")
    def same(a,b): return all(a["hashes"][k]==b["hashes"][k] for k in basis)
    assert same(*rows[:2]) and not same(*rows[2:]) and rows[0]["accuracy"]==rows[1]["accuracy"]
    assert rows[0]["hashes"]["accuracy"]!=rows[1]["hashes"]["accuracy"]
    return dict(system=dict(accelerator=system["accelerator_model_name"], n=system["accelerators_per_node"],
                framework=system["framework"],sha256=sha(root/"system.json")), rows=rows,
                distinct_performance_power_bundles=len({tuple(a["hashes"][k] for k in basis) for a in rows}),
                ratio_server_vs_offline_energy_per_sample={
                    q:rounded(Decimal(str(rows[2+i]["joules_per_completed_sample"]))/
                              Decimal(str(rows[i]["joules_per_completed_sample"])),5)
                    for i,q in enumerate(("99","99.9"))})


if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),indent=2,sort_keys=True))
