"""MLPerf Tiny v1.3; independent decimal replay. Python 3 stdlib only."""
from pathlib import Path
from decimal import Decimal as D
from statistics import median
import argparse, hashlib, json, re, urllib.request
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--fetch",action="store_true",help="download only the pinned sources; by default use local files")
args=parser.parse_args()
sources=json.loads((root/"sources.json").read_text())
for f in sources:
    p=root/f["file"]
    if args.fetch and not p.exists():
        data=urllib.request.urlopen(f["url"],timeout=60).read()
        assert hashlib.sha256(data).hexdigest()==f["sha256"]
        p.write_bytes(data)
    assert hashlib.sha256(p.read_bytes()).hexdigest()==f["sha256"],f["file"]
text=(root/"results.txt").read_text()
parsed=json.loads((root/"results.json").read_text(),parse_float=D)
patterns={"trial":r"trial (\d+)", "n":r"Inferences\s*:\s*(\d+)", "elapsed_s":r"Elapsed time\s*:\s*([.0-9]+)","mean_mW":r"Power\s*:\s*([.0-9]+) mW","active_uJ":r"Total Energy\s*:\s*([.0-9]+) uJ","per_uJ":r"Energy/Inf\s*:\s*([.0-9]+) uJ/inf"}
official={k:list(map(D,re.findall(p,text))) for k,p in patterns.items()}
assert len(parsed)==5 and all(len(x)==5 for x in official.values())
rows=[]; million=D(10)**6; last=-1
for trial, r in enumerate(parsed):
    powr=r["power"]; vals=powr["samples"]; stamps=list(map(tuple,powr["timestamps"]))
    assert powr["extracted_power"] is None and powr["voltage"]==3 and all(v>=0 for v in vals)
    ids=[int(e) for e,i in stamps]
    assert ids==list(range(last+1,last+1+len(ids))); last=ids[-1]
    idx=[i for e,i in stamps]
    assert 0<=min(idx) and max(idx)<=len(vals) and all(x<y for x,y in zip(idx,idx[1:]))
    s,t=idx[-2:]; n=r["infer"]["iterations"]; assert n==250 and r["infer"]["warmups"]==1
    a=sum(vals[s:t])*million; dt=D(t-s)/1000; avg=a/1000/dt; per=a/n
    before=sum(vals[:s])*million; after=sum(vals[t:])*million
    whole=sum(vals)*million
    assert a+before+after==whole
    assert trial==official["trial"][trial] and n==official["n"][trial]
    assert abs(dt-official["elapsed_s"][trial])<D("1e-13")
    assert avg.quantize(D(".0001"))==official["mean_mW"][trial]
    assert a==official["active_uJ"][trial]
    assert per.quantize(D(".001"))==official["per_uJ"][trial]
    rows.append(dict(trial=trial,filename=r["file"],events=stamps,n_samples=len(vals),measured_iterations=n,warmups=1,
                     elapsed_s=dt,active_uJ=a,mean_mW=round(avg,6),active_uJ_per_inf=per,
                     full_capture_uJ=whole,pre_uJ=before,post_uJ=after,full_divided_by_250_uJ=whole/n))
active_med=median(x["active_uJ_per_inf"] for x in rows); full_med=median(x["full_divided_by_250_uJ"] for x in rows)
assert active_med.quantize(D(".0001"))==D(re.search(r"Median energy cost is ([.\d]+)",text)[1])
q=parsed[0]["power"]; j=[i for _,i in q["timestamps"]]; firsttwo=sum(q["samples"][j[0]:j[1]])*million/250
result=dict(trials=rows,exact_active_median_uJ_per_inf=active_med,median_capture_divided_by_250_uJ=full_med,
            capture_vs_active_ratio_of_medians_pct=round(100*(full_med/active_med-1),6),
            trial0_first_two_instead_of_last_two_uJ_divided_by_250=firsttwo,
            exact_total_energy_matches=len(rows))
print(json.dumps(result,indent=2,default=str))
