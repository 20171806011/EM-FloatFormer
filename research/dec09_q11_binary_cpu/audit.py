#!/usr/bin/env python3
"""Prospective strict binary scoring; invalids never silently become LO."""
import collections,json,sys
from pathlib import Path
from itertools import product
HERE=Path(__file__).resolve().parent
LEGL={"HI":1,"LO":0}
def pairs(grid,axis):
    out=[]
    for j,k in product(range(2),repeat=2):
        keys=sorted((u for u in grid if tuple(v for i,v in enumerate(u) if i!=axis)==(j,k)),key=lambda u:u[axis])
        a,b=[grid[u] for u in keys]
        out.append("unscorable" if a is None or b is None else f"{a}->{b}")
    return dict(sorted(collections.Counter(out).items()))

def report(rows):
    return {"rows":len(rows),"valid":sum(r["prediction"] is not None for r in rows),
            "invalid":sum(r["prediction"] is None for r in rows),
            "correct":sum(r["prediction"]==r["expected"] for r in rows),
            "wrong_if_valid":sum(r["prediction"] is not None and r["prediction"]!=r["expected"] for r in rows)}

def main(path):
    tr={r["case_id"]:r for l in (HERE/"truth.jsonl").read_text().splitlines() if (r:=json.loads(l))}
    rows=[json.loads(l) for l in path.read_text().splitlines()]
    assert len(rows)==len(tr)==10 and {r["case_id"] for r in rows}==set(tr)
    full=[]
    for r in rows:
        h=tr[r["case_id"]]
        assert r["arm"]==h["arm"] and isinstance(r["raw_output"],str)
        d=LEGL.get(r["raw_output"].strip())
        full.append(dict(h,raw_output=r["raw_output"],prediction=d))
    intact=sorted((r for r in full if r["arm"]=="intact"),key=lambda r:(r["P"],r["N"],r["S"]))
    control=sorted((r for r in full if r["arm"]=="format"),key=lambda r:r["expected"])
    summ={a:report(r) for a,r in (("intact",intact),("supplied_answer",control))}
    def result(seq):
        return {name:pairs({(r["P"],r["N"],r["S"]):r[seq] for r in intact},a) for a,name in enumerate(("P","N","S_bundle"))}
    summ["intact_pairs"]=result("prediction")
    summ["oracle_pairs"]=result("P")
    summ["status_proxy_pairs"]=result("S")
    summ["intact_cells"]=intact
    summ["positive_control_cells"]=control
    print(json.dumps(summ,indent=2,sort_keys=True))
if __name__=="__main__":main(Path(sys.argv[1]))
