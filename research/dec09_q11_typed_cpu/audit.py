#!/usr/bin/env python3
"""Locked score, with separate grammar, consistency and task errors."""
import collections,json,re,sys
from pathlib import Path
from itertools import product
HERE=Path(__file__).resolve().parent
PAT=re.compile(r"^S1:(HI|LO) ANS:(YES|NO)$")

def normalize(x):
    s=next((l.strip() for l in x.splitlines() if l.strip()),"")
    return " ".join(s.upper().replace("|"," ").replace(";"," ").split())

def classified(text,expected):
    h=PAT.fullmatch(normalize(text))
    if not h: return ("malformed",None)
    a,b=(int(x in ("HI","YES")) for x in h.groups())
    if a!=b: return ("inconsistent",None)
    return ("exact" if a==expected else "wrong",a)

def contrasts(grid):
    result={}
    for axis,label in [(0,"physics_P"),(1,"nuisance_N"),(2,"status_bundle_S")]:
        vals=[]
        for j,k in product(range(2),repeat=2):
            keys=sorted((u for u in grid if tuple(v for i,v in enumerate(u) if i!=axis)==(j,k)),key=lambda u:u[axis])
            a,b=[grid[u] for u in keys]
            vals.append("unscorable" if a is None or b is None else f"{a}->{b}")
        result[label]=dict(sorted(collections.Counter(vals).items()))
    return result

def counts(rows):
    return dict(sorted(collections.Counter(r["outcome"] for r in rows).items()))

def main(path):
    truth={r["case_id"]:r for l in (HERE/"truth.jsonl").read_text().splitlines() if (r:=json.loads(l))}
    rows=[json.loads(l) for l in path.read_text().splitlines()]
    assert len(rows)==18 and len({r["case_id"] for r in rows})==18 and set(r["case_id"] for r in rows)==set(truth)
    merged=[]
    for r in rows:
        tr=truth[r["case_id"]]
        assert r["arm"]==tr["arm"] and isinstance(r["raw_output"],str)
        c,y=classified(r["raw_output"],tr["expected"])
        merged.append(dict(tr,outcome=c,predicted=y,normalized=normalize(r["raw_output"])))
    intact=[r for r in merged if r["arm"]=="intact"]
    def pos(r):return r["P"],r["N"],r["S"]
    summary={a:counts(r for r in merged if r["arm"]==a) for a in ("intact","status_only","format")}
    summary["status_only_note"]="exact/wrong here denotes coincidence with hidden labels, not available physics."
    summary["intact_pairs"]=contrasts({pos(r):r["predicted"] for r in intact})
    summary["intact_cells"]=sorted(intact,key=pos)
    for a,k in [("signed_byte_oracle","P"),("status_proxy","S")]:
        summary[a]={"exact":sum(r[k]==r["P"] for r in intact),"n":len(intact),
                    "pairs":contrasts({pos(r):r[k] for r in intact})}
    print(json.dumps(summary,indent=2,sort_keys=True))
if __name__=="__main__": main(Path(sys.argv[1]))
