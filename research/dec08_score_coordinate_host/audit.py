"""Confirm a replay subset matches the original inference artifact."""
import json
from pathlib import Path
import sys
from host import cases, VARIANTS, stat

ROWS=lambda p:json.loads(Path(p).read_text())
def index(r):
    return r["event"],r["pair"],r["format"],r["swap"]

def verify(data, path):
    available={(e,j,k,s): (x>y if s==0 else y>x) for e,j,x,y in cases(data)
               for k in VARIANTS for s in (0,1)}
    rows=ROWS(path)
    assert len(rows)==len(available) and {index(r) for r in rows}==available.keys()
    assert all(r["truth_A"]==available[index(r)] for r in rows)
    s=stat(rows)
    assert s["erased"]["paired_ties"]==s["erased"]["complete_pairs"]
    return rows

if __name__=="__main__":
    rows=verify(sys.argv[1],sys.argv[2])
    if len(sys.argv)>3:
        base={index(r):r for r in rows}
        q=ROWS(sys.argv[3])
        vals=[abs(r[k]-base[index(r)][k]) for r in q for k in ("a","b")
              if r[k] is not None and base[index(r)][k] is not None]
        print(json.dumps(dict(subset_rows=len(q), exact_rows=sum(base[index(r)]==r for r in q),
              max_token_logp_diff=max(vals),greedy_matches=sum(base[index(r)]["greedy"]==r["greedy"] for r in q)),
              sort_keys=True))
