#!/usr/bin/env python3
"""Generate a compact output artifact, or independently rescore that artifact."""
import json, sys
from collections import Counter
from run import ARM, items, summary

def paired(rows):
    by={a:{r["id"]:r for r in rows if r["arm"]==a} for a in ARM}
    comparisons=(("raw","receipt"),("receipt","receipt_decoy"),
                 ("checked","false_receipt"),("erased","decoy_only"))
    return {
        f"{left}->{right}": dict(Counter(
            f"{'ok' if a['answer']==a['expected'] else 'wrong'}->{ 'ok' if b['answer']==b['expected'] else 'wrong'}"
            for i,a in by[left].items() for b in (by[right][i],)
        ))
        for left,right in comparisons
    }
def read_artifact(path):
    a=json.load(open(path))
    cases=items()
    assert len(a)==len(cases)
    rows=[]
    for c,(i,arm,ans) in zip(cases,a,strict=True):
        assert (i,arm)==(c["id"],c["arm"])
        rows.append({**c,"answer":ans})
    return rows

if __name__=="__main__":
    if sys.argv[1]=="pack":
        rows=[json.loads(line) for line in open(sys.argv[2])]
        with open(sys.argv[3],"w") as f:
            f.write("[\n"+",\n".join(json.dumps([r["id"],r["arm"],r["answer"]],ensure_ascii=False) for r in rows)+"\n]\n")
        assert read_artifact(sys.argv[3])==rows
    else:
        rows=read_artifact(sys.argv[2])
    print(json.dumps({"by_arm":summary(rows),"paired":paired(rows)},indent=2))
