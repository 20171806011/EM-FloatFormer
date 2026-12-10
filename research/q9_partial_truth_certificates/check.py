"""Pinned audit of partial-truth certificates; no model or new physical read."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import numpy as np
import audit as a
import annotation
import clique

def correctness_rows(data):
    frames=list(a.records(data))
    keep=np.delete(np.arange(30),a.ANCHOR)
    idx=np.array([np.roll(a.ORDER,-i)[:6] for i in range(29)])
    sets={'address':[],'rank':[]}
    for mode in (1,2,3):
        group=[r for r in frames if r[1]==mode]; _,_,z=group[0]
        thr=np.quantile(np.abs(z[keep]),[1/3,2/3],method='linear')
        def cls(v):return np.searchsorted(thr,np.abs(v),side='right')
        old=cls(z)[idx]
        for seq,_,future in group[1:]:
            new=cls(z*(future[a.ANCHOR]/z[a.ANCHOR]))[idx]; true=cls(future)[idx]
            for typ in sets:
                oo,nn,yy=(old,new,true) if typ=='address' else tuple(np.sort(v,axis=1) for v in (old,new,true))
                for j,(v,w) in enumerate(zip(oo==yy,nn==yy)):
                    sets[typ].append((seq,mode,j,tuple(v),tuple(w)))
    return sets

def main(data):
    assert len(data)==11455 and sha256(data).hexdigest()==a.DIGEST
    base=a.run(data)
    assert base["panels"]==754 and base["unique_bin_targets"]==754
    assert base["bin_transitions"]==dict(stay_wrong=213,help=123,harm=67,stay_right=351)
    assert base["panel_transitions"]==dict(stay_wrong=543,help=37,harm=69,stay_right=105)
    ss,ff=clique.exhaustive()
    print(f"Exact tiny junction-tree enumeration: {ss} margin signatures, {ff} attainable integer counts.")
    print(f"Exact sorted candidate comparisons checked against all decision trees: {annotation.verify_small()}.")
    print("Pinned Intel trace, 26 later packets, 754 overlapping panels, one recording.")
    print("Unique address transitions (wrong->wrong, help, harm, right->right): 213, 123, 67, 351.")
    print("Sorted panel transitions (wrong->wrong, help, harm, right->right): 543, 37, 69, 105.")
    print("Signed new-minus-old whole-correct counts; widths 1 through 6:")
    rows=correctness_rows(data); witnesses=0
    for typ in ['rank','address']:
        for label,key in [('pooled',lambda s,m,i,o:0),('old whole correctness',lambda s,m,i,o:all(o)),
                          ('old correctness mask',lambda s,m,i,o:o),('packet plus old whole correctness',lambda s,m,i,o:(s,all(o)))]:
            stats,nt=clique.audited_intervals(rows[typ],key)
            print(f"  {typ}/{label}: {stats}")
            witnesses+=nt
    print(f"  Built and rechecked {witnesses} exact endpoint completions across nonempty strata.")
    p,pre,prea,changed,flows=annotation.final_replay(data)
    assert [sum(n for (*_,d),n in flows.items() if d==i) for i in (-1,1)]==[69,37]
    print(f"Known new candidate, hidden truth: changed {changed}; indistinguishable old/new 213.")
    print(f"  static vs adaptive worst-case rank probes: {sorted(p.items())}")
    print(f"  aggregate per-panel budgets: static {sum(a*n for (a,b),n in p.items())}; adaptive {sum(b*n for (a,b),n in p.items())}.")
    for j,win in enumerate(["all gains","[0.8,1.25]","[0.9,1.1]"]):
        print(f"Candidate not yet known; gain menu {win}: qualifying panels {sum(n for (k,_),n in pre.items() if k==j)} (assumed, not calibrated)")
        print(f"  static depth histogram {sorted((d,n) for (k,d),n in pre.items() if k==j)}")
        print(f"  adaptive depth histogram {sorted((d,n) for (k,d),n in prea.items() if k==j)}")
    assert [v for k,v in p.items() if k[0]!=0]==[v for k,v in p.items() if k[1]!=0]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path)
    arg=p.parse_args()
    if arg.data: main(arg.data.read_bytes())
    else:
        with urlopen(a.URL,timeout=30) as resp: main(resp.read())
