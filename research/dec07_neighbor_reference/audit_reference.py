"""Change the reference on the same joined frames, not the stimulus."""
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
from loader import load, audit, FAR, TEST

GUARDS = {"original": FAR, "disjoint": (-28,-27,26,27)}
TEST_SHA = "9e36612b6769ade7d96349ad0a4b42d18eac25fb018e03c769e4fdca2e8d42aa"

def selected(path):
    if TEST_SHA is not None:
        with (path / "methodology.zip").open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == TEST_SHA
    q = load(path, "methodology")
    assert {k[0] for k in q} == {"idx_16_run"}
    joins, a, b = {}, {}, {}
    for warm in (True, False):
        key = "idx_16_run", warm
        x,y = q[key+("iwl5300",)], q[key+("ax210",)]
        joins[str(warm)], i, j = audit(x,y)
        assert joins[str(warm)]["same_frame_timing_pass"]
        a[warm] = x[0],x[3][i]
        b[warm] = y[0],y[3][j]
    return joins, {"iwl5300":a,"ax210":b}

def measure(rows):
    tones, warm = rows[True]
    rt, run = rows[False]
    assert tones == rt and len(warm) and len(run)
    assert np.all(np.isfinite(warm)&(warm>0)) and np.all(np.isfinite(run)&(run>0))
    pos = [tones.index(t) for t in TEST]
    lw,lr = np.log(warm),np.log(run)
    delta = lr.mean(0)-lw.mean(0)
    pct = lambda t: np.round(100*np.expm1(t),6).tolist()
    out = dict(raw_mean_log_change_pct=pct(delta[pos]),
        shape_vs_upper_neighbor_mean_log_change_pct=pct(delta[pos]-delta[tones.index(-15)]))
    for name,indices in GUARDS.items():
        ix=[tones.index(i) for i in indices]
        dw,dr=lw[:,ix].mean(1),lr[:,ix].mean(1)
        gd=dr.mean()-dw.mean()
        w,r=lw-dw[:,None],lr-dr[:,None]
        nd=r.mean(0)-w.mean(0)
        assert np.max(abs(nd-(delta-gd)))<1e-11
        md=np.median(np.exp(r[:,pos]),axis=0)/np.median(np.exp(w[:,pos]),axis=0)-1
        halves=[]
        for ww,rr in zip(np.array_split(w,2),np.array_split(r,2)):
            halves.append(pct(rr.mean(0)[pos]-ww.mean(0)[pos]))
        out[name]=dict(guard_change_pct=pct(gd),guard_tone_changes_pct=pct(delta[ix]),
            norm_mean_log_change_pct=pct(nd[pos]),norm_median_change_pct=np.round(100*md,6).tolist(),
            descriptive_half_split_pct=halves)
    return out

def run(path):
    joins,rows=selected(path)
    return dict(tones=TEST, guards=GUARDS, joins=joins, receivers={d:measure(r) for d,r in rows.items()})

if __name__=="__main__":
    print(json.dumps(run(Path(sys.argv[1])),sort_keys=True,indent=2))
