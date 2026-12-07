"""Archive-only test of frequency mode transmission and cross-stimulus residuals."""
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
from loader import load,audit,TRAIN

DEVICES=("iwl5300","ax210","x310")
HOLD="idx_16_run"
TEST=(-18,-17,-16,-15,-14)
OFFSETS=(-2,-1,0,1,2)

def unpack(data, s):
    joined={}
    p={}
    for warm in (True, False):
        a,b,c=(data[s,warm,dev] for dev in DEVICES)
        chk,ia,ib=audit(a,b)
        assert chk["same_frame_timing_pass"]
        ctl,_,_=audit(c,b)
        joined[str(warm)]=dict(intel=chk,x310_vs_ax210=ctl)
        for dev,row,idx in zip(DEVICES,(a,b,c),(ia,ib,np.arange(len(c[1])))):
            x=row[-1][idx]
            assert (np.isfinite(x)&(x>0)).all()
            p[dev,warm]=dict(zip(row[0],np.mean(np.log(x),axis=0)))
    tones=sorted(set.intersection(*(set(v) for v in p.values())))
    assert tones==[i for i in range(-28,29) if i]
    profiles={dev:np.array([p[dev,False][i]-p[dev,True][i] for i in tones]) for dev in DEVICES}
    return tones,profiles,joined

def command(s,i):
    if s=="alternating_magnitude": return np.log(1.5) if i%2 else np.log(.5)
    if s=="magnitude_block": return np.log(2.) if -8<=i<=7 else 0.
    if s==HOLD: return np.log(2.) if i==-16 else 0.
    raise ValueError(s)

def scale(c,y):
    u=c-c.mean(); z=y-y.mean()
    return float(u @ z / (u @ u))

def model(rows, radii):
    aa=[]; bb=[]
    for c,y in rows:
        idx=np.arange(2,len(c)-2)
        # Skip any center whose ±2 neighborhood would cross missing DC.
        idx=idx[(idx<26)|(idx>29)]
        d=np.column_stack([c[idx+j] for j in radii]); z=y[idx]
        aa.append(d-d.mean(0)); bb.append(z-z.mean())
    a,b=np.vstack(aa),np.concatenate(bb)
    w,_,rank,s=np.linalg.lstsq(a,b,rcond=None)
    return w,int(rank),s,float(np.sqrt(np.mean((a@w-b)**2)))

def test_design(c,idx,radii,guard):
    a=np.column_stack([c[idx+j] for j in radii])
    g=np.column_stack([c[guard+j] for j in radii])
    return a - g.mean(0)

def analysis(path):
    # Verify SHA-256 before the copied parser checks publisher MD5.
    for line in Path(__file__).with_name("input.sha256").read_text().splitlines():
        digest,fn=line.split()
        with (path/fn).open("rb") as f:
            assert hashlib.file_digest(f,"sha256").hexdigest()==digest
    dev=load(path,"ax210_averaging"); hold=load(path,"methodology")
    ta={s:unpack(dev,s) for s in TRAIN}; ta[HOLD]=unpack(hold,HOLD)
    modes={}
    for s,(ts,ys,j) in ta.items():
        c=np.array([command(s,i) for i in ts])
        modes[s]={k:scale(c,y) for k,y in ys.items()}
    # Repeat the mode contrast away from edges, pilots and DC.
    contrast={}
    for s,(ts,ys,j) in ta.items():
        if s==HOLD: continue
        if s=="magnitude_block":
            A=(-6,-5,-4,-3,3,4,5,6)
            B=(-26,-25,-24,-23,23,24,25,26)
        else:
            A=tuple(t for t in ts if t%2 and 4<=abs(t)<=24 and abs(t)!=21)
            B=tuple(t for t in ts if not t%2 and 4<=abs(t)<=24)
        iy=lambda y,t:y[[ts.index(i) for i in t]]
        contrast[s]={k:float((iy(y,A).mean()-iy(y,B).mean())/
                             (np.mean([command(s,i) for i in A])-np.mean([command(s,i) for i in B])))
                     for k,y in ys.items()}
    ts,ys,j=ta[HOLD]
    idx=np.array([ts.index(i) for i in TEST])
    guard=np.array([ts.index(i) for i in (-26,-25,24,25)])
    tr_cmd={s:np.array([command(s,i) for i in ta[s][0]]) for s in TRAIN}
    h_cmd=np.array([command(HOLD,i) for i in ts])
    fit={}
    for d in DEVICES:
        fit[d]={}
        truth=ys[d][idx]-ys[d][guard].mean()
        for source in (("command",) if d=="x310" else ("command","x310")):
            rows=[(tr_cmd[s] if source=="command" else ta[s][1][source],ta[s][1][d]) for s in TRAIN]
            c=h_cmd if source=="command" else ys[source]
            for radii in ((0,),(-1,0,1),OFFSETS):
                w,rank,sv,tr_rmse=model(rows,radii)
                pred=test_design(c,idx,radii,guard)@w
                fit[d][f"{source}_{len(w)}"]=dict(weights=w.tolist(),rank=rank,singular=sv.tolist(),
                    train_centered_rmse=tr_rmse,hold_rmse=float(np.sqrt(np.mean((truth-pred)**2))),
                    predicted_ln_ratio=pred.tolist())
        fit[d]["observed_ln_ratio"]=truth.tolist()
    return dict(full_mode_response=modes,interior_mode_response=contrast,hold_tones=TEST,
        alignment={s:v[2] for s,v in ta.items()},fit=fit)

if __name__=="__main__":
    print(json.dumps(analysis(Path(sys.argv[1])),indent=2,sort_keys=True))
