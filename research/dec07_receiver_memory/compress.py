"""Pre-query receiver memory: equal byte budgets, fixed old-only encoders."""
import json
import sys
from collections import defaultdict
import numpy as np
from replay import load, OLD, ANCHORS, SHA256

N = 56
TONES = np.array([i for i in range(-28,29) if i])
BASIS = np.cos(np.pi * (np.arange(N)[:,None]+.5) * np.arange(N)[None,:]/N)
ANCHOR_IDX = np.searchsorted(TONES,ANCHORS)
TEST = np.flatnonzero(~np.isin(TONES,ANCHORS))
BYTES = (7,14,28,56)

def uniform(x, bits):
    # Exactly represent the two important physical states (0 and 1).
    # Other values are quantized on different fixed, public grids.
    if bits == 1:
        levels = np.array([0.,1.])
    else:
        levels = np.r_[0.,np.linspace(.5,1.5,2**bits-1)]
    idx = np.argmin(abs(x[:,None]-levels),axis=1)
    return idx, levels

def wire(indices, bits, length):
    # Actual packed representation. No metadata or query-dependent fields.
    assert len(indices)*bits == 8*length
    expanded = ((indices[:,None] >> np.arange(bits))&1).astype(np.uint8)
    payload = np.packbits(expanded.ravel()).tobytes()
    assert len(payload) == length
    raw = np.unpackbits(np.frombuffer(payload,dtype=np.uint8)).reshape(-1,bits)
    recovered = raw @ (1 << np.arange(bits))
    assert np.array_equal(indices,recovered)
    return recovered

def encode(x, length, method):
    if method == "per_tone":
        bits = length//7
        q, lev = uniform(x,bits)
        return lev[wire(q,bits,length)]
    if method == "blocks":
        groups = np.array_split(np.arange(N),length)
        q, lev = uniform(np.array([np.mean(x[g]) for g in groups]),8)
        return np.repeat(lev[wire(q,8,length)],[len(g) for g in groups])
    if method == "cosine":
        h = BASIS[:,:length]
        coeff = ((x-1) @ h)/np.sum(h*h,axis=0)
        q = np.rint(np.clip(coeff,-1,1)*127).astype(int)+127
        return 1+h @ ((wire(q,8,length)-127)/127)
    if method == "mask_two_levels":
        mask=(x>=.5).astype(int)
        # Mask uses 7 bytes; each class mean uses one byte, [0,1.5].
        levels=np.array([np.mean(x[mask==j]) if (mask==j).any() else float(j)
                         for j in (0,1)])
        q=np.rint(np.clip(levels,0,1.5)*170).astype(int)
        return (wire(q,8,2)/170)[wire(mask,1,7)]
    raise ValueError(method)

def stats(rows):
    out={}
    for name, parts in sorted(rows.items()):
        e=np.concatenate([p[0] for p in parts])
        confusion=np.sum([p[1] for p in parts],axis=0)
        out[name]=dict(mae=round(float(abs(e).mean()),8),rmse=round(float(np.sqrt((e*e).mean())),8),
            low_slope_tp_fp_fn_tn=confusion.tolist())
    return out

def run(path):
    data=load(path)
    scopes=defaultdict(lambda:defaultdict(list))
    shape=[]
    for new,old in OLD.items():
        for dev,ant in sorted(set(data[new]) & set(data[old])):
            x,y=(np.array([data[ch][dev,ant][t] for t in TONES]) for ch in (old,new))
            assert len(data[new][dev,ant]) == len(data[old][dev,ant]) == N
            predictions={"ideal":np.ones(N),"float_atlas":x,
                        "four_fresh":np.interp(TONES,ANCHORS,y[ANCHOR_IDX])}
            for b in BYTES:
                for kind in ("per_tone","blocks","cosine"):
                    predictions[f"{kind}_{b}B"]=encode(x,b,kind)
            predictions["cyclic_sham_7B"]=np.roll(predictions["per_tone_7B"],1)
            for kind in ("mask_two_levels","blocks","cosine"):
                predictions[f"{kind}_9B"]=encode(x,9,kind)
            for name, p in tuple(predictions.items()):
                if name not in ("four_fresh","ideal"):
                    a=p[ANCHOR_IDX]
                    g=float(a @ y[ANCHOR_IDX]/(a @ a)) if a @ a else 1.
                    predictions[name+"_plus_4"]=p*g
            for name, p in predictions.items():
                yh,yl=p[TEST]<.5,y[TEST]<.5
                c=np.array([(yh&yl).sum(),(yh&~yl).sum(),(~yh&yl).sum(),(~yh&~yl).sum()])
                for scope in ("ALL",f"ch{new}",dev,f"{dev}_ch{new}"):
                    scopes[scope][name].append((p[TEST]-y[TEST],c))
            shape.append(dict(channel=new,old=old,receiver=dev,antenna=ant,
                low_old=int((x[TEST]<.5).sum()),low_new=int((y[TEST]<.5).sum()),
                low_agreement=int(((x[TEST]<.5)==(y[TEST]<.5)).sum())))
    return dict(sha256=SHA256,anchors=ANCHORS,bytes=BYTES,test_points=len(shape)*len(TEST),
        panels=shape,metrics={k:stats(v) for k,v in scopes.items() if "_ch" not in k})
if __name__=="__main__":
    print(json.dumps(run(sys.argv[1]),sort_keys=True,separators=(",",":")))
