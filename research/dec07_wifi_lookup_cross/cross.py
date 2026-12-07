#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from collections import Counter
import csv,hashlib,io,json,sys
import numpy as np
from uji_pinned import load as load_uji, cache, EXPECTED as UJI_HASH

TAMPERE_HASH="25953400917ef0ced784e9cfd653698b1cdda9bd094a1da595cfca81e43dbd4d"
NAMES=("mask8","8x8","8x16","mask16","16x8","16x16")
def verify(path,hexdigest):
    assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==hexdigest
def load_tampere(path):
    verify(path,TAMPERE_HASH)
    x,z,dev,day=[],[],[],[]
    with ZipFile(path) as arc:
        def read(split,field):
            with arc.open(f'FINGERPRINTING_DB/{split}_{field}_21Aug17.csv') as f:
                return list(csv.reader(io.TextIOWrapper(f,newline="")))
        for split,n in (("Training",697),("Test",3951)):
            r,c,d,t=(read(split,field) for field in ("rss","coordinates","device","date"))
            assert len(r)==len(c)==len(d)==len(t)==n
            x.extend(r); z.extend(float(a[2]) for a in c)
            dev.extend(v[0] for v in d); day.extend(v[0][:10] for v in t)
    x=np.array(x,dtype=np.int16)
    assert x.shape==(4648,992) and np.all((x==100)|(x<=0))
    return x,np.array(z),np.array(dev),np.array(day)

def replay(ref,query,rt,qt,eligible,return_refs=False):
    ref={k:cache(ref,k) for k in (8,16)}
    query={k:cache(query,k) for k in (8,16)}
    masks={k:ref[k]!=100 for k in ref}
    sz={k:masks[k].sum(1) for k in ref}
    selected=np.full((len(qt),6),-1,dtype=np.int32)
    covered=np.zeros((len(qt),2),dtype=bool)
    n_short=np.zeros((len(qt),2),dtype=np.int32)
    for i,label in enumerate(qt):
        el=eligible(i)
        keys={k:np.flatnonzero(query[k][i]!=100) for k in ref}
        for a,j in ((8,0),(16,3)):
            kk=keys[a]
            s=masks[a][:,kk].sum(axis=1)
            valid=(s>0)&el
            if not np.any(valid): continue
            ds=np.full(len(rt),np.inf)
            ds[valid]=1.-s[valid]/(sz[a][valid]+len(kk)-s[valid])
            ids=np.argsort(ds,kind="stable")[:min(512,valid.sum())]
            covered[i,j//3]=np.any(rt[ids]==label)
            n_short[i,j//3]=len(ids)
            selected[i,j]=ids[0]
            for b,k in ((8,1),(16,2)):
                rb=ref[b][np.ix_(ids,keys[b])]
                qb=query[b][i,keys[b]]
                valid_r=(rb!=100)
                count=valid_r.sum(axis=1)
                signed=np.abs(qb-rb)
                ae=np.full(len(ids),30.,dtype=np.float64)
                ok=count>0
                ae[ok]=(signed*valid_r).sum(axis=1)[ok]/count[ok]
                combined=ds[ids]+0.25*np.minimum(ae,30.)/30.
                selected[i,j+k]=ids[np.argmin(combined)]
    if return_refs: return selected
    answer=selected>=0
    success=answer & (rt[np.maximum(selected,0)]==qt[:,None])
    return success,answer,covered,n_short

def summarize(scored,cohorts):
    s,a,c,m=scored
    results={}
    for title,g in cohorts.items():
        counts={name:{"correct":int(s[g,k].sum()),"answered":int(a[g,k].sum())}
                for k,name in enumerate(NAMES)}
        pairs={}
        for j,k in [(1,5),(1,2),(1,4),(4,5),(2,5),(0,3),(0,1),(3,5)]:
            pairs[f"{NAMES[j]}->{NAMES[k]}"]=[int((~s[g,j]&s[g,k]).sum()),
                                              int((s[g,j]&~s[g,k]).sum())]
        results[title]={"n":int(np.asarray(g).sum()),"counts":counts,
                        "shortlist_true_label":c[g].sum(axis=0).tolist(),
                        "shortlist_median_size":np.median(m[g],axis=0).tolist(),
                        "gained_lost":pairs}
    return results

def main(uji,tam):
    verify(uji,UJI_HASH)
    with ZipFile(uji) as arc:
        tr,meta=load_uji(arc,"training")
        va,tag=load_uji(arc,"validation")
    unseen=~np.isin(tag[:,2],np.unique(meta[:,2])); assert unseen.sum()==714
    trgt=meta[:,0]*10+meta[:,1]
    uv=replay(tr,va[unseen],trgt,tag[unseen,0]*10+tag[unseen,1],lambda _:np.ones(len(meta),bool))
    u=summarize(uv,{"all":np.ones(714,bool)})["all"]
    assert [u["counts"][m]["correct"] for m in ("mask8","8x8","mask16","16x16")]==[602,654,562,621]
    x,y,d,t=load_tampere(tam)
    d_counts=Counter(d); assert len(d_counts)==21
    grouped=sorted(d_counts,key=lambda a:(-d_counts[a],a))
    cohorts={"all":np.ones(len(x),bool),"stable_size":np.array([d_counts[z]>=81 for z in d])}
    cohorts.update({f"group_{i+1:02d}":d==z for i,z in enumerate(grouped) if d_counts[z]>=81})
    assert len(cohorts)==17
    outputs={"uji_previous_split":u}
    for name,rule in (("leave_device",lambda i:d!=d[i]),
                      ("leave_device_and_day",lambda i:(d!=d[i])&(t!=t[i]))):
        stats=summarize(replay(x,x,y,y,rule),cohorts)
        stats["macro_stable_size_correct_pct"]={
            k:round(100*np.mean([g["counts"][k]["correct"]/g["n"] for t,g in stats.items()
                                 if t.startswith("group_")]),6) for k in NAMES}
        outputs[name]=stats
    print(json.dumps(outputs,indent=2))

if __name__=="__main__": main(*sys.argv[1:])
