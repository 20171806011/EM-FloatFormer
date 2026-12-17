"""Strictly separated prefix gate: partition -> prepare -> score."""
import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile
import numpy as np

DIGEST = "c657ee8635275145b11c9e4ed3b4647b876f8acb638e61e7b1a6a18f27e0472a"
URL = "https://archive.ics.uci.edu/static/public/348/indoor+user+movement+prediction+from+rss+data.zip"
FOLDS=((1,2,3),(2,3,1),(3,1,2))
K=15
STATES=np.array([[0,0],[1,0],[0,1],[1,1]])
HERE=Path(__file__).resolve().parent

def dumps(x):
    return json.dumps(x,sort_keys=True,indent=2,allow_nan=False)+"\n"
def sha(s):
    return sha256(s.encode() if isinstance(s,str) else s).hexdigest()
def hashfile(p):
    return sha(p.read_bytes())
def save(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(dumps(x),encoding="utf-8")
def read(p):
    return json.loads(p.read_text("utf-8"))
def code_id():
    return dict(code=hashfile(HERE/"experiment.py"),protocol=hashfile(HERE/"PROTOCOL.md"))

def partition(source, root):
    b=source.read_bytes()
    assert sha(b)==DIGEST
    groups={}
    with ZipFile(BytesIO(b)) as z:
        rows=np.loadtxt(z.open("groups/MovementAAL_DatasetGroup.csv"),delimiter=",").astype(int)
        N=0
        for i,g in rows:
            x=np.loadtxt(z.open(f"dataset/MovementAAL_RSS_{i}.csv"),delimiter=",",ndmin=2)
            assert x.shape[1]==4 and np.isfinite(x).all()
            N+=len(x)
            groups.setdefault(int(g),[]).append((int(i),x))
        assert len(rows)==314 and N==13197 and set(groups)=={1,2,3}
    assert sum(len(x)>=24 for a in groups.values() for _,x in a)==279
    for f,c,t in FOLDS:
        dir_=root/f"held{t}"
        fit=[{'id':i,'v':x[:24].tolist()} for i,x in sorted(groups[f]) if len(x)>=24]
        cal=[{'id':i,'v':x[:24].tolist()} for i,x in sorted(groups[c]) if len(x)>=24]
        pre=[{'id':i,'v':x[:16].tolist()} for i,x in sorted(groups[t]) if len(x)>=24]
        post=[{'id':i,'new':x[16:24,1].tolist(),'truth':x[16:24,2:4].tolist()}
              for i,x in sorted(groups[t]) if len(x)>=24]
        save(dir_/"chooser"/"fit.json",{'group':f,'rows':fit})
        save(dir_/"chooser"/"calibrate.json",{'group':c,'rows':cal})
        save(dir_/"chooser"/"prefix.json",{'group':t,'rows':pre})
        save(dir_/"scorer"/"offered-hidden.json",{'group':t,'rows':post})

def parse(p,steps):
    a=read(p); ids=[r["id"] for r in a["rows"]]
    assert ids==sorted(set(ids))
    x=np.array([r["v"] for r in a["rows"]])
    assert x.shape==(len(ids),steps,4) and np.isfinite(x).all()
    return a["group"],ids,x
def features(block):
    h=block.shape[1]//2
    return np.stack([block.mean(1),block.std(1),block[:,:h].mean(1),
                     block[:,h:].mean(1),block[:,-1]-block[:,0]],axis=-1)
def old_feat(prefix):
    return features(prefix).reshape(len(prefix),-1)
def joint_feat(prefix,offered):
    return np.c_[old_feat(prefix),features(offered[:,:,None])[:,0,:]]
def build(x):
    sd=x.std(0); keep=np.any(x!=x[:1],axis=0)
    assert np.all(sd[keep]>0)
    return dict(x=x.tolist(), sd=sd.tolist(), keep=keep.tolist())
def predict(model,key,xt):
    s=model[key]
    x=np.array(s["x"]); scale=np.array(s["sd"]); h=np.array(s["keep"])
    d=np.sum(((x[None,:,h]-xt[:,None,h])/scale[h])**2,axis=2)
    ix=np.argsort(d,axis=1,kind="stable")[:,:K]
    z=np.array(model["labels"])[ix]
    counts=np.stack([(z==v).sum(1) for v in range(4)],axis=1)
    assert np.all(counts.sum(1)==K)
    modes=(2*(counts@STATES)[:,0]>K).astype(int)+2*(2*(counts@STATES)[:,1]>K)
    conf=counts[np.arange(len(modes)),modes]
    return modes,conf
def actual(model,x):
    return ((x.mean(axis=1)>np.array(model["threshold"]))@np.array([1,2]))
def drift(x):
    return abs(x[:,12:16,1].mean(1)-x[:,8:12,1].mean(1))
def qualify(hist):
    n=sum(hist); delta=hist[2]-hist[0]
    return ((delta>0)-(delta<0)) if n>=12 and 20*abs(delta)>=n+8 else 0
def profile(hist):
    return {"calibration_counts":hist,"posterior_counts":[z+a for z,a in zip(hist,(1,6,1))],
            "declared_sign":qualify(hist)}
def prepare(chooser, out):
    assert {p.name for p in chooser.iterdir()}=={"fit.json","calibrate.json","prefix.json"}
    f,fi,fit=parse(chooser/"fit.json",24)
    c,ci,cal=parse(chooser/"calibrate.json",24)
    t,ti,test=parse(chooser/"prefix.json",16)
    assert (f,c,t) in FOLDS and not (set(fi)&set(ci) or set(fi)&set(ti) or set(ci)&set(ti))
    target=fit[:,16:24,2:4].mean(1)
    model={"fit_env":f,"cal_env":c,"test_env":t,"threshold":np.median(target,axis=0).tolist(),
           "old":build(old_feat(fit[:,:16])),
           "new":build(joint_feat(fit[:,:16],fit[:,16:24,1]))}
    model["labels"]=actual(model,fit[:,16:24,2:4]).tolist()
    old,conf=predict(model,"old",old_feat(cal[:,:16]))
    new,_=predict(model,"new",joint_feat(cal[:,:16],cal[:,16:24,1]))
    truth=actual(model,cal[:,16:24,2:4])
    d=(new==truth).astype(int)-(old==truth).astype(int)
    edge=float(np.median(drift(cal[:,:16])))
    old_c=2*conf<K; drift_c=drift(cal[:,:16])>=edge
    def tables(parts):
        return {k:profile(np.bincount((d[z]+1),minlength=3).tolist()) for k,z in parts.items()}
    global_=tables({"all":np.ones(len(d),bool)})
    conf_=tables({str(i):old_c==i for i in range(2)})
    main_=tables({str(i)+str(j):(old_c==i)&(drift_c==j) for i in range(2) for j in range(2)})
    old_test,conf_test=predict(model,"old",old_feat(test))
    decision=[]
    for i,base,k,v in zip(ti,old_test,conf_test,drift(test)):
        lo=int(2*k<K); hi=int(v>=edge)
        decision.append(dict(id=i,old=int(base),confidence_count=int(k),
                   confidence_key=str(lo),main_key=str(lo)+str(hi),
                   conf_sign=conf_[str(lo)]["declared_sign"],main_sign=main_[str(lo)+str(hi)]["declared_sign"],
                   global_sign=global_["all"]["declared_sign"]))
    out.mkdir(parents=True,exist_ok=True)
    save(out/"model.json",model)
    save(out/"commit.json",dict(data_sha256=DIGEST,identifiers=code_id(),fit_env=f,cal_env=c,test_env=t,
                             n_fit=len(fi),n_cal=len(ci),n_test=len(ti),cal_drift_median=edge,
                             files={p.name:hashfile(p) for p in sorted(chooser.iterdir())},
                             model_sha256=hashfile(out/"model.json"),profiles={"main":main_,"conf":conf_,"global":global_},
                             decision=decision))
    print(dumps({'environment':t,'commit_sha256':hashfile(out/"commit.json"),
                 'model_sha256':hashfile(out/"model.json")}),end="")

def score(prefix,post,lock,revealed):
    packet=read(lock/"commit.json"); model=read(lock/"model.json")
    # The hash was produced by prepare and registered by the commitment runner.
    assert hashfile(lock/"commit.json")==revealed
    assert hashfile(lock/"model.json")==packet["model_sha256"]
    assert packet["identifiers"]==code_id() and packet["files"]["prefix.json"]==hashfile(prefix)
    g,ids,old_x=parse(prefix,16); suf=read(post)
    assert g==suf["group"]==packet["test_env"]
    rows=packet["decision"]; assert ids==[r["id"] for r in rows]==[r["id"] for r in suf["rows"]]
    y=np.array([r["truth"] for r in suf["rows"]]); offer=np.array([r["new"] for r in suf["rows"]])
    assert y.shape==(len(ids),8,2) and offer.shape==(len(ids),8) and np.isfinite(y).all() and np.isfinite(offer).all()
    old=np.array([r["old"] for r in rows])
    check,checkc=predict(model,"old",old_feat(old_x))
    assert np.array_equal(old,check) and np.array_equal(checkc,[r["confidence_count"] for r in rows])
    new,_=predict(model,"new",joint_feat(old_x,offer)); ref=actual(model,y)
    d=(new==ref).astype(int)-(old==ref).astype(int)
    def policy(read_):
        return dict(reads=int(read_.sum()),help=int(((d==1)&read_).sum()),harm=int(((d==-1)&read_).sum()),
                    tied=int(((d==0)&read_).sum()),net=int(d[read_].sum()),
                    correct=int((np.where(read_,new,old)==ref).sum()))
    s={name:np.array([r[key] for r in rows]) for name,key in [("main","main_sign"),("old_conf","conf_sign"),("unconditional_cal","global_sign")]}
    gates={"keep":np.zeros(len(ids),bool),"always":np.ones(len(ids),bool),"raw_low_confidence":checkc*2<K}
    gates.update({name:x==1 for name,x in s.items()})
    def conf_mat(guess):
        return {str(y):np.bincount(d[guess==y]+1,minlength=3).tolist() for y in (-1,0,1)}
    result=dict(env=g,fit=packet["fit_env"],cal=packet["cal_env"],n=len(ids),
                old_correct=int((old==ref).sum()),candidate_same=int((old==new).sum()),
                test_truth_counts=np.bincount(ref,minlength=4).tolist(),calibration_profiles=packet["profiles"],
                policy={name:policy(z) for name,z in gates.items()},confusions={k:conf_mat(v) for k,v in s.items()},
                commit_sha256=revealed,offered_sha256=hashfile(post))
    assert all(v["correct"]-result["old_correct"]==v["net"]==v["help"]-v["harm"] for v in result["policy"].values())
    print(dumps(result),end="")

def main():
    p=argparse.ArgumentParser(description=__doc__); s=p.add_subparsers(dest="stage",required=True)
    a=s.add_parser("fetch");a.add_argument("target",type=Path)
    a=s.add_parser("partition");a.add_argument("archive",type=Path);a.add_argument("output",type=Path)
    a=s.add_parser("prepare");a.add_argument("chooser",type=Path);a.add_argument("lock",type=Path)
    a=s.add_parser("score");a.add_argument("prefix",type=Path);a.add_argument("post",type=Path)
    a.add_argument("lock",type=Path);a.add_argument("commit_sha")
    x=p.parse_args()
    if x.stage=="fetch":
        with urlopen(URL,timeout=30) as r:b=r.read()
        assert sha(b)==DIGEST
        x.target.write_bytes(b)
    elif x.stage=="partition":partition(x.archive,x.output)
    elif x.stage=="prepare":prepare(x.chooser,x.lock)
    else: score(x.prefix,x.post,x.lock,x.commit_sha)
if __name__=="__main__": main()
