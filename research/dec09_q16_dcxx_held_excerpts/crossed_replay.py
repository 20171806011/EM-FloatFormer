#!/usr/bin/env python3
"""Locked DICHASUS crossed-view excerpt: trusted split -> fit/predict -> S-only score."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from html.parser import HTMLParser
from pathlib import Path
import struct
import numpy as np
from range_fetch import RUNS, S, declared

DOC="2e85ce422bdccee2c3ababef53a296253ee33638132c31ed3f5cbf53f49cd9bb"
PS=4.0
SUPPORT=2.0
AGE=.25
TIE=.5
HELD={"dc42":"dc41","dc32":"dc31"}
IDS=tuple(RUNS)


def sha(x):
    return sha256(x).hexdigest()


def canonical(x):
    return (json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n").encode()


def read(p):
    return json.loads(p.read_bytes())


def save(p,x):
    v=canonical(x)
    p.write_bytes(v)
    return sha(v)


def tidy(v):
    return round(float(v),10)


class Tables(HTMLParser):
    def __init__(self):
        super().__init__()
        self.tables=[]
        self.n=0
        self.on=[]
    def handle_starttag(self,t,a):
        if t=="table": self.n+=1
    def handle_endtag(self,t):
        if t=="table":
            self.n-=1
            self.tables.append(self.on)
            self.on=[]
    def handle_data(self,v):
        if self.n and v.strip(): self.on.append(v.strip())


def array_metadata(html):
    q=html.read_bytes()
    assert sha(q)==DOC
    s=q.decode()
    d=Tables(); d.feed(s)
    assert s.index("North wing antenna array</")<s.index("South wing antenna array</")
    N,S0=[list(map(int,x)) for x in d.tables[:2]]
    assert len(N)==len(S0)==32 and sorted(N+S0)==list(range(64))
    return {"north":N,"south":S0}


def var(b,i):
    x=0
    for s in range(0,70,7):
        v=b[i]
        i+=1
        x|=(v&127)<<s
        if v<128:
            return x,i
    raise ValueError("bad varint")


def fields(b):
    i=0
    while i<len(b):
        t,i=var(b,i)
        k,w=t>>3,t&7
        if w==0:
            v,i=var(b,i)
        elif w==2:
            n,i=var(b,i)
            v=b[i:i+n]
            i+=n
            assert len(v)==n
        elif w in (1,5):
            n=8 if w==1 else 4
            v=b[i:i+n]
            i+=n
            assert len(v)==n
        else:
            raise ValueError(w)
        yield k,v


def field(b,k):
    v=[x for kk,x in fields(b) if kk==k]
    assert len(v)==1,(k,len(v))
    return v[0]


CRC=[]
for i in range(256):
    a=i
    for _ in range(8):
        a=(a>>1)^(0x82f63b78 if a&1 else 0)
    CRC.append(a)


def crc(b):
    x=0xffffffff
    for c in b:
        x=(x>>8)^CRC[(x^c)&255]
    x^=0xffffffff
    return (((x>>15)|(x<<17))+0xa282ead8)&0xffffffff


def shaped_tensor(v,shape,dtype):
    ten=field(field(v,1),1)
    assert field(ten,1)==(1 if dtype=="<f4" else 2)
    assert [field(dim,1) for k,dim in fields(field(ten,2)) if k==2]==list(shape)
    return np.frombuffer(field(ten,4),dtype=dtype).reshape(shape)


def split_frame(record,run,mapping):
    n,c=struct.unpack_from("<QI",record)
    assert n+16==len(record) and crc(record[:8])==c
    assert crc(record[12:-4])==struct.unpack_from("<I",record,len(record)-4)[0]
    D={}
    for k,m in fields(field(record[12:-4],1)):
        assert k==1
        key=bytes(field(m,1)).decode()
        assert key not in D
        D[key]=field(m,2)
    assert {"csi","gt-interp-age-tachy","pos-tachy","snr","time","cfo"}.issubset(D)
    t=struct.unpack("<f",field(field(D["time"],2),1))[0]
    age=struct.unpack("<f",field(field(D["gt-interp-age-tachy"],2),1))[0]
    pos=shaped_tensor(D["pos-tachy"],(3,),"<f8")
    C=shaped_tensor(D["csi"],(64,1024,2),"<f4")
    def power(a):
        V=C[mapping[a]].astype(np.float64)  # split by physical array before mean/transform
        L=np.sum(V*V)/float(V.shape[0]*V.shape[1])
        return tidy(10*np.log10(L)) if np.isfinite(L) and L>0 else None
    assert np.isfinite(t)
    base=dict(time=tidy(t),age=tidy(age) if np.isfinite(age) else None,
              position=pos.tolist() if np.isfinite(pos).all() else None,north_power=power("north"))
    # dc31 is the prohibited training South cell. Explicitly never reduce it.
    if run=="dc31":
        return base,None
    truth=power("south")
    if run=="dc41":
        base["south_power"]=truth
        return base,None
    return base,truth


def separate(folder,doc):
    frameplan=read(Path("frame-lock.json"))
    ranges=read(Path("byte_manifest.json"))
    expect=declared()
    assert expect==frameplan and len(expect)==len(ranges)
    assert all(all(a[k]==b[k] for k in a) and b["ok"] for a,b in zip(expect,ranges,strict=True))
    mapping=array_metadata(doc)
    folder.mkdir(exist_ok=True,parents=True)
    v={k:[] for k in IDS}
    s={k:[] for k in HELD}
    seen=set()
    for r in ranges:
        run,w,k=r["run"],r["group"],r["first_record"]
        raw=(Path("raw")/f"{run}_{w}.bin").read_bytes()
        assert len(raw)==r["bytes_read"]==4*S and sha(raw)==r["sha256"]
        for i in range(4):
            b=memoryview(raw)[S*i:S*(i+1)]
            h=sha(b)
            assert h not in seen
            seen.add(h)
            a,truth=split_frame(b,run,mapping)
            meta={"ordinal":k+i,"group":w,"frame_sha256":h}
            v[run].append(a|meta)
            if run in HELD:
                s[run].append(meta|{"time":a["time"],"south_power":truth})
    assert len(seen)==128 and all(len(v[r])==32 for r in v)
    assert all("south_power" not in t for r in ("dc31","dc32","dc42") for t in v[r])
    vh=save(folder/"visible-train-and-held-N.json",v)
    sh=save(folder/"scorer-only-held-S.json",s)
    meta={"north_channels":mapping["north"],"south_channels":mapping["south"],
          "visible_sha256":vh,"sealed_scorer_sha256":sh,
          "source_manifest_sha256":sha(Path("byte_manifest.json").read_bytes()),
          "frames_per_parent":{k:len(v1) for k,v1 in v.items()},"frames_with_both_crcs_checked":len(seen),
          "dc31_south_reduction_count":0}
    return meta


def quality(r):
    return r["north_power"] is not None and r["age"] is not None and abs(r["age"])<=AGE and r["position"] is not None


def smoother(query,fit,key,skip_group=None):
    def dv(i):
        return float(np.linalg.norm(np.asarray(query)-i["position"]))
    group={}
    for l in fit:
        if l["group"]==skip_group or l[key] is None:
            continue
        d=dv(l)
        if d<=PS and (l["group"] not in group or (d,l["ordinal"])<group[l["group"]][:2]):
            group[l["group"]]=(d,l["ordinal"],l[key])
    choices=sorted(group.values())[:3]
    if not choices: return None
    weights=np.array([1/max(d,.25)**2 for d,_,_ in choices])
    avg=np.average([v for d,i,v in choices],weights=weights)
    return float(avg),choices[0][0]


def fit_and_commit(visible_path,commit):
    data=read(visible_path)
    assert set(data)==set(IDS)
    fit={k:[r for r in data[k] if quality(r)] for k in ("dc41","dc31")}
    assert all("south_power" not in w for w in fit["dc31"])
    open_fit=fit["dc41"]
    pairs=[]
    for r in open_fit:
        s=smoother(r["position"],open_fit,"south_power",r["group"])
        n=smoother(r["position"],open_fit,"north_power",r["group"])
        if s is not None and n is not None and r["south_power"] is not None:
            pairs.append((r["north_power"]-n[0],r["south_power"]-s[0]))
    assert len(pairs)>=12
    x,y=np.array(pairs).T
    assert np.dot(x,x)>0
    beta=float(np.clip(np.dot(x,y)/np.dot(x,x),-1,1))
    out={"fit_visible_sha256":sha(visible_path.read_bytes()),"held_dc31_south_values_accessible":False,
         "beta_open_leave_window_out":tidy(beta),"beta_fit_n":len(pairs),
         "fit_quality_n":{k:len(v) for k,v in fit.items()},
         "methods":["position_only","shared_additive","north_residual","north_residual_shuffled"],
         "held_views":{}}
    for run,env in HELD.items():
        rows=[]
        rejects=Counter()
        reasons={}
        for r in data[run]:
            assert "south_power" not in r
            who=r["ordinal"]
            if not quality(r):
                rejects["quality"]+=1
                reasons[who]="quality"
                continue
            pose=r["position"]
            ss=smoother(pose,open_fit,"south_power")
            no=smoother(pose,open_fit,"north_power")
            ne=smoother(pose,fit[env],"north_power")
            if any(x is None or x[1]>SUPPORT for x in (ss,no,ne)):
                rejects["position_support"]+=1
                reasons[who]="position_support"
                continue
            residual=r["north_power"]-ne[0]
            rows.append(dict(ordinal=who,group=r["group"],time=r["time"],frame_sha256=r["frame_sha256"],
                position_only=ss[0],shared_additive=ss[0]+r["north_power"]-no[0],north_residual=ss[0]+beta*residual,
                residual=residual,dist_open=tidy(max(ss[1],no[1])),dist_environment=tidy(ne[1])))
        ordered=sorted(rows,key=lambda o:o["ordinal"])
        for i,r in enumerate(ordered):
            r["north_residual_shuffled"]=r["position_only"]+beta*ordered[(i+1)%len(ordered)]["residual"]
            r["shuffle_ordinal"]=ordered[(i+1)%len(ordered)]["ordinal"]
            for f in (*out["methods"],"residual"):
                r[f]=tidy(r[f])
        orderpairs=[[a["ordinal"],b["ordinal"]] for a,b in zip(ordered[::2],ordered[1::2])]
        times=[d["time"] for d in data[run]]
        out["held_views"][run]={"fit_N_environment":env,"offered":len(data[run]),
          "rows":ordered,"unscored_by_precommitted_rule":dict(rejects),"unscored_ordinals":reasons,
          "pairs":orderpairs,"nonincreasing_time_step_in_archive_excerpt":sum(b<=a for a,b in zip(times,times[1:])),
          "unique_publisher_times_in_excerpt":len(set(times))}
    return {"prediction_commit_sha256":save(commit,out),
            "held_candidate_eligible":{k:len(v["rows"]) for k,v in out["held_views"].items()},
            "beta":out["beta_open_leave_window_out"]}


def score(commit,scorer_path,prepare_receipt,split_meta):
    locked=read(commit)
    receipt=read(prepare_receipt)
    assert sha(commit.read_bytes())==receipt["prediction_commit_sha256"]
    s=read(scorer_path)
    assert sha(scorer_path.read_bytes())==read(split_meta)["sealed_scorer_sha256"]
    assert set(s)==set(HELD)
    coverage={run:{"eligible":len(block["rows"]),
                   "eligible_groups":len({r["group"] for r in block["rows"]}),
                   "offered":block["offered"],"prelocked_exclusions":block["unscored_by_precommitted_rule"]}
              for run,block in locked["held_views"].items()}
    if not all(x["eligible"]>=12 and x["eligible_groups"]>=4 for x in coverage.values()):
        return {"verdict":"BLOCKED_COVERAGE_BEFORE_SOUTH_SCORE","prelocked_coverage":coverage,
                "prediction_commit_sha256":sha(commit.read_bytes()),"no_held_south_payoff_computed":True}
    methods=locked["methods"]
    aggregate={}
    for run,block in locked["held_views"].items():
        ix={row["ordinal"]:row for row in s[run]}
        rows=block["rows"]
        assert len(ix)==block["offered"]==32 and len(set(r["ordinal"] for r in rows))==len(rows)
        assert set(ix)=={r["ordinal"] for r in rows}|{int(k) for k in block["unscored_ordinals"]}
        assert all(ix[r["ordinal"]]["frame_sha256"]==r["frame_sha256"] and ix[r["ordinal"]]["time"]==r["time"] for r in rows)
        if not rows or any(ix[r["ordinal"]]["south_power"] is None for r in rows):
            aggregate[run]={"n_eligible":len(rows),"scope":"score target unavailable on locked support", "go":False}
            continue
        truth=np.array([ix[r["ordinal"]]["south_power"] for r in rows])
        paired=[(a,b) for a,b in block["pairs"]
                if abs(ix[a]["south_power"]-ix[b]["south_power"])>=TIE]
        metrics={}
        lookup={r["ordinal"]:r for r in rows}
        for m in methods+["constant_session_score_rank_control"]:
            strict=per_order=0
            pred=[] if m not in methods else [r[m] for r in rows]
            for a,b in paired:
                yes=int(ix[a]["south_power"]>ix[b]["south_power"])
                pa,pb=(0,0) if m not in methods else (lookup[a][m],lookup[b][m])
                f,g=int(pa>=pb),int(pb>=pa)
                # A constant tie predicts left in each presentation.
                strict+=f==yes and g==(1-yes)
                per_order+=(f==yes)+(g==(1-yes))
            metrics[m]={"both_order_correct":strict,"correct_presentations":per_order}
            if pred:
                err=np.asarray(pred)-truth
                metrics[m]|={"MAE":tidy(np.mean(np.abs(err))),"RMSE":tidy(np.sqrt(np.mean(err*err)))}
        eligible_groups=len({r["group"] for r in rows})
        passes_count=len(rows)>=12 and eligible_groups>=4
        pass_score=passes_count and all(metrics["north_residual"]["RMSE"]<metrics[m]["RMSE"]
                                         for m in ("position_only","north_residual_shuffled"))
        aggregate[run]={"n_eligible":len(rows),"n_excluded":block["offered"]-len(rows),
                        "unscored_by_precommitted_rule":block["unscored_by_precommitted_rule"],
                        "eligible_ordinal_groups":eligible_groups,"go":pass_score,
                        "coverage_pass":passes_count,"paired_rank_before_near_ties":len(block["pairs"]),
                        "paired_rank_retained":len(paired),
                        "nonincreasing_time_step_in_archive_excerpt":block["nonincreasing_time_step_in_archive_excerpt"],
                        "unique_publisher_times_in_excerpt":block["unique_publisher_times_in_excerpt"],
                        "metrics":metrics}
    return {"scope":"four distinct public DICHASUS parent excerpts; same-record matching, not all frames or calibrated phase",
            "source_manifest_sha256":read(split_meta)["source_manifest_sha256"],
            "prediction_commit_sha256":sha(commit.read_bytes()),
            "fit_quality_n":locked["fit_quality_n"],"beta":locked["beta_open_leave_window_out"],
            "beta_fit_n":locked["beta_fit_n"],"visibility":"dc31 only N; dc41 paired fit; dc32/dc42 held S scorer only",
            "sampled_parents_total_frames":128,
            "held_view_readiness_and_results":aggregate,
            "verdict":"GO" if all(v["go"] for v in aggregate.values()) else "NO_GO"}


if __name__=="__main__":
    p=ArgumentParser()
    a=p.add_subparsers(dest="stage",required=True)
    z=a.add_parser("separate");z.add_argument("doc",type=Path);z.add_argument("folder",type=Path)
    z=a.add_parser("prepare");z.add_argument("visible",type=Path);z.add_argument("commit",type=Path)
    z=a.add_parser("score");z.add_argument("commit",type=Path);z.add_argument("secret",type=Path);z.add_argument("receipt",type=Path);z.add_argument("split_meta",type=Path)
    j=p.parse_args()
    if j.stage=="separate":
        out=separate(j.folder,j.doc)
    elif j.stage=="prepare":
        out=fit_and_commit(j.visible,j.commit)
    else:
        out=score(j.commit,j.secret,j.receipt,j.split_meta)
    print(json.dumps(out,indent=2,sort_keys=True))
