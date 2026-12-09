#!/usr/bin/env python3
"""Three-stage POWDER replay: partition -> blinded chooser/commit -> suffix scorer."""
from argparse import ArgumentParser
from collections import Counter
from datetime import datetime
from hashlib import sha256
from pathlib import Path
import json
import math
import zipfile
import numpy as np

PIN="78eba432bbc6750a5549a0ef8cedd7128a749b5af46229f5e7e77146e0cd7d99"
DAYS=("2022-04-25","2022-11-23")
NAMES=("cbrssdr1-bes-comp","cbrssdr1-honors-comp","cbrssdr1-hospital-comp",
       "cbrssdr1-ustar-comp","ebc-nuc1-b210","guesthouse-nuc2-b210")
PREFIX=8
START=9   # keep previous-key control outside prefix
RATIO=.9
TOL=1e-12
EYE=np.eye(len(NAMES),dtype=bool)
T=np.arange(len(NAMES))


def sha(b):
    return sha256(b).hexdigest()


def jdump(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),allow_nan=False).encode()+b"\n"


def save(path,values):
    values=jdump(values)
    path.write_bytes(values)
    return sha(values)


def read(p):
    return json.loads(p.read_bytes())


def source_key(s):
    return datetime.fromisoformat(s)


def before(a,b):
    return source_key(a)<source_key(b)


def partition(path,folder):
    assert sha(path.read_bytes())==PIN
    folder.mkdir(exist_ok=True,parents=True)
    E={}
    with zipfile.ZipFile(path) as z:
        for f in sorted(z.namelist()):
            if "/stationary/" not in f or not f.endswith(".json"):
                continue
            raw=z.read(f)
            o=json.loads(raw)
            keys=sorted(o,key=source_key)
            assert len(keys)>=10 and all(before(a,b) for a,b in zip(keys,keys[1:]))
            day=source_key(keys[0]).date().isoformat()
            assert day in DAYS and all(source_key(t).date().isoformat()==day for t in keys)
            values=[]
            for k in keys:
                R={rx:[] for rx in NAMES}
                for val,_,_,rx in o[k]["rx_data"]:
                    if rx in R:
                        R[rx].append(val)
                assert all(len(a)==1 and type(a[0]) in (int,float) and math.isfinite(a[0]) for a in R.values())
                values.append([R[rx][0] for rx in NAMES])
            name=Path(f).stem
            E[name]={"values":values,"keys":keys,"day":day,"member":f,"member_sha256":sha(raw)}
    assert len(E)==13 and len({x["member_sha256"] for x in E.values()})==13
    assert Counter(x["day"] for x in E.values())=={DAYS[0]:3,DAYS[1]:10}
    for k,day in enumerate(DAYS):
        other=DAYS[1-k]
        train={n:e for n,e in E.items() if e["day"]==other}
        true={n:e for n,e in E.items() if e["day"]==day}
        public={n:{**{k:e[k] for k in ("day","member","member_sha256")},
                    "values":e["values"][:PREFIX],"keys":e["keys"][:PREFIX]}
                for n,e in true.items()}
        assert not set(train)&set(true)
        assert not ({x for e in train.values() for x in e["keys"]}&{x for e in true.values() for x in e["keys"]})
        save(folder/f"training-{day}.json",train)
        save(folder/f"held-prefix-{day}.json",public)
        save(folder/f"scorer-only-{day}.json",true)
    return {"parent_count":13,"source_sha256":PIN,"protected_suffix_written_separately":True}


def means(vals):
    ints=np.rint(100*np.asarray(vals).mean(axis=0))
    assert max(abs(ints))<=32767
    return ints.astype("<i2")


def decode(prefix_wire):
    return np.frombuffer(prefix_wire[:12],dtype="<i2")/100


def pack(centre,route):
    assert centre.shape==(6,) and centre.dtype==np.dtype("<i2")
    assert len(route)==6 and all(0<=j<6 and j!=t for t,j in enumerate(route))
    route_word=sum(int(j)<<(3*t) for t,j in enumerate(route)).to_bytes(3,"little")
    out=centre.tobytes()+route_word
    assert len(out)==15 and int.from_bytes(out[12:],"little")<2**18
    return out.hex()


def unpack_route(w):
    n=int.from_bytes(w[12:],"little")
    assert len(w)==15 and n<2**18
    return np.array([(n>>(3*t))&7 for t in range(len(NAMES))])


def train_fit(training):
    z=[]
    for row in training.values():
        y=np.asarray(row["values"],dtype=np.float64)
        c=means(y[:PREFIX]).astype(np.float64)/100
        z.append(y[START:]-c)
    sq=np.mean([np.mean(e**2,axis=0) for e in z],axis=0)[:,None]
    cov=np.mean([e.T@e/len(e) for e in z],axis=0)
    slope=np.clip(np.divide(cov,sq,out=np.zeros_like(cov),where=sq>0),-1,1)
    pred_loss=slope*slope*sq-2*slope*cov
    pred_loss[EYE]=np.inf
    fixed=np.argmin(pred_loss,axis=0)
    return slope,fixed


def preread_choose(held_prefix,slope,default):
    assert held_prefix.shape==(PREFIX,len(NAMES))
    losses=[]
    for begin,end,tbegin,tend in ((0,4,4,8),(4,8,0,4)):
        z=held_prefix[begin:end]-means(held_prefix[tbegin:tend]).astype(np.float64)/100
        losses.append(np.mean((z[:,None,:]-z[:,:,None]*slope[None,:,:])**2,axis=0))
    h=np.stack(losses)
    chosen=default.copy()
    for t,base in enumerate(default):
        m=h[:,base,t]
        admissible=[s for s in range(len(NAMES)) if s!=t and s!=base and
                   np.all(h[:,s,t]<=RATIO*m) and np.all(h[:,s,t]<m)]
        if admissible:
            chosen[t]=min(admissible,key=lambda s:(float(h[:,s,t].mean()),s))
    return chosen


def prepare(public_input,private_plan,report_path):
    # This entrypoint accesses only its public-input directory (no suffix input).
    plan={}
    public_log={}
    for i,day in enumerate(DAYS):
        q=public_input/f"training-{day}.json"
        p=public_input/f"held-prefix-{day}.json"
        training=read(q)
        prefixes=read(p)
        assert set(training).isdisjoint(prefixes) and all(x["day"]==DAYS[1-i] for x in training.values())
        beta,fixed=train_fit(training)
        plan[day]={"slopes":beta.tolist(),"parents":{}}
        public_log[day]={"held_day":day,"fit_day":DAYS[1-i],
            "train_data_sha256":sha(q.read_bytes()),"held_prefix_data_sha256":sha(p.read_bytes()),
            "external_slope_table_sha256":sha(jdump(beta.tolist())),"parents":{}}
        for k,e in sorted(prefixes.items()):
            assert all(f in e for f in ("keys","values","member","member_sha256","day"))
            assert len(e["keys"])==len(e["values"])==8 and e["day"]==day
            prefix=np.asarray(e["values"],dtype=np.float64)
            choice=preread_choose(prefix,beta,fixed)
            centre=means(prefix)
            b,a=pack(centre,fixed),pack(centre,choice)
            assert a[:24]==b[:24]
            plan[day]["parents"][k]={"fixed_state":b,"routed_state":a,
                                     "decision_key":e["keys"][-1],"member_sha256":e["member_sha256"]}
            public_log[day]["parents"][k]={"member":e["member"],"member_sha256":e["member_sha256"],
              "prefix_keys":e["keys"],"decision_after_index":PREFIX-1,
              "first_allowed_prediction_index":START,"decision_key":e["keys"][-1],
              "fixed_sources":fixed.tolist(),"chosen_sources":choice.tolist(),
              "source_switches":int(np.sum(fixed!=choice)),
              "fixed_state_sha256":sha(bytes.fromhex(b)),"routed_state_sha256":sha(bytes.fromhex(a))}
    plan_sha=save(private_plan,plan)
    doc={"scope":"per-parent route commitment generated from opposite-date training plus first eight held records",
         "source_sha256":PIN,"state_bytes_per_arm":15,"fixed_threshold":RATIO,"private_plan_sha256":plan_sha,
         "receiver_order":list(NAMES),"campaigns":public_log}
    save(report_path,doc)
    return {"locked_plan_sha256":plan_sha,"public_commit_sha256":sha(report_path.read_bytes())}


def delta_counts(deltas):
    d=np.asarray(deltas)
    return {"better":int(np.sum(d<-TOL)),"tie":int(np.sum(np.abs(d)<=TOL)),"worse":int(np.sum(d>TOL))}


def rounder(f):
    return round(float(f),10)


def score(protected,plan,commit):
    assert sha(plan.read_bytes())==commit["private_plan_sha256"] and commit["source_sha256"]==PIN
    private=read(plan)
    R={}
    for day in DAYS:
        expected=commit["campaigns"][day]["parents"]
        true=read(protected/f"scorer-only-{day}.json")
        rows=private[day]["parents"]
        assert set(true)==set(rows)==set(expected)
        beta=np.asarray(private[day]["slopes"])
        assert sha(jdump(beta.tolist()))==commit["campaigns"][day]["external_slope_table_sha256"]
        parents=[]
        effects=[]; ofr=[]; dt=[]
        methods=("cache","fixed","routed","same_route_previous_key","posthoc_same_slope_best")
        block_keys=Counter()
        for name,p in rows.items():
            e=true[name]
            f=expected[name]
            assert e["member_sha256"]==p["member_sha256"]==f["member_sha256"]
            assert p["decision_key"]==e["keys"][PREFIX-1] and e["keys"][:PREFIX]==f["prefix_keys"]
            assert all(before(p["decision_key"],u) for u in e["keys"][START-1:])
            block_keys.update(e["keys"])
            L=np.array(e["values"],dtype=np.float64)
            w0=bytes.fromhex(p["fixed_state"])
            w1=bytes.fromhex(p["routed_state"])
            assert sha(w0)==f["fixed_state_sha256"] and sha(w1)==f["routed_state_sha256"]
            assert w0[:12]==w1[:12] and w0[:12]==means(L[:PREFIX]).tobytes()
            fixed,switch=unpack_route(w0),unpack_route(w1)
            assert fixed.tolist()==f["fixed_sources"] and switch.tolist()==f["chosen_sources"]
            assert f["source_switches"]==int(np.sum(fixed!=switch))
            assert np.all(fixed!=T) and np.all(switch!=T)
            Z=L-decode(w0)
            target=Z[START:]
            lag=Z[START-1:-1]
            a0=target[:,fixed]*beta[fixed,T]  # only fixed source delivered, explicit target only to scorer
            a1=target[:,switch]*beta[switch,T]
            a2=lag[:,switch]*beta[switch,T]
            losses=np.stack((target**2,(target-a0)**2,(target-a1)**2,(target-a2)**2))
            oracle=np.mean((target[:,None,:]-target[:,:,None]*beta[None,:,:])**2,axis=0)
            oracle[EYE]=np.inf
            avg=np.vstack((losses.mean(axis=1),np.min(oracle,axis=0)))
            change=losses[2]-losses[1]
            effects.extend(change.ravel().tolist())
            ofr.extend((losses[2]-losses[0]).ravel().tolist())
            dt.extend((source_key(b)-source_key(a)).total_seconds()
                      for a,b in zip(e["keys"][START-1:],e["keys"][START:]))
            parents.append({
              "id":name,"n_suffix_records":len(target),"target_forecasts":target.size,
              "target_source_pairs_switched":f["source_switches"],
              "switched_forecasts":f["source_switches"]*len(target),
              "oldest_score_key":e["keys"][START],
              "mse":dict(zip(methods,map(rounder,avg.mean(axis=1)),strict=True)),
              "routed_minus_fixed":rounder((avg[2]-avg[1]).mean()),
              "routed_minus_cache":rounder((avg[2]-avg[0]).mean()),
              "routed_vs_fixed_target_cells":delta_counts(avg[2]-avg[1]),
              "routed_vs_fixed_individual_forecasts":delta_counts(change),
              "routed_vs_cache_individual_forecasts":delta_counts(losses[2]-losses[0]),
            })
        assert min(dt)>0
        groups=np.array([[h["mse"][t] for t in methods] for h in parents])
        avg=groups.mean(axis=0)
        rc=delta_counts(groups[:,2]-groups[:,1])
        nc=delta_counts(groups[:,2]-groups[:,0])
        R[day]={"fit_day":commit["campaigns"][day]["fit_day"],"parent_count":len(parents),
                "suffix_records":sum(p["n_suffix_records"] for p in parents),
                "target_forecasts":sum(p["target_forecasts"] for p in parents),
                "parent_target_switches":sum(p["target_source_pairs_switched"] for p in parents),
                "switched_forecasts":sum(p["switched_forecasts"] for p in parents),
                "routed_vs_fixed_parents":rc,"routed_vs_cache_parents":nc,
                "routed_vs_fixed_individual_forecasts":delta_counts(effects),
                "routed_vs_cache_individual_forecasts":delta_counts(ofr),
                "archive_same_day_record_keys_reused_across_parents":sum(n>1 for n in block_keys.values()),
                "prior_key_lag_seconds":{"min":min(dt),"median":float(np.median(dt)),"max":max(dt)},
                "episode_equal_mse":dict(zip(methods,map(rounder,avg),strict=True)),
                "go_for_this_day":avg[2]<avg[1]-TOL and rc["worse"]==0 and nc["worse"]==0,
                "entire_held_parents":parents}
    assert [R[day]["suffix_records"] for day in DAYS]==[140,722]
    return {"result":"GO" if all(x["go_for_this_day"] for x in R.values()) else "NO_GO",
            "go_rule":"strict improvement each day and no whole-parent regression vs fixed or cache",
            "commit_sha256":sha(jdump(commit)),
            "scope":"held-recording one-selected-RSS-read replay, not live retake or independent device clock proof",
            "same_structured_key_observation_source_only":True,"no_receiver_truth_read_before_commit":True,
            "campaigns":R}


if __name__=="__main__":
    p=ArgumentParser()
    a=p.add_subparsers(dest="action",required=True)
    p0=a.add_parser("partition");p0.add_argument("zip",type=Path);p0.add_argument("folder",type=Path)
    p1=a.add_parser("prepare");p1.add_argument("chooser_only_folder",type=Path);p1.add_argument("private_plan",type=Path);p1.add_argument("decision_commit",type=Path)
    p2=a.add_parser("score");p2.add_argument("protected_folder",type=Path);p2.add_argument("private_plan",type=Path);p2.add_argument("decision_commit",type=Path)
    x=p.parse_args()
    if x.action=="partition": out=partition(x.zip,x.folder)
    elif x.action=="prepare": out=prepare(x.chooser_only_folder,x.private_plan,x.decision_commit)
    else: out=score(x.protected_folder,x.private_plan,read(x.decision_commit))
    print(json.dumps(out,sort_keys=True,indent=2))
