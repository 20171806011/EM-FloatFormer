"""Separate arithmetic recount for the 6 synthetic journals (not the acceptance gate).
Uses only the emitted tables, commands and journals. No import of scorer or generator.
"""
from collections import Counter, defaultdict
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
from math import exp, fsum, lgamma, log, log2, log1p, prod, sqrt
from pathlib import Path
import sys

R=10**9
ODDS=(7/2,31/8,5/2)
L,M,N=map(log2,ODDS)
B=log2(158/273)
C=log2(194/79)


def need(q):
    if not q:
        raise ValueError("recount mismatch")


def sha(buf):
    return hashlib.sha256(buf).hexdigest()


def packed(obj):
    return (json.dumps(obj,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")


def grid(c):
    return (c.numerator*R+c.denominator-1)//c.denominator


def catalog(folder):
    model={}
    for row in json.loads((folder/"catalog.json").read_bytes()):
        if row["arm"] in "FWS":
            x=list(map(Q,row["cells"]))
            cmds=list(map(Q,row["commands"]))
            seq=list(map(int,row["label"]))
            # Normalize each path independently, integrating over its own partition.
            def likelihood(v):
                return prod(p if bit!=int(v<c) else 1-p for p,c,bit in
                            zip([Q(2,9),Q(8,39),Q(2,7)],cmds,seq))
            stops=sorted(set([Q(0),*cmds,Q(1)]))
            norm=sum((j-i)*likelihood(i) for i,j in zip(stops,stops[1:]))
            need([likelihood(i)/norm for i in x]==list(map(Q,row["density"])))
            row["cost"]={grid(k):log2(likelihood(k)/norm) for k in stops[:-1]}
            row["cmdq"]=[grid(c) for c in cmds]
        else:
            q=Q(1,4) if row["mode"]=="Y" else Q(0)
            correct=1-int(row["label"])
            a=[1-q if u==correct else q for u in (0,1)]
            expectation=([[Q(int(u==row["cache"])) for u in (0,1)],a] if row["arm"]=="R"
                         else [a,[a[i^row["cache"]] for i in (0,1)]])
            need(expectation==[list(map(Q,x)) for x in row["marginals"]])
        obj={k:v for k,v in row.items() if k not in ("cost","cmdq")}
        model[sha(packed(obj))]=row
    need(len(model)==64)
    return model


def eb(lower,upper,width,center,logged):
    n=len(lower)
    lo=fsum(lower)/n; hi=fsum(upper)/n
    var=min(fsum(max((x-c)**2,(y-c)**2) for x,y in zip(lower,upper))/(n-1) for c in (lo,center))
    bound=lo-sqrt(2*var*log(40)/n)-7*width*log(40)/(3*(n-1))
    for a,b in zip([lo,hi,var,bound],logged["mean_bounds"]+[logged["variance_upper"],logged["lower_floor"]]):
        need(abs(a-b)<1.01e-10)
    need(logged["n"]==n and (logged["test"]=="LOWER_CLEAR")== (bound>logged["threshold"]))


@lru_cache(maxsize=None)
def cp_lower(n,k):
    # Floating check only: directly integrate the binomial mass on its support
    # via log-factorials, rather than the gate's exact-ratio recurrence.
    left=0.; right=k/n
    jlog=[lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1) for j in range(k,n+1)]
    for _ in range(40):
        t=(left+right)/2
        a,b=log(t),log1p(-t)
        prob=fsum(exp(w+j*a+(n-j)*b) for j,w in enumerate(jlog,k))
        if prob>0.0025:
            right=t
        else:
            left=t
    return (left+right)/2


def score1(trace,x):
    return trace["cost"][max(c for c in trace["cost"] if c<=x)]


def errors(trace,x):
    return tuple(int(t)!=int(x<c) for t,c in zip(trace["label"],trace["cmdq"]))


def verify(folder,document):
    m=catalog(folder)
    h_lower=[]; h_upper=[]; y=[]; n=[]; k_lower=[]; k_upper=[]
    hist=defaultdict(Counter)
    differences=[]; third=Counter(); stage=Counter(); check_cross=Counter()
    with ExitStack() as stack:
        handles=[stack.enter_context((folder/(file+".jsonl")).open("rb")) for file in ("plan","read","vault")]
        for lines in zip(*handles,strict=True):
            p,r,v=map(json.loads,lines)
            need(p["id"]==r["id"]==v["id"])
            need(sha(lines[0])==r["plan"] and sha(lines[1])==v["read"])
            s=p["stage"]; stage[s]+=1
            tr={a["arm"]:m[a["density"]] for a in r["arms"]}
            for arm in r["arms"]:
                tab=tr[arm["arm"]]
                need(tab["label"]==arm["replies"] and tab["commands"]==arm["commands"]==arm["actual"])
            if s in ("C","X"):
                for a,t in tr.items():
                    j=int(a=="R")
                    old=p["old"][j]
                    u,w=v["meter"][j]
                    need(u==w and u//R==old)
                    point=u%R
                    err=errors(t,point) if s=="C" else (int(t["label"])==old,)
                    for k,yes in enumerate(err):
                        name=f'{s}/{a}/{old}/{t["label"][:k] or "-"}'
                        check_cross[name,"all"]+=1
                        check_cross[name,"error"]+=yes
                continue
            if s=="H":
                lo,hi=[z%R for z in v["meter"][0]]
                f,w=tr["F"],tr["W"]
                for a,t in (("F",f),("W",w)):
                    seq=t["label"]
                    hist[a+("+" if seq[0]=="1" else "-")][seq[1]]+=1
                # Enumerate only thresholds actually traversed on this paired path.
                points={lo,hi}|{x for t in (f,w) for x in t["cmdq"] if lo<=x<=hi}
                z=int(w["label"][0]==w["label"][1])
                possible=[]; krows=[]
                for x in points:
                    d=score1(f,x)-score1(w,x)
                    ef=errors(f,x); ew=errors(w,x)
                    k=fsum(log2(o)*(b-a) for o,a,b in zip(ODDS,ef,ew))
                    need(abs(d-(B+C*z+k))<1e-12)
                    possible.append(d); krows.append(k)
                h_lower.append(min(possible)); h_upper.append(max(possible))
                k_lower.append(min(krows)); k_upper.append(max(krows))
                # Quantized key solely for exact pointwise equality across matched fixtures.
                differences.append((p["id"],z,[(int(v)-int(u)) for u,v in zip(ef,ew)]))
                if lo==hi:
                    third["n"]+=1
                    third["effective_F_minus_W"]+=int(ef[2])-int(ew[2])
                    for a in ("F","W"):
                        wrong=int(v["raw"][a][-1])!=int(lo<tr[a]["cmdq"][-1])
                        third[a+"_raw_mismatch"]+=wrong
                        third[a+"_raw_x_dither"]+=wrong*int(v["dither"][a][-1])
            else:
                need(s in ("Y","N"))
                prodm=[]
                for a in "RX":
                    tab=tr[a]["marginals"]
                    prodm.append(prod(Q(tab[j][x]) for j,x in enumerate(p["old"])))
                (y if s=="Y" else n).append(log2(prodm[0]/prodm[1]))
    need(stage==Counter({"C":2048,"X":2048,"H":16384,"Y":4096,"N":4096}))
    need(n==[0]*4096)
    for key,r in document["calibration"].items():
        count=check_cross[key,"all"]; bad=check_cross[key,"error"]
        need([count,count,bad,bad]==r["counts"][:4])
    for key,r in document["branches"].items():
        k=hist[key]["1"]; den=k+hist[key]["0"]
        need(k==r["k"] and den==r["n"])
        lo=cp_lower(den,k)
        hi=1-cp_lower(den,den-k)
        need(-1e-12<=lo-r["interval"][0]<=1e-6+1e-12 and -1e-12<=r["interval"][1]-hi<=1e-6+1e-12)
    eb(h_lower,h_upper,C+2*(L+M+N),B+C/2,document["H"])
    eb(y,y,3*log2(3),log2(16/3)/2,document["Y"])
    for v,a in zip([k_lower,k_upper],document["diagnostics"]["H"]["K"]):
        need(abs(fsum(v)/len(v)-a)<1.01e-10)
    return {"counts":dict(stage),"third":dict(third),
            "pointwise_joint_key":sha(packed(differences)) if third["n"]==16384 else None,
            "binomial_windows_recomputed":len(hist),"calibration_cells_recounted":len(document["calibration"]),
            "paired_episodes_checked":len(h_lower)}


if __name__=="__main__":
    root=Path(sys.argv[1])
    stamp=sys.argv[2]
    need(sha((root/"scored.json").read_bytes())==stamp)
    pins=json.loads((root/"scored.json").read_bytes())
    summary=json.loads((root/"summary.json").read_bytes())
    out={}
    for name,props in summary["scenarios"].items():
        item=props["id"]
        raw=(root/(item+".score.json")).read_bytes()
        need(sha(raw)==pins["scores"][item])
        out[name]=verify(root/item,json.loads(raw)["metrics"])
    need(out["nominal"]["pointwise_joint_key"]==out["drift"]["pointwise_joint_key"])
    need(out["nominal"]["pointwise_joint_key"]!=out["local"]["pointwise_joint_key"])
    sys.stdout.buffer.write(packed({"verified":"6 synthetic journals, non-gating arithmetic check","results":out}))
