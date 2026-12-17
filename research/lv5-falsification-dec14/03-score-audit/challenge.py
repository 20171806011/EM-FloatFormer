"""Generate fictional row journals without hardware; decode labels only after scoring."""
from collections import defaultdict
import argparse
import json
from pathlib import Path
from random import Random
from fractions import Fraction as Q
from contextlib import ExitStack
from hashlib import sha256
from itertools import product
import sys

from theory import CATALOG, MODEL, P, PROTOCOL, R, RUNS, SCHEMA, digest, encode, token, need

# Independent action table, transcribed from pinned 6ba57aef bench.txt.
COMMANDS={
    "F": ("1/2","19/28","9/28","1385/1736","971/1736","765/1736","351/1736"),
    "W": ("1/2","9/28","19/28","2165/3038","857/1568","711/1568","873/3038"),
    "S": ("1/2",)*7, "R":("1/2",), "X":("1/2",)
}
PRE=("", "0", "1", "00", "01", "10", "11")
COMMAND={(a,h):c for a,cs in COMMANDS.items() for h,c in zip(PRE,cs)}
BARR={k:(Q(v).numerator*R+Q(v).denominator-1)//Q(v).denominator for k,v in COMMAND.items()}
SCENARIOS=("nominal","local","drift","wide","calibration","rx_fault")
HERE=Path(__file__).resolve().parent
MASKED=tuple(f"set{i:02}" for i in range(1,7))
CATALOG_BYTES=encode([MODEL[k] for k in sorted(MODEL)])
DECODERS={(d["arm"],d["cache"],d["label"],d.get("mode","V")):token(d) for d in json.loads(CATALOG_BYTES)}


def freeze():
    files=("LOCK.md","theory.py","score.py","challenge.py")
    raw={f:(HERE/f).read_bytes() for f in files}
    expected="".join(f"{digest(v)}  {f}\n" for f,v in raw.items())
    need((HERE/"FREEZE.sha256").read_text(encoding="ascii")==expected,"FROZEN_INPUT_CHANGED")
    need(digest(raw["LOCK.md"])==PROTOCOL and digest(CATALOG_BYTES)==CATALOG,"IDENTITY")
    seed=digest(raw["LOCK.md"]+raw["theory.py"]+raw["score.py"])
    return seed


def fresh(seed,*labels):
    return token([seed,*labels])[:32]


def draw(rng,p):
    return int(rng.randrange(p.denominator)<p.numerator)


def calibrated(stage,rng):
    # Deterministic positive plumbing controls. Stratification and fixed error
    # counts here expressly do NOT model iid independent calibration.
    d=1 if stage=="C" else 2
    ar="FWS" if d==1 else "RX"
    n=RUNS[stage]
    xx=[]
    for _ in range(d):
        vals=[b*R+((2*j+1)*R)//n for b in (0,1) for j in range(n//2)]
        rng.shuffle(vals)
        xx.append(vals)
    positions=list(zip(*xx))
    tapes=[{} for _ in range(n)]
    for a in ar:
        history=["" for _ in range(n)]
        j=int(a=="R")
        for i in range(n):
            tapes[i][a]=""
        for rate in (P if stage=="C" else [Q(1,4)]):
            groups=defaultdict(list)
            for i,point in enumerate(positions):
                groups[point[j]//R,history[i]].append(i)
            for indexes in groups.values():
                rng.shuffle(indexes)
                qty=round(len(indexes)*rate)
                for k,i in enumerate(indexes):
                    flip=int(k<qty)
                    tapes[i][a]+=str(flip)
                    x=positions[i][j]
                    raw=int(x%R<BARR[a,history[i]]) if d==1 else int(x<R)
                    history[i]+=str(raw^flip)
    return list(zip(positions,tapes))


def make(folder,seed,scenario):
    folder.mkdir()
    base=Random(fresh(seed,"common"))
    # Fixed common random numbers across challenges, not six independent experiments.
    local=Random(fresh(seed,"local"))
    drift=Random(fresh(seed,"drift"))
    records={"plan":sha256(),"read":sha256(),"vault":sha256()}
    injected=defaultdict(int)
    (folder/"catalog.json").write_bytes(CATALOG_BYTES)
    with ExitStack() as stack:
        streams={k:stack.enter_context((folder/(k+".jsonl")).open("xb")) for k in records}
        for s,n in RUNS.items():
            ar="FWS" if s in ("C","H") else "RX"
            d=1 if ar=="FWS" else 2
            m=3 if d==1 else 1
            cal=calibrated(s,base) if s in ("C","X") else None
            for i in range(n):
                if cal is not None:
                    pos,tapes=cal[i]
                else:
                    pos=[base.randrange(2*R) for _ in range(d)]
                    rates=P if s=="H" else (Q(1,4),)
                    t="".join(str(draw(base,p)) for p in rates) if s!="N" else "0"
                    tapes={a:t for a in ar}
                old=[x//R for x in pos]; standard=old.copy()
                meter=[[x,x] for x in pos]
                order="".join(base.sample(ar,k=len(ar)))
                if s=="H" and scenario=="wide":
                    meter=[[old[0]*R,(old[0]+1)*R-1]]
                    injected["wide_intervals"]+=1
                if s=="C" and scenario=="calibration" and old[0]==0 and injected["bad_standard"]<8:
                    standard[0]=1
                    injected["bad_standard"]+=1
                pid,hold,cluster,tape,nonce=[fresh(seed,s,i,domain) for domain in ("id","hold","cluster","tape","nonce")]
                sealed=dict(id=pid,tape=tape,nonce=nonce,dither=tapes)
                plan=dict(stage=s,i=i,id=pid,hold=hold,cluster=cluster,tape=tape,block=4*i//n,
                          order=order,old=old,commitment=token(sealed))
                read=dict(id=pid,hold=hold,plan=token(plan),arms=[])
                raw={}
                j=0
                drift_flip=(s=="H" and i>=n//2 and drift.randrange(2)==1)
                for a in order:
                    seq=""; cmd=[]; ticks=[]; raw[a]=""
                    for k in range(m):
                        name=COMMAND[a,seq]
                        bit=int(pos[0]%R<BARR[a,seq]) if d==1 else int(pos[int(a=="R")]<R)
                        if (s=="H" and k==2 and name in COMMANDS["F"][3:] and
                            R//5<=pos[0]%R<4*R//5 and local.randrange(4)==0 and scenario=="local"):
                            bit^=1; injected["local_raw"]+=1
                        if scenario=="drift" and drift_flip and k==2 and name!="1/2":
                            bit^=1; injected["drift_raw"]+=1
                        if scenario=="calibration" and s=="C" and old[0]==0 and k==2 and a=="F":
                            bit^=1; injected["calibration_raw"]+=1
                        if scenario=="rx_fault" and s=="Y" and a=="R":
                            bit^=1; injected["control_raw"]+=1
                        cmd.append(name); raw[a]+=str(bit)
                        seq+=str(bit^int(tapes[a][k]))
                        ticks.append([2*j,2*j+1]); j+=1
                    cache=old[0] if a!="X" else old[0]^old[1]
                    mode="V" if d==1 else ("N" if s=="N" else "Y")
                    read["arms"].append(dict(id=pid,hold=hold,arm=a,cache=cache,commands=cmd,actual=cmd,
                        replies=seq,ticks=ticks,density=DECODERS[a,cache,seq,mode],visible=["cache","own_prefix"]))
                vault=dict(**sealed,hold=hold,read=token(read),raw=raw,meter=meter,standard=standard,unseal=2*j+1)
                for k,ob in zip(("plan","read","vault"),(plan,read,vault)):
                    buf=encode(ob)
                    records[k].update(buf)
                    streams[k].write(buf)
    book=dict(schema=SCHEMA,protocol=PROTOCOL,catalog=CATALOG,cohort=fresh(seed,"cohort"),
              truth_source="independent-meter-v1",lineage="unique-runs",
              **{k:v.hexdigest() for k,v in records.items()})
    (folder/"book.json").write_bytes(encode(book))
    return token(book),dict(injected)


def create(root):
    seed=freeze(); root.mkdir()
    perm=list(SCENARIOS)
    Random(fresh(seed,"labels")).shuffle(perm)
    seals={}; labels={}
    for name,s in zip(MASKED,perm):
        seals[name],injections=make(root/name,seed,s)
        labels[name]={"challenge":s,"interventions":injections}
    (root/"labels.json").write_bytes(encode(labels))
    receipt={"seed_commitment":digest(bytes.fromhex(seed)),"labels":token(labels),"seals":seals}
    (root/"seals.json").write_bytes(encode(receipt))
    return receipt


def measure(root):
    # Does not use labels.json or the permutation.
    freeze()
    from score import audit
    meta=json.loads((root/"seals.json").read_bytes())
    outs={}
    for name in MASKED:
        result=audit(root/name,meta["seals"][name],root/(name+".strata.jsonl"))
        (root/(name+".score.json")).write_bytes(encode(result))
        outs[name]=token(result)
    receipt={"inputs":token(meta),"scores":outs}
    (root/"scored.json").write_bytes(encode(receipt))
    return receipt


def reveal(root,stamp):
    freeze()
    scored=json.loads((root/"scored.json").read_bytes())
    signing=json.loads((root/"seals.json").read_bytes())
    need(token(scored)==stamp and scored["inputs"]==token(signing),"SCORE_RECEIPT")
    labels=json.loads((root/"labels.json").read_bytes())
    need(token(labels)==signing["labels"],"LABEL_COMMITMENT")
    out={}
    for name in MASKED:
        result=json.loads((root/(name+".score.json")).read_bytes())
        need(token(result)==scored["scores"][name],"SCORE_CHANGED")
        short={"id":name,"structural":result["structural"],"injected":labels[name]["interventions"]}
        if "metrics" in result:
            q=result["metrics"]
            need(q["strata_sha256"]==digest((root/(name+".strata.jsonl")).read_bytes()),"STRATA_CHANGED")
            short.update(H=q["H"],Y=q["Y"],N=q["N_exact_zero"],CP=q["all_cp_inside"],
                         calibration=q["crossover_point_screen"],standard=q["standard_screen"],
                         K=q["diagnostics"]["H"]["K"],
                         drift={k:r["flag"] for k,r in q["drift"].items() if r["flag"]!="CLEAR"})
        else:
            short.update(first_error=result["first_error"],location=result["location"])
        out[labels[name]["challenge"]]=short
    return {"receipt":stamp,"scope":"synthetic_common_random_numbers_no_real_data","scenarios":out}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("phase",choices=["create","measure","reveal"])
    ap.add_argument("new_scratch",type=Path)
    ap.add_argument("--receipt")
    args=ap.parse_args()
    if args.phase=="create":
        out=create(args.new_scratch)
    elif args.phase=="measure":
        out=measure(args.new_scratch)
    else:
        out=reveal(args.new_scratch,args.receipt)
    sys.stdout.buffer.write(encode(out))
