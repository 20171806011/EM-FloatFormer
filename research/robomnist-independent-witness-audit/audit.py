"""Recompute the locked gates. The only payload reads are two public JSON files."""
from __future__ import annotations
import argparse
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha1, sha256
from itertools import combinations, pairwise, product
import json
from math import isfinite
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
LOCK = "2f8baacf4b8fd7c1328b6a2c7e8aadb530edd2662c508ed3b134b83a1aa7e784"
COMMIT = "70f5e6393acf6128a7ceb7afacf4463060626ca3"
PREFIX = "examples/data/Rp01_Ac6_Vhigh_Ar1_UNC187_Rxall_"
ROSTERS = {"prefix":tuple(range(14)), "suffix":tuple(range(16,30))}
NS = 10**9
THRESHOLD = F(1,50)

def require(ok, why):
    if not ok:
        raise ValueError(why)

def source_files(directory):
    src=json.loads((HERE/"SOURCES.json").read_bytes())
    require(src["repo"]=="SiamiLab/RoboMNIST" and src["commit"]==COMMIT,"source changed")
    require(set(src["inputs"])=={"pos","csi"},"input set")
    require(sum(v["bytes"] for v in src["inputs"].values())<=12*2**20,"over budget")
    records={}
    for tag,data in src["inputs"].items():
        path=PREFIX+tag+".json"
        require(path==data["path"],"path changed")
        if directory is not None:
            file=directory/Path(path).name
            if not file.is_file():
                file=directory/(tag+".json")
            raw=file.read_bytes()
        else:
            url=f"https://raw.githubusercontent.com/SiamiLab/RoboMNIST/{COMMIT}/{path}"
            with urlopen(url,timeout=30) as req:
                raw=req.read(data["bytes"]+1)
        require(len(raw)==data["bytes"],"size: "+tag)
        require(sha256(raw).hexdigest()==data["sha256"],"sha256: "+tag)
        require(sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==data["git_blob"],
                "Git object id: "+tag)
        records[tag]=json.loads(raw,parse_float=F)
    return records


def select(regs,key,id_):
    rec,=[r for r in regs if r[key]==id_]
    return rec


def clock(rec):
    t=rec["time_stamp_ns"]
    require(len(t)==450 and all(type(i) is int for i in t),"stamp schema")
    require(all(b>a for a,b in pairwise(t)),"bad time ordering")
    return t


def duplicates(rows):
    groups=defaultdict(list)
    for i,row in enumerate(rows):
        groups[tuple(row)].append(i)
    return [v for v in groups.values() if len(v)>1]


def integrity(rec):
    if "module_number" in rec:
        c=rec["complex_csi"]
        require(len(c)==450 and all(len(r)==256 for r in c),"CSI shape")
        cc=[tuple(map(complex,r)) for r in c]
        require(all(all(isfinite(z.real) and isfinite(z.imag) for z in row)
                    and any(row) for row in cc),"CSI numeric")
        require(len(rec["RSS"])==450,"RSS shape")
        return {"columns":sorted(rec),"shape":[450,256],"duplicate_complex_rows":duplicates(cc)}
    xy,ang=rec["EE_positions"],rec["joint_positions"]
    for vv,width in ((xy,3),(ang,7)):
        require(len(vv)==450 and all(len(r)==width and all(type(x) in (F,int) for x in r)
                                     for r in vv),"position dimensions/finite decimals")
    return {"columns":sorted(rec),"shape":[450,3],"duplicate_positions":duplicates(xy),
            "duplicate_joint_rows":duplicates(ang)}


def timing(regs):
    clocks={name:clock(r) for name,r in regs.items()}
    span={}
    for name,t in clocks.items():
        steps=[b-a for a,b in pairwise(t)]
        span[name]={"first_ns":t[0],"last_ns":t[-1],"unique_stamps":len(set(t)),
                    "step_ns":[min(steps),max(steps)],"distinct_steps":len(set(steps)),
                    "vector_sha256":sha256(",".join(map(str,t)).encode()).hexdigest()}
    skews={a+"_"+b:max(abs(x-y) for x,y in zip(clocks[a],clocks[b]))
           for a,b in combinations(clocks,2)}
    gaps=[];guards=[]
    for k in range(30):
        i=k*15
        gaps.append(clocks["M2"][i+4]-max(clocks["M1"][i+3],clocks["M2"][i+3]))
        guards.append(clocks["R1"][i+11]-clocks["M2"][i+7])
    ok=(all(5_000_000<=f["step_ns"][0]<=f["step_ns"][1]<=80_000_000
            for f in span.values()) and max(skews.values())<=20_000_000 and
        min(gaps)>0 and min(guards)>=60_000_000)
    return {"per_register":span,"pairwise_max_skew_ns":skews,
            "old_to_witness_ns":[min(gaps),max(gaps)],
            "witness_to_truth_ns":[min(guards),max(guards)],
            "all_450_stamps_equal":all(v==0 for v in skews.values()),
            "export_clock_numeric_gate":ok}


def speed_sq(rec,b):
    # Exact rational comparison. No interpolation, alignment search or fit.
    t=rec["time_stamp_ns"]
    pos=rec["EE_positions"]
    a,h=15*b+11,15*b+14
    dist2=sum((F(x)-F(y))**2 for x,y in zip(pos[a],pos[h]))
    return dist2*NS**2/(t[h]-t[a])**2


def pretty_speed(q):
    with localcontext() as ctx:
        ctx.prec=36
        return format((Decimal(q.numerator)/Decimal(q.denominator)).sqrt(),".9f")


def support(rec):
    ans={}
    for name,ii in ROSTERS.items():
        q=[speed_sq(rec,b) for b in ii]
        motion=[int(z>=THRESHOLD**2) for z in q]
        ans[name]={"blocks":[min(ii),max(ii)],"moving":sum(motion),
                   "quiet":len(motion)-sum(motion),"moving_bits":"".join(map(str,motion)),
                   "speed_range_mps":[pretty_speed(min(q)),pretty_speed(max(q))]}
    return ans


def order_diagnostic(motion):
    # Post-gate explanation, not a new split. Neither gap block is labeled.
    # Exhaust all binary completions and every nonempty contiguous gap with
    # nonempty chronological prefix and suffix, without reopening any CSI.
    eligible=attempts=0
    def enough(v):
        return sum(v)>=3 and len(v)-sum(v)>=3
    for gap in product((0,1),repeat=2):
        a=list(map(int,motion["prefix"]["moving_bits"]))+list(gap)
        a+=list(map(int,motion["suffix"]["moving_bits"]))
        require(len(a)==30,"order dimension")
        for first_after_fit,first_test in combinations(range(1,30),2):
            attempts+=1
            eligible+=int(enough(a[:first_after_fit]) and enough(a[first_test:]))
    return {"post_gate":True,"guard_completions":4,"positive_gap_splits_per_completion":406,
            "qualifying_splits_over_all_completions":eligible,"attempts":attempts}


def audit(data):
    regs={"M1":select(data["csi"],"module_number",1),"M2":select(data["csi"],"module_number",2),
          "R1":select(data["pos"],"robot_number",1),"R2":select(data["pos"],"robot_number",2)}
    schema={k:integrity(v) for k,v in regs.items()}
    tm=timing(regs)
    s={k:support(regs[k]) for k in ("R1","R2")}
    support_ok=all(min(q["moving"],q["quiet"])>=3 for q in s["R1"].values())
    neg_ok=all(q["moving"]==0 for q in s["R2"].values())
    if tm["export_clock_numeric_gate"] and support_ok and neg_ok:
        raise RuntimeError("Unexpected support pass on the locked pair; stop for provenance review.")
    return {"lock_sha256":LOCK,"recording_parents":1,"used_registers":schema,"timing":tm,
            "support":s,"primary_support_pass":support_ok,"inactive_arm_pass":neg_ok,
            "rf_fit_performed":False,"rf_score":None,
            "post_gate_order_check":order_diagnostic(s["R1"])}


def main():
    cli=argparse.ArgumentParser()
    mode=cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--input-dir",type=Path,help="folder with publisher basenames or csi.json, pos.json")
    mode.add_argument("--fetch",action="store_true",help="read the two public files in memory")
    cli.add_argument("--verify",action="store_true",help="compare the full derived record with RESULT.json")
    args=cli.parse_args()
    require(sha256((HERE/"LOCK.md").read_bytes()).hexdigest()==LOCK,"lock digest")
    rendered=json.dumps(audit(source_files(args.input_dir)),sort_keys=True,indent=2)+"\n"
    if args.verify:
        require(rendered.encode()==(HERE/"RESULT.json").read_bytes(),"record mismatch")
        print("Verified the two source files, alignment, support, negative control and order check.")
    else:
        print(rendered,end="")


if __name__=="__main__":
    main()
