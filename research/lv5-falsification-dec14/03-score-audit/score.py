"""Locked paired V1 synthetic log auditor; never imputes or drops a row."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
import re
import sys

from theory import (
    A, ACTION, CATALOG, CENTER, ENTRY, HALF, IDEAL, JOINT, MODEL, MODEL_ID,
    P, PROTOCOL, R, RUNS, SCALE, SCHEMA, START, WIDTH, W_RX, cell, cp, digest,
    eb, encode, enclosure, fm, interval, log, need, paths, testbit, token,
)

FILES = ("plan","read","vault")
EXPECTED = sum(RUNS.values())
TAG = "SYNTHETIC_ONLY_NOT_A_PHYSICAL_ACCEPTANCE"
HEX = re.compile(r"[0-9a-f]{32}")
SHA = re.compile(r"[0-9a-f]{64}")
ORDER = {s:"FWS" if s in ("C","H") else "RX" for s in RUNS}
MAXLINE = 4096
M = "n effective analog dither analog_and_dither".split()


def parse(line):
    need(len(line)<=MAXLINE,"ROW_SIZE")
    try:
        obj=json.loads(line)
        need(encode(obj)==line,"NONCANONICAL_OR_DUPLICATE_KEY")
    except (UnicodeError,json.JSONDecodeError,RecursionError,OverflowError):
        raise ValueError("INVALID_JSON") from None
    need(type(obj) is dict,"NOT_OBJECT")
    return obj


def keys(ob, names, code):
    need(type(ob) is dict and ob.keys()==set(names.split()),code)


def opaque(x):
    return type(x) is str and HEX.fullmatch(x) is not None


def arr(x,n):
    return type(x) is list and len(x)==n


def integer(x):
    return type(x) is int


def bits(x,n):
    return arr(x,n) and all(integer(b) and b in (0,1) for b in x)


def mask(x,n):
    return type(x) is str and len(x)==n and set(x)<=set("10")


def load_files(folder,seal,report):
    streams={}
    book_bytes=None
    for name in (*FILES,"book"):
        fn=folder/(name+(".jsonl" if name!="book" else ".json"))
        if not fn.exists():
            continue
        need(fn.is_file() and not fn.is_symlink(),"NOT_REGULAR_FILE")
        need(fn.stat().st_size<=(MAXLINE if name=="book" else EXPECTED*MAXLINE),"FILE_SIZE")
        buf=fn.read_bytes()
        if name=="book":
            book_bytes=buf
        else:
            lines=buf.splitlines(keepends=True)
            streams[name]=(digest(buf),lines)
            report["observed"][name]=len(lines)
    need(len(streams)==3 and book_bytes is not None,"MISSING_STREAM_OR_BOOK")
    need(type(seal) is str and SHA.fullmatch(seal) and digest(book_bytes)==seal,"EXTERNAL_SEAL")
    book=parse(book_bytes)
    keys(book,"schema protocol catalog cohort plan read vault truth_source lineage","BOOK_FIELDS")
    need(book["schema"]==SCHEMA and book["protocol"]==PROTOCOL and
         digest(Path(__file__).with_name("LOCK.md").read_bytes())==PROTOCOL,"PROTOCOL")
    need(book["catalog"]==CATALOG and opaque(book["cohort"]),"CATALOG_OR_COHORT")
    catalog=folder/"catalog.json"
    need(catalog.is_file() and not catalog.is_symlink() and catalog.stat().st_size<=100000
         and catalog.read_bytes()==encode([MODEL[k] for k in sorted(MODEL)]),"CATALOG_CONTENT")
    need(book["truth_source"]=="independent-meter-v1" and
         book["lineage"]=="unique-runs","TRUTH_OR_LINEAGE")
    report["seal"]=seal
    need(all(n==EXPECTED for n in report["observed"].values()),"ROW_COUNT")
    need(all(streams[k][0]==book[k] for k in FILES),"STREAM_HASH")
    return [streams[k][1] for k in FILES]


def check(p,r,v,s,i,seen,positions):
    """Match only on the complete locked order; do not sort/intersect/recode."""
    keys(p,"stage i id hold cluster tape block order old commitment","PLAN_FIELDS")
    keys(r,"id hold plan arms","READ_FIELDS")
    keys(v,"id hold read tape nonce dither raw meter standard unseal","VAULT_FIELDS")
    need(p["stage"]==s and integer(p["i"]) and p["i"]==i,"ORDER_OR_STRATUM")
    need(integer(p["block"]) and p["block"]==4*i//RUNS[s],"BLOCK")
    for x in (p["id"],p["hold"],p["cluster"],p["tape"],v["nonce"]):
        need(opaque(x),"ID_FORMAT")
        need(x not in seen,"DUPLICATE_ID_OR_SHARED_LINEAGE")
        seen.add(x)
    need(r["id"]==p["id"]==v["id"] and r["hold"]==p["hold"]==v["hold"]
         and p["tape"]==v["tape"],"MISALIGNED_LINEAGE")
    need(r["plan"]==token(p) and v["read"]==token(r),"ROW_HASH")
    ar=ORDER[s]; order=p["order"]; old=p["old"]
    d=1 if ar=="FWS" else 2
    m=3 if d==1 else 1
    need(type(order) is str and sorted(order)==sorted(ar),"ARM_PERMUTATION")
    need(bits(old,d) and bits(v["standard"],d),"OLD_OR_STANDARD_BITS")
    need(arr(v["meter"],d),"METER_ARITY")
    for j,(oldbit,ab) in enumerate(zip(old,v["meter"])):
        need(arr(ab,2) and all(integer(a) for a in ab),"METER_FORMAT")
        left,right=ab
        need(left<=right and left//R==right//R==oldbit,"UNSAFE_OR_WRONG_BIN")
        if s in ("C","X"):
            need(tuple(ab) not in positions[s,j,oldbit],"CALIBRATION_REUSE")
            positions[s,j,oldbit].add(tuple(ab))
    need(arr(r["arms"],len(order)),"ARM_COUNT")
    need(integer(v["unseal"]) and v["unseal"]==2*m*len(order)+1,"UNSEAL_TIMING")
    for g in ("raw","dither"):
        need(type(v[g]) is dict and set(v[g])==set(ar) and
             all(mask(t,m) for t in v[g].values()),"RAW_OR_DITHER_ARITY")
    need(p["commitment"]==token({k:v[k] for k in ("id","tape","nonce","dither")}),"DITHER_COMMITMENT")
    if s in ("H","Y","N"):
        need(len(set(v["dither"].values()))==1,"UNPAIRED_DITHER")
    recv={}
    for pos,(a,trace) in enumerate(zip(order,r["arms"])):
        keys(trace,"id hold arm cache commands actual replies ticks density visible","UNEXPECTED_CONTROLLER_FIELDS")
        need(trace["visible"]==["cache","own_prefix"],"LEAKED_VIEW")
        need(trace["arm"]==a and trace["id"]==p["id"] and
             trace["hold"]==p["hold"],"ARM_LINK_OR_ORDER")
        cache=old[0] if a!="X" else old[0]^old[1]
        need(integer(trace["cache"]) and cache==trace["cache"],"CACHE")
        need(arr(trace["ticks"],m),"TIMING")
        for j,t in enumerate(trace["ticks"],start=pos*m):
            need(arr(t,2) and all(integer(k) for k in t) and t==[2*j,2*j+1],"TIMING")
        y=trace["replies"]
        need(mask(y,m),"MISSING_OR_INVALID_REPLY")
        recv[a]=y
        mode="V" if d==1 else ("N" if s=="N" else "Y")
        idx=(a,cache,y,mode)
        need(trace["commands"]==MODEL[idx]["commands"],"WRONG_BRANCH_OR_COMMAND")
        need(trace["actual"]==trace["commands"],"SETTING_MISMATCH")
        need(trace["density"]==MODEL_ID[idx],"UNREGISTERED_OR_STALE_DENSITY")
        need(int(v["raw"][a],2)^int(v["dither"][a],2)==int(y,2),"XOR_MISMATCH")
        if s=="N":
            need(v["dither"][a]=="0" and int(y)==1-old[int(a=="R")],"IMPOSSIBLE_NOISELESS")
    return recv


def empty():
    return [0]*10


def add(acc,vals,optional=False):
    # Each adjacent pair is a lower and upper attainable count bound.
    # vals are truth-compatible (effective, raw error, dither, raw error & dither).
    acc[0]+=int(not optional)
    acc[1]+=1
    for j,(lo,hi) in enumerate(vals,start=1):
        if not optional:
            acc[2*j]+=lo
        acc[2*j+1]+=hi


@lru_cache(maxsize=None)
def witness(arm,pre,left,right,y,a,d):
    if arm in "RX":
        atoms=[(1-left, -1)]
    else:
        c=ACTION[arm,pre]
        atoms={(testbit(k,c),int(START[k]<A or START[k]>=1-A))
               for k in range(left,right+1)}
    def bounds(g):
        bts={z[0] for z in g}
        e=[int(y!=p) for p in bts]; r=[int(a!=p) for p in bts]
        return ((min(e),max(e)),(min(r),max(r)),(d,d),(d*min(r),d*max(r)))
    return bounds(atoms),[(u,t,bounds([(u,t)])) for u,t in sorted(atoms)]


@lru_cache(maxsize=None)
def contrast(f,w,lo,hi):
    vals=JOINT[f,w][lo:hi+1]
    return interval([x[0] for x in vals]),interval([x[1] for x in vals])


@lru_cache(maxsize=None)
def control_gain(old,r,x,s):
    """Cross-check the product of two reported marginals against rho_R/rho_X^2."""
    err=Q(1,4) if s=="Y" else Q(0)
    prodm=[Q(1),Q(1)]
    likelihood=[]
    for j,(a,h) in enumerate(zip("RX",(r,x))):
        cache=old[0] if a=="R" else old[0]^old[1]
        m=MODEL[a,cache,h,s]["marginals"]
        for k,u in enumerate(old):
            prodm[j]*=Q(m[k][u])
        likelihood.append(1-err if int(h)==1-old[1-j] else err)
    need(min(prodm)>0 and prodm[0]/prodm[1]==likelihood[0]/likelihood[1]**2,"RX_DENSITY_CHECK")
    return log(prodm[0]/prodm[1])


class Score:
    def __init__(self):
        self.classes=defaultdict(empty)
        self.leaf=defaultdict(empty)
        self.age=defaultdict(empty)
        self.arm=defaultdict(empty)
        self.reference=defaultdict(lambda:[0,0])
        self.branch=defaultdict(lambda:[0,0])
        self.delta=defaultdict(list)
        self.ks=defaultdict(list)
        self.z=Counter()
        self.gain=defaultdict(list)
        self.control=defaultdict(list)
        self.orders=Counter()
        self.grid_ambiguity=Counter()
        self.analogs=Counter()

    def observe(self,p,v,recv):
        s=p["stage"]; old=p["old"]; block=p["block"]; order=p["order"]
        self.orders[s+"/"+order]+=1
        for j,b in enumerate(old):
            val=self.reference[s,j,b]
            val[0]+=1; val[1]+=int(b!=v["standard"][j])
        if s in ("C","H"):
            lo,hi=(cell(x%R) for x in v["meter"][0])
            self.grid_ambiguity[s]+=int(lo!=hi)
            f=recv["F"]; w=recv["W"]
            self.analogs[s]+=int(v["raw"]["F"][0]!=v["raw"]["W"][0])
            delta,k=contrast(f,w,lo,hi)
            self.delta[s].append(delta)
            self.ks[s].append(k)
            self.z[s]+=int(w[0]==w[1])
        elif s!="X":
            self.control[s].append(control_gain(tuple(old),recv["R"],recv["X"],s))
        for a,y in recv.items():
            j=int(a=="R")
            b=old[j]
            if a in "FWS":
                self.gain[s,a].append(interval(ENTRY[a,y]["logs"][lo:hi+1]))
                if s=="H" and a!="S":
                    rec=self.branch[a+("+" if y[0]=="1" else "-")]
                    rec[0]+=1; rec[1]+=int(y[1])
            else:
                lo=hi=b
            for k,t in enumerate(y):
                h=y[:k]
                ag,atoms=witness(a,h,lo,hi,int(t),int(v["raw"][a][k]),int(v["dither"][a][k]))
                add(self.classes[s,a,b,h],ag)
                add(self.arm[s,a,k+1],ag)
                if s=="H":
                    add(self.age[a,k+1,block//2],ag)
                for pred,outer,count in atoms:
                    name=(s,a,b,h,pred,outer,order,block)
                    add(self.leaf[name],count,len(atoms)>1)

    def strata(self):
        for key,counts in sorted(self.leaf.items()):
            s,a,b,h,pred,outer,order,block=key
            yield encode([s,a,b,h,str(ACTION.get((a,h),HALF)),pred,outer,order,block,*counts])

    def finish(self):
        calibration={}; ref={}; drift={}; arms={}; gains={}
        for s in ("C","X"):
            for a in ORDER[s]:
                rates=P if s=="C" else (Q(1,4),)
                for k,rate in enumerate(rates):
                    for h in paths(k):
                        for b in range(2):
                            g=self.classes[s,a,b,h]
                            n=g[0]
                            ok=(n>0 and (rate-Q(1,100))*n<=g[2] and g[3]<=(rate+Q(1,100))*n)
                            calibration[f"{s}/{a}/{b}/{h or '-'}"]={"counts":g,"inside":ok}
        for s in RUNS:
            for j in range(1 if s in ("C","H") else 2):
                for b in (0,1):
                    n,bad=self.reference[s,j,b]
                    if s in ("C","X"):
                        need(n==1024,"CALIBRATION_DENOMINATOR")
                    ref[f"{s}/{j}/{b}"]={"n":n,"discordance":bad,"screen":(200*bad<=n if s in ("C","X") else None)}
        for a in "FWS":
            for k in range(1,4):
                first=self.age[a,k,0]; last=self.age[a,k,1]
                l=Q(last[2],last[0])-Q(first[3],first[0])
                u=Q(last[3],last[0])-Q(first[2],first[0])
                drift[f"{a}/{k}"]={"first":first,"last":last,"change":[fm(l),fm(u,True)],
                    "flag":"SHIFT" if l>Q(1,10) or u<-Q(1,10) else
                           ("AMBIGUOUS" if u>Q(1,10) or l<-Q(1,10) else "CLEAR")}
            g=enclosure(self.gain["H",a]); base=IDEAL[a]
            gains[a]={"nominal":base,"realized":g,"delta_display":[round(x-base,8) for x in g]}
        for (s,a,k),vals in sorted(self.arm.items()):
            arms[f"{s}/{a}/{k}"]=vals
            need(vals[0]==vals[1]==RUNS[s],"STAGE_DENOMINATOR")
        windows={"F+":(47,53),"F-":(47,53),"W+":(67,75),"W-":(25,33)}
        branches={k:cp(*self.branch[k],*windows[k]) for k in windows}
        h=eb(self.delta["H"],WIDTH,Q(8,100),CENTER)
        y=eb(self.control["Y"],W_RX,HALF,log(Q(16,3)))
        noiseless=sum(x==z==0 for x,z in self.control["N"])
        need(noiseless==RUNS["N"],"NOISELESS_NONZERO")
        diagnostics={s:{"n":len(self.ks[s]),"K":enclosure(self.ks[s]),
                        "Z_agreements":self.z[s],"F_W_raw_first_disagreements":self.analogs[s],
                        "grid_ambiguous":self.grid_ambiguity[s]} for s in ("C","H")}
        return {"crossover_point_screen":all(d["inside"] for d in calibration.values()),
                "standard_screen":all(d["screen"] is not False for d in ref.values()),
                "calibration":calibration,"standards":ref,"branches":branches,
                "all_cp_inside":all(d["inside"] for d in branches.values()),
                "H":h,"Y":y,"N_exact_zero":noiseless,"arm_gains":gains,
                "stage_counts":arms,"diagnostics":diagnostics,"drift":drift,"orders":dict(self.orders),
                "decoder":{"normalization":"exact","max_abs_log_deviation":0,
                           "catalog_digest":CATALOG,"witnesses":len(JOINT)*len(START)},
                "strata_columns":"stage arm measured_old prefix threshold predicate outer order block".split()+
                                 [m+"_"+a for m in M for a in ("min","max")]}


def audit(folder,seal,strata_path=None):
    result={"scope":TAG,"expected_each_stream":EXPECTED,"expected_by_stage":RUNS,
            "observed":dict.fromkeys(FILES,0),"validated":dict.fromkeys(RUNS,0),"structural":"REJECT"}
    phase="files"
    try:
        streams=load_files(Path(folder),seal,result)
        score=Score(); seen=set(); positions=defaultdict(set); ix=0
        for s,n in RUNS.items():
            for i in range(n):
                phase=f"{s}:{i}"
                p,r,v=[parse(lines[ix]) for lines in streams]
                recv=check(p,r,v,s,i,seen,positions)
                score.observe(p,v,recv)
                result["validated"][s]+=1
                ix+=1
        phase="aggregation"
        metrics=score.finish()
        buf=b"".join(score.strata())
        metrics["strata_sha256"]=digest(buf)
        metrics["strata_observed_cells"]=len(score.leaf)
        if strata_path is not None:
            phase="strata_output"
            with Path(strata_path).open("xb") as stream:
                stream.write(buf)
        result.update(structural="MATCHED",metrics=metrics)
    except (ValueError,TypeError,OverflowError,IndexError,KeyError,RecursionError,OSError) as exc:
        # Never reflect the offending payload or leak partial scores in a rejection.
        code=str(exc) if type(exc) is ValueError else ""
        result.update(first_error=code if re.fullmatch("[A-Z_]{2,64}",code) else "INVALID_INPUT_OR_IO",
                      location=phase)
    return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder")
    cli.add_argument("--seal",required=True,help="independent expected SHA-256 of book.json")
    cli.add_argument("--strata",help="optional new file, never clobbers existing data")
    args=cli.parse_args()
    out=audit(args.folder,args.seal,args.strata)
    sys.stdout.buffer.write(encode(out))
    sys.exit(0 if out["structural"]=="MATCHED" else 2)
