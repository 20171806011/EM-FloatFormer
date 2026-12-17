"""Reproduce the Green Bank calibration-state pairing audit with Python 3 (stdlib)."""
import argparse
import collections
import hashlib
import json
import math
import pathlib
import re
import statistics
import struct
import urllib.request

PIN = "5e1d3cdf2530fa32a76177fb76b28c27e95f48be"
BASE = f"https://raw.githubusercontent.com/GreenBankObservatory/dysh/{PIN}/"
SOURCES = [
    "testdata/TGBT21A_501_11/NGC2782/TGBT21A_501_11_NGC2782.raw.vegas.A.fits",
    "testdata/AGBT06C_035_01/AGBT06C_035_01.raw.acs/AGBT06C_035_01.raw.acs.fits",
    "testdata/AGBT17B_456_03/AGBT17B_456_03.raw.vegas.testtrim.fits",
]
BLOBS = ["616cbdaf7e39873a90bf206e027bb4efd77677f3", "2fc174776f73c7f0b2160526adbd316a41e798a8", "057e04d51b692f11f4dcb7870a83baf4ec985fd0"]
BRACK = ("DATE-OBS","SCAN","IFNUM","PLNUM","FDNUM","SIG","SUBREF_STATE","SAMPLER","FRONTEND")
NEED = set(BRACK) | {"CAL","DATA","DURATION","EXPOSURE","TIMESTAMP","OBJECT","CDELT1","CRVAL1","CRPIX1","TUNIT7"}
WIDTH = {"A":1,"I":2,"J":4,"D":8,"E":4}
FMT = {"I":"h","J":"i","E":"f","D":"d"}
def fits_header(raw, start):
    h={}
    pos=start
    while pos+80<=len(raw):
        c=raw[pos:pos+80].decode("ascii"); pos+=80
        name=c[:8].strip()
        if name=="END":
            return h, ((pos+2879)//2880)*2880
        if c[8:10]!="= ": continue
        val=c[10:].strip()
        if val.startswith("'"):
            val=val.split("'",2)[1].strip()
        else:
            val=val.split("/")[0].strip()
        h[name]=val
    raise ValueError("absent END card")

def rows(raw):
    primary,pos=fits_header(raw,0)
    assert primary["SIMPLE"]=="T" and primary["NAXIS"]=="0"
    h,start=fits_header(raw,pos)
    assert h["XTENSION"]=="BINTABLE" and h["PCOUNT"]=="0" and h["GCOUNT"]=="1"
    n,w=int(h["NAXIS2"]),int(h["NAXIS1"])
    assert len(raw)==((start+n*w+2879)//2880)*2880
    fields={}; offset=0
    for j in range(1, int(h["TFIELDS"])+1):
        name,shape=h["TTYPE"+str(j)],h["TFORM"+str(j)]
        count,typ=re.fullmatch(r"(\d*)([AEJID])",shape).groups()
        count=int(count or 1)
        assert h.get("TZERO"+str(j),"0")=="0" and h.get("TSCAL"+str(j),"1")=="1"
        if name in NEED: fields[name]=(offset,count,typ)
        offset+=count*WIDTH[typ]
    assert w==offset and set(fields)==NEED
    for i in range(n):
        p=start+i*w
        item={"row":i}
        for name,(off,num,typ) in fields.items():
            if name=="DATA":
                assert typ=="E" and num%4==0
                vals=struct.unpack_from(f">{num//2}f",raw,p+off+num)
                xs=[v for v in vals if math.isfinite(v)]
                item["finite"]=len(xs);item["nchan"]=num
                item["score"]=statistics.median(xs) if xs else None
            elif typ=="A":
                item[name]=raw[p+off:p+off+num].decode("ascii").strip(" \x00")
            else:
                assert num==1
                item[name]=struct.unpack_from(">"+FMT[typ],raw,p+off)[0]
        yield item

def audit(rr, rule):
    groups=collections.defaultdict(list)
    for r in rr: groups[tuple(r[k] for k in BRACK)].append(r)
    mult=collections.Counter(map(len,groups.values())); rejects=collections.Counter()
    pairs=[]
    for g in groups.values():
        if len(g)!=2:
            rejects[f"not_two_group_size_{len(g)}"]+=len(g);continue
        a,b=g
        if {a["CAL"],b["CAL"]}!={"T","F"}:
            rejects["not_a_T_F_pair"]+=2;continue
        assert all(a[k]==b[k] for k in ("OBJECT","CRVAL1","CRPIX1","CDELT1","nchan","TUNIT7"))
        if a["score"] is None or b["score"] is None:
            rejects["no_finite_middle_half"]+=2;continue
        # File-order score trained once with a single development run.
        first=int(a["CAL"]=="T")
        response=None if a["score"]==b["score"] else int(a["score"]>b["score"])
        pairs.append((a,b,first,response))
    early=sum(p[2] for p in pairs)
    if rule is None:
        assert pairs and early!=len(pairs)-early, "ambiguous development majority"
        rule=int(early>len(pairs)-early)
    hit=sum(p[2]==p[3] for p in pairs); tie=sum(p[3] is None for p in pairs)
    q=lambda xs: None if not xs else [min(xs),max(xs)]
    near=[(a,b) for a,b in zip(rr,rr[1:]) if a["CAL"]!=b["CAL"] and all(a[k]==b[k] for k in BRACK if k!="DATE-OBS")]
    ret=dict(adjacent_switch_opposite_same_path_ignoring_date=len(near),adjacent_switch_same_date=sum(a["DATE-OBS"]==b["DATE-OBS"] for a,b in near),rows=len(rr),cal_inventory=dict(sorted(collections.Counter(r["CAL"] for r in rr).items())),groups=len(groups),group_sizes=dict(sorted(mult.items())),
             dates=sorted({r["DATE-OBS"][:10] for r in rr}),scans=sorted({r["SCAN"] for r in rr}),
             frontend=sorted({r["FRONTEND"] for r in rr}),stored_channels=sorted({r["nchan"] for r in rr}),
             eligible_pairs=len(pairs),rejected_rows=dict(sorted(rejects.items())),
             distinct_eligible_integration_timestamps=len({p[0]["DATE-OBS"] for p in pairs}),
             first_on=early,order_rule_is_first_on=bool(rule),order_hits=sum(p[2]==rule for p in pairs),
             median_hits=hit,median_ties=tie,median_misses=len(pairs)-hit-tie,
             both_orders={"presentations":2*len(pairs),"slot_hits":len(pairs),"median_hits":hit*2,"median_ties":tie*2},
             same_scan_timestamp_field=sum(a["TIMESTAMP"]==b["TIMESTAMP"] for a,b,*_ in pairs),
             duration_s_range=q([r["DURATION"] for p in pairs for r in p[:2]]),
             exposure_s_range=q([r["EXPOSURE"] for p in pairs for r in p[:2]]),
             offset_positions_range=q([b["row"]-a["row"] for a,b,*_ in pairs]),
             same_DATE_OBS_for_eligible=sum(a["DATE-OBS"]==b["DATE-OBS"] for a,b,*_ in pairs))
    assert 2*len(pairs)+sum(rejects.values())==len(rr)
    return ret,rule

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--cache",default="radio_cache");ap.add_argument("--fetch",action="store_true")
    args=ap.parse_args()
    root=pathlib.Path(args.cache);root.mkdir(parents=True,exist_ok=True)
    result={"source_git_commit":PIN,"pairing_keys":BRACK,"files":[]};rule=None
    for idx,p in enumerate(SOURCES):
        f=root/p.rsplit("/",1)[-1]
        if args.fetch and not f.exists():
            with urllib.request.urlopen(BASE+p, timeout=90) as resp: b=resp.read(12_000_001)
            if len(b)>12_000_000:raise ValueError("download exceeds limit")
            f.write_bytes(b)
        b=f.read_bytes()
        oid=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest()
        if oid!=BLOBS[idx]:raise ValueError(f"source Git blob mismatch: {p}")
        stats,rule=audit(list(rows(b)),rule)
        result["files"].append(dict(split="dev" if idx==0 else "held",source=p,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),stats=stats))
    print(json.dumps(result,indent=2,sort_keys=True))
if __name__=="__main__":main()
