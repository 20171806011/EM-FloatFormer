"""Read-only, hash-verified overlap audit. No RF inference or neural model."""
import argparse
from collections import Counter,defaultdict
import hashlib
import json
import statistics
from pathlib import Path
import struct

from pilot import module_at

P=Path("research/stage10")
Q=P/"qwen"
B=Q/"blind_inputs"
NAMES=("gate1_blind_256","gate1_final_recheck_256","gate2_blind_512_batch1",
       "gate2_causal_multi_query_128","dev_atomic","dev_composite","dev_causal_multi_query")
LATER=(
"research/stage14_open_signal/results_phase1_option_a/phase1_option_a_per_pair_records.json",
"research/stage14_open_signal/results_stage15/m3b_frozen_baseline.json",
"research/dec08_host_binding_relation/results.json",
"research/dec08_score_coordinate_host/results.json",
)

def readl(p):
    return [json.loads(x) for x in p.read_text().splitlines() if x.strip()]

def jread(p):
    return json.loads(p.read_bytes())

def subset_digest(root, manifest, names):
    idx={Path(x["path"]).name:x for x in manifest}
    for n in names:
        e=idx[n]
        raw=(root/e["path"]).read_bytes()
        assert len(raw)==e["bytes"] and hashlib.sha256(raw).hexdigest()==e["sha256"]

def packet_key(row,name):
    s=row[name]
    assert isinstance(s,str) and len(s)==68
    b=bytes.fromhex(s)
    assert len(b)==34
    return b

def trusted(b): return bool(b[32]&0x10)

def plausible(b):
    # Public necessary byte checks, not a claim of analog/U5 provenance.
    return b[32]&3 == 3 and not b[32]&0xC0 and b[:2]==b[16:18]==b"\x20\0" and (
        (trusted(b) and not b[32]&0x20 and b[32]&0xC==0xC)
        or (not trusted(b) and b[32]&0x20 and b[:16]==b[16:32]))

def answer_1e1(b):
    i,j=struct.unpack_from("bb",b,2)
    return i*i+j*j>=1024

def cells(rows):
    by_phys=defaultdict(set)
    nuis=defaultdict(lambda:defaultdict(set))
    for b in rows:
        if plausible(b):
            by_phys[b[:32]].add(b[32:])
            if b[:16]==b[16:32]:
                # Only e1 in the old query and its safe mirror are allowed to
                # change between the physical low/high cases. All other bytes
                # held fixed when forming the factorial nuisance stratum.
                nuis[b[:2]+b[4:18]+b[20:32]][b[32:]].add(answer_1e1(b))
    status_overlap=sum(len(f)>1 for f in by_phys.values())
    opposite_overlap=sum(len({bool(z[0]&16) for z in f})>1 for f in by_phys.values())
    flip_holdflags=sum(len(y)==2 for group in nuis.values() for y in group.values())
    factorials=sum(len({bool(z[0]&16) for z,y in group.items() if len(y)==2})>1 for group in nuis.values())
    return status_overlap,opposite_overlap,flip_holdflags,factorials

def fmt(c):
    return ",".join(f"{k}:{v}" for k,v in sorted(c.items())) or "-"

def modern(root):
    def leafs(x):
        if isinstance(x,dict):
            yield x
            for y in x.values(): yield from leafs(y)
        if isinstance(x,list):
            for y in x: yield from leafs(y)
    for p in LATER:
        z=jread(root/p)
        groups=Counter(); key=Counter()
        for r in leafs(z):
            for k in ["packet_hex","flags_0","flags_1","raw_output","pair_id","target_0","target_1","pol_0"]:
                key[k]+=k in r
            if "pair_id" in r:
                groups[str(r.get("pair_id"))]+=1
        print(Path(p).parent.name+"/"+Path(p).name,"schema",z.get("schema","unlabeled"),
              "unique pair ids",len(groups),"fields",fmt(+key))

def main(root):
    man=jread(root/B/"PUBLIC_MANIFEST.json")
    subset_digest(root,man["files"],[n+".jsonl" for n in NAMES])
    em=Q/"gate1_emit"
    arms=["A3","S3","A5_swapped","A5_erased_keep_flags","A5_erased"]
    mm=jread(root/Q/"gate1_emit_manifest.json")
    subset_digest(root,mm["artifacts"],[n+".jsonl" for n in arms])
    data={n:readl(root/B/(n+".jsonl")) for n in NAMES}
    alls=set()
    g1=data["gate1_blind_256"]
    print("All original/swapped counts below are byte census, not new host output.")
    print("set | rows | orig accepted | fallback equal halves | swap same full flags | swap same trust | original: same coord diff flags/trust | exact P1 factorial groups")
    for name,rs in data.items():
        native=[packet_key(r,"packet_hex") for r in rs]
        alls.update(native)
        paired=[(a,packet_key(r,"packet_swapped_hex")) for r,a in zip(rs,native) if "packet_swapped_hex" in r]
        a=sum(trusted(b) for b in native)
        f=[b for b in native if b[32]&32]
        s,t,u,v=cells(native)
        print(name,len(rs),a,f"{sum(b[:16]==b[16:32] for b in f)}/{len(f)}",
              f"{sum(a[32:]==b[32:] for a,b in paired)}/{len(paired)}",
              f"{sum(trusted(a)==trusted(b) for a,b in paired)}/{len(paired)}",f"{s}/{t}",v)
        print("  native exact bundles",fmt(Counter(x[32:].hex() for x in native)))
        if paired:
            print("  both bytes changed/flags0 only/flags1 only/neither:",fmt(Counter(
                  f"{int(a[32]!=b[32])}{int(a[33]!=b[33])}" for a,b in paired)))
        triples={str(r.get("causal_block")) for r in rs if "causal_block" in r}
        if triples:
            print("  causal blocks",fmt(Counter(r.get("causal_block","none") for r in rs)))
            gp=defaultdict(list)
            for r in rs:
                if r.get("causal_block")=="same_query_opposite_records": gp[r["pair_group_id"]].append(r)
            assert all(len(g)==2 and g[0]["prompt"]==g[1]["prompt"] for g in gp.values())
            opp=[tuple(packet_key(r,"packet_hex") for r in g) for g in gp.values()]
            distance=[sum(x!=y for x,y in zip(a[:32],b[:32])) for a,b in opp]
            print("  same-query opposite pairs",len(opp),"same flags",sum(a[32:]==b[32:] for a,b in opp),
                  "same trust",sum(trusted(a)==trusted(b) for a,b in opp),
                  "physical byte-diff min/median/max",(min(distance),statistics.median(distance),max(distance)))
            donors=[(packet_key(r,"packet_hex"),packet_key(r,"donor_packet_hex")) for r in rs if "donor_packet_hex" in r]
            print("  step donors",len(donors),"same flags",sum(a[32:]==b[32:] for a,b in donors),
                  "same trust",sum(trusted(a)==trusted(b) for a,b in donors))
    print("pooled unique originals",len(alls),"plausible old/new",sum(plausible(b) for b in alls),
          "same-coord any-status / trust-overlap / e1 flips within same flags / strict factorial",cells(alls))
    print("Pooled marginal e1 cells (plausible native bundles, trust + threshold)",fmt(
            Counter(f"{int(trusted(b))}{int(answer_1e1(b))}" for b in alls if plausible(b))))
    print("Pooled same-window bytes by trust",fmt(Counter(f"{int(trusted(b))}{int(b[:16]==b[16:32])}" for b in alls)))
    native=[packet_key(r,"packet_hex") for r in g1]
    paired=[(a,packet_key(r,"packet_swapped_hex")) for r,a in zip(g1,native)]
    assert all(packet_key(r,"packet_erased_hex")==bytes(34) for r in g1)
    assert all(packet_key(r,"packet_erased_keep_flags_hex")==bytes(32)+packet_key(r,"packet_hex")[32:] for r in g1)
    print("Gate1 A5 swapped exactly an original Gate1 packet",sum(b in set(native) for a,b in paired),"/",len(paired))
    print("Gate1 exact repeated prompts =",len(g1)-len({r["prompt"] for r in g1}))
    a3=module_at("stage10_q11_archive_a3",root/Q/"baselines.py")
    ar={n:{r["example_id"]:r["raw_output"] for r in readl(root/em/(n+".jsonl"))} for n in arms}
    normalize=a3.normalize_structured_output
    cnt=Counter()
    flips=[]
    for r,(a,b) in zip(g1,paired):
        rid=r["example_id"]
        first=a3.run_a3_atomic_single(r["prompt"],a.hex())
        second=a3.run_a3_atomic_single(r["prompt"],b.hex())
        assert normalize(first["raw_output"])==normalize(ar["A3"][rid])
        cnt[(first["parsed_kind"],"all")]+=1
        if a[32:]==b[32:]:
            cnt[(first["parsed_kind"],"same flags")]+=1
            if first["parsed_kind"]=="P1" and first["raw_output"]!=second["raw_output"]:
                flips.append(rid)
                cnt[("P1","same flags and A3 truth flip")]+=1
                cnt[("P1","both archived outputs correct in that subset")]+=(
                    normalize(ar["S3"][rid])==first["raw_output"] and
                    normalize(ar["A5_swapped"][rid])==second["raw_output"])
    print("Gate1 archive-only posthoc A3 row census",fmt(cnt))
    print("Gate1 same-flag P1 cross-block A3 sign-flip IDs",",".join(flips))
    modern(root)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--root",type=Path,default=Path("input"))
    args=ap.parse_args()
    main(args.root)
