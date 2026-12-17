"""Hash-pinned adapters for two different Q12/Q13 archived formats."""
import argparse,copy,hashlib,itertools,json,re
from pathlib import Path
from urllib.request import urlopen
from gate import check

BASE="https://raw.githubusercontent.com/20171806011/EM-FloatFormer/"
B="34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/"
H="25539eb39a8142f953b6f9fec0c0f1054fee12b8/research/dec09_frozen_host_emission/"
SOURCES={
    "brams-fixtures.json":(B+"fixtures.json","ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17"),
    "brams-outputs.jsonl":(B+"outputs.jsonl","29162a80ab5988f0fd46aa22684f04c290e1ade954519e7eb9a879e459ecbb86"),
    "host-inputs.json":(H+"inputs.json","1279b9e8345e2d5e4522959dd05fd2a5e19ff63924ca6abc20e46f1aed21a883"),
    "host-greedy.jsonl":(H+"greedy_raw.jsonl","65bda751774e9322e66f05cb4b87fabeb571db022a39a04865a2f58976c9f5bc")
}
BR_KEYS=("First","Second")
HO_KEYS=("Lark","Moss")
BR_SYS="You report records from a radio log. Each record has a letter and a two-digit evidence tile, written together as LETTER@NN. A replacement supersedes its earlier record. Reply with ONLY the requested current record in exactly that format."
HO_SYS="You answer questions about labeled records. Reply with exactly A or B, with no explanation."

def get(root,name,download):
    p=root/name;path,sha=SOURCES[name]
    if p.exists():b=p.read_bytes()
    elif download:
        with urlopen(BASE+path,timeout=30) as res:b=res.read(45001)
    else:raise FileNotFoundError(p)
    assert hashlib.sha256(b).hexdigest()==sha
    if not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    return [json.loads(l) for l in b.splitlines()] if name.endswith(".jsonl") else json.loads(b)

def answers(lines,sys):
    got={}
    for r in lines:
        a,b=r["messages"]
        assert a=={"role":"system","content":sys} and b["role"]=="user"
        text=b["content"]
        assert text not in got
        got[text]=r["answer"].strip() if r["finish"]=="stop" else None
    return got

def retrieve(outputs,query_items,parse,expected):
    d={}
    for i,k,usr in query_items:
        expected.add(usr)
        if usr in outputs:d[k]=parse(outputs[usr],i)
    return {"mode":"snapshot","fields":d}

def br_render(c,i):
    assert type(c) is int and 0<=c<64
    return f"{'AB'[c%2]}@{32*i+c//2:02}"

def br_parse(v,i):
    if not isinstance(v,str) or not re.fullmatch(r"[AB]@[0-9]{2}",v) or int(v[2:])//32!=i:return None
    return v

def brams(raw,lines):
    manifest={}; output=answers(lines,BR_SYS)
    ps={k:{} for k in ("history","snapshot")};expected=set()
    assert not raw["missing"]
    ins={i["id"]:i for i in raw["inputs"]}; S={}
    for s in raw["states"]:
        d=br_render(s["codes"][0],0),br_render(s["codes"][1],1)
        gt=[br_render(2*ins[s["id"]]["locations"][i][int(c)]+int(c),i) for i,c in enumerate(s["world"])]
        assert list(d)==s["read"] and gt==s["truth"]
        assert int.from_bytes(bytes.fromhex(s["packed_hex"]),"little")==s["codes"][0]+64*s["codes"][1]
        S[s["id"],s["world"]]=(d,gt)
    for e in raw["edges"]:
        par,l,r,k=e["id"],e["old"],e["new"],e["key"]
        before,_=S[par,l];after,external=S[par,r]
        assert k in (0,1) and {i for i in (0,1) if l[i]!=r[i]}=={k}
        assert br_render(e["patch_code"],k)==e["patch"]==after[k] and before[1-k]==after[1-k]
        cid=f"{par}/{l}->{r}/{BR_KEYS[k]}"
        assert cid not in manifest
        manifest[cid]={"before":dict(zip(BR_KEYS,before)),"after":dict(zip(BR_KEYS,after)),
                       "external_after":dict(zip(BR_KEYS,external)),"external_kind":"digital_planting",
                       "group":par,"group_kind":"source_recording",
                       "parent_sha256":ins[par]["sha256"]}
        for arm in ps:
            seq=before if arm=="history" else after
            text=f"Radio log:\nFirst: {seq[0]}\nSecond: {seq[1]}"
            if arm=="history":text+=f"\nReplacement: {BR_KEYS[k]}: {after[k]}"
            qs=[(i,key,text+f"\nWhat is the current {key} record?") for i,key in enumerate(BR_KEYS)]
            ps[arm][cid]=retrieve(output,qs,br_parse,expected)
    assert len(ins)==4 and len(S)==16 and len(manifest)==32
    return manifest,ps,{"required_unique_outputs":len(expected),"available_required_outputs":len(expected&output.keys()),
                        "missing_unique":len(expected-output.keys()),"full_archive_unique":len(output)}

def synthetic(raw,lines):
    manifest={};output=answers(lines,HO_SYS)
    ps={k:{} for k in ("history","snapshot","routed")};expected=set()
    def ho_parse(v,_):return v if v in ("A","B") else None
    def facts(seq,indices):return "\n".join(f"{HO_KEYS[i]}: {seq[i]}" for i in indices)
    for x,y,k,new in itertools.product("AB","AB",(0,1),"AB"):
        before=(x,y);after=list(before);after[k]=new
        cid=f"{x}{y}-{HO_KEYS[k]}-{new}"
        manifest[cid]={"before":dict(zip(HO_KEYS,before)),"after":dict(zip(HO_KEYS,after)),
                       "group":x+y,"group_kind":"scripted_initial_state_family"}
        for arm in ps:
            qs=[]
            for j,key in enumerate(HO_KEYS):
                if arm=="history":
                    msg="Initial records:\n"+facts(before,range(2))+f"\nReplacement: set {HO_KEYS[k]} to {new}. Leave the other record unchanged."
                else:
                    msg="Current records:\n"+facts(after,range(2) if arm=="snapshot" else [j])
                qs.append((j,key,msg+f"\nWhat is the current label of {key}?"))
            ps[arm][cid]=retrieve(output,qs,ho_parse,expected)
    framed={f"<|im_start|>system\n{HO_SYS}<|im_end|>\n<|im_start|>user\n{u}<|im_end|>\n<|im_start|>assistant\n" for u in expected}
    assert framed==set(raw["prompts"]) and len(manifest)==16
    return manifest,ps,{"required_unique_outputs":len(expected),"available_required_outputs":len(expected&output.keys()),
                        "missing_unique":len(expected-output.keys()),"full_archive_unique":len(output)}

def compact(r):
    return {k:v for k,v in r.items() if k not in ("state_issues","external_wrong_fields")}

def controls(m,kind):
    valid={cid:{"mode":"delta","fields":{k:b for k,b in c["after"].items() if c["before"][k]!=b}}
           for cid,c in m.items()}
    a=check(m,valid)
    assert a["state_release"]=="PASS"
    if kind=="brams":assert a["external_truth_track"]=="FAIL"
    else: assert a["external_truth_track"]=="BLOCKED"
    pick=next(cid for cid in sorted(valid) if valid[cid]["fields"])
    omit=copy.deepcopy(valid);omit[pick]["fields"].clear();b=check(m,omit)
    assert b["state_issues"][pick]["type"]=="detector_state_mismatch" and b["state_issues"][pick]["omitted_updates"]
    missing=copy.deepcopy(valid);del missing[pick];d=check(m,missing)
    assert d["state_issues"][pick]["type"]=="missing_response" and not d["counts"]["explicit_abstention"]
    refgroup=sorted({c["group"] for c in m.values()})[0]
    collapse=copy.deepcopy(valid)
    for cid,c in m.items():
        if c["group"]==refgroup:collapse[cid]={"mode":"abstain","reason":"synthetic group blackout regression"}
    e=check(m,collapse)
    assert e["aggregate_coverage_pass"] and e["group_coverage_below_floor"]==[refgroup] and e["state_blockers"]==["group_coverage"]
    return {"exact_detector_control":compact(a),"omission_control":{"case":pick,"issue":b["state_issues"][pick]},
            "missing_control":{"case":pick,"issue":d["state_issues"][pick]},
            "group_blackout_control":compact(e)}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--inputs",type=Path,default=Path(__file__).parent/"upstream")
    p.add_argument("--download",action="store_true")
    p.add_argument("--export",type=Path,help="Optional canonical manifest and arm packet JSON directory.")
    a=p.parse_args()
    v={k:get(a.inputs,k,a.download) for k in SOURCES}
    out={"pinned_sources":{k:{"path":path,"sha256":h} for k,(path,h) in SOURCES.items()}}
    for kind,(m,packs,join) in {
        "brams":brams(v["brams-fixtures.json"],v["brams-outputs.jsonl"]),
        "synthetic":synthetic(v["host-inputs.json"],v["host-greedy.jsonl"])}.items():
        report={arm:compact(check(m,r)) for arm,r in packs.items()}
        out[kind]={"join":join,"arms":report,"controls":controls(m,kind)}
        if a.export:
            a.export.mkdir(parents=True,exist_ok=True)
            for key,data in {"manifest":m,**packs}.items():
                (a.export/f"{kind}-{key}.json").write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    print(json.dumps(out,indent=2,sort_keys=True))
