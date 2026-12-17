"""Archive-only witness and coverage audit; no detector or host inference."""
import argparse
from collections import Counter, defaultdict
import hashlib, json, pathlib, re
from urllib.request import urlopen

REF="34cfb6f11b08920fceaf97eaf9bddfbc72f393dd"
BASE="https://raw.githubusercontent.com/20171806011/EM-FloatFormer/"+REF+"/research/dec09_brams_typed_revision/"
HASH={
    "fixtures.json":("ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17","5ba80bd46d84f840be0d84fca3325ce48564133d"),
    "outputs.jsonl":("29162a80ab5988f0fd46aa22684f04c290e1ade954519e7eb9a879e459ecbb86","a051b9194f6176e455fb44e841365fc28285f918")
}
KEY=("First","Second")
SYS="You report records from a radio log. Each record has a letter and a two-digit evidence tile, written together as LETTER@NN. A replacement supersedes its earlier record. Reply with ONLY the requested current record in exactly that format."

def checked_read(root,file,download):
    p=root/file
    if not p.exists() and download:
        with urlopen(BASE+file,timeout=30) as h:
            buf=h.read(60001)
        assert len(buf)<=60000
    else:
        buf=p.read_bytes()
    want_sha,want_blob=HASH[file]
    assert hashlib.sha256(buf).hexdigest()==want_sha
    assert hashlib.sha1(f"blob {len(buf)}\0".encode()+buf).hexdigest()==want_blob
    if not p.exists() and download:
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(buf)
    return buf

def code(v,k):
    assert type(v) is int and 0<=v<64
    return f"{'AB'[v%2]}@{k*32+v//2:02}"

def parse(text,slot):
    v=text.strip()
    m=re.fullmatch(r"([AB])@([0-9]{2})",v,re.ASCII)
    if not m:return None,"syntax"
    if int(m[2])//32!=slot:return None,"out_of_scope"
    return v,"valid"

def prompt(read,slot,patch=None):
    msg="Radio log:\n"+ "\n".join(f"{key}: {v}" for key,v in zip(KEY,read,strict=True))
    if patch is not None:
        i,v=patch
        msg+=f"\nReplacement: {KEY[i]}: {v}"
    return msg+f"\nWhat is the current {KEY[slot]} record?"

def delta(old,new):
    return {k:b for k,a,b in zip(KEY,old,new,strict=True) if a!=b}

def check(old,new,packet):
    need=delta(old,new)
    local=all(k in need and need[k]==v for k,v in packet.items())
    return {"local":local,"complete":local and set(packet)==set(need),
            "omitted":sorted(set(need)-set(packet)),
            "wrong":sorted(k for k,v in packet.items() if need.get(k)!=v)}

def verify(fixt,lines):
    assert not fixt["missing"]
    inputs={r["id"]:r for r in fixt["inputs"]}
    assert len(inputs)==len(fixt["inputs"])==4
    assert set(inputs)=={f"{d}-{s}" for d in (16,17) for s in ("BEGENT","BEHASS")}
    states={}
    for r in fixt["states"]:
        s=(r["id"],r["world"])
        assert s not in states and s[0] in inputs and s[1] in ("00","01","10","11")
        vv=tuple(r["codes"]); rd=[code(v,k) for k,v in enumerate(vv)]
        packed=int.from_bytes(bytes.fromhex(r["packed_hex"]),"little")
        assert len(r["packed_hex"])==4 and packed>>12==0 and (packed&63,packed>>6)==vv
        assert rd==r["read"]
        x=[code(2*inputs[s[0]]["locations"][k][int(b)]+int(b),k) for k,b in enumerate(s[1])]
        assert x==r["truth"]
        states[s]=(rd,x)
    assert len(states)==16
    actual={}
    for o in lines:
        m=o["messages"]
        assert len(m)==2 and m[0]=={"role":"system","content":SYS} and m[1]["role"]=="user"
        u=m[1]["content"]
        assert u not in actual and isinstance(o["answer"],str)
        actual[u]=(o["answer"],o["finish"])
    expected=defaultdict(list)
    for (parent,world),(d,t) in states.items():
        for k in range(2):
            expected[prompt(d,k)].append((parent,world,world,"before",KEY[k]))
    keys=set(); controls=defaultdict(Counter); hosts=defaultdict(Counter)
    cases={}; example_hosts={}; rows=[]
    def record_case(which,case,packet,c_det,c_plant):
        cases.setdefault(which,{"case":case,"packet":packet,"detector":c_det,"planting":c_plant})
    def control(which,case,old,new,truth_old,truth_new,packet):
        d=check(old,new,packet); t=check(truth_old,truth_new,packet)
        stats=controls[which]
        stats["n"]+=1
        for k,value in (("detector_local",d["local"]),("detector_complete",d["complete"]),("planting_complete",t["complete"])):
            stats[k]+=value
        record_case(which,case,packet,d,t)
    for e in fixt["edges"]:
        p,l,r,k=e["id"],e["old"],e["new"],e["key"]
        case=(p,l,r,KEY[k])
        assert k in range(2) and (p,l,k) not in keys
        keys.add((p,l,k))
        assert int(r[k])==1-int(l[k]) and r[1-k]==l[1-k]
        old,oldplant=states[p,l]; new,newplant=states[p,r]
        assert code(e["patch_code"],k)==e["patch"]==new[k] and new[1-k]==old[1-k]
        det=delta(old,new); plant=delta(oldplant,newplant)
        assert set(det) in (set(),{KEY[k]}) and set(plant)=={KEY[k]}
        control("detector_expected_delta",case,old,new,oldplant,newplant,det)
        control("omitted_detector_edit" if det else "detector_empty_delta",case,old,new,oldplant,newplant,{})
        control("unauthorized_untouched_update",case,old,new,oldplant,newplant,{KEY[1-k]:old[1-k]})
        row={"case":case,"detector":det,"planting":plant,"host":{}}
        for arm in ("snapshot","history"):
            queried=[prompt(new,j) if arm=="snapshot" else prompt(old,j,(k,e["patch"])) for j in range(2)]
            for j,q in enumerate(queried):
                expected[q].append((p,l,r,arm,KEY[j]))
            ans=[actual.get(q) for q in queried]
            parsed=[(None,"missing") if x is None else parse(x[0],j) for j,x in enumerate(ans)]
            vals=[v for v,_ in parsed]
            C=hosts[arm]
            C["n"]+=1
            missing=sum(a is None for a in ans)
            malformed=sum(a is not None and v is None for a,v in zip(ans,vals))
            unfinished=sum(a is not None and a[1]!="stop" for a in ans)
            C["missing_fields"]+=missing
            C["syntax_invalid_fields"]+=sum(why=="syntax" for _,why in parsed)
            C["out_of_scope_fields"]+=sum(why=="out_of_scope" for _,why in parsed)
            C["unfinished_fields"]+=unfinished
            detail={"raw":ans,"status":"missing_or_invalid","field_status":[w for _,w in parsed]}
            if not (missing or malformed or unfinished):
                C["complete_strict_pairs"]+=1
                proposed=delta(old,vals) # derived, not an original host packet
                d=check(old,new,proposed)
                C["derived_detector_local"]+=d["local"]
                C["derived_detector_complete"]+=d["complete"]
                C["derived_detector_omission"]+=bool(d["omitted"])
                C["derived_detector_local_pass_with_omission"]+=d["local"] and bool(d["omitted"])
                detail.update(status="derived_delta",packet=proposed,check=d)
                if d["local"] and d["omitted"]:
                    example_hosts.setdefault(arm,{"case":case,**detail})
            row["host"][arm]=detail
        rows.append(row)
    assert len(keys)==32 and set(keys)=={(p,w,k) for p,w in states for k in range(2)}
    missing_unique=sorted(expected.keys()-actual.keys())
    extra_unique=sorted(actual.keys()-expected.keys())
    cross_parent=[uses for uses in expected.values() if len({u[0] for u in uses})>1]
    report={"pinned_commit":REF,"inputs":{k:{"sha256":v[0],"git_blob":v[1]} for k,v in HASH.items()},
            "parents":len(inputs),"worlds":len(states),"transitions":len(keys),
            "prompt_coverage":{"unique_expected":len(expected),"unique_present":len(actual),"missing_unique":missing_unique,
            "extra_unique":extra_unique,"multi_use_unique":sum(len(x)>1 for x in expected.values()),
            "cross_parent_unique":len(cross_parent),"archived_parent_ids_are_not_in_host_prompts":True},
            "controls":controls,"control_examples":cases,"archived_strict_pairs_projected_to_delta":hosts,
            "archived_omission_examples":example_hosts,"per_transition":rows}
    return report

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--inputs",type=pathlib.Path,default=pathlib.Path(__file__).parent/"upstream")
    p.add_argument("--download",action="store_true",help="Only retrieve the two small pinned text artifacts if absent.")
    a=p.parse_args()
    f=json.loads(checked_read(a.inputs,"fixtures.json",a.download))
    o=[json.loads(l) for l in checked_read(a.inputs,"outputs.jsonl",a.download).decode().splitlines()]
    verified=verify(f,o)
    # Synthetic format-coverage mutation only: remove the addressed after-history
    # generation for the first recorded transition, with no changes to detector truth.
    e=f["edges"][0]
    state=next(x for x in f["states"] if x["id"]==e["id"] and x["world"]==e["old"])
    chosen=prompt(state["read"],e["key"],(e["key"],e["patch"]))
    held=[x for x in o if x["messages"][1]["content"]!=chosen]
    assert len(held)==len(o)-1
    missing=verify(f,held)
    assert missing["prompt_coverage"]["missing_unique"]==[chosen]
    arm=missing["archived_strict_pairs_projected_to_delta"]["history"]
    assert arm["missing_fields"]>=1 and missing["per_transition"][0]["host"]["history"]["status"]=="missing_or_invalid"
    verified["synthetic_missing_output_control"]={
        "case":verified["per_transition"][0]["case"],"unique_host_rows_removed":1,
        "affected_history_calls_missing":arm["missing_fields"],
        "detector_manifest_controls_unchanged":missing["controls"]==verified["controls"],
        "first_case_history_not_scored_as_no_change":True}
    print(json.dumps(verified,indent=2,sort_keys=True))
