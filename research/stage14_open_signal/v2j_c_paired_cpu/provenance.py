"""Read-only pins for an independent reviewer. No downloads or launch path."""
from pathlib import Path
import argparse
import json
import hashlib
import re
from urllib.parse import urlsplit,unquote

ROOT=Path(__file__).resolve().parent
QSHA="878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1"
WSHA="159d04a17ea97f090011c4db5e7291ed58c8d9d46fd7a508ee3cd3b980ea4e6f"
def require(b,k):
    if not b:raise ValueError(k)
def read(name,h):
    raw=(ROOT/name).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==h,"wrong lock: "+name)
    return json.loads(raw)
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def lines(files):
    h=hashlib.sha256()
    for name,pin in sorted(files.items()):
        require("/" not in name and "\\" not in name and name not in ("",".",".."),"unsafe path")
        h.update(name.encode()+b"\0"+bytes.fromhex(pin["sha256"]))
    return h.hexdigest()
def pinset():
    q=read("qwen.complete.lock.json",QSHA)
    w=read("wheels.candidate.json",WSHA)["wheels"]
    require(q["model"]=="Qwen/Qwen3.5-4B" and q["revision"]=="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a","identity")
    weights={k:v for k,v in q["files"].items() if k.endswith(".safetensors")}
    config={k:v for k,v in q["files"].items() if k not in weights}
    require(len(weights)==2 and len(config)==9 and len(w)==60,"counts")
    require(lines(config)==q["tokenizer_config_tree_sha256"] and
            lines(weights)==q["weights_tree_sha256"],"tree pin")
    require(sum(x["bytes"] for x in weights.values())==9319828096,"weight length")
    for name,v in q["native_versions"].items():require(w[name]["version"]==v,"native "+name)
    for name,row in w.items():
        src=urlsplit(row["source"])
        require(src.scheme=="https" and not src.query and not src.fragment and
                src.netloc==("download-r2.pytorch.org" if name=="torch" else "files.pythonhosted.org")
                and unquote(src.path.split("/")[-1])==row["wheel"],"wheel source")
        require(re.fullmatch("[0-9a-f]{64}",row["sha256"]) and
                Path(row["wheel"]).name==row["wheel"] and row["wheel"].endswith(".whl"),"wheel hash")
        if row["wheel"] in q["wheel_sha256"]:
            require(row["sha256"]==q["wheel_sha256"][row["wheel"]],"old wheel mismatch")
    return q,w,config,weights

def closed(q,w):
    from packaging.requirements import Requirement
    from packaging.utils import canonicalize_name as norm,parse_wheel_filename
    from packaging.version import Version
    from packaging import tags
    plats=[f"manylinux_2_{x}_x86_64" for x in range(28,4,-1)]+[
        "manylinux2014_x86_64","manylinux2010_x86_64","manylinux1_x86_64","linux_x86_64"]
    allowed=set(tags.cpython_tags((3,12),abis=["cp312"],platforms=plats))
    allowed.update(tags.compatible_tags((3,12),interpreter="cp312",platforms=plats))
    roots=set(q["native_versions"])
    env={"python_version":"3.12","python_full_version":"3.12.16",
         "platform_system":"Linux","sys_platform":"linux","platform_machine":"x86_64"}
    extras={k:{""} for k in w}
    edges=0
    for name,row in w.items():
        a,b,_,t=parse_wheel_filename(row["wheel"])
        require(name==a and b==Version(row["version"]) and bool(t&allowed),"wheel ABI: "+name)
        for d in row["active_requirements"]:
            r=Requirement(d)
            k=norm(r.name)
            require(k in w and r.url is None and Version(w[k]["version"]) in r.specifier,"dep "+d)
            extras[k].update(r.extras)
            edges+=1
    seen=set()
    while roots:
        name=roots.pop()
        if name in seen:continue
        seen.add(name)
        for d in w[name]["active_requirements"]:
            r=Requirement(d)
            require(r.marker is None or any(r.marker.evaluate({**env,"extra":x}) for x in extras[name]),"stale marker: "+d)
            roots.add(norm(r.name))
    require(seen==set(w),"orphan dependency")
    return edges

def material(directory,files):
    p=Path(directory)
    require(not p.is_symlink() and p.is_dir() and {f.name for f in p.iterdir()}==set(files),
            "isolated material directory required")
    seen=set()
    total=0
    for name,pin in sorted(files.items()):
        f=p/name
        require(f.is_file() and not f.is_symlink(),"missing/symlink: "+name)
        st=f.stat()
        require((st.st_dev,st.st_ino) not in seen and st.st_nlink==1,"duplicate/linked material")
        seen.add((st.st_dev,st.st_ino))
        require(st.st_size==pin.get("bytes",st.st_size) and sha(f)==pin["sha256"],"file pin: "+name)
        if "git_blob" in pin and not name.endswith(".safetensors") and name!="tokenizer.json":
            require(hashlib.sha1(f"blob {st.st_size}\0".encode()+f.read_bytes()).hexdigest()==pin["git_blob"],
                    "non-LFS object ID: "+name)
        total+=st.st_size
    return {"files":len(seen),"bytes":total}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--config-only",type=Path)
    p.add_argument("--snapshot",type=Path)
    p.add_argument("--wheelhouse",type=Path)
    p.add_argument("--deps",action="store_true")
    a=p.parse_args()
    q,w,config,weights=pinset()
    result=dict(status="OFFLINE_REFERENCE_ONLY",stage_C="NOT_EVALUATED",hardware=None,
                tokenizer_config=q["tokenizer_config_tree_sha256"],weights=q["weights_tree_sha256"],
                config_files_checked=None,snapshot_files_checked=None,wheel_files_checked=None,active_edges=None)
    if a.deps:result["active_edges"]=closed(q,w)
    if a.config_only:
        result["config_files_checked"]=material(a.config_only,config)
    if a.snapshot:
        require(a.snapshot.name==q["revision"],"wrong snapshot revision directory")
        result["snapshot_files_checked"]=material(a.snapshot,q["files"])
    if a.wheelhouse:
        result["wheel_files_checked"]=material(a.wheelhouse,{p["wheel"]:p for p in w.values()})
    print(json.dumps(result,sort_keys=True,indent=2))

