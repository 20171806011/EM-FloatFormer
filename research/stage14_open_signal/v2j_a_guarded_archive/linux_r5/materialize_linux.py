"""Overlay an independently versioned Linux entrypoint on a verified 2R snapshot."""
import argparse
import hashlib
from pathlib import Path
import sys

BASE_SHA="94b4c63aa9ccbc203199a49a579a3fa6b39ced31f6edc7aba0fbfdefad5265e1"
FILES=("linux_control.py","linux_guard.py","linux_smoke.py","linux_distribution.py",
       "linux_compute.py","linux_validate.py","linux_run.py","v2j_associations.py",
       "materialize_linux.py","test_linux.py","LINUX.md")


def checked(path,sha):
    if (path.is_symlink() or not path.is_file() or
        hashlib.sha256(path.read_bytes()).hexdigest()!=sha):
        raise ValueError("expected exact unaltered 2R release")


def materialize(repo,dest,protocol_repo=None):
    repo = repo.resolve()
    protocol_repo = (protocol_repo or repo).resolve()
    dest = dest.resolve()
    must(sys.dont_write_bytecode and __debug__ and sys.version_info>=(3,11),
         "Python 3.11+ with -B and assertions required")
    must(not dest.exists() and dest.parent.is_dir(),"destination must be new, with an existing parent")
    for tracked in (repo,protocol_repo):
        top = Path(git(tracked,"rev-parse","--show-toplevel").decode().strip()).resolve()
        must(not dest.is_relative_to(top),"destination cannot be in a reference checkout")
    must(not dest.is_relative_to(HERE),"destination cannot be in source directory")
    external(dest)
    raw = (HERE/"source_sha256.json").read_bytes().replace(b"\r\n",b"\n")
    must(sha256(raw).hexdigest()==MANIFEST,"wrong materialization manifest")
    m=parse(raw)
    must(m["head"]==PIN and len(m["sources"])==40 and len(m["history"])==6,
         "unexpected allowlist")
    protocol = git(protocol_repo,"cat-file","blob",PREREG+":"+BASE+"/v2j_archive_replay/A_protocol.md")
    must(git_blob(protocol)==PROTO_BLOB,"protocol Git pin mismatch")
    # No overwrite or repair in place on a subsequent invocation.
    dest.mkdir()
    for name in (*PROGRAMS,"test_v2j_runner.py","materialize_inputs.py","README.md"):
        p = HERE/name
        must(p.is_file() and not p.is_symlink(),"missing or linked runner code")
        put(dest/name,p.read_bytes().replace(b"\r\n",b"\n"))
    put(dest/"A_protocol.md",protocol)
    crlf=0
    for category,folder in (("sources","src"),("history","history")):
        for name,rec in m[category].items():
            path = name if category=="sources" else BASE+"/results_phase2_v2/"+name
            blob = git(repo,"cat-file","blob",PIN+":"+path)
            must(git_blob(blob)==rec["git_blob"] and sha256(blob).hexdigest()==rec["sha256_lf"],
                 "Git source mismatch: "+name)
            if category=="sources" and rec["sha256"]!=rec["sha256_lf"]:
                blob=blob.replace(b"\n",b"\r\n")
                crlf+=1
            verify_bytes(name,rec,blob,category=="sources")
            put(dest/folder/name,blob)
    return dict(status="MATERIALIZED_ONLY",source_count=40,source_crlf=crlf,history_count=6,
                protocol_count=1,weights_loaded=False,fitted=False,network=False,
                baseline_head=PIN,protocol_head=PREREG)



if __name__=="__main__":
    if not (__debug__ and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
            and sys.pycache_prefix=="/dev/null"):
        raise SystemExit("use python -I -S -B -X pycache_prefix=/dev/null")
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ("base-2r","repo","dest"):
        cli.add_argument("--"+name,required=True,type=Path)
    cli.add_argument("--protocol-repo",type=Path)
    args=cli.parse_args()
    source=Path(__file__).resolve().parent
    root=args.base_2r.resolve(strict=True)
    check=root/"SHA256SUMS"
    checked(check,BASE_SHA)
    for line in check.read_text().splitlines():
        sha,name=line.split()
        checked(root/name,sha)
    sys.path.insert(0,str(root))
    sys.path.append(str(source))
    from materialize_inputs import git,put
    from v2j_contract import (HERE,BASE,PIN,PREREG,PROTO_BLOB,MANIFEST,PROGRAMS,
                              must,parse,git_blob,verify_bytes)
    from linux_distribution import external
    from hashlib import sha256
    import json
    out=materialize(args.repo,args.dest,args.protocol_repo)
    for name in FILES:
        with (args.dest/name).open("xb") as fh:
            fh.write((source/name).read_bytes())
    print(json.dumps({**out,"linux_overlay":len(FILES),"windows_2r_sha256":BASE_SHA},indent=2))
