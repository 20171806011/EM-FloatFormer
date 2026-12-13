"""Construct a private V2-J runtime from exact local Git objects, never a checkout.

No network, weights, pickle, model imports, shell, writes to the source tree, or
general tree traversal. Only the 40+6+1 allowlisted objects can become inputs.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from v2j_contract import (
    HERE,BASE,PIN,PREREG,PROTO_BLOB,MANIFEST,PROGRAMS,must,parse,git_blob,verify_bytes
)


def git(repo,*args):
    env = {**os.environ,"GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0",
           "GIT_OPTIONAL_LOCKS":"0","GIT_NO_REPLACE_OBJECTS":"1"}
    cmd = ["git","-C",str(repo),"-c","protocol.allow=never","--no-lazy-fetch","--no-optional-locks",
           "--no-replace-objects","-c","core.fsmonitor=false","-c","core.hooksPath="+os.devnull,
           *args]
    p = subprocess.run(cmd,env=env,capture_output=True,timeout=90)
    if p.returncode!=0:
        raise RuntimeError("Local Git object unavailable or Git lacks --no-lazy-fetch: "+str(args[-1]))
    return p.stdout


def put(file,b):
    file.parent.mkdir(parents=True,exist_ok=True)
    with file.open("xb") as fd:
        fd.write(b)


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
    must(not dest.is_relative_to(HERE) and not any((p/".git").exists() for p in dest.parents),
         "destination cannot be in source directory or a Git worktree")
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


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--protocol-repo",type=Path)
    p.add_argument("--dest",type=Path,required=True)
    args=p.parse_args()
    print(json.dumps(materialize(args.repo,args.dest,args.protocol_repo),indent=2))


if __name__=="__main__":
    main()
