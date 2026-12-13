"""Optional check against an already local, trusted copy of both Git commits.

This command does not launch the tensor worker or inspect a weight cache.
Only the public execution contract, 40 source-tree entries and R5 summary are used.
"""
from __future__ import annotations
from hashlib import sha1, sha256
from pathlib import Path
import json
import os
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import basis as b
import compare as c

BASE="research/stage14_open_signal/v2j_a_guarded_archive/"


def verify(repo,archive_dir=None):
    env=dict(os.environ,GIT_NO_LAZY_FETCH="1",GIT_NO_REPLACE_OBJECTS="1",
             GIT_TERMINAL_PROMPT="0",GIT_OPTIONAL_LOCKS="0",GIT_ALLOW_PROTOCOL="")
    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(repo),*args],
                                       env=env,stdin=subprocess.DEVNULL)
    rec=c.read_bound(c.HERE/"trace_linux.json",c.FROZEN["trace_linux.json"])
    pinned=dict(rec["bound_runtime_sha256"],**{"admission_negative.json":b.NEGATIVE})
    paths={k:BASE+("runner_2r/" if k in ("v2j_contract.py","source_sha256.json")
                  else "linux_r5/")+k for k in pinned}
    archive={}
    for name,path in paths.items():
        if archive_dir is not None:
            p=archive_dir/path.removeprefix(BASE)
            c.check(p.resolve()==p and p.is_file() and p.stat().st_size<262144)
            raw=p.read_bytes()
        else:
            raw=git("cat-file","blob",b.HEAD+":"+path)
        c.check(sha256(raw).hexdigest()==pinned[name])
        blob=sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
        c.check(git("rev-parse","--verify",b.HEAD+":"+path).decode().strip()==blob)
        archive[name]=raw
    old=c.strict(archive["admission_negative.json"])
    c.check(old["outcome"]=="ADMISSION_BLOCKED" and old["first_mismatch"]==dict(
        actual=b.R5,expected=b.EXPECTED,field="U_sha256") and old["worker_exit_code"]==1)
    m=c.strict(archive["source_sha256.json"])
    c.check(m["head"]==b.PIN and len(m["sources"])==40)
    expected={path:r["git_blob"] for path,r in m["sources"].items()}
    for head in (b.PIN,b.HEAD):
        c.check(git("rev-parse","--verify",head+"^{commit}").decode().strip()==head)
        tree=git("ls-tree","-r","-z","--full-tree",head,"--",*sorted(expected))
        result={}
        for row in tree.split(b"\0"):
            if row:
                fields,path=row.decode("utf8").split("\t",1)
                mode,kind,digest=fields.split()
                c.check(mode in ("100644","100755") and kind=="blob" and path not in result)
                result[path]=digest
        c.check(result==expected)
    return dict(archive_objects_checked=len(pinned),numerical_pin=b.PIN,public_head=b.HEAD,
                manifest_source_blob_matches_each_commit=len(expected),
                manifest_source_blob_mismatches=0,negative_summary_sha256=b.NEGATIVE,
                negative_first_mismatch=old["first_mismatch"],weights_read=0,
                numerical_work=False)


if __name__=="__main__":
    if len(sys.argv) not in (2,3):
        raise SystemExit("usage: python -I -B -S verify_sources.py LOCAL_REPOSITORY [LOCAL_PUBLIC_ARCHIVE]")
    print(json.dumps(verify(*[Path(v).resolve(strict=True) for v in sys.argv[1:]]),sort_keys=True,indent=2))

