"""Assemble a new archive-free A4 tree; no Torch, source fetch or numerical work."""
import hashlib
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
FILES = ("stage.py","linux_run.py","engine.py","contract.py","audit.py","FREEZE.md")
A3SHA = {
    "PROTOCOL.md":"b3e053573c19634b176a888cacccf8c9812ae82e4c0ec7b64d53fe4f3cc65c95",
    "assemble.py":"f6e2a89b5c598e52f54154d1053cc784fb5b47ea279bc751c344b91553620f12",
    "linux_run.py":"99602ab48102d9161c07871be431d0c65293d7836aa21b7fd9ec009f61e49b1d",
    "logical.json":"9cf5115b6de0f8dea198cf0721770e5aa4d1aec3799e5c4de3a6d2db0137a6d9",
    "native.py":"a6ba6746e321acb2fd4af58ce45cfc39af1f149dce15f98eb9eecd4c81812a3c",
}
AUDITOR = "2cec453c1f82f958f1a68970ba960fb8127aa99c913e39368d8edd6b76d6dd33"


def need(condition, why):
    if not condition:
        raise ValueError(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(p):
    need(p.is_file() and p.resolve() == p.absolute() and p.stat().st_nlink == 1, "unsafe file")
    return p.read_bytes()


def check_py():
    need(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode and __debug__
         and sys.pycache_prefix == "/dev/null", "require -I -S -B -X pycache_prefix=/dev/null")


def bind(folder=ROOT):
    check_py()
    need(folder == folder.resolve() and
         {p.name for p in folder.iterdir()} == {*FILES,"old_audit.py","_a3"},
         "worker tree inventory")
    base = folder/"_a3"
    need(base == base.resolve() and all(sha(read(base/name)) == pin for name,pin in A3SHA.items())
         and sha(read(folder/"old_audit.py")) == AUDITOR, "A3 changed")
    return {k:sha(read(folder/k)) for k in FILES}


def build(a3, r5, a2, dest):
    check_py()
    os.umask(0o077)
    for p in (a3, r5, a2, dest, ROOT):
        need(p.resolve() == p and p.is_absolute(), "absolute paths, no links")
    for p in (a3,r5,a2,ROOT):
        need(not dest.is_relative_to(p),"separate new output")
    need(all(sha(read(a3/n)) == pin for n,pin in A3SHA.items())
         and sha(read(a3/"audit.py")) == AUDITOR, "unrecognized A3 source")
    for p in (dest,*dest.parents):
        git = p/".git"
        need(not git.is_symlink() and (not git.exists() or
             (git == Path("/tmp/.git") and git.is_dir() and not list(git.iterdir()))),
             "no materialization inside repositories")
    sys.path.insert(0,str(a3))
    import assemble
    dest.mkdir(mode=0o700)
    assemble.assemble(r5,a2,dest/"_a3")
    for name in FILES:
        (dest/name).write_bytes(read(ROOT/name))
    (dest/"old_audit.py").write_bytes(read(a3/"audit.py"))
    from v2j_contract import fingerprint
    print(fingerprint(bind(dest)))


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit("stage.py A3_RELEASE R5 A2 NEW_CONTROLLER (absolute paths)")
    build(*(Path(v) for v in sys.argv[1:]))
