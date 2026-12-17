"""Admission for an exact official wheel + isolated, already-installed dependencies."""
from __future__ import annotations
import base64
import csv
import hashlib
import io
import os
from pathlib import Path
import re
import sys
import stat
import zipfile
import linux_guard as guard
from v2j_contract import HERE,HEX,PROGRAMS,must,digest,fingerprint,TORCH,JOB_ID,ENV,MANIFEST,LIMIT,MAPPING

SCHEMA="phase2_v2j_a_linux_v1"
BACKEND="linux_x86_64_rlimit_as"
WHEEL="torch-2.12.1+cpu-cp312-cp312-manylinux_2_28_x86_64.whl"
WHEEL_SHA="ae4bb28409f5370852bd71af221066236c38d647f780d9b0a7240c330a9c12df"
RUNTIME=(*PROGRAMS,"linux_distribution.py","linux_guard.py","linux_smoke.py","linux_compute.py",
         "linux_validate.py","linux_run.py","linux_control.py","v2j_associations.py")
CAPS=dict(rlimit_as_soft_bytes=LIMIT,rlimit_as_hard_bytes=LIMIT,threads=4,interop=1,
          active_process_limit=1,maximum_new_fits=35,total_updates=44800,
          max_ambient_mapping_bytes=MAPPING)
must(LIMIT==guard.LIMIT and all(guard.ENV[k]==v for k,v in ENV.items()),"contract drift")


def empty_mount(marker):
    """The ephemeral sandbox may mount an empty, protected /tmp/.git.
    Never treat a worktree gitfile, link, nonempty directory or an uninspectable
    path as that placeholder; re-check identity around the empty-directory read.
    """
    if marker!=Path("/tmp/.git"):
        return False
    s=marker.lstat()
    # Mount write flags can differ between the controller and a test namespace.
    # An accessible, genuinely empty 0755 (or stricter) directory is not a
    # Git worktree marker. No gitfile/symlink/nonempty/inaccessible exception.
    if (not stat.S_ISDIR(s.st_mode) or s.st_uid not in (0,os.getuid()) or
            s.st_mode & 0o7022 or s.st_nlink!=2 or s.st_size>4096):
        return False
    fd=os.open(marker,os.O_RDONLY|os.O_DIRECTORY|os.O_CLOEXEC|os.O_NOFOLLOW)
    try:
        def stable(t):
            return os.path.samestat(s,t) and s.st_ctime_ns==t.st_ctime_ns
        return (stable(os.fstat(fd)) and not os.listdir(fd) and
                stable(marker.lstat()) and not os.listdir(fd) and stable(os.fstat(fd)))
    finally:
        os.close(fd)


def external(path):
    p=path.absolute()
    must(p==p.resolve() and not p.is_symlink(),"linked path not permitted")
    for i,folder in enumerate((p,*p.parents)):
        marker=folder/".git"
        try:
            marker.lstat()
        except (FileNotFoundError,NotADirectoryError):
            pass
        else:
            must(empty_mount(marker),f"external path inside Git: ancestor depth {i}")
        must(not ((folder/"HEAD").exists() and (folder/"objects").is_dir()
                  and (folder/"refs").is_dir()),"external path inside bare Git repository")
    return p


def regular(p):
    must(p.is_file() and not p.is_symlink() and p.resolve(strict=True)==p.absolute()
         and p.stat().st_nlink==1,"nonregular, linked or missing file")
    return p


def code_hashes():
    return {name:digest(regular(HERE/name)) for name in RUNTIME}


def installed(wheel,packages):
    guard.require_platform()
    must(wheel.name==WHEEL and digest(regular(external(wheel)))==WHEEL_SHA,"official wheel mismatch")
    must(external(packages).is_dir() and packages.name=="site-packages","isolated site-packages required")
    dist="torch-"+TORCH+".dist-info/"
    roots={"torch","functorch","torchgen"}
    with zipfile.ZipFile(wheel) as z:
        record=z.read(dist+"RECORD")
        entries=list(csv.reader(io.StringIO(record.decode("utf8"))))
        names={e[0] for e in entries}
        members=[v for v in z.namelist() if not v.endswith("/")]
        must(len(names)==len(entries)==len(members) and set(members)==names,
             "wheel manifest inventory")
        must(b"Tag: cp312-cp312-manylinux_2_28_x86_64" in z.read(dist+"WHEEL"),
             "wheel platform mismatch")
    values={}
    for base,dirs,files in os.walk(packages,followlinks=False):
        for item in dirs:
            must(not (Path(base)/item).is_symlink(),"linked dependency directory")
        if "__pycache__" in dirs:
            dirs.remove("__pycache__")
        for item in files:
            p=Path(base)/item
            rel=p.relative_to(packages).as_posix()
            must(not item.endswith((".pyc",".pyo")),"legacy unverified bytecode")
            must(not p.is_symlink() and p.is_file(),"irregular dependency")
            values[rel]=(p.stat().st_size,digest(p))
    for name,h,n in entries:
        if name==dist+"RECORD":
            continue
        must(name in values and h.startswith("sha256="),"missing package file")
        size,sha=values[name]
        must(size==int(n) and base64.urlsafe_b64encode(bytes.fromhex(sha)).decode().rstrip("=")==h[7:],
             "installed torch differs from official RECORD")
    must(not any(rel.split("/")[0] in roots and rel not in names for rel in values),
         "extra files in installed torch")
    must(not any(rel in values for rel in ("torch.py","functorch.py","torchgen.py")),
         "torch package shadow")
    libs={name.split("/",1)[0] for name in values if name.count("/")==1 and name.endswith(".dist-info/METADATA")}
    must(all(any(s.startswith(x+"-") for s in libs)
             for x in ("numpy","scipy","filelock","sympy","typing_extensions","fsspec","networkx",
                       "jinja2","setuptools","mpmath","markupsafe")),"missing installed dependency")
    return dict(backend=BACKEND,python=sys.version.split()[0],python_sha256=digest("/proc/self/exe"),
                torch=TORCH,torch_wheel_sha256=WHEEL_SHA,torch_wheel_name=WHEEL,
                torch_record_sha256=hashlib.sha256(record).hexdigest(),torch_wheel_records=len(entries),
                dependencies_sha256=fingerprint(values),installed_files=len(values),
                distributions=sorted(libs),kernel=os.uname().release,
                cpus=sorted(os.sched_getaffinity(0))[:4],environment=guard.ENV,
                code_sha256=code_hashes(),source_manifest_sha256=MANIFEST)
