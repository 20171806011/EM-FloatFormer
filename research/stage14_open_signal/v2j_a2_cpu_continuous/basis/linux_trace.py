#!/usr/bin/env python3
"""A2 only: one guarded worker, synthetic guard test OR read-only provenance, never R5."""
from __future__ import annotations
import resource
import sys

LIMIT = 2_999_984_128
resource.setrlimit(resource.RLIMIT_AS,(LIMIT,LIMIT))
if resource.getrlimit(resource.RLIMIT_AS)!=(LIMIT,LIMIT):
    raise SystemExit("native address-space cap absent")

from pathlib import Path
import argparse
import hashlib
import json
import os
import select
import subprocess
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import basis as b

RUNTIME = {
    "linux_guard.py":"78139503a87e6cbb70aba701b3507dee2195b07151db6019632a4012aab03bad",
    "linux_smoke.py":"4e8c3b04685143547f7a856f82184aa23ab4936b942bf1652cd23b0576429e15",
    "linux_distribution.py":"e1e8230e15ce5e3e9cd678d3ce0fd011d64c20475f68db087373e1cbede079b7",
    "v2j_contract.py":"40c19b890da5186f8061a0866d76219052f8d3a9825eb010eaf15b4f744d0a86",
    "source_sha256.json":b.MANIFEST,
}
DEPS = "3dbc5ce8164efd7912875db92e9ea6c2976c1a5546d691d8edbdde15fd6d8ddc"
PYTHON = "23bc148d2b48964b621c5561ff2b81c1d9c7b717967a7491efbf12f4304882b5"
BPF = "4b7fdc5847b2e9dee5237ab3a400d48468fae8f1512e9aca394007cc27e5a090"
TIMEOUT = 150
LIMIT_KEYS = ("rlimit_as_soft_bytes","rlimit_as_hard_bytes")


def parse():
    p=argparse.ArgumentParser()
    p.add_argument("action",choices=["synthetic","trace"])
    for name in ("runtime","env","out","cache","proof"):
        p.add_argument("--"+name,type=Path,required=name in ("runtime","env","out"))
    p.add_argument("--handshake",type=int,nargs=3,help=argparse.SUPPRESS)
    a=p.parse_args()
    b.need((a.action=="synthetic" and a.cache is None and a.proof is None) or
           (a.action=="trace" and a.cache is not None and a.proof is not None),
           "synthetic: no cache; trace: proof and cache mandatory")
    b.need(all(x is None or (x.is_absolute() and x==x.resolve())
               for x in (a.runtime,a.env,a.cache,a.proof,a.out)), "absolute unlinked paths only")
    return a


def bind(runtime):
    b.need(__debug__ and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
           and sys.pycache_prefix=="/dev/null" and b.LIMIT==LIMIT, "isolated interpreter required")
    b.need({f:b.file_digest(runtime/f) for f in RUNTIME}==RUNTIME,"source binding failure")
    sys.path.append(str(runtime))
    import linux_guard as g
    b.need(g.LIMIT==LIMIT and Path(g.__file__)==runtime/"linux_guard.py","guard binding failure")
    return g


def self_hashes():
    return {f:b.file_digest(HERE/f) for f in ("basis.py","linux_trace.py")}


def proof(a):
    if a.action=="synthetic":
        return None
    raw=a.proof.read_bytes()
    d=json.loads(raw)
    b.need(d["action"]=="synthetic" and d["tool_sha256"]==self_hashes()
           and d["guard"]["seccomp_bpf_sha256"]==BPF and d["exit_code"]==0
           and d["guard"]["parent_verified"] is True
           and d["result"]["synthetic_bitwise_equal"] is True
           and d["result"]["denials"]["fork_errno"]==1
           and d["result"]["denials"]["thread_inherits_guard"] is True,
           "synthetic proof required")
    return hashlib.sha256(raw).hexdigest()


def worker(a,g):
    parent,ready,go=a.handshake
    record=g.activate(parent)
    b.need(record["seccomp_bpf_sha256"]==BPF,"unexpected native policy")
    payload=json.dumps(record,separators=(",",":")).encode()
    b.need(len(payload)<4096 and os.write(ready,payload)==len(payload),"handshake failed")
    os.close(ready)
    b.need(os.read(go,1)==b"1","parent rejected worker")
    os.close(go)
    g.current_guards()
    proof_sha=proof(a)
    if a.action=="synthetic":
        checks=g.demonstrates_denials()
    import linux_distribution as dist
    import v2j_contract as contract
    packages=a.env/"venv/lib/python3.12/site-packages"
    runtime=dist.installed(a.env/"wheels"/dist.WHEEL,packages)
    b.need(runtime["dependencies_sha256"]==DEPS and runtime["python_sha256"]==PYTHON,
           "unrecognized installation")
    sys.path.append(str(packages))
    m,v=contract.bound_sources()
    b.need(v._cpu_build()=="2.12.1+cpu" and m["head"]==b.PIN and "torch" not in sys.modules,
           "source manifest or CPU wheel mismatch")
    from linux_smoke import load_torch, check_torch
    torch=load_torch()
    seen=[]
    def guard():
        check_torch(torch)
        seen.append(g.current_guards())
    guard()
    if a.action=="synthetic":
        b.need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ,"unexpected cache")
        from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
        from research.stage14_open_signal.phase2_relational_encoder import OrthogonalSubspaceProjector
        e=torch.eye(16)
        with torch.no_grad():
            p=OrthogonalSubspaceProjector(16,e[:,:2],e[:,2:4],e[:,4:6],d_rel=4)
            u=p.orthogonal_u()
            verified=b.trace_u(p,u,torch,pp.au.tensor_hash)
        result=dict(denials=checks,synthetic_bitwise_equal=verified["bitwise_equal_uninstrumented"],
                    stages=list(verified["stages"]),checkpoints_read=0)
    else:
        dist.external(a.cache)
        result=b.collect(a.cache,contract,torch,guard)
    guard()
    b.need(all(0<v["vm_peak_bytes"]<=LIMIT for v in seen),"resource mismatch")
    audit={k:record[k] for k in (*LIMIT_KEYS,"seccomp_bpf_sha256","seccomp_api","seccomp_filter",
         "threads_only","preimport_guard","tsync","clone_flags_exact","clone3_errno",
         "fork_exec_errno","kill_on_parent_exit","environment")}
    audit.update(no_child_checks=len(seen),native_peak=seen[-1])
    selected={k:runtime[k] for k in ("python","python_sha256","torch","torch_wheel_sha256",
         "torch_record_sha256","torch_wheel_records","dependencies_sha256","installed_files")}
    report=dict(schema="v2j_a2_linux_diagnostic_v1",action=a.action,tool_sha256=self_hashes(),
        bound_runtime_sha256=RUNTIME,guard=audit,environment=selected,result=result,
        synthetic_proof_sha256=proof_sha,prior_r5=dict(summary_sha256=b.NEGATIVE,
        expected=b.EXPECTED,actual=b.R5,outcome="ADMISSION_BLOCKED",unchanged=True),
        policy=b.POLICY)
    print(json.dumps(report,sort_keys=True,allow_nan=False),flush=True)


def parent_check(g,pid,info):
    s=g.read_proc(pid)
    b.need(resource.prlimit(pid,resource.RLIMIT_AS)==(LIMIT,LIMIT)
       and int(s["PPid"])==os.getpid() and int(s["Tgid"])==pid and int(s["Threads"])==1
       and int(s["NoNewPrivs"])==1 and int(s["Seccomp"])==2 and int(s["TracerPid"])==0
       and int(s["CapEff"],16)==int(s["CapPrm"],16)==0
       and int(s["Seccomp_filters"])==info["filter_count_after"]==info["filter_count_before"]+1
       and 0<g.count_bytes(s,"VmPeak")<=LIMIT and Path(f"/proc/{pid}/exe").samefile("/proc/self/exe")
       and info["worker_pid"]==pid and info["controller_pid"]==os.getpid()
       and info["seccomp_bpf_sha256"]==BPF and info["environment"]==g.ENV
       and info["clone_flags_exact"]==g.THREAD_FLAGS
       and info["affinity"]==sorted(os.sched_getaffinity(pid))==sorted(os.sched_getaffinity(0))[:4]
       and len(info["affinity"])==4 and all(info[k]==LIMIT for k in LIMIT_KEYS)
       and all(info[k] is True for k in ("seccomp_filter","threads_only","preimport_guard",
                                          "kill_on_parent_exit","tsync")),
       "controller cannot confirm confinement")


def parent(a,g):
    b.need(not a.out.exists() and not a.out.is_symlink(),"output already exists")
    psha=proof(a)
    argv=[sys.executable,"-I","-B","-S","-u","-X","pycache_prefix=/dev/null",
          str(HERE/"linux_trace.py"),*sys.argv[1:]]
    r,w=os.pipe2(os.O_CLOEXEC)
    rx,wx=os.pipe2(os.O_CLOEXEC)
    env={**g.BASE_ENV}
    if a.action=="trace":
        env["STAGE14_PUBLIC_CACHE_DIR"]=str(a.cache)
    argv.extend(["--handshake",str(os.getpid()),str(w),str(rx)])
    start=time.monotonic()
    saved=self_hashes()
    p=subprocess.Popen(argv,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,
                     stderr=None,pass_fds=(w,rx),close_fds=True,env=env,cwd=HERE)
    os.close(w)
    os.close(rx)
    try:
        b.need(select.select([r],[],[],15)[0],"worker startup timeout")
        d=json.loads(os.read(r,4096))
        parent_check(g,p.pid,d)
        b.need(os.write(wx,b"1")==1,"handshake error")
        out,_=p.communicate(timeout=max(0.1,TIMEOUT-(time.monotonic()-start)))
    finally:
        os.close(r)
        os.close(wx)
        if p.poll() is None:
            p.kill()
            p.wait()
    wall=time.monotonic()-start
    b.need(p.returncode==0 and 0<wall<=TIMEOUT,"worker did not finish successfully")
    data=json.loads(out)
    b.need(data["action"]==a.action and data["synthetic_proof_sha256"]==psha==proof(a)
           and data["tool_sha256"]==saved==self_hashes()
           and data["guard"]["seccomp_bpf_sha256"]==BPF
           and data["policy"]==b.POLICY and "torch" not in sys.modules,"unexpected worker output")
    data["guard"]["parent_verified"]=True
    data.update(exit_code=p.returncode,worker_wall_s=round(wall,6),wall_cap_s=TIMEOUT,
                parent_children_max_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024)
    raw=(json.dumps(data,indent=2,sort_keys=True,allow_nan=False)+"\n").encode()
    with a.out.open("xb") as f:
        f.write(raw)
    print(json.dumps(dict(action=a.action,exit_code=p.returncode,
         sha256=hashlib.sha256(raw).hexdigest(),native=data["guard"]["native_peak"],
         original_U=data["result"].get("original_au_bases_sha256"))))


if __name__=="__main__":
    args=parse()
    g=bind(args.runtime)
    if args.handshake is not None:
        worker(args,g)
    else:
        parent(args,g)

