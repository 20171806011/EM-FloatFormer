"""Non-computing, time-bounded parent. Exactly one gated interpreter, never a shell."""
from __future__ import annotations
from contextlib import contextmanager
import fcntl
import math
import os
from pathlib import Path
import resource
import select
import signal
import subprocess
import sys
import time
from types import SimpleNamespace
import linux_guard as g
from linux_distribution import (regular,external,installed,code_hashes,CAPS,BACKEND,SCHEMA,
                                WHEEL_SHA)
from v2j_contract import (HERE,PIN,PREREG,JOB_ID,TORCH,WEIGHTS,POLICY,MANIFEST,LIMIT,
                          HEX,must,parse,digest,canonical,weights,protocol,fingerprint,bound_sources)
from v2j_a import write_exclusive,safe_history

RESERVE="reservation.json"
LOG="worker.log"
PENDING="phase2_v2j_linux.partial.json"
TEMP="phase2_v2j_linux.partial.tmp"
OUTPUT="phase2_v2j_linux_a_cpu_audit.json"
AUDIT="execution_audit.json"
SMOKE="synthetic_smoke.json"
ADMIT="admission_only.json"
PROOF="guard_test.json"
RUN_ID=JOB_ID+"-linux"
START_FILES={RESERVE,LOG,PENDING}


def state_dir():
    folder=Path("/tmp")/("v2j-linux-"+str(os.getuid())+"-"+JOB_ID)
    folder.mkdir(mode=0o700,exist_ok=True)
    external(folder)
    must(folder.is_dir() and folder.stat().st_uid==os.getuid()
         and folder.stat().st_mode&0o077==0,"insecure local run state")
    return folder


@contextmanager
def mutex():
    path=state_dir()/"worker.lock"
    fd=os.open(path,os.O_RDWR|os.O_NOFOLLOW|os.O_CREAT|os.O_CLOEXEC,0o600)
    try:
        s=os.fstat(fd)
        must(s.st_nlink==1 and s.st_uid==os.getuid() and s.st_mode&0o077==0 and
             os.path.samestat(s,regular(path).stat()),"unsafe singleton lock")
        fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        yield
    finally:
        os.close(fd)


def barrier(out,names):
    must(external(out).is_dir() and out.stat().st_uid==os.getuid() and
         out.stat().st_mode&0o077==0,"run directory not private")
    entries=list(out.iterdir())
    must({p.name for p in entries}==set(names),"stale, partial, or unexpected output")
    for p in entries:
        regular(p)


def single_use(args):
    return (state_dir()/"historical.consumed",args.permit.with_name(args.permit.name+".consumed"))


def consumed_payload(args,stamp,pid):
    return dict(run_id=RUN_ID,permit_sha256=args.permit_sha256,
                input_fingerprint=stamp,worker_pid=pid)


def permit(args,stamp):
    q=regular(external(args.permit))
    must(q.stat().st_uid==os.getuid() and q.stat().st_mode&0o077==0 and
         type(args.permit_sha256) is str and HEX.fullmatch(args.permit_sha256)
         and digest(q)==args.permit_sha256,"changed or exposed root permit")
    d=parse(q.read_bytes())
    wall=d["wall_limit_s"]
    must(type(wall) is int and 0<wall<2**31,"positive frozen integer wall deadline required")
    expected=dict(issued_by="root",authorized=True,scope="historical_cpu_A_linux_only",
                  run_id=RUN_ID,runner="linux_run",workers=1,backend=BACKEND,
                  input_fingerprint=stamp,output_directory=str(args.out),wall_limit_s=wall,
                  wheel_sha256=WHEEL_SHA,caps=CAPS)
    must(canonical(d)==canonical(expected),"unbound Linux root permit")
    return wall


def initial_slot(args,lock,pid=None):
    barrier(args.out,START_FILES)
    for name in (RESERVE,PENDING):
        must(canonical(parse(regular(args.out/name).read_bytes()))==canonical(lock),
             "unexpected reservation or partial state")
    must(lock["status"]=="INCOMPLETE" and lock["input_fingerprint"]==fingerprint(lock["input_manifest"]),
         "invalid starting state")
    if args.action in ("run","admit"):
        safe_history(args.history)
    if args.action=="run":
        stamp=lock["input_fingerprint"]
        must(permit(args,stamp)==lock["wall_limit_s"],"deadline changed")
        for marker in single_use(args):
            if pid is None:
                must(not marker.exists() and not marker.is_symlink(),"already consumed")
            else:
                must(canonical(parse(regular(marker).read_bytes()))==
                     canonical(consumed_payload(args,stamp,pid)),"missing or stale consumed marker")


def update(out,body):
    barrier(out,START_FILES)
    write_exclusive(out/TEMP,body)
    os.replace(out/TEMP,out/PENDING)


def read_message(fd):
    raw=os.read(fd,4097)
    must(0<len(raw)<=4096 and raw.endswith(b"\n"),"gate message missing or truncated")
    return parse(raw)


def send_message(fd,msg):
    payload=canonical(msg)+b"\n"
    must(len(payload)<=min(4096,os.fpathconf(fd,"PC_PIPE_BUF"))
         and os.write(fd,payload)==len(payload),"gate write failed")


def deadline(stop):
    left=stop-time.monotonic()
    if left<=0:
        raise TimeoutError("single worker wall deadline exceeded")
    return left


def wait_fd(fd,stop):
    poll=select.poll()
    poll.register(fd,select.POLLIN|select.POLLHUP|select.POLLERR)
    while not poll.poll(max(1,min(500,math.floor(1000*deadline(stop))))):
        pass
    deadline(stop)


def check_child(pid,proof,report):
    s=g.read_proc(pid)
    soft,hard=resource.prlimit(pid,resource.RLIMIT_AS)
    must((soft,hard)==(LIMIT,LIMIT) and int(s["PPid"])==os.getpid()
         and int(s["Tgid"])==pid and int(s["Threads"])==1 and int(s["NoNewPrivs"])==1
         and int(s["Seccomp"])==2 and int(s["Seccomp_filters"])==proof["filter_count_after"]
         and int(s["TracerPid"])==0 and int(s["CapEff"],16)==int(s["CapPrm"],16)==0
         and 0<g.count_bytes(s,"VmPeak")<=LIMIT and Path(f"/proc/{pid}/exe").samefile("/proc/self/exe"),
         "parent could not independently inspect the confined worker")
    must(proof["worker_pid"]==pid and proof["controller_pid"]==os.getpid()
         and proof["filter_count_after"]==proof["filter_count_before"]+1
         and all(proof[k] is True for k in ("seccomp_filter","threads_only","preimport_guard",
                                             "kill_on_parent_exit","tsync"))
         and proof["clone_flags_exact"]==g.THREAD_FLAGS and proof["environment"]==g.ENV
         and proof["affinity"]==sorted(os.sched_getaffinity(pid))==report["cpus"]
         and len(proof["affinity"])==4 and proof["rlimit_as_soft_bytes"]==
         proof["rlimit_as_hard_bytes"]==LIMIT,"worker identity or resource conflict")


def launch(args,lock,tmp):
    """One process plus its own threads. Wait4 CPU/max-RSS is independent of child /proc."""
    deadline_s=lock["wall_limit_s"]
    must(type(deadline_s) is int and 0<deadline_s<2**31,"invalid wall limit")
    env={**g.BASE_ENV,"TMPDIR":str(tmp),"HOME":str(tmp)}
    if args.action in ("run","admit"):
        env["STAGE14_PUBLIC_CACHE_DIR"]=str(args.cache)
    ready_r,ready_w=os.pipe2(os.O_CLOEXEC)
    go_r,go_w=os.pipe2(os.O_CLOEXEC)
    fds={ready_r,ready_w,go_r,go_w}
    process=None
    pidfd=None
    ptime=time.monotonic()
    stop=ptime+deadline_s
    def close(fd):
        os.close(fd)
        fds.remove(fd)
    try:
        command=[sys.executable,"-I","-B","-S","-u","-X","pycache_prefix=/dev/null",
                 str(HERE/"linux_run.py"),"_child",str(os.getpid()),str(ready_w),str(go_r)]
        with (args.out/LOG).open("xb") as log:
            process=subprocess.Popen(command,env=env,cwd=HERE,stdin=subprocess.DEVNULL,
                    stdout=log,stderr=log,close_fds=True,pass_fds=(ready_w,go_r))
        close(ready_w)
        close(go_r)
        pidfd=os.pidfd_open(process.pid,0)
        wait_fd(ready_r,stop)
        proof=read_message(ready_r)
        close(ready_r)
        runtime=lock["input_manifest"]["runtime"]
        check_child(process.pid,proof,runtime)
        initial_slot(args,lock)
        deadline(stop)
        if args.action in ("run","admit"):
            ref=lock["input_manifest"]["smoke_guard"]
            must(proof["seccomp_bpf_sha256"]==ref["seccomp_bpf_sha256"] and
                 proof["seccomp_api"]==ref["seccomp_api"],"filter differs from synthetic admission")
        if args.action=="run":
            for marker in single_use(args):
                write_exclusive(marker,consumed_payload(args,lock["input_fingerprint"],process.pid))
            initial_slot(args,lock,process.pid)
        message=dict(action=args.action,reservation_sha256=digest(args.out/RESERVE),
                     paths={k:str(v) for k,v in vars(args).items() if isinstance(v,Path)},
                     permit_sha256=getattr(args,"permit_sha256",None))
        deadline(stop)
        send_message(go_w,message)
        close(go_w)
        wait_fd(pidfd,stop)
        pid,status,usage=os.wait4(process.pid,0)
        process.returncode=os.waitstatus_to_exitcode(status)
        wall=time.monotonic()-ptime
        must(pid==process.pid and 0<wall<=deadline_s,"late exit or worker PID changed")
        audit=dict(**proof,backend=BACKEND,exit_code=process.returncode,
                   wall_time_s=wall,wall_limit_s=deadline_s,
                   cpu_time_s=usage.ru_utime+usage.ru_stime,max_rss_bytes=usage.ru_maxrss*1024,
                   input_fingerprint=lock["input_fingerprint"],
                   reservation_sha256=message["reservation_sha256"],
                   permit_sha256=message["permit_sha256"],parent_checked=True)
        if process.returncode!=0:
            partial=regular(args.out/PENDING)
            audit["partial_sha256"]=digest(partial)
            audit["last_observed_resources"]=parse(partial.read_bytes()).get("native_resources")
            write_exclusive(args.out/"worker_failure.json",audit)
            raise RuntimeError("worker failed, preserving incomplete state and log")
        return audit
    finally:
        if process is not None and process.returncode is None:
            # No unsafe PID reuse: this is an unreaped direct child.
            try:
                if pidfd is not None:
                    signal.pidfd_send_signal(pidfd,signal.SIGKILL)
                else:
                    os.kill(process.pid,signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait(timeout=5)
        for fd in fds:
            os.close(fd)
        if pidfd is not None:
            os.close(pidfd)


def child(proof,ready,go):
    send_message(ready,proof)
    os.close(ready)
    msg=read_message(go)
    os.close(go)
    args=SimpleNamespace(action=msg["action"],permit_sha256=msg["permit_sha256"],
                         **{k:Path(v) for k,v in msg["paths"].items()})
    must(args.action in ("run","admit","smoke","guard"),"unknown child role")
    started=time.monotonic()
    must(digest(regular(args.out/RESERVE))==msg["reservation_sha256"],"reservation changed")
    lock=parse((args.out/RESERVE).read_bytes())
    initial_slot(args,lock,os.getpid())
    runtime=lock["input_manifest"]["runtime"]
    must(lock["action"]==args.action and code_hashes()==runtime["code_sha256"],
         "child request or executable changed")
    if args.action=="guard":
        data={**lock,"checks":g.demonstrates_denials()}
    else:
        must(canonical(installed(args.wheel,args.packages))==canonical(runtime),
             "wheel or dependencies changed before worker")
        sys.path.append(str(args.packages))
        bound_sources()
        initial_slot(args,lock,os.getpid())
        if args.action=="smoke":
            from linux_smoke import synthetic
            data={**lock,"synthetic":synthetic()}
            print("Synthetic steps completed; resource snapshot:",g.current_guards(),flush=True)
        else:
            from linux_run import historical
            data=historical(args,lock,started)
    data.update(status="WORKER_COMPLETE",wall_time_s=time.monotonic()-started,
                native_resources=g.current_guards(),guard_fingerprint=fingerprint(proof))
    update(args.out,data)
    return 0
