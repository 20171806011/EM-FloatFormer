#!/usr/bin/env python3
"""V2-J A independent Windows entry. preflight and verify never import torch."""
from __future__ import annotations

import argparse
import ctypes
import gc
import importlib.util
import importlib.metadata
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import uuid

from v2j_contract import (
    HERE,SRC,PIN,PREREG,PROTO_BLOB,MANIFEST,BASE,JOB_ID,ENV,TORCH,WEIGHTS,HEX,LIMIT,
    MAPPING, POLICY, SCREEN, CONFIRM, bound_sources, safe_history, archives, weights, program_hashes, parse,
    must, canonical, git_blob, digest, fingerprint, protocol, require_worker_env,
)
from v2j_validate import validate

OUTPUT = "phase2_v2j_a_cpu_audit.json"
PENDING = "phase2_v2j_a_cpu_audit.partial.json"
RESERVE = "reservation.json"
TEMP = "phase2_v2j_a_cpu_audit.partial.tmp"


def scratch():
    # Inspect, never create, during read-only preflight.
    return Path(next((os.environ[k] for k in ("TMPDIR","TEMP","TMP") if os.environ.get(k)),
                     "/tmp" if os.name!="nt" else str(Path.home()/"AppData"/"Local"/"Temp"))).resolve()


def emit(d):
    print(json.dumps(d,allow_nan=False,ensure_ascii=True,indent=2),flush=True)


def write_exclusive(p,d):
    with p.open("x",encoding="utf8",newline="\n") as fd:
        json.dump(d,fd,allow_nan=False,separators=(",",":"))
        fd.write("\n")
        fd.flush()
        os.fsync(fd.fileno())


def update_partial(out,d):
    must(not (out/OUTPUT).exists(),"refusing replacement")
    write_exclusive(out/TEMP,d)
    os.replace(out/TEMP,out/PENDING)


def local_git(repo,*args,allow=(0,)):
    """Local and read-only: no lazy fetch, object replacement, external diff or FSMonitor."""
    env = {**os.environ,"GIT_NO_LAZY_FETCH":"1","GIT_TERMINAL_PROMPT":"0",
           "GIT_NO_REPLACE_OBJECTS":"1","GIT_OPTIONAL_LOCKS":"0"}
    for k in ("GIT_DIR","GIT_WORK_TREE","GIT_INDEX_FILE","GIT_COMMON_DIR","GIT_OBJECT_DIRECTORY",
              "GIT_ALTERNATE_OBJECT_DIRECTORIES","GIT_CONFIG_PARAMETERS","GIT_CONFIG_COUNT"):
        must(not env.get(k),"Git environment overrides forbidden")
    cmd = ["git","-C",str(repo),"--no-optional-locks","--no-lazy-fetch","--no-replace-objects",
           "--literal-pathspecs","-c","protocol.allow=never","-c","core.fsmonitor=false",
           "-c","core.untrackedCache=false","-c","core.hooksPath="+os.devnull,*args]
    p = subprocess.run(cmd,env=env,capture_output=True,timeout=90)
    must(p.returncode in allow,"unavailable local Git object or checkout")
    return p


def clean_tree(repo,head,files):
    """Pin HEAD, index stages and actual allowlisted bytes independently.

    In particular, an MM change can cancel between HEAD and worktree even
    though both diffs are dirty. The index must never hide any required path.
    """
    def git(*args,allow=(0,)):
        return local_git(repo,*args,allow=allow)
    must(git("rev-parse","HEAD").stdout.decode().strip()==head,"changed Git HEAD")
    switches = ("--quiet","--no-ext-diff","--no-textconv")
    if git("diff-index","--cached",*switches,head,"--",allow=(0,1)).returncode:
        return False
    if git("diff-files",*switches,"--",allow=(0,1)).returncode:
        return False
    index = {}
    raw = git("ls-files","--stage","-v","-z","--",*files).stdout
    for record in raw.split(b"\0"):
        if not record:
            continue
        desc,name = record.decode("utf8").split("\t",1)
        flag,mode,blob,stage = desc.split()
        if (flag!="H" or mode not in ("100644","100755") or stage!="0" or name in index):
            return False
        index[name]=blob
    if index!=files:
        return False
    for name,oid in files.items():
        p=repo/name
        if not p.is_file() or p.is_symlink() or p.resolve(strict=True)!=p.absolute():
            return False
        content=p.read_bytes()
        lf=content.replace(b"\r\n",b"\n")
        if git_blob(lf)!=oid or (content!=lf and content!=lf.replace(b"\n",b"\r\n")):
            return False
    return True


def repo_state(repo,manifest):
    repo=repo.resolve(strict=True)
    def git(*args):
        return local_git(repo,*args)
    head = git("rev-parse","HEAD").stdout.decode().strip()
    must(head in (PIN,PREREG),"unapproved execution HEAD")
    file_map = {path:d["git_blob"] for path,d in manifest["sources"].items()}
    file_map.update({BASE+"/results_phase2_v2/"+k:v["git_blob"] for k,v in manifest["history"].items()})
    if head==PREREG:
        file_map[BASE+"/v2j_archive_replay/A_protocol.md"] = PROTO_BLOB
    actual = {}
    for rec in git("ls-tree","-r","-z",head,"--",*file_map).stdout.split(b"\0"):
        if rec:
            desc,path = rec.decode().split("\t",1)
            mode,kind,oid = desc.split()
            must(kind=="blob" and mode in ("100644","100755") and path not in actual,"wrong source type")
            actual[path] = oid
    must(actual==file_map,"checkout content not pinned")
    return dict(head=head,tree_pins=len(file_map),clean_tracked_tree=clean_tree(repo,head,file_map))


def process_image(hp=None):
    """Query the actual loaded .exe, not the argv alias. Fail closed on error."""
    from ctypes import wintypes as w
    k=ctypes.WinDLL("kernel32",use_last_error=True)
    current=k.GetCurrentProcess
    current.argtypes=[]
    current.restype=w.HANDLE
    query=k.QueryFullProcessImageNameW
    query.argtypes=[w.HANDLE,w.DWORD,w.LPWSTR,ctypes.POINTER(w.DWORD)]
    query.restype=w.BOOL
    buf=ctypes.create_unicode_buffer(32768)
    size=w.DWORD(len(buf))
    if not query(current() if hp is None else hp,0,buf,ctypes.byref(size)):
        raise ctypes.WinError(ctypes.get_last_error())
    must(0<size.value<len(buf) and len(buf.value)==size.value,"unverifiable executable image")
    return Path(buf.value)


def standalone_interpreter(ctx,loaded_image,environment):
    """Check direct CPython identity before reserving or consuming anything."""
    must(ctx.implementation.name=="cpython" and not getattr(ctx,"frozen",False),
         "standalone CPython required")
    must(not any(environment.get(k) for k in ("VIRTUAL_ENV","__PYVENV_LAUNCHER__","PYTHONHOME")),
         "activated or redirected environment")
    def same(a,b):
        return (bool(a) and bool(b) and Path(a).is_absolute() and Path(b).is_absolute()
                and Path(a).resolve(strict=True)==Path(b).resolve(strict=True)
                and Path(a).samefile(b))
    must(same(ctx.prefix,ctx.base_prefix) and same(ctx.exec_prefix,ctx.base_exec_prefix),
         "virtual environment or redirector prefix")
    exe=Path(ctx.executable)
    must(exe.is_file() and exe.name.lower()=="python.exe" and not exe.is_symlink()
         and same(exe.parent,ctx.base_prefix) and same(exe,getattr(ctx,"_base_executable",None))
         and same(exe,loaded_image),"direct executable image mismatch")
    must(not any((p/"pyvenv.cfg").exists() for p in (exe.parent,exe.parent.parent)),
         "virtual interpreter configuration")
    return digest(exe)


def runtime_image(hp=None):
    must(os.name=="nt","standalone Windows CPython required")
    return standalone_interpreter(sys,process_image(hp),os.environ)


def require_same_image(expected,hp=None):
    must(isinstance(expected,str) and HEX.fullmatch(expected) and runtime_image(hp)==expected,
         "unverified or changed interpreter image")


def build_report(args, archive, manifest, verify):
    blockers = []
    def block(field):
        blockers.append(field)

    platform = dict(windows=os.name=="nt",assertions=__debug__,bytecode_disabled=sys.dont_write_bytecode,
                    file_digest=hasattr(__import__("hashlib"),"file_digest"),python=sys.version.split()[0],
                    win32job=importlib.util.find_spec("win32job") is not None,
                    win32process=importlib.util.find_spec("win32process") is not None,
                    win32event=importlib.util.find_spec("win32event") is not None,
                    bits=ctypes.sizeof(ctypes.c_void_p)*8)
    platform["standalone_image_sha256"]=None
    if not platform["windows"]:
        block("WINDOWS_JOB_COMMIT_CAP_UNAVAILABLE")
    else:
        try:
            platform["standalone_image_sha256"]=runtime_image()
        except (AttributeError,ValueError,OSError,RuntimeError,TypeError):
            block("DIRECT_STANDALONE_CPYTHON_REQUIRED")
    if not (platform["win32job"] and platform["win32process"] and platform["win32event"]):
        block("PYWIN32_REQUIRED")
    if platform["bits"]!=64 or not platform["file_digest"]:
        block("PYTHON_RUNTIME_UNSUPPORTED")
    try:
        platform["torch"] = verify._cpu_build()
    except (AssertionError,AttributeError,OSError,KeyError,TypeError,ValueError):
        platform["torch"] = None
    if platform["torch"]!=TORCH:
        block("EXACT_TORCH_CPU_BUILD_REQUIRED")
    try:
        platform["numpy"] = importlib.metadata.version("numpy")
    except importlib.metadata.PackageNotFoundError:
        platform["numpy"] = None
        block("NUMPY_REQUIRED")
    try:
        repo = repo_state(args.repo,manifest)
        if not repo["clean_tracked_tree"]:
            block("CLEAN_CHECKOUT_REQUIRED")
    except (ValueError,OSError,subprocess.SubprocessError):
        repo = dict(head=None,clean_tracked_tree=False)
        block("GIT_PIN_OR_CHECKOUT_UNAVAILABLE")
    if args.cache.is_relative_to(args.repo) or args.cache.is_relative_to(HERE):
        block("CACHE_MUST_BE_EXTERNAL")
    current = weights(args.cache)
    for k,h in WEIGHTS.items():
        if current[k]!=h:
            block(("CHECKPOINT_MISSING:" if current[k]=="MISSING" else "CHECKPOINT_MISMATCH:")+k)
    if not scratch().is_dir() or shutil.disk_usage(scratch()).free<MAPPING+256*1024**2:
        block("INSUFFICIENT_MAPPING_SCRATCH")
    if not all(v==manifest["history"][k]["sha256_lf"]
               for k,v in archive["provenance"]["raw_history_sha256"].items()):
        block("USE_EXACT_HISTORY_GIT_BLOBS")
    bound = dict(run_id=JOB_ID,baseline_head=PIN,protocol_head=PREREG,manifest=MANIFEST,
                 repo=repo,environment=platform,checkpoint_sha256=current,code_sha256=program_hashes(),
                 provenance=archive["provenance"],protocol_sha256=fingerprint(protocol()),
                 caps=dict(process_and_job_commit_limit_bytes=LIMIT,threads=4,active_process_limit=1,
                           maximum_new_fits=35,total_updates=44800,max_ambient_mapping_bytes=MAPPING))
    return dict(status="BLOCKED" if blockers else "PREREQUISITES_PASS_NOT_AUTHORIZED",
                blockers=blockers,torch_imported="torch" in sys.modules,trained=False,
                permit_required=True,input_fingerprint=fingerprint(bound),bound=bound,
                **POLICY)


def load_history(args):
    must(git_blob((HERE/"A_protocol.md").read_bytes())==PROTO_BLOB,"preregistration changed")
    manifest, verify = bound_sources()
    safe_history(args.history)
    archive = archives(args.history,verify,manifest)
    return archive,manifest,verify


def check_permit(args,fingerprint_value):
    must(args.permit.is_file() and not args.permit.is_symlink() and HEX.fullmatch(args.permit_sha256)
         and digest(args.permit)==args.permit_sha256, "missing or changed root permit")
    permit = parse(args.permit.read_bytes())
    duration = permit.get("wall_limit_s")
    must(type(duration) is int and duration>0,"explicit positive wall deadline in seconds required")
    expected = dict(run_id=JOB_ID,issued_by="root",authorized=True,scope="historical_cpu_A_only",
                    runner="v2j_a",workers=1,threads=4,new_fits=35,total_updates=44800,
                    process_and_job_commit_limit_bytes=LIMIT,wall_limit_s=duration,
                    input_fingerprint=fingerprint_value,output_directory=str(args.out))
    must(canonical(permit)==canonical(expected),"unbound permit or unexpected scope")
    for p in (args.repo,args.history,HERE,args.cache):
        must(not args.out.is_relative_to(p) and not args.permit.is_relative_to(p),
             "private output and permit must remain outside all inputs")
    return duration


def check_job(j,job,hp,verify):
    verify.rt._check_job(j,job,hp)
    info = j.QueryInformationJobObject(job,j.JobObjectExtendedLimitInformation)
    b = info["BasicLimitInformation"]
    must(all(type(x) is int for x in (b["LimitFlags"],b["ActiveProcessLimit"],
         info["ProcessMemoryLimit"],info["JobMemoryLimit"]))
         and info["ProcessMemoryLimit"]==info["JobMemoryLimit"]==LIMIT
         and (b["LimitFlags"]&j.JOB_OBJECT_LIMIT_ACTIVE_PROCESS)!=0 and b["ActiveProcessLimit"]==1,
         "worker cap missing")


def execution_files(out,extra=()):
    must(out.is_dir() and out.resolve(strict=True)==out.absolute() and not out.is_symlink(),
         "unsafe worker output")
    entries=list(out.iterdir())
    must({p.name for p in entries}=={PENDING,RESERVE,"worker.log",*extra}
         and all(p.is_file() and not p.is_symlink() and p.resolve(strict=True)==p.absolute()
                 and p.stat().st_nlink==1 for p in entries),"unexpected output inventory")


def marker_payload(args,stamp):
    return {"run":JOB_ID,"permit_sha256":args.permit_sha256,
            "input_fingerprint":stamp,"reservation_sha256":digest(args.out/RESERVE)}


def initial_slot(args,stamp,consumed):
    safe_history(args.history)
    execution_files(args.out)
    lock=parse((args.out/RESERVE).read_bytes())
    must(lock["status"]=="INCOMPLETE" and canonical(lock)==canonical(parse((args.out/PENDING).read_bytes()))
         and lock["permit_sha256"]==args.permit_sha256
         and lock["input_fingerprint"]==fingerprint(lock["input_manifest"])==stamp,
         "stale worker reservation")
    marker=args.permit.with_name(args.permit.name+".consumed")
    if consumed:
        must(marker.is_file() and not marker.is_symlink() and marker.stat().st_nlink==1
             and canonical(parse(marker.read_bytes()))==canonical(marker_payload(args,stamp)),
             "missing or incorrect consumption marker")
    else:
        must(not marker.exists() and not marker.is_symlink(),"already consumed")
    return lock


def watchdog(args,duration,verify,stamp,image_hash):
    """Single suspended process in a new kernel Job. KILL_ON_CLOSE plus hard wall deadline."""
    import _winapi as win
    import win32process as proc
    import win32job as j
    import msvcrt
    name = "V2J_"+uuid.uuid4().hex
    job = j.CreateJobObject(None,name)
    hp=ht=None
    try:
        cls = j.JobObjectExtendedLimitInformation
        info = j.QueryInformationJobObject(job,cls)
        basic = info["BasicLimitInformation"]
        basic["LimitFlags"] |= verify.rt._flags(j) | j.JOB_OBJECT_LIMIT_ACTIVE_PROCESS
        basic["ActiveProcessLimit"] = 1
        info["ProcessMemoryLimit"] = info["JobMemoryLimit"] = LIMIT
        j.SetInformationJobObject(job,cls,info)
        env = {**os.environ,**ENV,"V2J_JOB":name,"V2J_RUN":JOB_ID,"V2J_STAMP":stamp,
               "STAGE14_PUBLIC_CACHE_DIR":str(args.cache),"GIT_OPTIONAL_LOCKS":"0",
               "PYTHONPATH":"","PYTHONOPTIMIZE":"","CUDA_VISIBLE_DEVICES":""}
        argv = [sys.executable,"-B","-u",str(HERE/"v2j_a.py"),"_worker",
                "--repo",str(args.repo),"--history",str(args.history),"--cache",str(args.cache),
                "--permit",str(args.permit),"--permit-sha256",args.permit_sha256,"--out",str(args.out)]
        si = subprocess.STARTUPINFO()
        si.dwFlags |= subprocess.STARTF_USESTDHANDLES
        with open(os.devnull,"rb") as null, (args.out/"worker.log").open("xb") as log:
            handles = [msvcrt.get_osfhandle(x.fileno()) for x in (null,log)]
            si.hStdInput,si.hStdOutput,si.hStdError = handles[0],handles[1],handles[1]
            si.lpAttributeList = {"handle_list":handles}
            saved = {h:os.get_handle_inheritable(h) for h in handles}
            try:
                for h in handles:
                    os.set_handle_inheritable(h,True)
                t0 = time.monotonic()
                hp,ht,pid,_ = win.CreateProcess(sys.executable,subprocess.list2cmdline(argv),None,None,
                                                True,proc.CREATE_SUSPENDED,env,str(HERE),si)
            finally:
                for h,v in saved.items():
                    os.set_handle_inheritable(h,v)
        j.AssignProcessToJobObject(job,hp)
        check_job(j,job,hp,verify)
        must(time.monotonic()-t0<duration,"startup consumed wall limit before resume")
        require_same_image(image_hash,hp)
        must(time.monotonic()-t0<duration,"image check consumed wall limit before resume")
        # No restart or forwarding process. Reserve once, only for an identified suspended child.
        initial_slot(args,stamp,False)
        must(time.monotonic()-t0<duration,"late reservation before consumption")
        write_exclusive(args.permit.parent/(args.permit.name+".consumed"),marker_payload(args,stamp))
        initial_slot(args,stamp,True)
        must(time.monotonic()-t0<duration,"wall limit reached before resume")
        must(proc.ResumeThread(ht)==1,"suspension failure")
        while True:
            remaining = duration - (time.monotonic()-t0)
            if remaining<=0:
                raise TimeoutError("root wall limit reached")
            rc = win.WaitForSingleObject(hp,max(1,min(500,math.floor(1000*remaining))))
            if rc==win.WAIT_TIMEOUT:
                continue
            must(rc==0,"unexpected process wait result")
            break
        must(time.monotonic()-t0<=duration,"worker exceeded wall limit")
        code = win.GetExitCodeProcess(hp)
        times = [ctypes.c_uint64() for _ in range(4)]
        timer = ctypes.WinDLL("kernel32",use_last_error=True).GetProcessTimes
        if not timer(ctypes.c_void_p(hp),*(ctypes.byref(t) for t in times)):
            raise ctypes.WinError(ctypes.get_last_error())
        mem = proc.GetProcessMemoryInfo(hp)
        q = j.QueryInformationJobObject(job,cls)
        audit = dict(exit_code=code,worker_pid=pid,
                    wall_time_s=(times[1].value-times[0].value)/1e7,
                    cpu_time_s=(times[2].value+times[3].value)/1e7,
                    PeakPagefileUsage=mem["PeakPagefileUsage"],PeakWorkingSetSize=mem["PeakWorkingSetSize"],
                    PeakJobMemoryUsed=q["PeakJobMemoryUsed"],process_and_job_commit_limit_bytes=LIMIT,
                    attached_suspended=True,environment=ENV,wall_limit_s=duration,active_process_limit=1,
                    input_fingerprint=stamp,permit_sha256=args.permit_sha256,
                    reservation_sha256=digest(args.out/RESERVE),standalone_image_sha256=image_hash)
        execution_files(args.out)
        if code==0:
            raw=(args.out/PENDING).read_bytes()
            complete=parse(raw)
            must(complete["status"]=="WORKER_COMPLETE","incomplete writer state")
            audit.update(worker_body_sha256=fingerprint(complete),
                         worker_bytes_sha256=__import__("hashlib").sha256(raw).hexdigest())
        write_exclusive(args.out/"execution_audit.json",audit)
        must(code==0,"worker failed; retained partial and log")
        return audit
    except BaseException:
        if hp is not None and win.GetExitCodeProcess(hp)==259:
            win.TerminateProcess(hp,1)
            win.WaitForSingleObject(hp,5000)
        raise
    finally:
        for h in (ht,hp):
            if h is not None:
                win.CloseHandle(h)
        job.Close()  # KILL_ON_JOB_CLOSE covers the child if the controller exits.


def worker(args):
    require_worker_env()
    import win32job as j
    m,v = bound_sources()
    job = j.OpenJobObject(4,False,os.environ["V2J_JOB"])
    try:
        check_job(j,job,-1,v)
    finally:
        job.Close()
    started = time.perf_counter()
    stamp = os.environ["V2J_STAMP"]
    check_permit(args,stamp)
    lock = initial_slot(args,stamp,True)
    require_same_image(lock["input_manifest"]["environment"]["standalone_image_sha256"])
    must(lock["input_fingerprint"]==fingerprint(lock["input_manifest"])==stamp
         and lock["permit_sha256"]==args.permit_sha256,
         "stale worker request")
    must(lock["code_sha256"]==program_hashes() and lock["head"] in (PIN,PREREG)
         and lock["checkpoint_sha256"]==weights(args.cache)==WEIGHTS,"worker input drift")
    must(os.environ["STAGE14_PUBLIC_CACHE_DIR"]==str(args.cache) and v._cpu_build()==TORCH,
         "CPU build or cache drift")
    must(canonical(initial_slot(args,stamp,True))==canonical(lock),"worker slot changed")
    archive = archives(args.history,v,m)
    must(archive["provenance"]==lock["provenance"] and
         canonical(initial_slot(args,stamp,True))==canonical(lock),"archive or reservation drift")
    gc.collect()
    import torch
    must(str(torch.__version__)==TORCH and torch.version.cuda is None and torch.version.hip is None,
         "strict CPU-only torch required")
    torch.set_num_threads(4)
    torch.set_num_interop_threads(1)
    must(torch.get_num_threads()==4 and torch.get_num_interop_threads()==1,"thread mismatch")
    from v2j_compute import compute
    from research.stage14_open_signal.phase2_v2_116tok_cpu_ablation import peak_private
    data = dict(**lock,device="cpu",threads=4,torch_version=TORCH,protocol=protocol(),
                source_sha256=v.rt.sources("screen"),
                reference_sha256=archive["provenance"]["raw_history_sha256"],endpoints={})

    def save(progress=None):
        if progress is None:
            data.pop("progress",None)
        else:
            data["progress"]=progress
            print(json.dumps(progress),flush=True)
        safe_history(args.history)
        execution_files(args.out)
        data.update(wall_time_s=time.perf_counter()-started,peak_private_memory_bytes=peak_private())
        must(0<data["peak_private_memory_bytes"]<=LIMIT,"worker memory receipt invalid")
        update_partial(args.out,data)

    save()
    compute(data,v,archive,save)
    require_worker_env()
    must(weights(args.cache)==WEIGHTS and data["source_sha256"]==v.rt.sources("screen")
         and data["code_sha256"]==program_hashes(),"input changed during fitting")
    data["status"]="WORKER_COMPLETE"
    save()
    return 0


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("preflight","archive","verify","run","_worker"))
    parser.add_argument("--history",required=True,type=Path)
    parser.add_argument("--repo",type=Path)
    parser.add_argument("--cache",type=Path,default=Path(os.environ.get("STAGE14_PUBLIC_CACHE_DIR")
                        or (scratch()/"em_floatformer_stage14_cache")))
    parser.add_argument("--permit",type=Path)
    parser.add_argument("--permit-sha256")
    parser.add_argument("--out",type=Path)
    parser.add_argument("--result",type=Path)
    args=parser.parse_args()
    must(sys.version_info>=(3,11),"Python 3.11+ required")
    must(__debug__ and sys.dont_write_bytecode and not os.environ.get("PYTHONOPTIMIZE"),
         "use python -B, assertions enabled")
    for k,v in vars(args).items():
        if isinstance(v,Path):
            must(not v.is_symlink(),"symlinked arguments not allowed")
            setattr(args,k,v.expanduser().resolve())
    if args.action in ("run","_worker"):
        must(all((args.permit,args.permit_sha256,args.repo,args.out)),"explicit permit and destination required")
    if args.action=="_worker":
        return worker(args)
    archive,m,v=load_history(args)
    if args.action=="archive":
        emit(dict(status="ARCHIVE_REPLAY_ONLY",torch_imported="torch" in sys.modules,
                  protocol=protocol(),provenance=archive["provenance"],**POLICY))
        return 0
    if args.action=="verify":
        must(args.result is not None and args.result.name==OUTPUT,"only finalized output accepted")
        raw = args.result.read_bytes()
        result = parse(raw)
        counts = validate(result,archive,v,args.result.parent)
        must(v.scan([args.result])==(0,0),"output hygiene")
        emit(dict(status="VERIFIED",counts=counts,sha256=digest(args.result),**POLICY))
        return 0
    must(args.repo is not None,"--repo required")
    report=build_report(args,archive,m,v)
    must("torch" not in sys.modules,"unexpected Torch import")
    if args.action=="preflight" or report["blockers"]:
        emit(report)
        return 2 if report["blockers"] else 0
    stamp=report["input_fingerprint"]
    image_hash=report["bound"]["environment"]["standalone_image_sha256"]
    require_same_image(image_hash)
    duration=check_permit(args,stamp)
    must(not args.out.exists(),"preserve existing output or partial")
    must(not (args.permit.parent/(args.permit.name+".consumed")).exists(),"permit already consumed")
    args.out.mkdir(exist_ok=False)
    lock = dict(**POLICY,schema="phase2_v2j_a_v1",run_id=JOB_ID,baseline_head=PIN,protocol_head=PREREG,
                head=report["bound"]["repo"]["head"],status="INCOMPLETE",input_fingerprint=stamp,
                permit_sha256=args.permit_sha256,code_sha256=program_hashes(),checkpoint_sha256=WEIGHTS,
                provenance=archive["provenance"])
    lock.update(input_manifest=report["bound"],wall_limit_s=duration)
    write_exclusive(args.out/RESERVE,lock)
    write_exclusive(args.out/PENDING,lock)
    # Never allow two authorized execution copies to overlap on one Windows session.
    import win32event as evt
    mutex=evt.CreateMutex(None,False,"Local\\"+JOB_ID)
    try:
        must(evt.WaitForSingleObject(mutex,0)==evt.WAIT_OBJECT_0,"V2-J worker already active or abandoned")
        try:
            audit=watchdog(args,duration,v,stamp,image_hash)
        finally:
            evt.ReleaseMutex(mutex)
    finally:
        mutex.Close()
    # No in-place fallback: rehash sources, git tree, artifacts and external checkpoints after exit.
    again,m2,v2=load_history(args)
    must(build_report(args,again,m2,v2)==report,"preflight changed during execution")
    check_permit(args,stamp)
    execution_files(args.out,("execution_audit.json",))
    data=parse((args.out/PENDING).read_bytes())
    must(data["status"]=="WORKER_COMPLETE" and not (args.out/TEMP).exists()
         and all(canonical(data[k])==canonical(value) for k,value in lock.items() if k!="status"),"worker seal absent")
    data.update(status="COMPLETE",execution_audit=audit)
    counts=validate(data,again,v2,args.out)
    # The retained partial remains WORKER_COMPLETE on verification failure.
    # Scan the exact proposed bytes with an ordinary JSON extension.
    proposal = args.out/"phase2_v2j_a.seal_pending.json"
    write_exclusive(proposal,data)
    must(v2.scan([proposal])==(0,0),"output hygiene")
    must(not (args.out/OUTPUT).exists(),"already sealed")
    execution_files(args.out,("execution_audit.json",proposal.name))
    must(digest(args.out/PENDING)==audit["worker_bytes_sha256"],"worker bytes changed")
    (args.out/PENDING).rename(args.out/"worker_complete.json")
    proposal.rename(args.out/OUTPUT)  # Windows refuses replacement.
    emit(dict(status="COMPLETE",counts=counts,sha256=digest(args.out/OUTPUT),**POLICY))
    return 0


if __name__=="__main__":
    sys.exit(main())
