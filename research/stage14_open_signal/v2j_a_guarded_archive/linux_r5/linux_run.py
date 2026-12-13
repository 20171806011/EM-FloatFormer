#!/usr/bin/env python3
"""Explicit Linux-only V2-J controller. No preregistered historical update without a root permit."""
from __future__ import annotations
import sys

if __name__=="__main__" and sys.argv[1:2]==["_child"]:
    # CPython -I -S -B boots without site hooks. Set BOTH native limits before
    # importing any package, archive reader, tensor library, or numerical code.
    import resource
    resource.setrlimit(resource.RLIMIT_AS,(2_999_984_128,2_999_984_128))
    if resource.getrlimit(resource.RLIMIT_AS)!=(2_999_984_128,2_999_984_128):
        raise SystemExit("native RLIMIT_AS did not bind")
    import os
    sys.path.insert(0,os.path.dirname(os.path.realpath(__file__)))
    import linux_guard
    bootstrap=linux_guard.activate(int(sys.argv[2]))
    from linux_control import child
    raise SystemExit(child(bootstrap,int(sys.argv[3]),int(sys.argv[4])))

import argparse
import gc
import json
import os
from pathlib import Path
import shutil
import tempfile
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
import linux_guard as g
import linux_control as ctl
from linux_distribution import (external,regular,installed,code_hashes,BACKEND,SCHEMA,CAPS,WHEEL_SHA)
from v2j_contract import (HERE,PIN,PREREG,POLICY,MANIFEST,JOB_ID,TORCH,LIMIT,ENV,MAPPING,
                          WEIGHTS,SCREEN,CONFIRM,TRAIN,PREC,SPLITS,SEEDS,DATA,CFG,FULL,
                          must,digest,parse,canonical,fingerprint,protocol,weights,weight_paths,
                          bound_sources)
from v2j_a import (load_history,repo_state,safe_history,write_exclusive,emit)
from linux_validate import validate,check_smoke,check_guard,check_admission


def strict_protocol(history):
    q=protocol()
    fixed={k:q[k] for k in ("train_pairs","eval_pairs","batch_size","epochs","steps_per_fit",
            "optimizer","lr","weight_decay","clip_grad_norm","schedule","calibration","seeds",
            "fit_seed","role_seed","encoder_updates","task_heads","full116_config",
            "selection","independent_seeds","memory_limit_bytes","max_ambient_mapping_bytes")}
    fixed.update(order="member_0 then member_1",train_split=TRAIN,
                 classification=POLICY["classification"])
    for name in (SCREEN,CONFIRM):
        d=parse((history/name).read_bytes())["protocol"]
        must(canonical({k:d[k] for k in fixed})==canonical(fixed),"archived protocol mismatch")
        must(d["compact_bytes_per_arm"]==q["compact_bytes_per_view"][FULL]
             and d["eval"]=="materialized FP32 and BF16 RNE; one forward per input and orientation","archived packet budget or rounding mismatch")
    return fingerprint(fixed)


def preflight(args,runtime):
    archive,m,v=load_history(args)
    repo=repo_state(args.repo,m)
    must(repo["clean_tracked_tree"] is True,"dirty pinned worktree")
    must(all(h==m["history"][k]["sha256_lf"] for k,h in
             archive["provenance"]["raw_history_sha256"].items()),"noncanonical archive")
    smoke_path=regular(external(args.smoke_receipt))
    must(smoke_path.name==ctl.SMOKE,"unexpected smoke result path")
    ctl.barrier(smoke_path.parent,{ctl.RESERVE,ctl.LOG,ctl.SMOKE,ctl.AUDIT,"worker_complete.json"})
    smoke=parse(smoke_path.read_bytes())
    check_smoke(smoke,runtime,smoke_path.parent)
    sa=smoke["execution_audit"]
    smoke_guard={k:sa[k] for k in ("seccomp_api","seccomp_bpf_sha256")}
    for p in weight_paths(args.cache).values():
        if p.exists():
            regular(external(p))
    actual=weights(args.cache)
    blockers=[("CHECKPOINT_MISSING:" if actual[k]=="MISSING" else "CHECKPOINT_MISMATCH:")+k
              for k,sha in WEIGHTS.items() if actual[k]!=sha]
    if shutil.disk_usage(args.scratch).free<MAPPING+256*1024**2:
        blockers.append("INSUFFICIENT_MAPPING_SCRATCH")
    report=dict(runtime=runtime,repo=repo,baseline_head=PIN,protocol_head=PREREG,
                run_id=ctl.RUN_ID,backend=BACKEND,scope="historical_cpu_A_linux_only",
                checkpoint_sha256=actual,provenance=archive["provenance"],caps=CAPS,
                protocol_sha256=fingerprint(protocol()),archived_protocol_sha256=strict_protocol(args.history),
                smoke_sha256=digest(smoke_path),smoke_guard=smoke_guard)
    if args.admission_receipt is not None:
        path=regular(external(args.admission_receipt))
        must(path.name==ctl.ADMIT,"expected completed admission receipt")
        ctl.barrier(path.parent,{ctl.RESERVE,ctl.LOG,ctl.ADMIT,ctl.AUDIT,"worker_complete.json"})
        admission=parse(path.read_bytes())
        check_admission(admission,archive,v,path.parent)
        must(canonical(admission["input_manifest"])==canonical(report),
             "admission environment no longer matches")
        report.update(admission_sha256=digest(path),
                      admission_proof_sha256=fingerprint(admission["pre_admission"]))
    must("torch" not in sys.modules,"parent imported Torch")
    result=dict(status="BLOCKED" if blockers else "PREREQUISITES_PASS_NOT_AUTHORIZED",
                blockers=blockers,trained=False,torch_imported=False,permit_required=True,
                historical_admission_complete=args.admission_receipt is not None,
                input_fingerprint=fingerprint(report),bound=report,**POLICY)
    return result,archive,v


def historical_schema(action):
    return {"run":SCHEMA,"admit":"phase2_v2j_linux_admission_v1"}[action]


def historical(args,lock,started):
    # No automatic mode, fallback, download, or hidden calibration on unverified data.
    g.current_guards()
    must(lock["schema"]==historical_schema(args.action) and lock["run_id"]==ctl.RUN_ID and
         lock["input_manifest"]["checkpoint_sha256"]==WEIGHTS and
         canonical(lock["input_manifest"]["caps"])==canonical(CAPS) and
         os.environ["STAGE14_PUBLIC_CACHE_DIR"]==str(external(args.cache)),
         "invalid historical worker request")
    ctl.initial_slot(args,lock,os.getpid())
    archive,m,v=load_history(args)
    bound=lock["input_manifest"]
    must(canonical(archive["provenance"])==canonical(bound["provenance"])
         and bound["protocol_sha256"]==fingerprint(protocol())
         and strict_protocol(args.history)==bound["archived_protocol_sha256"]
         and bound["runtime"]["code_sha256"]==code_hashes() and v._cpu_build()==TORCH
         and weights(args.cache)==WEIGHTS,"historical input drift")
    gc.collect()
    ctl.initial_slot(args,lock,os.getpid())
    from linux_smoke import load_torch,check_torch
    torch=load_torch()
    from linux_compute import compute,admit_only
    data=dict(**lock,device="cpu",threads=4,torch_version=TORCH,protocol=protocol(),
              reference_sha256=archive["provenance"]["raw_history_sha256"],
              source_sha256=v.rt.sources("screen"),endpoints={})
    def save(progress=None):
        if progress is None:
            data.pop("progress",None)
        else:
            data["progress"]=progress
            print(json.dumps(progress),flush=True)
        check_torch(torch)
        safe_history(args.history)
        data.update(wall_time_s=time.monotonic()-started,native_resources=g.current_guards())
        ctl.update(args.out,data)
    if args.action=="admit":
        data.update(historical_fits=0,historical_updates=0)
    save(dict(phase="FROZEN_CHECKPOINT_VALIDATION",historical_fits=0))
    try:
        if args.action=="admit":
            must(args.permit_sha256 is None and "permit_sha256" not in lock,
                 "an admission cannot use a fit permit")
            admit_only(data,v,archive,save)
        else:
            must(args.action=="run" and args.permit_sha256==lock["permit_sha256"]
                 and "admission_sha256" in bound,"admission and run permit required")
            compute(data,v,archive,save)
    except Exception as exc:
        # Keep exact first mismatch for diagnosis without serializing weights or raw inputs.
        msg=str(exc)
        data["failure"]=dict(kind=type(exc).__name__,
                message=msg[:512] if msg.startswith("historical mismatch ") else "see private worker log")
        if args.action=="admit":
            data.update(historical_fits=0,historical_updates=0)
        data.update(wall_time_s=time.monotonic()-started,native_resources=g.current_guards())
        ctl.update(args.out,data)
        raise
    check_torch(torch)
    safe_history(args.history)
    must(weights(args.cache)==WEIGHTS and v.rt.sources("screen")==data["source_sha256"]
         and code_hashes()==data["code_sha256"],"numerical inputs changed")
    data.pop("progress",None)
    return data


def reservation(args,report,duration):
    lock=dict(action=args.action,status="INCOMPLETE",wall_limit_s=duration,input_manifest=report,
              input_fingerprint=fingerprint(report),backend=BACKEND,run_id=ctl.RUN_ID,
              code_sha256=code_hashes())
    if args.action in ("run","admit"):
        lock.update(**POLICY,schema=historical_schema(args.action),
                    baseline_head=PIN,protocol_head=PREREG,head=report["repo"]["head"],
                    checkpoint_sha256=WEIGHTS,provenance=report["provenance"])
        if args.action=="run":
            lock["permit_sha256"]=args.permit_sha256
    return lock


def seal(args,lock,audit,archive=None,verify=None):
    ctl.barrier(args.out,ctl.START_FILES)
    path=regular(args.out/ctl.PENDING)
    must(audit["reservation_sha256"]==digest(args.out/ctl.RESERVE)
         and canonical(parse((args.out/ctl.RESERVE).read_bytes()))==canonical(lock),"reservation changed")
    data=parse(path.read_bytes())
    must(data["status"]=="WORKER_COMPLETE" and all(canonical(data[k])==canonical(v)
         for k,v in lock.items() if k!="status"),"incomplete or altered worker result")
    fields=("vm_peak_bytes","vm_hwm_bytes","vm_rss_bytes","vm_size_bytes","threads")
    audit.update(worker_body_sha256=fingerprint(data),worker_bytes_sha256=digest(path),
                 **{k:data["native_resources"][k] for k in fields})
    data.update(status="COMPLETE",execution_audit=audit)
    write_exclusive(args.out/ctl.AUDIT,audit)
    out=args.out/{"smoke":ctl.SMOKE,"guard":ctl.PROOF,"run":ctl.OUTPUT,"admit":ctl.ADMIT}[args.action]
    if args.action=="run":
        counts=validate(data,archive,verify,args.out)
    elif args.action=="admit":
        counts=check_admission(data,archive,verify,args.out)
    elif args.action=="smoke":
        counts=check_smoke(data,lock["input_manifest"]["runtime"],args.out)
    else:
        counts=check_guard(data,args.out)
    # POSIX rename replaces existing files. Use exclusive publication instead.
    stage=args.out/"seal_pending.json"
    write_exclusive(stage,data)
    if verify is not None:
        must(verify.scan([stage])==(0,0),"failed result hygiene")
    ctl.barrier(args.out,ctl.START_FILES|{ctl.AUDIT,stage.name})
    must(digest(path)==audit["worker_bytes_sha256"],"raw worker output changed")
    path.rename(args.out/"worker_complete.json")
    os.link(stage,out,follow_symlinks=False)
    stage.unlink()
    emit(dict(status="COMPLETE",action=args.action,sha256=digest(out),counts=counts,
              audit=audit,**POLICY))


def parse_args():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("guard","smoke","preflight","admit","run","verify"))
    for name in ("wheel","packages","scratch","out","history","repo","cache","permit",
                 "smoke-receipt","admission-receipt","result"):
        parser.add_argument("--"+name,type=Path)
    parser.add_argument("--permit-sha256")
    parser.add_argument("--test-wall-s",type=int)
    parser.add_argument("--admit-wall-s",type=int)
    a=parser.parse_args()
    needed={"guard":{"out","scratch"},"smoke":{"out","scratch","wheel","packages"},
            "verify":{"history","result","wheel","packages"},
            "preflight":{"repo","history","cache","smoke_receipt","scratch","wheel","packages"}}
    needed["run"]=needed["preflight"]|{"out","permit","admission_receipt"}
    needed["admit"]=needed["preflight"]|{"out"}
    if a.action=="preflight" and a.admission_receipt is not None:
        needed["preflight"].add("admission_receipt")
    must((a.action=="admit")==bool(a.admit_wall_s is not None),
         "only admit mode requires an explicit --admit-wall-s")
    fields={k for k in vars(a) if isinstance(getattr(a,k),Path)}
    must(fields==needed[a.action],"missing or forbidden path argument for this mode")
    must((a.action=="run")==bool(a.permit_sha256),"only historical run needs --permit-sha256")
    must(a.action in ("guard","smoke") or a.test_wall_s is None,"no runtime wall override")
    external(HERE)
    for k in fields:
        path=getattr(a,k).expanduser().absolute()
        must(not path.is_symlink() and path.resolve()==path,"ambiguous or linked input")
        if k!="repo":
            external(path)
        setattr(a,k,path)
    if "scratch" in fields:
        must(a.scratch.is_dir() and not a.scratch.is_relative_to(HERE),"external scratch required")
    for k in ("out","permit","cache","wheel","packages","smoke_receipt","admission_receipt"):
        if k in fields:
            p=getattr(a,k)
            must(not p.is_relative_to(HERE) and
                 all(not p.is_relative_to(getattr(a,x)) for x in
                     ("cache","packages","history") if x!=k and x in fields),
                 "inputs and outputs must be separate")
    if a.history is not None:
        must(a.history==HERE/"history","exact materialized historical directory required")
    return a


def main():
    os.umask(0o077)
    g.require_platform()
    args=parse_args()
    if args.action!="guard":
        runtime=installed(args.wheel,args.packages)
        # The separate controller may import NumPy only for archive replay; never Torch.
        os.environ.update(g.ENV)
        sys.path.append(str(args.packages))
    if args.action=="verify":
        must(args.result.name==ctl.OUTPUT,"only final Linux result accepted")
        ctl.barrier(args.result.parent,{ctl.RESERVE,ctl.LOG,ctl.OUTPUT,ctl.AUDIT,"worker_complete.json"})
        archive,m,v=load_history(args)
        data=parse(regular(args.result).read_bytes())
        counts=validate(data,archive,v,args.result.parent)
        must(v.scan([args.result])==(0,0),"result hygiene failed")
        emit(dict(status="VERIFIED",sha256=digest(args.result),counts=counts,**POLICY))
        return 0
    archive=verify=None
    if args.action=="guard":
        runtime=dict(code_sha256=code_hashes(),cpus=sorted(os.sched_getaffinity(0))[:4])
    else:
        bound_sources()
    if args.action in ("run","preflight","admit"):
        report,archive,verify=preflight(args,runtime)
        if args.action=="preflight" or report["blockers"]:
            emit(report)
            return 2 if report["blockers"] else 0
        bound=report["bound"]
        if args.action=="run":
            duration=ctl.permit(args,report["input_fingerprint"])
        else:
            duration=args.admit_wall_s
            must(type(duration) is int and 0<duration<2**31,"invalid admission wall limit")
    else:
        duration=180 if args.test_wall_s is None else args.test_wall_s
        must(type(duration) is int and 0<duration<=3600,"invalid test wall")
        bound=dict(runtime=runtime,scope=args.action)
    lock=reservation(args,bound,duration)
    with ctl.mutex():
        if args.action=="run":
            must(not any(p.exists() or p.is_symlink() for p in ctl.single_use(args)),"run previously consumed")
        args.out.mkdir(mode=0o700,exist_ok=False)
        for name in (ctl.RESERVE,ctl.PENDING):
            write_exclusive(args.out/name,lock)
        with tempfile.TemporaryDirectory(prefix="v2j-linux-",dir=args.scratch) as temp:
            audit=ctl.launch(args,lock,Path(temp))
        if args.action!="guard":
            must(canonical(installed(args.wheel,args.packages))==canonical(runtime),"runtime drift")
            bound_sources()
        if args.action in ("run","admit"):
            again,archive,verify=preflight(args,runtime)
            must(canonical(again)==canonical(report),"postflight mismatch")
            if args.action=="run":
                ctl.permit(args,report["input_fingerprint"])
        seal(args,lock,audit,archive,verify)
    return 0


if __name__=="__main__":
    raise SystemExit(main())
