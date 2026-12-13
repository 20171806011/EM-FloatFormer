"""Private, manually armed A4 worker: one synthetic trial OR precisely one paid arm."""
import sys,resource
LIMIT=2_999_984_128
resource.setrlimit(resource.RLIMIT_AS,(LIMIT,LIMIT))
if resource.getrlimit(resource.RLIMIT_AS)!=(LIMIT,LIMIT):
    raise SystemExit("AS limit not installed")
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from contract import (c,g,a3,ctl,lv,ROOT,stage,PROGRAM,need,read,sha,parse,canon,digest,external,regular,
                      sealed,prereq,private,marker,marker_data,prior,fp,slot,same,validate,
                      expected_inputs,smoke_inputs,marked,atom,ARM_FILE,SMOKE_FILE,write_exclusive)
from linux_distribution import installed
import argparse
import json
import os
import tempfile
import time
from types import SimpleNamespace
from unittest.mock import patch

PATHS={"out","scratch","wheel","packages"}
REAL_PATHS=PATHS|{"reference","control","cache","ledger"}


def check_code():
    same(stage.bind(),PROGRAM,"program drift")
    a3.spec.imports()
    same(a3.spec.hashes(),stage.A3SHA,"A3 changed")
    need("torch" not in sys.modules,"numerical parent")


def environment(args):
    check_code()
    runtime=installed(args.wheel,args.packages)
    same({k:runtime[k] for k in a3.ANCHOR["environment"]},a3.ANCHOR["environment"],"runtime mismatch")
    return runtime


def binding(args,inputs):
    return fp(dict(scope="one arm; no retry",inputs=inputs,
              paths={k:str(v) for k,v in vars(args).items() if isinstance(v,Path)}))


def unique_slot(i):
    for j in range(i,36):
        loc=marker(j)
        tmp=loc.with_name(loc.name+".uncommitted")
        need(not loc.exists() and not loc.is_symlink() and not tmp.exists() and not tmp.is_symlink(),
             "arm already spent or interrupted")


def paths(args):
    need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ, "no implicit cache")
    actual={k for k,v in vars(args).items() if isinstance(v,Path)}
    need(actual==(PATHS if args.action=="mock" else REAL_PATHS),"incorrect paths")
    for k in actual:
        p=external(getattr(args,k))
        need(p.is_absolute() and not p.is_relative_to(ROOT),"worker-local path")
        setattr(args,k,p)
    private(args.scratch)
    private(args.out.parent)
    for p in (args.out,args.scratch):
        need(not p.is_relative_to(args.packages),"output in dependencies")
    if args.action=="arm":
        private(args.ledger)
        need(args.out.parent==args.ledger and args.cache.is_dir() and
             not args.ledger.is_relative_to(args.cache) and not args.scratch.is_relative_to(args.cache)
             and not args.cache.is_relative_to(args.ledger) and not args.scratch.is_relative_to(args.ledger)
             and not args.control.is_relative_to(args.cache) and not args.reference.is_relative_to(args.cache)
             and not args.ledger.is_relative_to(args.control) and not args.scratch.is_relative_to(args.control)
             and not args.ledger.is_relative_to(args.reference.parent)
             and not args.scratch.is_relative_to(args.reference.parent), "unsafe directory relationship")


def child(proof,ready,go):
    ctl.send_message(ready,proof)
    os.close(ready)
    message=ctl.read_message(go)
    os.close(go)
    start=time.monotonic()
    action=message["action"]
    need(action in ("mock","arm") and set(message["paths"])==(REAL_PATHS if action=="arm" else PATHS),
         "unknown child request")
    args=SimpleNamespace(action=action,permit_sha256=message["permit_sha256"],
                         **{k:Path(v) for k,v in message["paths"].items()})
    paths(args)
    need(digest(regular(args.out/ctl.RESERVE))==message["reservation_sha256"],"reservation drift")
    lock=parse(read(args.out/ctl.RESERVE))
    ctl.initial_slot(args,lock,os.getpid())
    inputs=lock["input_manifest"]
    need(lock["action"]==action==inputs["action"] and
         lock["wall_limit_s"]==inputs["wall_limit_s"],"role or budget drift")
    data=dict(lock)

    def log(stage,**kw):
        data.update(last_stage=stage,native_resources=g.current_guards())
        if kw:
            data["progress"]=kw
        ctl.update(args.out,data)
        if stage!="step_reserved" and stage!="step_completed":
            print(stage,data["native_resources"]["vm_peak_bytes"],flush=True)
    try:
        a3.check_guard(proof)
        log("environment")
        runtime=environment(args)
        if action=="mock":
            need(args.permit_sha256 is None,"mock permit")
            same(inputs,smoke_inputs(runtime),"mock drift")
            ref=None
        else:
            ref,actual=prereq(args,inputs["a3_sha256"],inputs["a3_permit_sha256"],inputs["smoke_sha256"])
            same(runtime,actual,"different A3 runtime")
            expected=expected_inputs("arm",runtime,inputs["a3_sha256"],inputs["a3_permit_sha256"],
                    inputs["smoke_sha256"],inputs["prior_sha256"],inputs["wall_limit_s"])
            same(inputs,expected,"plan drift")
            need(binding(args,inputs)==args.permit_sha256 and
                 args.out.name==slot(inputs["arm"]["index"]),"unapproved arm")
            marked(inputs,args.permit_sha256)
            # The parent has fully validated the prefix. Re-read the raw anchors only.
            for i,h in enumerate(inputs["prior_sha256"],1):
                need(sha(read(args.ledger/slot(i)/ARM_FILE))==h,"prefix changed before update")
            os.environ["STAGE14_PUBLIC_CACHE_DIR"]=str(args.cache)
        data["denials"]=g.demonstrates_denials()
        log("guarded_import")
        sys.path.append(str(args.packages))
        import engine
        report=engine.execute(args,inputs,ref,log)
        data.pop("progress",None)
        data.update(report=report,status="WORKER_COMPLETE",wall_time_s=time.monotonic()-start,
                    guard_fingerprint=fp(proof))
        log("complete")
        return 0
    except Exception as exc:
        data.pop("report",None)
        data.update(status="INCOMPLETE",failure_kind=type(exc).__name__)
        ctl.update(args.out,data)
        raise


def main():
    g.require_platform()
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument("action",choices=("mock","plan","arm"))
    for k in sorted(REAL_PATHS):
        p.add_argument("--"+k,type=Path,required=k in PATHS-{"out"})
    for k in ("reference","a3-permit","control"):
        p.add_argument("--"+k+"-sha256")
    p.add_argument("--index",type=int)
    p.add_argument("--wall-s",type=int)
    p.add_argument("--approve",dest="permit_sha256")
    args=p.parse_args()
    plan=args.action=="plan"
    need((args.permit_sha256 is not None)==(args.action=="arm"),"per-arm approval only")
    if plan:
        args.action="arm"
    real=args.action=="arm"
    for k in ("index","wall_s","reference_sha256","a3_permit_sha256","control_sha256"):
        need((getattr(args,k) is not None)==real,"bad action options")
    need((args.out is None)==real,"--out for mock only")
    if real:
        need(isinstance(args.ledger,Path),"ledger required")
        args.out=args.ledger/slot(args.index)
    paths(args)
    need(not args.out.exists() and not args.out.is_symlink(),"not a new output")
    runtime=environment(args)
    ref=None
    if real:
        ref,actual=prereq(args,args.reference_sha256,args.a3_permit_sha256,args.control_sha256)
        same(runtime,actual,"issued CPU environment not reproduced")
    # Scalar verifier imports Stage 10 contracts (NumPy only); bind its exact installation first.
    os.environ.update(g.ENV)
    sys.path.append(str(args.packages))
    _,scalar=c.bound_sources()
    need("torch" not in sys.modules,"forbidden parent Torch")
    with ctl.mutex():
        if real:
            previous,_=prior(args.ledger,args.index-1,runtime,ref,args.reference_sha256,
                             args.a3_permit_sha256,args.control_sha256,check_local=True)
            inputs=expected_inputs("arm",runtime,args.reference_sha256,args.a3_permit_sha256,
                                   args.control_sha256,previous,args.wall_s)
            unique_slot(args.index)
            permit=binding(args,inputs)
            if plan:
                print(json.dumps(dict(approval_sha256=permit, arm=inputs["arm"],
                    wall_limit_s=args.wall_s, program_sha256=fp(PROGRAM),
                    maximum_cumulative_updates=inputs["exposure"]["updates"])))
                return 0
            need(args.permit_sha256==permit,"missing exact approval")
            atom(ctl.state_dir(),marker(args.index).name,marker_data(inputs,permit))
            marked(inputs,permit)
        else:
            inputs=smoke_inputs(runtime)
        args.out.mkdir(mode=0o700,exist_ok=False)
        lock=dict(status="INCOMPLETE",action=args.action,wall_limit_s=inputs["wall_limit_s"],
                  input_manifest=inputs,input_fingerprint=fp(inputs))
        for k in (ctl.RESERVE,ctl.PENDING):
            write_exclusive(args.out/k,lock)
        with tempfile.TemporaryDirectory(dir=args.scratch,prefix="a4-") as tmp, patch.object(ctl,"HERE",ROOT):
            e=ctl.launch(args,lock,Path(tmp))
        ctl.barrier(args.out,ctl.START_FILES)
        same(runtime,environment(args),"postflight drift")
        same(lock,parse(read(args.out/ctl.RESERVE)),"reservation changed")
        if real:
            marked(inputs,permit)
            need(sha(read(args.reference))==args.reference_sha256 and
                 sha(read(args.control/SMOKE_FILE))==args.control_sha256,"preconditions changed")
            for i,h in enumerate(previous,1):
                need(sha(read(args.ledger/slot(i)/ARM_FILE))==h,"prefix changed during worker")
        pending=regular(args.out/ctl.PENDING)
        body=parse(read(pending))
        e.update(worker_bytes_sha256=digest(pending),worker_body_sha256=fp(body))
        result=dict(reservation=lock,worker=body,execution_audit=e)
        validate(result,inputs,ref)
        need(scalar.scan([pending])==(0,0),"private pending output hygiene")
        need(e["worker_bytes_sha256"]==digest(pending),"output drift")
        pending.rename(args.out/"worker_complete.json")
        write_exclusive(args.out/ctl.AUDIT,e)
        filename=ARM_FILE if real else SMOKE_FILE
        pin=atom(args.out,filename,result)
        have,_=sealed(args.out,inputs,ref)
        need(pin==have,"postflight")
    print(json.dumps(dict(scope=body["report"]["scope"],receipt_sha256=pin,program_sha256=fp(PROGRAM),
          historical_updates_consumed_in_worker=1280 if real else 0,synthetic_steps=0 if real else 1,
          vm_peak_bytes=body["native_resources"]["vm_peak_bytes"],max_rss_bytes=e["max_rss_bytes"],
          wall_s=e["wall_time_s"],cpu_s=e["cpu_time_s"],decision="NO_GO")))
    return 0


if __name__=="__main__":
    raise SystemExit(child(a3.proof,int(sys.argv[3]),int(sys.argv[4])) if a3.CHILD else main())
