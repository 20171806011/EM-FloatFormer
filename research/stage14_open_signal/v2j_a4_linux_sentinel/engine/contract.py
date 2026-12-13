"""A4 common read-only validation, shared by the one-arm launcher and independent export."""
from __future__ import annotations
from collections import Counter
from pathlib import Path
import json
import os
import sys

import stage
from stage import need, read, sha, ROOT
PROGRAM = stage.bind()
sys.path.insert(0, str(ROOT/"_a3"))
# A3 bootstrap activates the unchanged R5 pre-import child guard on _child only.
import linux_run as a3
import old_audit
import linux_control as ctl
import linux_guard as g
import linux_validate as lv
import v2j_contract as c
from v2j_contract import (A,P,T,F,FULL,FIRST,DIRECT,TRAIN,C25,PREC,SPLITS,SEEDS,
                          fingerprint as fp,canonical as canon,parse,digest)
from linux_distribution import external,regular
from v2j_a import write_exclusive

LABEL = c.JOB_ID + ".A4-linux-diagnostic-1"
ISSUE = "d73b97f64192652d04730636e25378b875beaff91f45628914ea14bb80b141ac"
ARM_FILE = "arm.json"
SMOKE_FILE = "smoke.json"
MATRIX = c.fits()
CAP = 35
STEPS = 1280
WALL = 3600
SMOKE_WALL = 300
POLICY = dict(**c.POLICY, historical_scores_reused=0, historical_admission=False,
              fresh_accessed=False, r5_changed=False, encoder_updates=0, role_full116_comparable=False)
VIEW = (FULL,FIRST,DIRECT)
SEAL_FILES = {ctl.RESERVE,ctl.LOG,ctl.AUDIT,"worker_complete.json"}
TGT = {"base":"3715a6deec765e21cb3b5512ce582c72185e3d7fe8841477b33182367adefda1",
       "D":"203ffbabfe89d8bca40a2a4df4b550a76e047a6df3290bd16f7f746145af4bcd"}
TGT.update(F=TGT["base"],FD=TGT["D"])
need(len(MATRIX)==CAP and MATRIX[0]==c.Fit(T,FULL,SEEDS[0]) and
     CAP*STEPS==44800 and c.LIMIT==2_999_984_128, "matrix")
need(a3.ROOT == ROOT/"_a3" and a3.spec.hashes()==stage.A3SHA and
     a3.a2.BASIS=="2889b0ad72c8450eae1007ef569ff5010d4dcd6a5c5e9df5a3b9e320a14afece",
     "unexpected base runtime")


def number(i):
    need(type(i) is int and 1<=i<=CAP, "bad arm index")
    return MATRIX[i-1]


def definition(i):
    f=number(i)
    return dict(index=i, endpoint=f.endpoint, view=f.view, seed=f.seed, tag=f.tag, design=f.design,
                updates=STEPS, sequences=c.WIDTHS[f.view], splits=list(SPLITS[f.endpoint]))


def private(path):
    external(path)
    need(path.is_dir() and path.stat().st_uid==os.getuid()
         and not (path.stat().st_mode & 0o077),"not a private directory")
    return path


def same(actual,expected,reason):
    need(canon(actual)==canon(expected),reason)


def material(row):
    return {k:v for k,v in row.items() if k!="parity"}


def logical_reference(data,pin,permit):
    a3.valid_hash(pin)
    a3.valid_hash(permit)
    need(sha(data)==pin==ISSUE, "external A3 digest mismatch")
    ref=parse(data)
    need(old_audit.inspect(a3,lv,ref)=="issue" and
         ref["execution_audit"]["permit_sha256"] == permit, "completed A3 issue only")
    ip=ref["reservation"]["input_manifest"]
    expected=dict(label=a3.LABEL,source=c.PIN,root=a3.a2.HEAD,base=a3.a2.BASIS,a2=a3.spec.A2,
                  program_sha256=stage.A3SHA,runtime=ip["runtime"],policy=a3.POLICY,
                  action="issue",limits=dict(AS=c.LIMIT,max_workers=1,threads=4,interop=1,
                  fits=0,wall_seconds=2400),linux_U=a3.spec.LINUX_U,cfg=c.CFG,c25=C25,
                  intended_seeds=SEEDS,data_seeds=c.DATA,logical_sha256=fp(a3.PINS),
                  weights_expected=c.WEIGHTS)
    same(ip,expected,"A3 binding")
    return ref


def slices(ref):
    return {r["name"]:r for r in ref["worker"]["report"]["slices"]}


def validate_slice(ep,key,info,ref):
    """Re-key an emitted R5 record into exactly the A3 input-evidence schema."""
    train=key==TRAIN
    name=ep+"/"+key
    p=a3.PINS["slices"][name]
    data={k:fp(info[k]) for k in p}
    same(data,p,"logical drift: "+name)
    fields={"ordered_members_sha256","member_order_sha256","windows_sha256","targets_sha256",
            "sha256_x","coord_sha256","coord92_sha256","mask_sha256","mask92_sha256",
            "valid_rows","compact_raw_sha256","packet_sha256"}
    if ep==T and not train:
        fields.update(("direct_packet_sha256","direct_mask_sha256","direct_coord_sha256"))
    need(set(info)==set(p)|fields|{"H_sha256"}|(set() if train else {"bf16_Ut_inverse"})
         and set(info["H_sha256"])=={C25} and
         (train or set(info["bf16_Ut_inverse"])=={C25}),"slice inventory")
    inv=None if train else info["bf16_Ut_inverse"][C25]
    q=dict(name=name, members=2*info["pairs"],logical_columns=len(p),logical_fingerprint=fp(data),
           role_sha256=info.get("roles",{}).get("digest"),H_sha256=info["H_sha256"][C25],
           bf16_Ut_inverse=inv, **{k:info[k] for k in fields})
    same(q,material(slices(ref)[name]),"Linux input identity: "+name)
    return fp(q)


def factor_check(obj):
    need(set(obj)=={"cells"} and set(obj["cells"])==set(TGT),"factorial reference")
    for k,row in obj["cells"].items():
        need(set(row)=={"targets","x_sha256"} and fp(row["targets"])==TGT[k],
             "factorial logical drift")
        a3.valid_hash(row["x_sha256"])


def validate_payload(report, i, ref, max_vm):
    f=number(i)
    ep=f.endpoint
    need(set(report)=={"endpoints","factorial_reference","input_slices","step_meter","reader_unchanged",
                       "reference","arm","scope","evaluation_calls"}
         and report["scope"]=="LINUX_ONE_ARM" and report["reader_unchanged"] is True,
         "wrong report scope")
    same(report["arm"],definition(i),"identity")
    same(report["reference"],ref["worker"]["report"]["reference"],"provenance changed")
    same(report["step_meter"],meter(STEPS),"update meter")
    need(list(report["endpoints"])==[ep], "extra endpoint")
    row=report["endpoints"][ep]
    need(set(row)=={"slices",*VIEW} and tuple(row["slices"])==(TRAIN,*SPLITS[ep])
         and all(list(row[v])==([f.tag] if v==f.view else []) for v in VIEW),
         "different fit or slice set")
    signatures={k:validate_slice(ep,k,info,ref) for k,info in row["slices"].items()}
    same(report["input_slices"],signatures,"input links")
    run=row[f.view][f.tag]
    need(run["vm_peak_so_far_bytes"]<=max_vm and run["rss_peak_so_far_bytes"]<=max_vm,
         "fit outside VM audit")
    fact=report["factorial_reference"]
    required=ep==T and f.view==DIRECT and f.seed==SEEDS[0]
    if required:
        factor_check(fact)
    else:
        need(fact is None and "factorial" not in run,"unexpected factorial")
    _,verify=c.bound_sources()
    counts=Counter()
    lv.validate_fit(f,run,row,{"factorial":fact},verify,counts)
    m=len(SPLITS[ep])*len(PREC)
    expected=Counter(paired_vectors=m*(6 if ep in (A,P) else 1))
    if ep in (A,P):
        expected.update(orientation_records=3*m,odd_records=m)
    if required:
        expected.update(factorials=1)
    need(counts==expected,"R5 score inventory")
    same(report["evaluation_calls"],{k:forward_plan(ep,1024) for k in SPLITS[ep]},"batch audit")
    return counts


def forward_plan(ep,n):
    return dict(batch=64,members=n,real_forwards=(n//64)*(4 if ep in (A,P) else 2),
                zero_forwards=(n//64)*(4 if ep in (A,P) else 0),precisions=list(PREC))


def meter(n):
    return dict(optimizer="AdamW",constructions=1,started=n,completed=n,limit=n,
                parameter_identity=True, finite_checks=True, schedule_checked=True)


def validate_mock(report):
    need(set(report)=={"scope","fixtures","step_meter","checkpoint_reads","historical_fits",
                       "historical_updates","stream_equals_materialized","negative_controls"} and
         report["scope"]=="SYNTHETIC_ONLY" and report["stream_equals_materialized"] is True
         and report["checkpoint_reads"]==report["historical_fits"]==report["historical_updates"]==0,
         "bad synthetic scope")
    same(report["step_meter"],meter(1),"synthetic meter")
    same(report["negative_controls"],["blocked_before","blocked_second","tampered_packet"],
         "synthetic challenges")
    need(set(report["fixtures"])=={T+"/"+FULL,T+"/"+FIRST,T+"/"+DIRECT,A+"/"+FIRST},
         "synthetic views")
    for k,v in report["fixtures"].items():
        need(set(v)=={"sha256","calls"},"fixture fields")
        same(v["calls"],forward_plan(k.split("/")[0],128),"synthetic calls")
        a3.valid_hash(v["sha256"])


def anchor(data):
    return sha((json.dumps(data,allow_nan=False,separators=(",",":"))+"\n").encode())


def expected_inputs(action,runtime,refpin,permit,smoke,previous,wall):
    real=action=="arm"
    need((real and len(previous)<CAP and type(wall) is int and 1<=wall<=WALL)
         or (action=="mock" and not previous and wall==SMOKE_WALL and
             refpin is None and permit is None and smoke is None),"bad wall/scope")
    if real:
        for h in (refpin,permit,smoke,*previous):
            a3.valid_hash(h)
        need(len(previous)==len(set(previous)),"duplicate old seal")
    return dict(label=LABEL,policy=POLICY,action=action,program_sha256=PROGRAM, a3_code_sha256=stage.A3SHA,
                a3_sha256=refpin,a3_permit_sha256=permit,smoke_sha256=smoke,
                runtime=runtime,base=a3.a2.BASIS,source=c.PIN,linux_U=a3.spec.LINUX_U,
                matrix_sha256=fp([definition(i+1) for i in range(CAP)]),prior_sha256=previous,
                arm=definition(len(previous)+1) if real else None,
                exposure=dict(fits=len(previous)+int(real),updates=(len(previous)+int(real))*STEPS,
                              synthetic_updates=int(not real)),wall_limit_s=wall)


def validate(result,inputs,ref):
    """No trust in the counts stated by the producing script."""
    need(set(result)=={"reservation","worker","execution_audit"},"unexpected seal shape")
    lock=result["reservation"]; body=result["worker"]; e=result["execution_audit"]
    mock=inputs["action"]=="mock"
    same(lock,dict(status="INCOMPLETE",action=inputs["action"],wall_limit_s=inputs["wall_limit_s"],
            input_manifest=inputs,input_fingerprint=fp(inputs)), "reservation binding")
    for k in set(lock)-{"status"}:
        same(body[k],lock[k],"worker binding: "+k)
    need(set(body)==set(lock)|{"guard_fingerprint","wall_time_s","last_stage","native_resources",
         "report","denials"} and body["status"]=="WORKER_COMPLETE" and body["last_stage"]=="complete",
         "partial output")
    lv.denial_checks(body["denials"])
    need(set(e)==set(lv.PROOF_FIELDS)|{"backend","exit_code","wall_time_s","wall_limit_s",
         "cpu_time_s","max_rss_bytes","input_fingerprint","reservation_sha256","permit_sha256",
         "parent_checked","worker_bytes_sha256","worker_body_sha256"}, "unexpected exit record")
    need(type(e["exit_code"]) is int and e["exit_code"]==0 and e["parent_checked"] is True
         and 0<e["controller_pid"]!=e["worker_pid"]>0 and e["startup"]["threads"]==1
         and e["input_fingerprint"]==fp(inputs) and e["worker_body_sha256"]==fp(body)
         and e["worker_bytes_sha256"]==anchor(body) and e["reservation_sha256"]==anchor(lock)
         and 0<e["max_rss_bytes"]<=c.LIMIT and 0<e["cpu_time_s"] and
         0<body["wall_time_s"]<=e["wall_time_s"]<=e["wall_limit_s"]==inputs["wall_limit_s"]
         and e["backend"]==lv.BACKEND and e["seccomp_arch"]==0xc000003e
         and e["filter_count_after"]==e["filter_count_before"]+1
         and e["affinity"]==inputs["runtime"]["cpus"] and len(set(e["affinity"]))==4
         and body["guard_fingerprint"]==fp({k:e[k] for k in lv.PROOF_FIELDS}), "execution record")
    a3.check_guard(e)
    for mark in (e["startup"],body["native_resources"]):
        lv.memory(mark)
    need(e["startup"]["vm_peak_bytes"]<=body["native_resources"]["vm_peak_bytes"],"peak drift")
    if mock:
        need(e["permit_sha256"] is None and ref is None,"synthetic must not carry a permit")
        validate_mock(body["report"])
    else:
        a3.valid_hash(e["permit_sha256"])
        validate_payload(body["report"],inputs["arm"]["index"],ref,body["native_resources"]["vm_peak_bytes"])


def sealed(folder,inputs,ref):
    private(folder)
    filename=SMOKE_FILE if ref is None else ARM_FILE
    ctl.barrier(folder,SEAL_FILES|{filename})
    raw=read(folder/filename)
    result=parse(raw)
    validate(result,inputs,ref)
    for path,k in ((ctl.RESERVE,"reservation"),("worker_complete.json","worker"),
                   (ctl.AUDIT,"execution_audit")):
        need(sha(read(folder/path))==anchor(result[k]),"sidecar mismatch")
    need(sha(raw)==anchor(result),"seal byte encoding")
    return sha(raw),result


def slot(index):
    number(index)
    return "arm_%02d"%index


def smoke_inputs(runtime):
    return expected_inputs("mock",runtime,None,None,None,[],SMOKE_WALL)


def prereq(paths,refpin,permit,smokepin):
    ref=logical_reference(read(regular(paths.reference)),refpin,permit)
    runtime=ref["reservation"]["input_manifest"]["runtime"]
    have,_=sealed(paths.control,smoke_inputs(runtime),None)
    need(have==smokepin, "different smoke receipt")
    return ref,runtime


def marker(i):
    return ctl.state_dir()/(LABEL+"."+slot(i)+".spent")


def marker_data(inputs,pin):
    return dict(label=LABEL,index=inputs["arm"]["index"],lock_sha256=fp(inputs),plan_sha256=pin)


def marked(inputs,pin):
    data=marker_data(inputs,pin)
    target=regular(marker(data["index"]))
    need(target.stat().st_uid==os.getuid() and not (target.stat().st_mode&0o077)
         and sha(read(target))==anchor(data),"missing or altered local spend")


def prior(folder,n,runtime,ref,refpin,permit,smokepin, *, check_local, include=False):
    """Read-only prefix verification. No skipping, overwrite or fit recovery."""
    need(type(n) is int and 0<=n<=CAP,"prefix size")
    private(folder)
    need({p.name for p in folder.iterdir()}=={slot(i+1) for i in range(n)},
         "unexpected entries, missing or incomplete slot")
    pins=[]
    results=[]
    for i in range(1,n+1):
        out=folder/slot(i)
        wall=parse(read(regular(out/ctl.RESERVE)))["wall_limit_s"]
        current=expected_inputs("arm",runtime,refpin,permit,smokepin,list(pins),wall)
        pin,row=sealed(out,current,ref)
        if check_local:
            marked(current,row["execution_audit"]["permit_sha256"])
        pins.append(pin)
        if include:
            results.append(row["worker"]["report"])
    return pins,results


def atom(folder,filename,data):
    path=folder/filename
    tmp=folder/(filename+".uncommitted")
    need(not path.exists() and not path.is_symlink(),"sealed target already exists")
    write_exclusive(tmp,data)
    need(sha(read(tmp))==anchor(data),"pre-seal byte drift")
    os.link(tmp,path,follow_symlinks=False)
    tmp.unlink()
    fd=os.open(folder,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return sha(read(path))
