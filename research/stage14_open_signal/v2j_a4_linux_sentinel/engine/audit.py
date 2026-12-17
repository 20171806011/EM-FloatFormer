"""Tensor-free private postflight and snapshot bridge; never launches or enables a fit."""
import sys,resource
resource.setrlimit(resource.RLIMIT_AS,(2_999_984_128,)*2)
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from contract import (c,g,lv,ROOT,PROGRAM,fp,parse,read,sha,a3,need,same,private,prereq,prior,number,
                      sealed,smoke_inputs,SMOKE_FILE,atom,external,definition)
import argparse
import json
import os


def combine(reports,pins,refpin,permit):
    n=len(reports)
    need(n in (1,35) and n==len(pins) and len(set(pins))==n,"SENTINEL or COMPLETE35 only")
    endpoints={}
    factorial=None
    for i,report in enumerate(reports,1):
        f=number(i)
        same(report["arm"],definition(i),"arm order")
        row=report["endpoints"][f.endpoint]
        dest=endpoints.setdefault(f.endpoint,dict(slices=row["slices"],full116={},first92={},direct={}))
        same(dest["slices"],row["slices"],"different per-seed inputs")
        need(f.tag not in dest[f.view],"duplicate fitted record")
        dest[f.view][f.tag]=row[f.view][f.tag]
        if report["factorial_reference"] is not None:
            need(factorial is None and i==11,"duplicate or misplaced factorial")
            factorial=report["factorial_reference"]
    need((factorial is not None)==(n==35),"factorial inventory")
    need(not any(endpoints[ep]["full116"] for ep in (c.A,c.P) if ep in endpoints),
         "nonexistent roles")
    return dict(schema="v2j_a4_scoring_input_v1",scope="SENTINEL" if n==1 else "COMPLETE35",
                receipt_sha256=fp(pins),a3_sha256=refpin,a3_permit_sha256=permit,
                endpoints=endpoints,factorial_reference=factorial)


def export(folder,reports,pins,refpin,permit):
    private(folder.parent)
    folder.mkdir(mode=0o700)
    packet=combine(reports,pins,refpin,permit)
    score=atom(folder,"score.json",packet)
    ledger=dict(a3_sha256=refpin,a3_permit_sha256=permit,score_sha256=score,arm_sha256=pins)
    pin=atom(folder,"ledger.json",ledger)
    same(parse(read(folder/"score.json")),packet,"score snapshot drift")
    same(parse(read(folder/"ledger.json")),ledger,"ledger drift")
    return dict(scope=packet["scope"],fit_count=len(reports),updates=len(reports)*1280,
                ledger_sha256=pin,score_sha256=score,receipt_sha256=fp(pins),decision="NO_GO")


def main():
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument("mode",choices=("mock","sentinel","complete35"))
    p.add_argument("--control",type=Path,required=True)
    p.add_argument("--control-sha256",required=True)
    for k in ("reference","ledger","snapshot","packages","wheel"):
        p.add_argument("--"+k,type=Path)
    for k in ("reference-sha256","a3-permit-sha256","arm-bundle-sha256"):
        p.add_argument("--"+k)
    args=p.parse_args()
    for k,v in vars(args).items():
        if isinstance(v,Path):
            setattr(args,k,external(v))
    if args.mode=="mock":
        need(all(v is None for k,v in vars(args).items() if k not in
                 ("mode","control","control_sha256")),"mock paths")
        raw=read(args.control/SMOKE_FILE)
        need(sha(raw)==args.control_sha256,"external mock digest")
        runtime=parse(raw)["reservation"]["input_manifest"]["runtime"]
        same({k:runtime[k] for k in a3.ANCHOR["environment"]},a3.ANCHOR["environment"],"runtime")
        pin,result=sealed(args.control,smoke_inputs(runtime),None)
        need(pin==args.control_sha256,"different mock")
        out=dict(scope="SYNTHETIC_ONLY",control_sha256=pin,passed=True,decision="NO_GO",
                 historical_fits=0,synthetic_steps=1,program_sha256=fp(PROGRAM))
    else:
        need(all(v is not None for v in vars(args).values()),"all independent anchors required")
        ref,rt=prereq(args,args.reference_sha256,args.a3_permit_sha256,args.control_sha256)
        from linux_distribution import installed
        same(installed(args.wheel,args.packages),rt,"different verified postflight runtime")
        os.environ.update(g.ENV)
        sys.path.append(str(args.packages))
        c.bound_sources()
        n=1 if args.mode=="sentinel" else 35
        pins,reports=prior(args.ledger,n,rt,ref,args.reference_sha256,args.a3_permit_sha256,
                         args.control_sha256,check_local=False,include=True)
        need(fp(pins)==args.arm_bundle_sha256,"external ordered arm digest list")
        need(not any(args.snapshot.is_relative_to(p) for p in
             (args.control,args.reference.parent,args.ledger,ROOT)), "separate private snapshot")
        out=export(args.snapshot,reports,pins,args.reference_sha256,args.a3_permit_sha256)
    need("torch" not in sys.modules,"unexpected Torch import")
    print(json.dumps(out,sort_keys=True))


if __name__=="__main__":
    main()
