#!/usr/bin/env python3
"""One-shot and replay-only driver. Run as python3 -I -B custodian.py ... .
All sensitive custody state is external to the public archive.
"""
import os,resource,sys,time
CAP=2_999_984_128
resource.setrlimit(resource.RLIMIT_AS,(CAP,CAP))
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
if resource.getrlimit(resource.RLIMIT_AS)!=(CAP,CAP):
    raise RuntimeError("AS_LIMIT")
os.umask(0o077)
os.environ.update({"OMP_NUM_THREADS":"1","MKL_NUM_THREADS":"1","OPENBLAS_NUM_THREADS":"1",
                   "MALLOC_ARENA_MAX":"2","OMP_STACKSIZE":"1M"})
from pathlib import Path
import json, hashlib, secrets, signal, argparse
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE))
import numpy as np
import challenge as ch
from challenge import sha,need
from grading import ARMS,canon,inventory,score,verdict
from processes import Chain,counts_gate,trial
PINS={"detector_lock.json":"20e612bc21c67adcab49c5b25c57187bd534390f0007e018d8c28b0e78986db0",
      "detector_dev.json":"1b9a9f6a72810ba171ede58cdadb78670f8803dde455656aa42c5bd5d51a475d",
      "dev_origins.json":"04eb3b7299e9cdd59e2cd6338af50f258ce111b96e3d3b730fc073b15c881778",
      "public_decoder.py":"6b9b7e4c262aa7b8d5f91e2a4d16df14c29fae256c23ac9ad3056da8b4758252"}
OWN=("custodian.py","challenge.py","grading.py","processes.py","test_custodian.py",
     "BLIND_PRELOCK.md","SOURCES.md")
def verified():
    fetch=lambda k:(BASE/k).read_bytes()
    for name,h in PINS.items(): need(sha(fetch(name))==h,"PIN")
    lock=json.loads(fetch("detector_lock.json"))
    for name,h in lock.items(): need(sha(fetch(name))==h,"DEV_FILE")
    dev=json.loads(fetch("detector_dev.json"))
    origins=json.loads(fetch("dev_origins.json"))
    need(dev["lock_sha256"]==PINS["detector_lock.json"] and dev["status"]=="PASS_DEVELOPMENT_PROXY"
         and len(dev["page_rows"])==6 and all(r["raw_ok"] and r["match"] for r in dev["page_rows"])
         and dev["twin_swap"]==[True]*3 and dev["dev_origins"]==origins
         and len(set(origins))==6, "DEVELOPMENT")
    return dict(lock,**PINS,**{k:sha(fetch(k)) for k in OWN}), set(origins)

def rho_v0():
    b=(BASE/"public_decoder.py").read_bytes()
    need(sha(b)==PINS["public_decoder.py"],"SCALAR_HASH")
    ns={"__name__":"legacy_scalar"}
    exec(compile(b,"public_decoder.py","exec"),ns)
    return ns["read_ref"]

def handle_alarm(*_): raise RuntimeError("WALL_TIMEOUT")
def run(seed,origins,lock,chain,mode):
    wall=time.monotonic_ns()
    start=time.process_time_ns()
    report={"type":mode,"seed_commitment_sha256":sha(seed),"freeze_sha256":sha(canon(lock).encode()),
            "real_G2":False,"real_receiver":False,"signal":"synthetic periodic BPSK and continuous QPSK",
            "main":"analytic proxy; 64 data rows and 52 zero rows","CU":0,"GPU":False,"training":False,
            "scope":{"independent_source_draws":9,"paired_draws":5,"independent_control_draws":4,
                     "captures":14,"raw_cells":56,"ref_questions_per_page":4,"orders_per_method":2,
                     "decisions_per_method":112,"positive_per_method":72,"negative_per_method":40,
                     "planned_main_encodes":14,"planned_reference_encodes":224},
            "py":sys.version.split()[0],"np":np.__version__,"as_hard_B_per_process":CAP,
            "children":{},"protocol_stops":0,"completed_decisions":0}
    signal.signal(signal.SIGALRM,handle_alarm); signal.alarm(360)
    try:
        pages=ch.build(seed,rho_v0())
        need(not ({sha(p.raw) for p in pages} & origins),"OVERLAP_DEV")
        report["development_origins_compared"]=len(origins)
        report["development_capture_collisions"]=0
        report["power_and_physical_swap_pairs"]=5
        report["scalar_rho_all_one_bitlevel"]=True
        report["gauge_and_distinct_reference_checks"]=True
        report["all_samples_nonzero"]=True
        ok,raw=ch.adjudicate(pages)
        report["raw"]=raw
        need(ok,"RAW_UNRESOLVED")
        mainhash,bankhash,rows,repeats=trial(pages,lock,report["children"],chain)
        need(chain.n==756,"JOURNAL_TOTAL")
        counts_gate(report["children"])
        table=inventory(pages,mainhash,bankhash,rows)
        report["completed_decisions"]=len(table)
        report["frequency_of_highest_raw64_repeated_row_counts"]=repeats
        report["gauge_identical_and_all_AB_C_distinct_banks"]=True
        same=sum(mainhash[2*i]==mainhash[2*i+1] for i in range(5))
        report["byte_identical_twin_packets"]=same
        report["arms"]=graded={arm:{k:score(arm,k,pages,table) for k in ch.DEN} for arm in ARMS}
        report["verdict"]=verdict(graded,max(repeats["twins"]))
        report["status"]="COMPLETED_SYNTHETIC_ONLY"
    except Exception as exc:
        reason=str(exc)
        report["status"]="STOP_UNRESOLVED"
        report["protocol_stops"]=1
        report["guard"]=(reason if reason.isupper() and reason.replace("_","").isalnum()
                         and len(reason)<64 else type(exc).__name__)
        report["received_before_stop"]=sum(report["children"].get(a,{}).get("complete_requests",0) for a in ARMS)
    finally:
        signal.alarm(0)
        report["journal"]={"links":chain.n,"final_digest":chain.mac.hex()}
        report["wall_ns"]=time.monotonic_ns()-wall
        report["custodian_cpu_ns"]=time.process_time_ns()-start
        report["custodian_peak_rss_KiB"]=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        report["cpu_us_estimate_in_loop"]=round(report["custodian_cpu_ns"]/1000)+sum(
            x.get("cpu_kernel_us",0)+x.get("cpu_user_us",0) for x in report["children"].values())
    return report

def publish(x):
    print(json.dumps(x,indent=2,sort_keys=True,allow_nan=False))
def main():
    par=argparse.ArgumentParser(description=__doc__)
    g=par.add_mutually_exclusive_group(required=True)
    g.add_argument("--manifest",action="store_true",help="verify locked files with no data draw")
    g.add_argument("--prepare",type=Path,help="new, private directory outside archive")
    g.add_argument("--confirm",type=Path,help="one attempt from a prepared directory")
    g.add_argument("--replay",action="store_true",help="new deterministic fixture, NOT the locked cohort")
    args=par.parse_args()
    lock,origins=verified()
    h=sha(canon(lock).encode())
    if args.manifest:
        publish({"files":lock,"freeze_sha256":h})
        return 0
    if args.replay:
        seed=hashlib.sha256(b"PUBLIC UNRELATED DOCUMENTATION REPLAY / no confirmatory value").digest()
        out=run(seed,origins,lock,Chain(seed),"PUBLIC_REPLAY_ONLY")
    else:
        state=(args.prepare or args.confirm).absolute()
        need(not state.resolve().is_relative_to(BASE),"PRIVATE_LOCATION")
        if args.prepare:
            state.mkdir(mode=0o700,exist_ok=False)
            seed=secrets.token_bytes(32)
            receipt={"seed_commitment_sha256":sha(seed),"freeze_sha256":h}
            (state/"custody").write_bytes(seed)
            (state/"receipt").write_text(canon(receipt))
            publish(receipt)
            return 0
        need(state.stat().st_uid==os.getuid() and state.stat().st_mode&0o077==0,"PRIVATE_MODE")
        seed=(state/"custody").read_bytes()
        need(len(seed)==32 and json.loads((state/"receipt").read_text())==
             {"seed_commitment_sha256":sha(seed),"freeze_sha256":h},"LOCK_CHANGED")
        with (state/"one_attempt").open("x") as log:
            out=run(seed,origins,lock,Chain(seed,log),"LOCKED_SYNTHETIC_ONLY")
        (state/"aggregate").write_text(canon(out))
    publish(out)
    return 0 if out["status"]=="COMPLETED_SYNTHETIC_ONLY" else 2
if __name__=="__main__":
    raise SystemExit(main())
