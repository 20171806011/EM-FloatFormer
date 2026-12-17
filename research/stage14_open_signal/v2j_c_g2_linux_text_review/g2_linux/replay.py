"""Replay the locked Linux diagnostic twice in sequential new processes."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sys

HERE=Path(__file__).resolve().parent
if not __package__:
    sys.path.insert(0,str(HERE))
from linux_binding import HIST_U, LABEL, LINUX_U, MODES, need
from probe import PAGES


def cold(work, a, n):
    job=work/f"cold-{n}"
    job.mkdir(mode=0o700)
    for name in ("home","tmp","cache"):
        (job/name).mkdir(mode=0o700)
    env=os.environ.copy()
    env.update(HOME=str(job/"home"),TMPDIR=str(job/"tmp"),XDG_CACHE_HOME=str(job/"cache"),
               HF_HOME=str(job/"cache"),PYTHONNOUSERSITE="1",PYTHONDONTWRITEBYTECODE="1")
    cmd=[str(a.python),"-I","-B",str(HERE/"probe.py")]
    if a.thin:
        cmd.append("--thin")
    for k in ("a_package","project_src","prior","cache","parent_host","scipy_wheel"):
        cmd.extend(("--"+k.replace("_","-"),str(getattr(a,k))))
    r=subprocess.run(cmd,cwd=job,env=env,capture_output=True,timeout=180,check=False)
    (job/"receipt.json").write_bytes(r.stdout)
    # Error texts from the interpreter are intentionally not persisted.
    if r.returncode != 0:
        try:
            safe=json.loads(r.stdout)
            label=safe.get("error_type","unknown_failure")
        except ValueError:
            label=f"rc_{r.returncode}"
        raise ValueError(f"COLD_WORKER_{n}_STOPPED_{label}")
    need(not r.stderr or a.thin,"UNEXPECTED_WORKER_STDERR")
    return r.stdout


def assert_fields(raw, thin):
    d=json.loads(raw)
    need(d["reference"]==LABEL and d["status"]=="LINUX_CPU_DIAGNOSTIC_OBSERVED"
         and d["stage_C"]=="NOT_EVALUATED" and d["gpu"] is False and d["model4b_loaded"] is False
         and d["passed_production_binding"] is False and d["native_run"] is False
         and d["cu"]==0 and d["optimizer_steps"]==0,"SCOPE_DRIFT")
    need(d["historical_U_sha256"]==HIST_U and d["diagnostic_U_sha256"]==LINUX_U and
         {r["u_used_by_g2"]["sha256"] for r in d["generation"].values()}=={LINUX_U},"WRONG_U")
    i=d["integration"]
    need(i["paired_mode_slots"]==12 and i["parity_measurements"]==24
         and i["claimed_historical_equivalence"] is False and i["bound_signal_calls"]==17
         and i["parity_W_calls"]=={"original_full":4,"bound_full":4,"cuts":0}
         and i["original_windows_guard_rejections_before"]==i["original_windows_guard_rejections_after"]==3,
         "PAIRING_SCOPE")
    need(tuple(row["pages"] for row in i["pages"])==PAGES
         and all(row["main_encoder_calls"]==1 and row["W"]["exact_closed_form_bytes"] is True
                 and row["full_state_frozen"] is True and set(row["exact_original_parity_modes"])==set(MODES)
                 for row in i["pages"]),"ORDER_OR_W")
    need((i["supplementary_thin_host"] is not None) == thin,"THIN_RECEIPT")
    return d


if __name__=="__main__":
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("python","a-package","project-src","prior","cache","parent-host","scipy-wheel","out"):
        p.add_argument("--"+k,required=True,type=Path)
    p.add_argument("--thin",action="store_true")
    a=p.parse_args()
    need(all(v.is_absolute() for v in vars(a).values() if isinstance(v,Path)),"ABSOLUTE_PATHS")
    a.out.mkdir(mode=0o700,exist_ok=False)
    r=cold(a.out,a,1)
    one=assert_fields(r,a.thin)
    v=cold(a.out,a,2)
    two=assert_fields(v,a.thin)
    need(r==v and one==two,"COLD_BYTES_DIFFER")
    summary=dict(status="TWO_INDEPENDENT_CPU_PROCESSES_IDENTICAL",reference=LABEL,
                 exact_receipt_sha256=sha256(r).hexdigest(),independent_processes=2,
                 bound_original_parities=12,strict_windows_guard_rejected=True,stage_C="NOT_EVALUATED",
                 native_run=False,gpu=False,cu=0,optimizer_steps=0)
    report=json.dumps(summary,indent=2,sort_keys=True)+"\n"
    (a.out/"summary.json").write_text(report)
    print(report,end="")
