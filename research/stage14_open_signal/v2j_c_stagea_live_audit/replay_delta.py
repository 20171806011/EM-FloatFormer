"""Cold offline replay of A/B/C/E4 public code; no private G2 access or GPU."""
import argparse
from hashlib import sha256
from importlib.util import find_spec
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/"v2j_c4b_ready"
LOCK="a733130203db21178842ac0b27c4f95652f7401bc841c0c54b7ebaa3491e7d33"


def need(x, why):
    if not x:
        raise ValueError(why)


def manifest(base, pinned=None):
    file=base/"SHA256SUMS"
    body=file.read_bytes()
    if pinned:
        need(sha256(body).hexdigest()==pinned,"wrong pinned baseline manifest")
    paths=set()
    for line in body.decode("ascii").splitlines():
        m=re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)",line)
        need(m is not None,"bad manifest line")
        sig, rel=m.groups()
        name=Path(rel)
        need(not name.is_absolute() and ".." not in name.parts and rel not in paths
             and rel!="SHA256SUMS","bad input path")
        path=base
        for part in name.parts:
            path=path/part
            need(not path.is_symlink(),"linked input")
        need(path.is_file() and sha256(path.read_bytes()).hexdigest()==sig,"file drift: "+rel)
        paths.add(rel)
    seen={p.relative_to(base).as_posix() for p in base.rglob("*") if p.is_file() or p.is_symlink()}
    need(seen==paths|{"SHA256SUMS"},"extra or missing file in frozen package")
    return len(paths)


def replay(out,cpu):
    this=manifest(HERE)
    frozen=manifest(BASE,LOCK)
    code_source={p.relative_to(HERE).as_posix():sha256(p.read_bytes()).hexdigest()
                 for p in sorted(HERE.rglob("*.py"))}
    source_sha256=sha256(json.dumps(code_source,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    out=out.resolve()
    need(not out.is_relative_to(HERE) and not out.is_relative_to(BASE),"fresh external output only")
    out.mkdir(mode=0o700,exist_ok=False)
    progress=[]

    def run(label,argv,*,exit=0,comp=None,tests=False):
        home=out/label
        home.mkdir(mode=0o700)
        env=dict(PATH=os.defpath,LC_ALL="C.UTF-8",HOME=str(home),TMPDIR=str(home),TORCHINDUCTOR_CACHE_DIR=str(home/"torch-cache"),
                 HF_HUB_OFFLINE="1",HF_HUB_DISABLE_IMPLICIT_TOKEN="1",HF_HUB_DISABLE_TELEMETRY="1",
                 CUDA_VISIBLE_DEVICES="",TOKENIZERS_PARALLELISM="false",OMP_NUM_THREADS="1",
                 OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1")
        p=subprocess.run(argv,cwd=home,env=env,capture_output=True,timeout=900,check=False)
        (home/"stdout").write_bytes(p.stdout)
        (home/"stderr").write_bytes(p.stderr)
        detail=dict(name=label,exit=p.returncode)
        progress.append(detail)
        (out/"progress.json").write_text(json.dumps(progress,sort_keys=True)+"\n")
        need(p.returncode==exit,"unexpected exit: "+label)
        if tests:
            m=re.search(rb"Ran (\d+) tests?",p.stderr)
            need(m is not None and p.stderr.rstrip().endswith(b"OK"),"test evidence: "+label)
            detail["tests"]=int(m[1])
        if comp:
            need((HERE/comp).read_bytes()==p.stdout,"wrong output: "+label)
            detail["exact_fixture_receipt"]=True
        return p.stdout

    std=[sys.executable,"-I","-B","-S"]
    local=[sys.executable,"-I","-B"]
    cpu=[str(cpu.absolute()),"-I","-B"]
    launch=json.loads(run("unbound",[*std,HERE/"coordinator.py","--web"],exit=78))
    need(launch["actual_gpu_evidence_linked"] is False and launch["runtime_requested"] is False
         and launch["stage_A"]=="NOT_EVALUATED","unbound entry claim")
    run("baseline-mocks",[*std,HERE/"audit_bound.py",BASE],comp="mock-qa-stdlib.json")
    if find_spec("cryptography") is not None:
        run("coordinator-local-signatures",[*local,HERE/"test_coordinator.py"],tests=True)
    run("A-mode",[*std,HERE/"a_input_closure/test_binding.py"],tests=True)
    run("B-static-ledger",[*std,HERE/"b/pin_ledger.py",BASE/"e1"],comp="b/expected_ledger.json")
    run("B-oracle-structural",[*std,HERE/"b/test_oracle.py"],comp="b/metadata_checks.json")
    b=run("B-capture-cpu",[*cpu,HERE/"b/test_capture.py",BASE],comp="b/capture_checks.json")
    (out/"b-cpu-observation.sha256").write_text(sha256(b).hexdigest()+"\n")
    code="import sys,unittest; sys.path[:0]=sys.argv[1:3]; sys.argv=sys.argv[:1]+sys.argv[3:]; unittest.main(module=None,argv=sys.argv)"
    run("C-contract-and-CPU-doubles",[*cpu,"-c",code,HERE,BASE,"c.test_contract","c.test_cpu"],tests=True)
    need(this==manifest(HERE) and frozen==manifest(BASE,LOCK),"files changed during replay")
    answer=dict(status="PUBLIC_CPU_REPLAY_ONLY",actual_GPU_work=False,private_G2_replayed_by_this_entry=False,
                real_4b_loaded=False,accounting_verified=False,stage_A="NOT_EVALUATED",
                unchanged_baseline_files=frozen,verified_follow_on_files=this,
                independent_code_sha256=source_sha256,
                b_cpu_stdout_sha256=sha256(b).hexdigest(),steps=progress)
    content=json.dumps(answer,sort_keys=True,indent=2)+"\n"
    (out/"redacted.json").write_text(content)
    print(content,end="")


if __name__=="__main__":
    ap=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--cpu-python",type=Path,required=True)
    opt=ap.parse_args()
    replay(opt.out,opt.cpu_python)
