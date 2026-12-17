"""Run the exact CPU tests and Lean checker in a clean, temporary build directory."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("PrefixCapacity","DecisionDual","CellLottery","ShiftPlant",
           "KernelBridge","SeedBudget","SeedSynthesis","LossMoments","FixedScore","Geometry","Sharing","Replay")


def invoke(command,work,env):
    r = subprocess.run(command,cwd=work,env=env,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError(f"{command!r} exited {r.returncode}\n{r.stdout}")
    return r.stdout


def compare(filename,content):
    baseline = ROOT/"records"/filename
    if not baseline.is_file():
        raise RuntimeError(f"missing {baseline}")
    if baseline.read_bytes() != content.encode():
        raise RuntimeError(f"replay differs from {baseline}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit-lean", action="store_true",
                        help="print the fresh full Lean log for an independent audit")
    parser.add_argument("--check-only", action="store_true",
                        help="compare the CPU record, then replay kernel without comparing saved log")
    parser.add_argument("--cpu", action="store_true", help="skip all Lean commands")
    args = parser.parse_args()
    env = os.environ.copy()
    env.update(PYTHONHASHSEED="0",PYTHONDONTWRITEBYTECODE="1",LEAN_NUM_THREADS="2")
    def progress(s):
        print(s,file=sys.stderr,flush=True)

    if not args.check_only:
        for line in (ROOT/"SHA256SUMS").read_text().splitlines():
            digest,rel = line.split("  ",1)
            if hashlib.sha256((ROOT/rel).read_bytes()).hexdigest() != digest:
                raise RuntimeError(f"hash mismatch: {rel}")
        progress("SHA256SUMS matched")
    answer = invoke([sys.executable,"-B","oracle.py"],ROOT,env)
    compare("oracle.json",answer)
    progress("Exact rational oracle matched")
    if args.cpu:
        return
    version = invoke(["lean","--version"],ROOT,env)
    if "version 4.36.0," not in version:
        raise RuntimeError("Lean 4.36.0 is required")
    log = [version]
    def run(cmd):
        progress("+ " + " ".join(cmd))
        log.append("+ " + " ".join(cmd) + "\n")
        output = invoke(cmd,work,env)
        log.append(output)
        return output

    with tempfile.TemporaryDirectory(prefix="active-kernel-") as tmp:
        work = Path(tmp)
        # Only dependency paths and freshly built local modules are put first.
        lp = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(work),*lp])
        count = 0
        for module in MODULES:
            src = module+".lean"
            shutil.copyfile(ROOT/src,work/src)
            code = (work/src).read_text()
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",code):
                raise RuntimeError(f"unexpected proof escape in {src}")
            names = re.findall(r"^theorem\s+(\w+)",code,re.MULTILINE)
            prints = re.findall(r"^#print axioms Active\.(\w+)",code,re.MULTILINE)
            if names != prints:
                raise RuntimeError(f"incomplete axiom coverage in {src}")
            output = run(["lean","-j2","--trust=0","-DwarningAsError=true",
                          "-o",module+".olean",src])
            reports = output.splitlines()
            if len(reports) != len(names):
                raise RuntimeError(f"unexpected Lean output for {src}: {output}")
            for name,line in zip(names,reports):
                tag = "'Active."+name+"' "
                if not line.startswith(tag):
                    raise RuntimeError(line)
                if line.endswith("does not depend on any axioms"):
                    continue
                match = re.fullmatch(r"depends on axioms: \[([^\]]*)\]",line[len(tag):])
                if not match or not set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                    raise RuntimeError(line)
            count += len(names)
            run(["leanchecker","-v",module])
            log.append(module+" checked, exit 0\n")
        run(["leanchecker","--fresh","-v","Replay"])
        log.append("Replay including imports checked from a fresh kernel environment, exit 0\n")
        log.append(f"Audited {count} theorem declarations.\n")
    output = "".join(log)
    if args.emit_lean:
        sys.stdout.write(output)
    if not args.check_only:
        compare("lean.txt",output)
    progress(f"Complete: {count} named theorems, all module checks and fresh replay passed")


if __name__ == "__main__":
    main()
