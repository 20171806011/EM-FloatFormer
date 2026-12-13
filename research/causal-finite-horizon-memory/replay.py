from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ["Signal","Words","Marks","Controller","Public","Stationary","Uniform","Physical","Auto","Calendar","Cycle","Roots","Drive","Compile","Gears","Alignment","Packing","Index","Grid","State","Renew","Ride","Frontier","Private","Stairs","Discount","Projection","Flow","MarkovPrice","Proxy","PrivateLower","Bands","Segments","Neutral","Reload","Escape","Tapes","Simultaneous","Recur","Loops","Envelope","Dual","Window","Passage","Taboo","Elimination","FirstHit","Testing","Scaled","ExpRows","Charges","Hazard","Spend","Survival","FiniteTape","ScaleLaw","Replay"]
WHITELIST = {"propext","Classical.choice","Quot.sound"}

def call(cmd,here,env):
    print("+"," ".join(cmd),file=sys.stderr,flush=True)
    pr=subprocess.run(cmd,cwd=here,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if pr.returncode:
        raise RuntimeError(pr.stdout)
    return pr.stdout

def run():
    p=argparse.ArgumentParser()
    p.add_argument("--cpu",action="store_true",help="skip kernel checks")
    p.add_argument("--fresh",action="store_true",help="also recheck all transitive imports")
    p.add_argument("--emit-lean",action="store_true",help="rebuild just the Lean record, printing to stdout")
    args=p.parse_args()
    env=os.environ.copy()
    if not args.emit_lean:
        for row in (ROOT/"SHA256SUMS").read_text().splitlines():
            sha,rel=row.split("  ",1)
            if hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()!=sha:
                raise RuntimeError("hash mismatch: "+rel)
        answer=call([sys.executable,"-B","oracle.py"],ROOT,env)
        if answer.encode()!=(ROOT/"EXACT.json").read_bytes():
            raise RuntimeError("oracle mismatch")
        print("Hashes and exact CPU record matched.",file=sys.stderr)
    if args.cpu: return
    log=call(["lean","--version"],ROOT,env)
    if "version 4.36.0," not in log: raise RuntimeError(log)
    n=0
    with tempfile.TemporaryDirectory(prefix="horizon-check-") as tmp:
        d=Path(tmp)
        env["LEAN_PATH"]=os.pathsep.join([tmp]+[str(Path(v).resolve()) for v in env.get("LEAN_PATH","").split(os.pathsep) if v])
        for m in MODULES:
            source=m+".lean"
            shutil.copyfile(ROOT/source,d/source)
            code=(d/source).read_text()
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",code):
                raise RuntimeError("proof escape: "+source)
            names=re.findall(r"^theorem (\w+)",code,re.M)
            checked=re.findall(r"^#print axioms (Marginal\.(?:Horizon\.)?\w+)",code,re.M)
            if [v.split(".")[-1] for v in checked]!=names: raise RuntimeError(source)
            output=call(["lean","-j2","--trust=0","-DwarningAsError=true","-o",m+".olean",source],d,env)
            if len(output.splitlines())!=len(names): raise RuntimeError(output)
            for name,line in zip(checked,output.splitlines()):
                head="'"+name+"' "
                if not line.startswith(head): raise RuntimeError(line)
                if line.endswith("does not depend on any axioms"): continue
                m0=re.fullmatch(r"depends on axioms: \[([^\]]+)\]",line[len(head):])
                if not m0 or not set(m0.group(1).split(", "))<=WHITELIST: raise RuntimeError(line)
            n+=len(names)
            log+=output+call(["leanchecker","-v",m],d,env)+m+" checked, exit 0\n"
        log+=str(n)+" named declarations checked.\n"
        if args.emit_lean:
            print(log,end="",flush=True)
        elif log.encode()!=(ROOT/"LEAN.txt").read_bytes():
            raise RuntimeError("Lean log mismatch")
        print(str(n)+" named declarations and all module replays passed.",file=sys.stderr,flush=True)
        if args.fresh:
            print(call(["leanchecker","--fresh","-v","Replay"],d,env),file=sys.stderr,end="")
            print("Fresh recheck of all imports passed, exit 0.",file=sys.stderr)
if __name__=="__main__":
    run()
