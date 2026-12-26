"""从干净临时副本复算并逐字节比较，不改原包。可选现有理论 A 的 EMFA_exact.py 路径。"""
import hashlib, json, subprocess, sys, tempfile, shutil, time, resource, argparse
from pathlib import Path
if not __debug__: raise SystemExit('不能关闭断言')
base=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('--theory',type=Path)
option=ap.parse_args()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime+time.process_time()
def invoke(p,cmd):
    before=cpu()
    def cap():resource.setrlimit(resource.RLIMIT_CPU,(90,90))
    x=subprocess.run([sys.executable,'-IB','scripts/'+cmd[0]+'.py',*cmd[1:]],cwd=p,check=True,timeout=180,preexec_fn=cap)
    print('CPU',cmd[0],round(cpu()-before,6),flush=True)
invoke(base,['verify'])
with tempfile.TemporaryDirectory(prefix='A72-replay-') as tmp:
    p=Path(tmp)
    for f in ('scripts','holdout','records'):shutil.copytree(base/f,p/f)
    shutil.copy2(base/'protocol.json',p/'protocol.json')
    for f in ('results','inputs','review'):(p/f).mkdir()
    args=['run','replay']
    if option.theory is not None: args+=['--theory',str(option.theory.resolve())]
    invoke(p,args)
    invoke(p,['frontier'])
    invoke(p,['tables'])
    invoke(p,['verify'])
    checks={}
    for folder in ('results','inputs','review'):
        for file in (base/folder).iterdir():
            if file.name=='theory_a.json' and not option.theory:continue
            rel=file.relative_to(base)
            assert (p/rel).is_file() and sha(file)==sha(p/rel),str(rel)
            checks[str(rel)]=sha(file)
    print('byte identical',len(checks),'files')
    print('archived solver rerun',bool(option.theory))
print('total CPU',cpu())
