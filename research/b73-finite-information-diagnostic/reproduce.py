"""Recompute without changing any published table. Python 3.12, standard library only."""
import hashlib,json,os,shutil,subprocess,sys,tempfile,time
from pathlib import Path
base=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert __debug__,"Do not disable assertions."
assert sys.version_info>=(3,10)
if (base/'SHA256SUMS').exists():
    manifest=(base/'SHA256SUMS').read_text().splitlines()
    for line in manifest:
        s,name=line.split('  ',1)
        assert digest(base/name)==s,('hash differs',name)
    print('Checked',len(manifest),'archived hashes.',flush=True)
start=time.monotonic()
scripts=['exact.py','audit.py','continuum.py','sensitivity.py','rational.py','check_rows.py']
with tempfile.TemporaryDirectory(prefix='B73-F1-') as work:
    p=Path(work)
    shutil.copytree(base/'freeze',p/'freeze')
    for name in scripts:shutil.copy2(base/name,p/name)
    for name in scripts:
        extra=['--compare'] if name=='audit.py' else []
        cmd=[sys.executable,'-B',name,*extra]
        env=dict(os.environ);env.pop('PYTHONOPTIMIZE',None)
        subprocess.run(cmd,cwd=p,check=True,timeout=90,env=env)
    expected=sorted(q.relative_to(base) for name in ['qa','results'] for q in (base/name).glob('*') if q.is_file())
    actual=sorted(q.relative_to(p) for name in ['qa','results'] for q in (p/name).glob('*') if q.is_file())
    assert actual==expected
    failures=[str(x) for x in expected if digest(p/x)!=digest(base/x)]
    if failures:raise RuntimeError('Byte mismatch: '+','.join(failures))
    print('PASS',len(actual),'recomputed CSV/JSON files are byte-identical. Wall seconds',round(time.monotonic()-start,3))
