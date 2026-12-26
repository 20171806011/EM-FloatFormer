"""Build and validate a single private delivery bundle from an explicit allow list."""
import sys,time,zipfile,subprocess,hashlib,tempfile,json,resource
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def call(args,cwd):
    def cap():resource.setrlimit(resource.RLIMIT_CPU,(90,90))
    r=subprocess.run([sys.executable,'-IB',*args],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     timeout=150,preexec_fn=cap)
    if r.returncode:print(r.stdout.decode());raise RuntimeError(args)
    return r.stdout.decode()
if not __debug__:raise SystemExit('Keep assertions')
allow={'A72_D4.pdf','A72_D4_certificate.json','README_zh.md','protocol.json'}
ext={'scripts':{'.py'},'report':{'.typ'},'inputs':{'.json'},'results':{'.json','.csv'},'review':{'.json'},'holdout':{'.json'},'records':{'.json','.log'}}
for folder,suffixes in ext.items():
    for a in (root/folder).iterdir():
        assert a.is_file() and a.suffix in suffixes and not a.is_symlink(),str(a)
        allow.add(str(a.relative_to(root)))
certificate=json.loads((root/'A72_D4_certificate.json').read_bytes())
for n in ('main','B1','B2'):
    assert certificate['cases'][n]==json.loads((root/'results'/(n+'.json')).read_bytes())
assert certificate['frontier']==json.loads((root/'results/frontier.json').read_bytes())
text=''.join(sha(root/f)+'  '+f+'\n' for f in sorted(allow))
(root/'SHA256SUMS').write_text(text)
allow.add('SHA256SUMS')
out=root/'A72_D4_repro.zip'
with zipfile.ZipFile(out,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name in sorted(allow):
        z.write(root/name,'A72_D4/'+name)
with tempfile.TemporaryDirectory(prefix='A72-pack-check-') as tmp:
    with zipfile.ZipFile(out) as z:
        assert z.testzip() is None and len(z.namelist())==len(allow)
        z.extractall(tmp)
    dest=Path(tmp)/'A72_D4'
    for name in allow:assert (dest/name).read_bytes()==(root/name).read_bytes()
    print('Clean extracted ZIP. Exact local bytes:',len(allow))
    print(call(['scripts/reproduce.py'],dest).split('All checks complete')[-1])
    print(call(['scripts/implementation.py'],dest))
    print('CPU before/after clean run included',cpu())
for f in (out,root/'A72_D4.pdf',root/'A72_D4_certificate.json'):
    print(f.name,f.stat().st_size,sha(f))
