#!/usr/bin/env python3
import hashlib,os,re,shutil,subprocess,tempfile
from pathlib import Path
p=Path(__file__).resolve().parent
D=lambda f:hashlib.sha256(Path(f).read_bytes()).hexdigest()
assert __debug__
pins={'lean':'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
      'leanchecker':'2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798'}
for b,h in pins.items():
 path=shutil.which(b)
 if path is None or D(path)!=h:raise RuntimeError('Need Lean 4.36.0 official linux-x86_64 binaries: '+b)
code=(p/'SelectedNull.lean').read_text()
assert code.startswith('import Init.Data.List.MinMax\n') and not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|partial)\b',code)
names=re.findall(r'^theorem (\w+)',code,re.M); assert len(names)==13 and len(set(names))==len(names)
with tempfile.TemporaryDirectory() as s:
 dst=Path(s);(dst/'SelectedNull.lean').write_text(code)
 env=dict(PATH=os.environ['PATH'],LEAN_PATH='.',LEAN_NUM_THREADS='1',LC_ALL='C.UTF-8')
 def run(*cmd):
  c=subprocess.run(cmd,cwd=dst,env=env,text=True,capture_output=True,timeout=180)
  print(' '.join(cmd),'exit',c.returncode,flush=True)
  if c.returncode:raise RuntimeError(c.stdout+c.stderr)
  return c.stdout.strip()
 a=('lean','-j1','--trust=0','-DwarningAsError=true')
 print(run('lean','--version'))
 assert not run(*a,'-o','SelectedNull.olean','SelectedNull.lean')
 (dst/'Axioms.lean').write_text('import SelectedNull\n'+''.join('#print axioms SelectedNull.'+n+'\n' for n in names))
 for name,line in zip(names,run(*a,'Axioms.lean').splitlines(),strict=True):
  print(line);prefix=f"'SelectedNull.{name}'"
  if line==prefix+' does not depend on any axioms':continue
  header=prefix+' depends on axioms: ['
  assert line.startswith(header) and line.endswith(']')
  assert set(line[len(header):-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
 run('leanchecker','-v','SelectedNull')
 run('leanchecker','--fresh','-v','SelectedNull')
print('PASS')
