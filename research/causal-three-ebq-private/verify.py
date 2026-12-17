"""Replay only the frozen private-coin companion. No external data or network."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
LEAN='PrivateEBQ'
SRC=LEAN+'.lean'
REC=ROOT/'records'
LOCK='11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5'


def need(ok,reason):
    if not ok:
        raise SystemExit('FAIL: '+str(reason))


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def verify_list(file,base):
    paths=set()
    for line in file.read_text().splitlines():
        digest,sep,name=line.partition('  ')
        need(sep and name and name not in paths and
             not Path(name).is_absolute() and '..' not in Path(name).parts,name)
        need(sha(base/name)==digest,name)
        paths.add(name)
    return paths


def run(argv,cwd=ROOT,env=None):
    p=subprocess.run(argv,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode!=0:
        sys.stderr.buffer.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def cpu():
    paths=verify_list(ROOT/'SHA256SUMS',ROOT)
    allpaths=list(ROOT.rglob('*'))
    need(not any(p.is_symlink() for p in allpaths),'symlink')
    need({str(p.relative_to(ROOT)) for p in allpaths if p.is_file()}==paths|{'SHA256SUMS'},
         'file set')
    print('sealed',len(paths),sha(ROOT/'SHA256SUMS'),flush=True)
    raw=run([sys.executable,'-B','-I','-S','exact.py'])
    need(raw==(REC/'exact.json').read_bytes(),'CPU trace')
    data=json.loads(raw)
    src=(ROOT/SRC).read_text()
    need(not re.search(r'\b(?:axiom|sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b',
                       src),'source inspection')
    thms=re.findall(r'^theorem (\w+)',src,re.M)
    need(len(thms)==len(set(thms))==23,'statement count')
    need(re.findall(r'^#print axioms PrivateEBQ\.(\w+)$',src,re.M)==thms,'audit list')
    log=(REC/'axioms.txt').read_text().splitlines()
    need(len(log)==len(thms),'logged statements')
    for t,line in zip(thms,log):
        m=re.fullmatch(r"'PrivateEBQ\.(\w+)' depends on axioms: \[(.+)\]",line)
        need(m and m[1]==t and set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'},t)
    need((REC/'checker.txt').read_bytes()==b'replaying PrivateEBQ\n','checker record')
    print('CPU exact:',data['dual']['total'],'latent atoms:',data['construction']['atoms'],
          'archived statements:',len(log),flush=True)


def lean():
    need(os.environ.get('M2_TOOLS'),'set M2_TOOLS to the toolchain directory')
    tools=Path(os.environ['M2_TOOLS']).resolve()
    binpath=tools/'lean-4.36.0-linux/bin'
    mathlib=tools/'mathlib4'
    need(sha(mathlib/'lake-manifest.json')==LOCK,'Mathlib lockfile')
    imports=verify_list(REC/'imports.sha256',mathlib)
    direct={s.replace('.','/')+'.lean' for s in
            re.findall(r'^import (\S+)$',(ROOT/SRC).read_text(),re.M)}
    need(imports==direct and len(imports)==6,'direct import set')
    with tempfile.TemporaryDirectory(prefix='three-private-') as tmp:
        shutil.copyfile(ROOT/SRC,Path(tmp)/SRC)
        dirs=[tmp]+[str(x) for x in sorted(mathlib.glob('.lake/packages/*/.lake/build/lib/lean'))]
        dirs.append(str(mathlib/'.lake/build/lib/lean'))
        env=dict(os.environ,PATH=str(binpath)+os.pathsep+os.environ['PATH'],
                 LEAN_PATH=os.pathsep.join(dirs),LEAN_NUM_THREADS='1')
        version=run([binpath/'lean','--version'],tmp,env)
        need(b'version 4.36.0,' in version and
             b'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,'Lean revision')
        print(version.decode().strip(),flush=True)
        a=run([binpath/'lean','-j1','-t0','-DwarningAsError=true','-o',LEAN+'.olean',SRC],
              tmp,env)
        need(a==(REC/'axioms.txt').read_bytes(),'new axiom output')
        c=run([binpath/'leanchecker','-v',LEAN],tmp,env)
        need(c==(REC/'checker.txt').read_bytes(),'new checker output')
        print('fresh Lean 4 replay OK: 23 statements, dependencies reused',flush=True)


if __name__=='__main__':
    need(sys.version_info>=(3,10),'Python 3.10+')
    need(sys.argv[1:] in ([],['--cpu']),'usage: python3 -B verify.py [--cpu]')
    cpu()
    if len(sys.argv)==1:
        lean()
