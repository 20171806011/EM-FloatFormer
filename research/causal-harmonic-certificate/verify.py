"""Local read-only release replay. Python >=3.10, offline."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE=Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def require(flag, msg):
    if not flag: raise SystemExit('FAIL '+str(msg))
def run(argv,wd,env=None):
    cp=subprocess.run(argv,cwd=wd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if cp.returncode:
        sys.stderr.buffer.write(cp.stdout)
        raise SystemExit(cp.returncode)
    return cp.stdout

def seals():
    entries={}
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, sep, name=line.partition('  ')
        require(name and sep and name not in entries and re.fullmatch('[0-9a-f]{64}',digest),line)
        entries[name]=digest
    paths=list(HERE.rglob('*'))
    require(not any(p.is_symlink() for p in paths),'link in package')
    require({str(p.relative_to(HERE)) for p in paths if p.is_file()}==set(entries)|{'SHA256SUMS'},'inventory')
    for name,digest in entries.items():
        require(sha(HERE/name)==digest,name)
    require(entries['CONTRACT.md']=='b0af1253e4833c8452e424d2e892a76bc0e612435c37ee8ce3ada3d00ea3fc48','contract')
    print('inventory OK:',len(entries),'sealed files; SHA256SUMS',sha(HERE/'SHA256SUMS'),flush=True)

def cpu():
    source=(HERE/'Harmonic.lean').read_text()
    require(not re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',source),'source guard')
    names=re.findall(r'^theorem (\w+)',source,re.M)
    require(len(names)==len(set(names))==55,'theorem count')
    require(re.findall(r'^#print axioms Harmonic\.(\w+)$',source,re.M)==names,'axiom queries')
    logs=(HERE/'records/axioms.txt').read_text().splitlines()
    require(len(logs)==len(names),'number of axioms reports')
    for name,text in zip(names,logs):
        m=re.fullmatch(r"'Harmonic\.(\w+)' depends on axioms: \[(.+)\]",text)
        require(m and m[1]==name and set(m[2].split(', '))<={'Classical.choice','propext','Quot.sound'},text)
    require((HERE/'records/checker.txt').read_bytes()==b'replaying Harmonic\n','checker report')
    data=run([sys.executable,'-I','-B','exact.py'],HERE)
    require(data==(HERE/'records/exact.json').read_bytes(),'exact trace')
    r=json.loads(data)
    print('CPU exact OK:',sum(x['pairs'] for x in r['sweep']),'frequency pairs at fixed errors;',
          sum(r['eight']['partition_counts']['all']),'partitions;',
          len(r['sharpness']),'asymptotic checks; 55 logged axiom sets',flush=True)

def lean():
    base=os.environ.get('M2_TOOLS')
    require(base,'set M2_TOOLS as in VERIFY.md')
    tools=Path(base).resolve()
    ml=tools/'mathlib4'
    require(sha(ml/'lake-manifest.json')=='11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5','Mathlib lockfile')
    for line in (HERE/'records/imports.sha256').read_text().splitlines():
        digest,name=line.split('  ',1)
        require(sha(ml/name)==digest,name)
    bindir=tools/'lean-4.36.0-linux/bin'
    with tempfile.TemporaryDirectory(prefix='harmonic-') as work:
        deps=[work]+[str(x) for x in sorted(ml.glob('.lake/packages/*/.lake/build/lib/lean'))]+[str(ml/'.lake/build/lib/lean')]
        env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':os.pathsep.join(deps),
             'PATH':str(bindir)+os.pathsep+os.environ['PATH']}
        shutil.copyfile(HERE/'Harmonic.lean',Path(work)/'Harmonic.lean')
        version=run([bindir/'lean','--version'],work,env)
        require(b'version 4.36.0,' in version and b'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,'Lean version')
        print(version.decode().strip(),flush=True)
        report=run([bindir/'lean','-j1','-t0','-DwarningAsError=true','-o','Harmonic.olean','Harmonic.lean'],work,env)
        require(report==(HERE/'records/axioms.txt').read_bytes(),'fresh axioms')
        checker=run([bindir/'leanchecker','-v','Harmonic'],work,env)
        require(checker==(HERE/'records/checker.txt').read_bytes(),'fresh replay')
    print('Lean OK: fresh Harmonic only, 55 theorems; imports reused; leanchecker output matches')

if __name__=='__main__':
    require(sys.version_info>=(3,10),'Python >=3.10')
    require(sys.argv[1:] in ([],['--cpu']),'usage: python3 -B verify.py [--cpu]')
    seals()
    cpu()
    if len(sys.argv)==1:lean()

