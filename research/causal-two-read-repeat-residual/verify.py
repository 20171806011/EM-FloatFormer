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
    require(entries['CONTRACT.md']=='43682f1b8eda8e8fd22513967f2f4ea50d6983b96fa5f7a9c28443f495e9fbfc','contract')
    require(entries['records/parent-cuts.json']=='6d7efa6379db0f37ef36ccda872dbb90dfbd29d2729e2bec93b7cc1be1779e41','input')
    print('inventory OK:',len(entries),'sealed files; SHA256SUMS',sha(HERE/'SHA256SUMS'),flush=True)

def cpu():
    source=(HERE/'RepeatAudit.lean').read_text()
    require(not re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',source),'source guard')
    names=re.findall(r'^theorem (\w+)',source,re.M)
    require(len(names)==len(set(names))==76,'theorem count')
    require(re.findall(r'^#print axioms RepeatAudit\.(\w+)$',source,re.M)==names,'axiom queries')
    logs=(HERE/'records/axioms.txt').read_text().splitlines()
    require(len(logs)==len(names),'number of axioms reports')
    for name,text in zip(names,logs):
        m=re.fullmatch(r"'RepeatAudit\.(\w+)' depends on axioms: \[(.+)\]",text)
        require(m and m[1]==name and set(m[2].split(', '))<={'Classical.choice','propext','Quot.sound'},text)
    require((HERE/'records/checker.txt').read_bytes()==b'replaying RepeatAudit\n','checker report')
    data=run([sys.executable,'-I','-B','exact.py'],HERE)
    require(data==(HERE/'records/exact.json').read_bytes(),'exact trace')
    r=json.loads(data)
    print('CPU exact OK:',sum(x['ordered_next_cases'] for x in r['full_ordered_prefix']),
          'next words;',sum(x['free_bin_inequalities'] for x in r['finite_visits']),
          'count inequalities;',len(r['patch']),'patch checks; 76 recorded axiom sets',flush=True)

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
    with tempfile.TemporaryDirectory(prefix='repeataudit-') as work:
        deps=[work]+[str(x) for x in sorted(ml.glob('.lake/packages/*/.lake/build/lib/lean'))]+[str(ml/'.lake/build/lib/lean')]
        env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':os.pathsep.join(deps),
             'PATH':str(bindir)+os.pathsep+os.environ['PATH']}
        shutil.copyfile(HERE/'RepeatAudit.lean',Path(work)/'RepeatAudit.lean')
        version=run([bindir/'lean','--version'],work,env)
        require(b'version 4.36.0,' in version and b'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,'Lean version')
        print(version.decode().strip(),flush=True)
        report=run([bindir/'lean','-j1','-t0','-DwarningAsError=true','-o','RepeatAudit.olean','RepeatAudit.lean'],work,env)
        require(report==(HERE/'records/axioms.txt').read_bytes(),'fresh axioms')
        checker=run([bindir/'leanchecker','-v','RepeatAudit'],work,env)
        require(checker==(HERE/'records/checker.txt').read_bytes(),'fresh replay')
    print('Lean OK: fresh RepeatAudit only, 76 theorems; imports reused; leanchecker output matches')

if __name__=='__main__':
    require(sys.version_info>=(3,10),'Python >=3.10')
    require(sys.argv[1:] in ([],['--cpu']),'usage: python3 -B verify.py [--cpu]')
    seals()
    cpu()
    if len(sys.argv)==1:lean()

