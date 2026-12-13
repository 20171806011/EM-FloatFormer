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
    require(entries['CONTRACT.md']=='ff47f30c4ef3fbe5ca1b97b810a8a922f605a9c9cc567039a9b89a186889ab40','contract')
    print('inventory OK:',len(entries),'sealed files; SHA256SUMS',sha(HERE/'SHA256SUMS'),flush=True)

def cpu():
    source=(HERE/'ActiveTV.lean').read_text()
    require(not re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',source),'source guard')
    names=re.findall(r'^theorem (\w+)',source,re.M)
    require(len(names)==len(set(names))==40,'theorem count')
    require(re.findall(r'^#print axioms ActiveTV\.(\w+)$',source,re.M)==names,'axiom queries')
    logs=(HERE/'records/axioms.txt').read_text().splitlines()
    require(len(logs)==len(names),'number of axioms reports')
    for name,text in zip(names,logs):
        m=re.fullmatch(r"'ActiveTV\.(\w+)' depends on axioms: \[(.+)\]",text)
        require(m and m[1]==name and set(m[2].split(', '))<={'Classical.choice','propext','Quot.sound'},text)
    require((HERE/'records/checker.txt').read_bytes()==b'replaying ActiveTV\n','checker report')
    tracks={}
    for program,trace in [('exact.py','writer'),('dual.py','dual')]:
        data=run([sys.executable,'-I','-B',program],HERE)
        require(data==(HERE/'records'/f'{trace}.json').read_bytes(),f'{trace} trace')
        tracks[trace]=json.loads(data)
    # Independent encodings of every mask: raw roots vs centered moments.
    import runpy
    from fractions import Fraction
    roots=runpy.run_path(str(HERE/'exact.py'))['ALL']
    coeff=runpy.run_path(str(HERE/'dual.py'))['coefficients']
    require(len(roots)==16384,'all masks')
    for mask,poly in roots.items():
        require(poly==coeff(int(mask[::-1],2)),('mask polynomial',mask))
    r=tracks['writer'];d=tracks['dual']
    require(r['free']['L']==d['lower_TV'],'normalization')
    require(0<Fraction(r['free']['L'])<Fraction(r['free']['U'])<
        Fraction(r['matched']['delta'])<Fraction(r['matched']['symmetric']),'strict gaps')
    print('CPU exact OK:',len(roots),'cross-checked masks;',
          r['matched']['piece_pairs'],'envelope pairs;',
          r['free']['physical']['traffic'],'positive branches;',
          len(d['certificates']),'bands;',d['leaves'],'leaves;',d['mask_boxes'],'mask-boxes;',
          '40 logged axiom sets',flush=True)
    print('TV:',r['free']['L'],'<= free <',r['free']['U'],'<',
          r['matched']['delta'],'matched <',r['matched']['symmetric'],'fixed',flush=True)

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
    with tempfile.TemporaryDirectory(prefix='activetv-') as work:
        deps=[work]+[str(x) for x in sorted(ml.glob('.lake/packages/*/.lake/build/lib/lean'))]+[str(ml/'.lake/build/lib/lean')]
        env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':os.pathsep.join(deps),
             'PATH':str(bindir)+os.pathsep+os.environ['PATH']}
        shutil.copyfile(HERE/'ActiveTV.lean',Path(work)/'ActiveTV.lean')
        version=run([bindir/'lean','--version'],work,env)
        require(b'version 4.36.0,' in version and b'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,'Lean version')
        print(version.decode().strip(),flush=True)
        report=run([bindir/'lean','-j1','-t0','-DwarningAsError=true','-o','ActiveTV.olean','ActiveTV.lean'],work,env)
        require(report==(HERE/'records/axioms.txt').read_bytes(),'fresh axioms')
        checker=run([bindir/'leanchecker','-v','ActiveTV'],work,env)
        require(checker==(HERE/'records/checker.txt').read_bytes(),'fresh replay')
    print('Lean OK: fresh ActiveTV only, 40 theorems; imports reused; leanchecker output matches')

if __name__=='__main__':
    require(sys.version_info>=(3,10),'Python >=3.10')
    require(sys.argv[1:] in ([],['--cpu']),'usage: python3 -B verify.py [--cpu]')
    seals()
    cpu()
    if len(sys.argv)==1:lean()

