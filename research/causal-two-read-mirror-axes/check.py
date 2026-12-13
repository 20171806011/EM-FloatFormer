"""Audit the appendix; use the parent source closure but never edit it."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = Path(os.environ.get('TWO_BASE', HERE.parent/'causal-two-read-feedback')).resolve()
BASE_SHA = '32d861cdd8531b82e756011965fabc0d4538711ce0e17c45247913a2e95b9b01'
LEAN = 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def manifest(root):
    pairs=[]
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ')
        assert re.fullmatch(r'[0-9a-f]{64}',digest) and re.fullmatch(r'[a-zA-Z0-9_.\-/]+',name)
        assert '..' not in Path(name).parts and not Path(name).is_absolute()
        pairs.append((name,digest))
    assert len(pairs)==len(dict(pairs))
    return dict(pairs)

def local():
    ref=manifest(HERE)
    files=sorted(str(p.relative_to(HERE)) for p in HERE.rglob('*') if p.is_file()
                 and p!=HERE/'SHA256SUMS' and '.git' not in p.parts and '__pycache__' not in p.parts)
    assert sorted(ref)==files
    assert all(not (HERE/name).is_symlink() and sha(HERE/name)==ref[name] for name in files)
    assert (HERE/'ImportAxes.lean').read_text()=='import TwoTypicalRates\n'
    src=(HERE/'MirrorAxes.lean').read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|extern)\b',src)
    assert re.findall(r'^import (.*)$',src,re.M)==['ImportAxes','Mathlib.MeasureTheory.Group.Prod']
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names==re.findall(r'^#print axioms Feedback\.Mirror\.(\w+)$',src,re.M)
    ax=(HERE/'records/axioms.txt').read_text().splitlines()
    assert len(names)==len(set(names))==len(ax)==58
    for name,line in zip(names,ax):
        m=re.fullmatch(r"'Feedback\.Mirror\.(\w+)' depends on axioms: \[([^\]]+)\]",line)
        assert m and m[1]==name and set(m[2].split(', '))<=ALLOWED
    assert (HERE/'records/checker.txt').read_text()=='replaying MirrorAxes\n'
    result=subprocess.check_output([sys.executable,'-B','exact.py'],cwd=HERE)
    assert result==(HERE/'records/exact.json').read_bytes()
    print(f'PASS {len(files)} fingerprints, 58 archived axiom reports; exact arithmetic and table replay',flush=True)

def imported(mode):
    assert sha(BASE/'SHA256SUMS')==BASE_SHA
    ref=manifest(BASE)
    def verified(name):
        p=BASE/name
        assert sha(p)==ref[name], name
        return p
    order={}
    if mode=='--fragments':
        cache=Path(os.environ['FRAGMENT_CACHE']).resolve()
        with verified('records/sources.tsv').open() as h:
            rows={r['section']:r for r in csv.DictReader(h,delimiter='\t')}
        def follow(name):
            if name in order or name.startswith('Mathlib.'):return
            r=rows[name]
            for dep in r['imports'].split():follow(dep)
            src=cache/'unmerged'/(name+'.lean')
            assert sha(src)==r['original_sha256'] and (cache/(name+'.olean')).is_file(),name
            order[name]=src
        follow('TypicalRates')
        assert len(order)==724
        return order,cache
    def follow(name):
        if name in order or name.startswith('Mathlib.'):return
        assert re.fullmatch(r'Two\w+',name)
        path=verified(name+'.lean')
        for dep in re.findall(r'^import (\S+)$',path.read_text(),re.M):follow(dep)
        order[name]=path
    follow('TwoTypicalRates')
    assert len(order)==109
    return order,None

def run(mode):
    mods,cache=imported(mode)
    if mode=='--list':
        print('\n'.join(path.name for path in mods.values()))
        return
    tools=Path(os.environ.get('M2_TOOLS',HERE.parent/'m2-tools')).resolve()
    ml=Path(os.environ.get('MATHLIB_ROOT',tools/'mathlib4')).resolve()
    bins=tools/'lean-4.36.0-linux/bin'
    assert sha(ml/'lake-manifest.json')=='11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5'
    env=os.environ.copy()
    if bins.is_dir():env['PATH']=str(bins)+os.pathsep+env['PATH']
    env['LEAN_NUM_THREADS']='1'
    with tempfile.TemporaryDirectory(prefix='two-pinned-') as loc:
        tmp=Path(loc)
        deps=[tmp,*sorted(ml.glob('.lake/packages/*/.lake/build/lib/lean')),ml/'.lake/build/lib/lean']
        if cache is not None:deps.append(cache)
        env['LEAN_PATH']=os.pathsep.join(map(str,deps))
        def call(*params):
            print('+',' '.join(params),flush=True)
            p=subprocess.run(params,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode:raise RuntimeError(p.stdout.decode())
            return p.stdout
        assert call('lean','--version').decode().strip()==LEAN
        def compile_one(mod):
            return call('lean','-j1','-t0','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
        if cache is None:
            for mod,src in mods.items():
                shutil.copyfile(src,tmp/src.name)
                compile_one(mod)
            shutil.copyfile(HERE/'ImportAxes.lean',tmp/'ImportAxes.lean')
        else:
            print('PASS hashes of 724 original sources; prebuilt dependencies, NOT fresh parent replay.')
            (tmp/'ImportAxes.lean').write_text('import TypicalRates\n')
        shutil.copyfile(HERE/'MirrorAxes.lean',tmp/'MirrorAxes.lean')
        assert compile_one('ImportAxes')==b''
        assert compile_one('MirrorAxes')==(HERE/'records/axioms.txt').read_bytes()
        assert call('leanchecker','-v','MirrorAxes')==(HERE/'records/checker.txt').read_bytes()
        print('PASS -t0 and kernel replay of new module; exact transcript match')

if __name__=='__main__':
    if not __debug__ or sys.version_info<(3,10):raise RuntimeError('Use Python >=3.10 with assertions')
    if sys.argv[1:] not in ([],['--cpu'],['--list'],['--fragments']):
        raise SystemExit('Usage: python3 -B check.py [--cpu|--list|--fragments]')
    mode=sys.argv[1] if len(sys.argv)>1 else '--grouped'
    if mode!='--list':local()
    if mode!='--cpu':run(mode)
