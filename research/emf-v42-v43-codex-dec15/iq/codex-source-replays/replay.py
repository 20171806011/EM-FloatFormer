#!/usr/bin/env python3
"""Verify archive integrity by default. Explicitly select one offline replay level."""
from pathlib import Path
import argparse, ast, hashlib, json, os, subprocess, sys
ROOT=Path(__file__).resolve().parent
GROUPS=['IQ_foundations','IQ_7_10','IQ_bounds','IQ_11','IQ_3pt','IQ_reopt','IQ_family','IQ_seven','IQ_coupling']
# The expected output is either a file, a built-in test, or a literal line.
# Each element in a sequence is an independent Python process. Join stdout in order.
TASKS={
 'IQ_7_10':[(None,['replay.py'])],
 'IQ_bounds':[('reference.txt',['verify.py']),('columns.tsv',['verify.py --columns']),
              ('counts.tsv',['verify.py --counts']),('=PASS: 4224 exact threshold and decision tests',['check_rules.py'])],
 'IQ_11':[('reference.txt',['verify.py','families.py','toy.py','two_point.py']),
          ('gaussian.tsv',['verify.py --tails']),('spectral.tsv',['two_point.py --masses']),
          ('table.tsv',['families.py --columns']),('retained.tsv',['families.py --search'])],
 'IQ_3pt':[('reference.txt',['run.py'])],
 'IQ_reopt':[('output.txt',['verify.py']),('certificate.json',['verify.py --json']),
             ('crosscheck.txt',['crosscheck.py']),('residual.txt',['RESIDUAL.py']),('old_vector.txt',['old_vector.py'])],
 'IQ_family':[('short.txt',['short.py']),('reference.txt',['verify.py']),('certificate.json',['verify.py --json']),
              ('crosscheck.txt',['crosscheck.py']),('geometry.txt',['geometry.py'])],
 'IQ_seven':[('reference.txt',['verify.py']),('certificate.json',['verify.py --json']),
             ('crosscheck.txt',['crosscheck.py']),('neighbor.txt',['neighbor.py']),('symmetry.txt',['symmetry.py'])],
 'IQ_coupling':[('reference.txt',['verify.py']),('certificate.json',['verify.py --json']),
                ('audit.txt',['audit.py']),('transport.txt',['transport.py']),('glue.txt',['glue.py --all']),
                ('small.txt',['small.py']),('separate.txt',['separate.py'])]
}
def digest(x):
    return hashlib.sha256(x).hexdigest()
def check_manifest(base):
    seen=set()
    for line in (base/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        val, name = line.split('  ',1)
        path=base/name
        if name in seen or path.is_symlink() or not path.resolve().is_relative_to(base.resolve()):
            raise ValueError('Invalid manifest path '+name)
        seen.add(name)
        b=path.read_bytes()
        if digest(b)!=val: raise ValueError('Hash mismatch '+str(path))
        if path.suffix=='.py': ast.parse(b,filename=str(path))
        if path.suffix=='.json': json.loads(b)
    return seen
def inventory():
    whole=check_manifest(ROOT)
    for n in GROUPS:
        expected=check_manifest(ROOT/n)
        if {n+'/'+f for f in expected}|{n+'/SHA256SUMS'}!={f for f in whole if f.startswith(n+'/')}:
            raise ValueError('Manifest scope '+n)
        print('Integrity',n,len(expected)+1,'files')
    for n,tasks in TASKS.items():
        for target,seq in tasks:
            for command in seq:
                assert n+'/'+command.split()[0] in whole
            if target and not target.startswith('='):assert n+'/'+target in whole
    assert (ROOT/'IQ_11/spectral.tsv').read_bytes()==(ROOT/'IQ_3pt/source.tsv').read_bytes()
    for i,j in [('original','code'),('expected','results')]:
        for p in (ROOT/'IQ_7_10'/i).iterdir():
            if p.name=='audit.txt' or not p.is_file(): continue
            assert p.read_bytes()==(ROOT/'IQ_foundations'/j/p.name).read_bytes()
    res=ROOT/'IQ_foundations/results'
    lines=(res/'reproducibility.log').read_text().splitlines()
    assert len(lines)==26
    for line in lines:
        verdict,name,sha=line.split()
        assert verdict=='PASS' and 'IQ_foundations/results/'+name in whole
        assert digest((res/name).read_bytes())==sha
    print('Verified',len(whole)+1,'manifested files including root SHA256SUMS. No research run in integrity mode.',flush=True)
def exact():
    for n,tasks in TASKS.items():
        for target,seq in tasks:
            chunks=[]
            for command in seq:
                chunks.append(subprocess.check_output([sys.executable,'-I','-B',*command.split()],cwd=ROOT/n))
            actual=b''.join(chunks)
            if target is None:
                print(actual.decode(),end='')
                continue
            want=(target[1:]+'\n').encode() if target.startswith('=') else (ROOT/n/target).read_bytes()
            if actual!=want:
                raise RuntimeError(f'{n} {seq}: output mismatch {digest(actual)} vs {digest(want)}')
            print('PASS',n,' + '.join(seq),digest(actual),flush=True)
def main():
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--integrity',action='store_true',help='hashes, syntax, table dependencies and saved receipts only (default)')
    g.add_argument('--certificates',action='store_true',help='eight self-contained certificates, Python standard library')
    g.add_argument('--full',action='store_true',help='certificates plus 24 offline foundational checks with C++17 and NumPy')
    args=p.parse_args()
    inventory()
    if args.full or args.certificates:exact()
    if args.full:
        subprocess.run([sys.executable,'-B','code/verify.py','--deep','--numeric'],cwd=ROOT/'IQ_foundations',check=True)
if __name__=='__main__':main()
