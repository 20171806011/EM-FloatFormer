#!/usr/bin/env python3
"""Offline by default. Rerun self-contained arithmetic and compare every byte.
Optional archived comparisons use a separate local tree prepared in advance.
"""
import argparse,difflib,hashlib,os,shutil,subprocess,sys,tempfile
from pathlib import Path
BASE=Path(__file__).resolve().parent.parent
def check(command,result):
    data=subprocess.run([str(x) for x in command],cwd=BASE,stdout=subprocess.PIPE,check=True).stdout
    expected=(BASE/'results'/result).read_bytes()
    if data!=expected:
        print(''.join(list(difflib.unified_diff(expected.decode().splitlines(True),data.decode().splitlines(True)))[:24]),file=sys.stderr)
        raise RuntimeError('reference mismatch '+result)
    print('PASS', result, hashlib.sha256(data).hexdigest(),flush=True)
def main():
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise RuntimeError("Assertions must be enabled")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,help='local combined checkout, read archived ledgers')
    p.add_argument('--originals',action='store_true',help='also execute hash-checked archival CPU audit code (requires --source)')
    p.add_argument('--python-only',action='store_true',help='skip the large C++ enumeration, retain Python lower bounds')
    p.add_argument('--numeric',action='store_true',help='also check NumPy CPU split and full family controls')
    p.add_argument('--deep',action='store_true',help='repeat the extended controlled bit search (slower)')
    args=p.parse_args()
    if args.originals and not args.source:p.error('--originals requires --source')
    for name in ('structure','timing','renewal','transfer','iq_bound','iq_frontier','iq_linear','iq_nonlinear','iq_small','iq_r2','iq_syndrome','iq_compress','iq_receiver','extended_receiver','frontier','witness','crossed','cut_audit','mix_witness'):
        check([sys.executable,'-B',BASE/'code'/(name+'.py')],name+'.json')
    if args.numeric:
        os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
        check([sys.executable,'-B',BASE/'code'/'split_control.py'],'split_control.json')
        check([sys.executable,'-B',BASE/'code'/'iq_prefix.py'],'iq_prefix.json')
    if args.deep:
        check([sys.executable,'-B',BASE/'code'/'renewal.py','--deep'],'renewal_deep.json')
    if not args.python_only:
        cxx=shutil.which(os.environ.get('CXX','c++'))
        if not cxx:raise RuntimeError('C++17 compiler not found')
        with tempfile.TemporaryDirectory(prefix='emf-code-')as d:
            f=Path(d)/'audit'
            subprocess.run([cxx,'-std=c++17','-O3','-Wall','-Wextra','-pedantic',str(BASE/'code'/'two_round.cpp'),str('-o'),str(f)],check=True)
            check([f],'two_round.txt')
        if args.deep:
            check([sys.executable,'-B',BASE/'code'/'r2check.py'],'r2_independent.txt')
    if args.source:
        for name in (['archive_audit','paired39','replay_originals']if args.originals else ['archive_audit','paired39']):
            check([sys.executable,'-B',BASE/'code'/(name+'.py'),args.source.resolve()],name+'.json')
if __name__=='__main__':main()
