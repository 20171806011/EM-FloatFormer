"""Replay the finite checks. No network access or writes to the bundle."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess,sys

def main():
    parser=ArgumentParser()
    parser.add_argument('--proofs',action='store_true',help='omit the NumPy phase toy')
    parser.add_argument('--compare',action='store_true',help='also require the exact recorded stdout')
    args=parser.parse_args()
    if not __debug__:raise SystemExit('Run Python without -O or PYTHONOPTIMIZE.')
    root=Path(__file__).resolve().parents[1]
    jobs=['certify','exact','entropy_bound','multiscale','colored','adaptive','rare','heat','pivots','finite_blocks','scale','paired','prefix','embed','constructions']
    if not args.proofs:jobs.append('iq')
    for file in jobs:
        print('===',file,'===',flush=True)
        sub=subprocess.run([sys.executable,'-B',str(root/'repro'/(file+'.py'))],cwd=root,
                           encoding='utf-8',stdout=subprocess.PIPE,check=True)
        print(sub.stdout,end='',flush=True)
        if not sub.stdout.strip().endswith('PASS'):raise RuntimeError(file)
        if args.compare:
            saved=(root/'records'/(file+'.txt')).read_text(encoding='utf-8')
            if saved!=sub.stdout:raise RuntimeError('Output differs from saved record: '+file)
    print('PASS',len(jobs),'checks',('matched records' if args.compare else 'completed'))

if __name__=='__main__':main()
