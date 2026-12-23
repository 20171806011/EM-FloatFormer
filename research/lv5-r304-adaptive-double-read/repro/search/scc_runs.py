#!/usr/bin/env python3
"""Generate a reproducible search log, resuming completed lines. One CPU per process.
python3 scc_runs.py 0   # even A+B
python3 scc_runs.py 1   # odd A+B
"""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile
from time import time

here=Path(__file__).resolve().parent
def jobs(parity):
    for trial in range(4):
        for total in range(10+parity,25,2):
            for A in range((total+1)//2,min((total+1)//2+3,14)):
                B=total-A
                if B<2 or A>2*B: continue
                # Equalize work across arities. Each run uses all five starts.
                reps=min(2500,max(5,60000//(1<<max(0,total-10))))
                seed=30400000+trial*10000+A*100+B
                yield A,B,seed,reps,24

def main(parity):
    logfile=here/f'scc_{parity}.log'
    done=set()
    if logfile.exists():
        for line in logfile.read_text().splitlines():
            jobspec=tuple(map(int,line.split()[:5]))
            assert len(line.split())==9+sum(jobspec[:2])
            done.add(jobspec)
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'scc'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native','-std=c++17',
                        str(here/'scc.cpp'),'-o',str(exe)],check=True)
        for spec in jobs(parity):
            if spec in done: continue
            start=time()
            result=subprocess.check_output([str(exe),*map(str,spec)],text=True)
            assert len(result.split())==9+sum(spec[:2])
            with logfile.open('a') as fp: fp.write(result)
            ratio=float(result.split()[8])
            print(spec,round(time()-start,2),ratio,flush=True)
            if ratio>1+1e-10: raise SystemExit("Investigate immediately: floating candidate > 1")
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('parity',type=int,choices=(0,1))
    main(ap.parse_args().parity)
