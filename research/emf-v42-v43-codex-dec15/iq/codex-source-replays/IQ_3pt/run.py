#!/usr/bin/env python3
"""Run finite checks first. No baseline file outside this directory is needed."""
from pathlib import Path
import subprocess,sys
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parent
for s in ['small','robust_small','sparse','verify','robust','mixture','cut']:
    print('---',s+'.py',flush=True)
    subprocess.run([sys.executable,'-I','-B',s+'.py'],cwd=root,check=True)
for opt,name in [('--kernel','kernel.tsv'),('--slope','direction.tsv')]:
    assert subprocess.check_output([sys.executable,'-I','-B','mixture.py',opt],cwd=root)==(root/name).read_bytes()
print('PASS: checks and two bytewise TSV matches.')
