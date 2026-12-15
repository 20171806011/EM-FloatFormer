#!/usr/bin/env python3
"""Fixed larger CPU challenge to the R2/b16 witness, after 4/128 initial false admits.
No fitting or mathematical guarantees from empirical frequencies. The same
two Gaussian means and the same threshold are used. Compiles with C++17."""
from pathlib import Path
from hashlib import sha256
import os,tempfile,subprocess
B=Path(__file__).resolve().parent
def run():
    cols=[]
    for i in range(192):
        h=sha256(f'EMF-CODE/0/{i}'.encode('ascii')).digest()
        cols.extend(int.from_bytes(h[o:o+2],'little') for o in (0,4))
    assert sha256(b''.join(x.to_bytes(2,'little') for x in cols)).hexdigest()=='dd6471c60e93d5f7186d218e47b37f848d80c0570e45fe3ea9724d90705363b0'
    with tempfile.TemporaryDirectory(prefix='emf-b16-check-')as d:
        f=Path(d)/'check'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-ffp-contract=off','-Wall','-Wextra','-pedantic',str(B/'r2_independent.cpp'),'-o',str(f)],check=True)
        subprocess.run([str(f)],input=(' '.join(map(str,cols))).encode('ascii'),check=True)
if __name__=='__main__':run()
