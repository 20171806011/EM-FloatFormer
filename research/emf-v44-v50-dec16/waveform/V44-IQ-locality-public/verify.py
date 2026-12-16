"""Public synthetic sanity checks; optional private exact replay. CPU only."""
import os,sys,tempfile,hashlib,subprocess,json
from pathlib import Path
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE));import locality_integer44 as m
def verify(q):
    if not q:raise ValueError('failed check')
def smoke():
    z=np.array([0,2.**-70,2.**-64,2.**-15,1.,1.375,-2+1.125j,1.e15j],dtype='<c8')
    for p,n in zip(z.real*z.real+z.imag*z.imag,m.integer_powers(z),strict=True):
        a,b=float(p).as_integer_ratio();verify(n*b==(a<<149))
    a=np.zeros(8192,'<c8');a[1536:2304]=1;a[5120:5888]=1.5
    b=a.copy();b[5120:5888]=-1.25j
    verify(m.arm(a,b,0,5120)[0]=='certified')
    b[5120:5888]=0;verify(m.arm(a,b,0,5120)[0]=='coarse')
    b[3]=23
    try:m.arm(a,b,0,5120)
    except ValueError:pass
    else:raise ValueError('did not reject nonlocal change')
    print('OK: binary32 scaling, positive box, inconclusive and invalid controls.')

if __name__=='__main__':smoke()
