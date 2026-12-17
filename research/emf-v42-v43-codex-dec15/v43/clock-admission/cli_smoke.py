"""Read-only endpoint smoke on an algebraic waveform unrelated to the panel."""
import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
import numpy as np
def main():
    with tempfile.TemporaryDirectory(prefix='v43-readonly-cli-') as d:
        root=Path(__file__).resolve().parent
        p=Path(d)/'iq.npy'
        t=np.arange(768)
        c=np.exp(1j*(np.pi*.337 + np.pi*(np.array([1,0,-1,0])[t%4])/12
                      + 2*np.pi*((17*t)%24)/24 + (np.pi/2)*(t//24%4)))
        np.save(p,c)
        before=hashlib.sha256(p.read_bytes()).hexdigest()
        raw=subprocess.check_output([sys.executable,'-B',str(root/'score.py'),str(p)])
        v=json.loads(raw)
        assert v['decision']=='EQUAL_8_12_EXCLUDES_6'
        assert before==hashlib.sha256(p.read_bytes()).hexdigest() and list(Path(d).iterdir())==[p]
        reject=subprocess.run([sys.executable,'-B',str(root/'score.py'),str(p)+'.missing'],
                              capture_output=True,text=True)
        assert reject.returncode!=0 and not reject.stdout
        print('PASS algebraic CLI, input unchanged and no local output file')
if __name__=='__main__':main()
