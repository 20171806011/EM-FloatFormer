"""Non-held-data mechanics check. Never regenerates the training or blind inputs."""
import hashlib,json,sys,os
from pathlib import Path
HERE=Path(__file__).resolve().parent
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
sys.path.insert(0,str(HERE/'code'))
import dataset42 as d,generate45 as x
x.req(d.accepted())
z=d.rd(HERE/'REPORT.json')
for k in ('raw','compact','pre'):
    a=z[k]
    for field in a['total']:
        for g in ('by_family','by_condition'):
            x.req(sum(t[field] for t in a[g].values())==a['total'][field])
    x.req(a['total']['n']==1836 and a['physical_translation']['triples']==288)
sys.path.insert(0,str(d.V39/'world'))
import world39 as w
u,v=x.one(w,'FRESH-PUBLIC-MECHANICS-SMOKE-NOT-HELD','flat8',1,0)
x.req(len(u)==102 and len(v)==8)
print('OK: sealed source, aggregate arithmetic, unrelated CPU synthetic cropping/assembly smoke. No held waveforms.')

