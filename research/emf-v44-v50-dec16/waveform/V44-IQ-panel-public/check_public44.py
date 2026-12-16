"""Synthetic mechanics-only check; no original records or private locks."""
from pathlib import Path
from collections import Counter
import json,os,sys
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p/'code'))
import dataset42 as d,generate44 as g,cross44 as c,features40 as f
assert d.accepted()
for k in ('world','clock','impl'):sys.path.insert(0,str(d.V39/k))
import world39 as w,representation39 as r,codec39 as codec,soft39 as s
import preprojection_v39_witness42 as pre
import numpy as np
key='PUBLIC-MECHANICS-ONLY-NOT-AN-ADMISSION'
y,refs,locations,k,codes,pack=g.one(w,key,0,'clock10')
z,_=c.alternates(w,key,'clock10',0,pack,k)
assert z.shape==(2,2,768) and refs.shape==(6,768)
p0=r.prepare_main(y[0]);q=r.prepare_refs([refs[0]])[0][0]
x0=f.main_features(p0.compact,codec.decode);r0=f.ref_features(q)
ans=pre.decide(x0,[r0],tally=Counter(),np=np,soft=s)[0][0]
assert x0.x.shape==(2,3,12,83) and ans['decision'] in ('A','R','U')
report=json.loads((p/'REPORT.json').read_text())
for panel,n in (('core',864),('cross',2304)):
    for rec in report[panel].values():
        assert rec['total']['n']==n
        assert rec['total']['located']+rec['total']['reject']==rec['total']['correct']
print('OK: V44 public unregistered mechanical fixture and aggregate arithmetic; not a private replay.')
