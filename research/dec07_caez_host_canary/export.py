"""Local-only derive 4-byte records; do not redistribute output."""
from hashlib import sha256
import json
import sys
import numpy as np
from extract import dataset
from prefix import payload,INTERVAL

MATCH=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]

def fixture(root):
    d,_=dataset(root,2)
    start,end=INTERVAL[2]
    keep=(d['samples_per_bin'][start:end]>0).all(1)
    x=payload(root,2,d['samples_per_bin'])[keep,:,0]
    assert np.isfinite(x).all()
    x=np.rint(4*(x-x.mean(axis=1,keepdims=True))).clip(-127,127).astype(np.int8)
    rows=np.flatnonzero(keep)
    used=set()
    groups=[]
    for m,pairs in enumerate(MATCH):
        h=lambda r: sha256(f'caez-gain-host-v1:{m}:{int(rows[r])+start}'.encode()).digest()
        candidates=sorted(range(len(rows)),key=h)
        take=[]
        for i in candidates:
            if i not in used and all(x[i,a]!=x[i,b] for a,b in pairs):
                used.add(i); take.append(x[i].tolist())
            if len(take)==4: break
        assert len(take)==4
        groups.extend(dict(coords=z,pairing=pairs) for z in take)
    print(json.dumps(groups))
if __name__=='__main__':
    fixture(sys.argv[1])
