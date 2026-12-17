"""Only the positive short pulse and two signed distant pulses are digitally inserted."""
import argparse
from pathlib import Path
import numpy as np
from source import M,CELLS,raw,targets,calib,render,tid,digest,write_json

def main(p):
    p.mkdir(parents=True,exist_ok=True)
    rows=[]
    assert len(M['inputs'])==24
    for row in M['inputs']:
        raw_x=raw(row); fs=row['sample_rate_hz']; scale=calib(raw_x,fs)
        target=targets(raw_x,fs)
        for mode,s,r,g in CELLS:
            a=render(target,scale,mode,s,r,g)
            rows.append((tid(row['sha256'],mode,a),mode,scale,a))
    rows.sort(key=lambda r:r[0])
    assert len({r[0] for r in rows})==len(rows)==384
    data=p/'blind.npz'
    with data.open('xb') as f:
        np.savez(f,tokens=np.array([r[0] for r in rows]),
                 modes=np.array([r[1] for r in rows],dtype=np.int8),
                 scale=np.array([r[2] for r in rows],dtype=np.float64),
                 samples=np.array([r[3] for r in rows],dtype=np.float64))
    print('blind sample bundle',len(rows),digest(data))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);main(p.parse_args().out)
