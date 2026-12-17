"""Independent in-memory controls. No data file, no network, no simulated performance."""
import json
from pathlib import Path
import sys
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from subset import ROWS,L,SIZE
from run import temporal,admission,ask,registration_pair,target,require


def check():
    note=json.loads((HERE/'BLOCKED.json').read_text())
    require(note['scientific_outcome'] is None and note['received_frames']==0
            and note['status']=='NETWORK_BLOCKED','do not attribute a result')
    require(not (HERE/'pinned.json').exists() and not (HERE/'expected.json').exists(),
            'this archive must not contain run data or scores')
    require(ROWS==[int((i+.5)*14511/40) for i in range(40)] and
            len(set(ROWS))==40 and SIZE==14511*L,'range sampling')
    for i,lo,hi in note['requested_unique_ranges']:
        require(i in ROWS and lo==i*L and hi==(i+1)*L-1,'offset')
    # Permute whole handles, not one column; arbitrary masks and synthetic
    # origins follow the source index. The clock alone controls membership.
    k=np.arange(40)
    t=k*18.
    xy=np.column_stack([5.0+k,np.sin(k)])
    # Include one corroborated pause; this is not a universal repeat detector.
    xy[20]=xy[19]
    xy[21,0]+=.4
    leica=np.column_stack([xy,np.ones(40)])
    for a in range(1,40,2):
        if a%5==0:
            continue
        perm=(a*k+11)%40
        blobs={ROWS[j]:(t[p],xy[p],leica[p],p%2,p<8) for j,p in enumerate(perm)}
        order,st,c=temporal(ROWS,[blobs[r][0] for r in ROWS])
        tt,z,g,mask,reg=map(np.asarray,zip(*(blobs[r] for r in order)))
        require(c['clock_supported'] and all(np.array_equal(u,v) for u,v in
                [(tt,t),(tt,st),(z,xy),(g,leica),(mask,k%2),(reg,k<8)]),'row permutation')
        ok,pair,m=admission(z,g,tt)
        require(ok and m['repeat_discordance']==0,'legitimate paired stop')
    for what in ['gap','short','nonfinite']:
        tt=t.copy()
        if what=='gap': tt[20:]+=100.
        elif what=='short': tt/=2
        else: tt[0]=float('nan')
        require(not temporal(ROWS,tt)[2]['clock_supported'],'invalid campaign time')
    corrupted=leica.copy()
    corrupted[9,0]=np.nan
    require(not admission(xy,corrupted,t)[0],'nonfinite verifier')
    restricted=leica.copy()
    restricted[8:]=restricted[8]
    require(not admission(xy,restricted,t)[0],'plateau in test')
    # Lower-level chart, margin, order and availability are not observations.
    cells=tuple(((5*i)%31-15,30+5*i) for i in range(32))
    response=ask(tuple(range(32)),cells)
    chart=registration_pair(cells,response,target(xy,t))
    require(chart['visible_bytes_equal_without_chart'],'chart masking')
    print('Offline only: 16 handle permutations, role and mask preservation, clock stops,')
    print('paired pause, lost query instrument and chart masking checked. No CSI measurements.')


if __name__=='__main__':
    check()

