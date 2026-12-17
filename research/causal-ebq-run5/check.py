"""Tiny local tests; no project import, no real data."""
import itertools
from pathlib import Path
import sys

import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from decode import require,masked_crc
from run import ask,monotone_lower,score,tasks


def main():
    # Published CRC32C check vector, after the TFRecord mask operation.
    require(masked_crc(b'123456789')==0xc78ab0e5,'CRC32C')
    vals=np.array([3.,0.,4.,1.])
    for order in itertools.permutations(range(4)):
        feature=np.array(order)
        exact=min(np.abs(np.array(seq)-vals[np.argsort(feature)]).sum()/4
                  for seq in itertools.combinations_with_replacement(sorted(vals),4))
        require(exact==monotone_lower(feature,vals),'monotone optimum')
    require(monotone_lower(np.zeros(4),vals)==1.5,'tied inputs')
    axis=np.arange(32)
    truth=tasks((axis,axis,axis,axis))
    # Intentionally artificial cells. Equal radii are not awarded.
    roster=tuple((11*i)%32 for i in range(32))
    cells=tuple((j,100*j) for j in roster)
    ans=ask(roster,cells)
    metrics=score(ans,truth)
    require(metrics['complete_quartets']==8,'roster')
    ties=ask(roster,tuple((j,100) for j in roster))
    require(score(ties,truth)['range_all']==0,'pair tie')
    print('Self-checks: CRC, monotone DP, roster, and strict pair ties verified.')


def protocol_tests():
    from run import temporal,admission
    clock=np.arange(40)*20.0
    order,t,m=temporal(list(range(40)),clock[::-1])
    require(order==tuple(range(39,-1,-1)) and m['clock_supported'] and np.array_equal(t,clock),'reverse file')
    _,_,m=temporal(list(range(40)),np.zeros(40))
    require(not m['clock_supported'],'duplicate time')
    # Artificial repeated cells are not counted as motion.
    i=np.arange(40)
    xy=np.column_stack((1.0+i,.01*i*i)).astype(float)
    ref=np.column_stack((xy,np.ones(40))).astype(float)
    ok,pair,meta=admission(xy,ref,clock)
    require(ok and meta['frame']=='native','matched instruments')
    ok,pair,meta=admission(xy,None,clock)
    require(not ok and meta['failed']==['leica_absent'],'missing secondary reference')
    c=ref.copy()
    c[:8]=c[0]
    ok,pair,meta=admission(xy,c,clock)
    require(not ok and 'repeat_discordance' in meta['failed'] and
            'leica_degenerate' in meta['failed'],'frozen reference')
    c=ref.copy()
    c[30,1]+=.36
    ok,pair,meta=admission(xy,c,clock)
    require(not ok and 'test_mismatch' in meta['failed'],'one outlier fails gate')
    c=ref.copy()
    c[:,:2]=xy[:,::-1]+2.
    ok,pair,meta=admission(xy,c,clock)
    require(ok and meta.get('reflection') and meta['test_max_m']<1.e-9,'rigid reflection')
    c=ref.copy()
    c[8:,:]=np.roll(c[8:,:],1,axis=0)
    ok,pair,meta=admission(xy,c,clock)
    require(not ok and 'test_mismatch' in meta['failed'],'reference shuffle')
    print('Verified record order, motion, no reference, frozen reference, rigid map, offset and label shift.')


if __name__=='__main__':
    main()
    protocol_tests()

