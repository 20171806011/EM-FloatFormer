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


if __name__=='__main__':
    main()
