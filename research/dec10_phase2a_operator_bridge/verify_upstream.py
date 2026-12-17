"""Spot-check the draw mirror against selected pure functions of an
explicit local, trusted checkout of the pinned revision. No torch or network.
"""
from __future__ import annotations
import ast
from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
import sys
import types
from typing import Any, Sequence
import numpy as np
import verify

SOURCE_FUNCTIONS = {
    '_mix_phase2_seed', 'generate_phase2_ssl_parent_batch',
    'sample_heisenberg_weyl_transform_tuples',
}
SOURCE_ASSIGNMENTS = {
    'PHASE2_SCENE_REGIMES', 'PHASE2_SSL_NAMESPACES',
    *(f'PHASE2_SSL_{split}_{name}' for split in ['TRAIN','CALIB','DEV']
      for name in ['SEED_BASE','FS_POOL','FC_POOL']),
}


def run(path):
    tree = ast.parse(sys.stdin.read() if str(path) == "-" else path.read_text())
    tree.body[:] = [
        node for node in tree.body if
        (isinstance(node, ast.FunctionDef) and node.name in SOURCE_FUNCTIONS)
        or (isinstance(node, ast.ClassDef) and node.name == 'HeisenbergWeylTransformTuple')
        or (isinstance(node, ast.AnnAssign) and node.target.id in SOURCE_ASSIGNMENTS)
    ]
    spans=[]
    def trace_hann(plen,c,w):
        spans.append((int(c-w/2),int(c+w/2)))
        return np.zeros(plen)
    namespace = dict(globals(),
        PAGE_SAMPLES=8192, torch=types.SimpleNamespace(from_numpy=lambda p:p),
        AcquisitionMetadata=type('AcquisitionMetadata',(),{
            '__init__':lambda self,**kw:None, 'to_allowlist_dict':lambda self:{}}),
        assert_allowlist_clean=lambda _:None, _hann_pulse=trace_hann)
    exec(compile(tree,str(path),'exec'),namespace)
    pairs=0
    flags=0
    for step in [0,1,2,3,4,11,19,30,51,64,79,99,219,456,769,1000,1023,1582,2046,2047]:
        L=[8192,15360][step%2]
        for col in range(32):
            if (step*32+col)%11 not in (6,7) and col!=0: continue
            # Narrow each loaded function's outer batch loop to this one
            # original row without changing the step, batch size, or row seed.
            namespace['range']=lambda n:(col,)
            tup=namespace['sample_heisenberg_weyl_transform_tuples'](step,32,verify.HW_SEED,parent_len=L)[0]
            assert (tup.d1,tup.is_coherent)==verify.hw_flags(step,col,L)
            flags+=1
            if (step*32+col)%11==6:
                spans.clear()
                batch=namespace['generate_phase2_ssl_parent_batch'](step,32,verify.TRAIN_SEED)
                n,g,a,b=verify.c5_support(step,col,L)
                assert (batch['valid_samples'][col],*spans)==(n,a,b)
                pairs+=1
    print(f'C5 supports matched: {pairs}')
    print(f'HW flags matched: {flags}')


if __name__ == '__main__':
    run(Path(sys.argv[1]))
