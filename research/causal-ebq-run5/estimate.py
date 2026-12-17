"""Numerical worker for complete-panel estimation, not question answering."""
import json
import sys
import os
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from beam import encode, selftest

if __name__=='__main__':
    spec,offset=json.loads(sys.stdin.buffer.readline())
    if set(spec)!={'frequency','bandwidth','antennas'} or set(offset)!={'cpo','sto'}:
        raise ValueError('auxiliary fields')
    samples=np.frombuffer(sys.stdin.buffer.read(),dtype='<c16').reshape(32,32,1024)
    selftest(spec,offset)
    pred=encode(samples,spec,offset)
    print(json.dumps([pred.normal,pred.no_offset,pred.scalar_power],allow_nan=False))
