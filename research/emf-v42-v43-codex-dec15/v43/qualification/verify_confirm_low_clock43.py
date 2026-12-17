"""Read-only exact verification of the original V43 confirmation table."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import confirm_low_clock43 as c

def main():
    p=argparse.ArgumentParser();p.add_argument('--expect-result-sha',required=True);p.add_argument('--expect-lock-sha',required=True)
    a=p.parse_args()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    os.environ.update(CUDA_VISIBLE_DEVICES='',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
    d=c.DIR;lock=d/'CONFIRM-LOCK.json';report=d/'CONFIRM-RESULT.json'
    assert c.a.hf(lock)==a.expect_lock_sha and c.a.hf(report)==a.expect_result_sha
    z=c.a.rd(lock)
    assert z['wrapper']==c.a.hf(Path(c.__file__)) and z['internal_lock']==c.a.hf(d/'LOW-CLOCK-LOCK.json')
    c.bind_seed()
    assert c.a.rd(d/'LOW-CLOCK-LOCK.json')['seed_commit']==c.a.sh(c.a.SEED.encode())
    proof=[]
    def verify(target,obj):
        assert target==report
        b=(json.dumps(obj,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
        assert b==report.read_bytes() and hashlib.sha256(b).hexdigest()==a.expect_result_sha
        proof.append(True)
    c.a.jd=verify
    c.classified_readback()
    assert proof==[True]
    print('PASS byte-identical private confirmation result; no new roots, output writes, GPU or model.')
if __name__=='__main__':main()

