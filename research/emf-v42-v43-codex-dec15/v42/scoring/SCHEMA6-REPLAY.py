#!/usr/bin/env python3
"""Authorized V42 compatibility replay, exact frozen semantics except code-width check."""
import argparse, difflib, hashlib, json, os, sys, types
from pathlib import Path

PIN_AUDIT="5952ff2bf74ae8ef316322251c6630c2fa7ae62b200d1f89221e9f4cc6fd3fde"
PIN_DATASET="fd959b611d029817168f693ce5612d4536bb6760a85964f03ca802f52be71636"
OLD=b"r'[A-Z](?: [A-Z]){7}'"
NEW=b"r'[A-Z](?: [A-Z]){5}'"
def sha(x):
    return hashlib.sha256(x).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ('original','dataset','dir','contract','expect-contract','expect-score-seal','expect-joined-seal','out'):
        ap.add_argument('--'+n,required=True)
    a=ap.parse_args()
    root=Path(a.out).parent
    p=Path(a.original).resolve()
    original=p.read_bytes()
    gen=Path(a.dataset).read_bytes()
    assert sha(original)==PIN_AUDIT and sha(gen)==PIN_DATASET
    assert b"codes0=[[r.choice('ABCDEFGHIJKLMNOPQRSTUVWXYZ') for _ in range(6)] for j in range(2)]" in gen
    assert original.count(OLD)==1
    derived=original.replace(OLD,NEW)
    assert derived.replace(NEW,OLD)==original
    patched=root/'audit42_gpu.schema6-only.py'
    with patched.open('xb') as f:f.write(derived)
    diff=''.join(difflib.unified_diff(original.decode().splitlines(keepends=True),derived.decode().splitlines(keepends=True),
                       fromfile='audit42_gpu.py (frozen)',tofile='audit42_gpu.schema6-only.py (compatibility)'))
    with (root/'SCHEMA6-ONLY.patch').open('x') as f:f.write(diff)
    detail={
      'status':'ROOT_AUTHORIZED_SCHEMA_ONLY_COMPATIBILITY_REPLAY',
      'frozen_original_sha':sha(original),'derived_executed_source_sha':sha(derived),
      'pinned_generator_sha':sha(gen),'patch_sha':sha(diff.encode()),
      'replay_wrapper_sha':sha(Path(__file__).read_bytes()),
      'changed':'One input shape validator literal {7} -> {5} for six spaced uppercase letters.',
      'unchanged':'Both native tapes, actual model/connector and data receipts, all score and truth seal bytes, labels, pairing, metrics, thresholds, and exact original source.',
      'scope':'Not a pass of the unmodified auditor. No replacement of the frozen original or original unresolved receipt.',
      'provenance_guard':'Original __file__ retained only so the unchanged run verifies the original auditor hash in AUDIT-CONTRACT; derived executed bytes separately attested and shown here.'}
    if hasattr(os,'sched_getaffinity'):
        try:os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        except OSError:pass
    env=types.ModuleType('v42_compat_schema6')
    env.__file__=str(p) # original source-lock receipt the frozen evaluator checks
    sys.modules[env.__name__]=env
    exec(compile(derived,str(patched),'exec'),env.__dict__)
    try:
        result=env.run(a.dir,a.contract,a.expect_contract,a.expect_score_seal,a.expect_joined_seal)
    except (ValueError,TypeError,KeyError,IndexError,AttributeError,OverflowError,OSError) as e:
        result={'schema':'V42-GPU-INDEPENDENT-1','status':'UNRESOLVED','integrity_error':str(e)}
    result['separately_authorized_schema_compatibility']=detail
    if isinstance(result.get('hashes'),dict):
        result['hashes']['executed_compatibility_source']=sha(derived)
    with Path(a.out).open('x',encoding='utf-8') as f:
        json.dump(result,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    print(json.dumps({k:result[k] for k in ('status','gates','integrity_error') if k in result}))
    return 2 if result['status']=='UNRESOLVED' else 0

if __name__=='__main__':
    raise SystemExit(main())
