#!/usr/bin/env python3
"""CPU-only V42 score seal followed by separate custody truth join.

No dataset/model imports. Execute score only after both frozen tapes verify.
Execute join only with root's exact score seal and custodian authorization.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

FILES=('before.jsonl','after.jsonl','v39.jsonl','checkpoints.json','parameter_audit.json','intake.jsonl')
BASE='060db6499f32faf8b98477b0a26969ef7d8b9987'

def need(ok,why):
    if not ok:raise ValueError(why)
def fsha(p):
    p=Path(p);need(p.is_file() and not p.is_symlink(),'not an ordinary file')
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def load(p,sha):
    need(fsha(p)==sha,'supplied root anchor mismatch for '+Path(p).name)
    def obj(pairs):
        x={}
        for k,v in pairs:
            need(k not in x,'duplicate JSON key');x[k]=v
        return x
    return json.loads(Path(p).read_bytes(),object_pairs_hook=obj)
def emit(p,z):
    with Path(p).open('x',encoding='utf-8') as f:
        json.dump(z,f,sort_keys=True,indent=2,allow_nan=False)
        f.write('\n');f.flush();os.fsync(f.fileno())
    return fsha(p)
def copy_bound(src,dst,sha):
    if dst.exists():
        need(fsha(dst)==sha,'existing private copy disagrees with frozen custodian hash')
        return
    need(fsha(src)==sha,'custodian bytes differ from anchored seal')
    with Path(src).open('rb') as s,dst.open('xb') as out:
        shutil.copyfileobj(s,out,length=1<<20);out.flush();os.fsync(out.fileno())
    need(fsha(dst)==sha,'copy readback failed')
def manifest(p,sha,stage):
    m=load(p,sha)
    need(m['schema']=='V42-private-derived-feature-bank-v1' and m['stage']==stage
         and m['rows']==(5520 if stage=='train' else 416),'wrong independent bank manifest')
    return m

def score(a):
    root=Path(a.dir); c=root/'AUDIT-CONTRACT.json'
    contract=load(c,a.expect_contract)
    need(contract['protocol']=='V42-GPU-NATIVE-1' and contract['optimizer_steps']==345 and
        contract['compiled_intake_sha']==fsha(root/'intake.jsonl'),'output intake mismatch')
    m=manifest(a.held_manifest,a.expect_held_manifest,'held')
    copy_bound(Path(a.held_manifest).parent/'v39.jsonl',root/'v39.jsonl',m['files']['v39.jsonl'])
    check=load(root/'checkpoints.json',a.expect_checkpoints)
    need(set(check)=={'before','after'} and check['after']['optimizer_steps']==345 and
        check['before']['optimizer_steps']==0 and all(x['base_revision']==BASE for x in check.values()),
        'initial/final checkpoint scope mismatch')
    for stage,want in (('before',a.expect_before),('after',a.expect_after)):
        need(fsha(root/(stage+'.jsonl'))==want,'wrong native stage tape')
    copy_bound(Path(a.parameter_audit_file),root/'parameter_audit.json',check['after']['parameter_audit_sha'])
    d={'schema':'V42-GPU-SCORES-PRETRUTH-1','protocol_sha':a.expect_contract,
       'held_bank_manifest_sha':a.expect_held_manifest,'files':{k:fsha(root/k) for k in FILES}}
    need(not (root/'truth.jsonl').exists(),'truth already copied into native score directory')
    return dict(score_seal_sha=emit(root/'score_seal.json',d),protocol_sha=a.expect_contract)

def join(a):
    root=Path(a.dir);s=load(root/'score_seal.json',a.expect_score_seal)
    need(s['schema']=='V42-GPU-SCORES-PRETRUTH-1' and s['protocol_sha']==a.expect_contract
         and s['held_bank_manifest_sha']==a.expect_held_manifest
         and set(s['files'])==set(FILES),'root did not provide the exact pretruth score seal')
    need(all(fsha(root/k)==v for k,v in s['files'].items()),'native score bytes changed after seal')
    load(root/'AUDIT-CONTRACT.json',a.expect_contract)
    held=manifest(a.held_manifest,a.expect_held_manifest,'held')
    train=manifest(a.train_manifest,a.expect_train_manifest,'train')
    copy_bound(Path(a.held_manifest).parent/'truth.jsonl',root/'truth.jsonl',held['files']['truth.jsonl'])
    copy_bound(Path(a.train_manifest).parent/'fingerprints.json',root/'train_fingerprints.json',train['files']['fingerprints.json'])
    copy_bound(Path(a.legacy_file),root/'legacy_fingerprints.json',a.expect_legacy)
    extras=('truth.jsonl','train_fingerprints.json','legacy_fingerprints.json')
    d={'schema':'V42-GPU-PAIRED-JOIN-1','protocol_sha':a.expect_contract,
       'prior_score_seal_sha':a.expect_score_seal,'held_bank_manifest_sha':a.expect_held_manifest,
       'train_bank_manifest_sha':a.expect_train_manifest,'files':s['files']|{k:fsha(root/k) for k in extras}}
    return dict(joined_seal_sha=emit(root/'seal.json',d),score_seal_sha=a.expect_score_seal,
                protocol_sha=a.expect_contract)

def cli():
    ap=argparse.ArgumentParser(description=__doc__)
    parts=ap.add_subparsers(dest='step',required=True)
    common=('dir','expect-contract','held-manifest','expect-held-manifest')
    for name,more in (
        ('score',('expect-checkpoints','expect-before','expect-after','parameter-audit-file')),
        ('join',('expect-score-seal','train-manifest','expect-train-manifest','legacy-file','expect-legacy'))):
        sp=parts.add_parser(name)
        for k in (*common,*more):sp.add_argument('--'+k,required=True)
    a=ap.parse_args()
    try:r=(score if a.step=='score' else join)(a)
    except (ValueError,KeyError,TypeError,AttributeError,OSError) as exc:sys.exit('UNRESOLVED: '+str(exc))
    print(json.dumps(r,sort_keys=True))

if __name__=='__main__':cli()
