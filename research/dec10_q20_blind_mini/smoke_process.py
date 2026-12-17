"""Replay exact views from each parent in a fresh minimal reference worker.

Scorer-side file access in this smoke runner is intentional; the separately
launched trusted worker receives a whitelist JSON and only code in temp cwd.
This is not an OS sandbox against replacement/untrusted implementations.
"""
import argparse
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from physical import jread
from players import POLICIES,ROLES
from stage import view

BASE=Path(__file__).resolve().parent

def invoke(where,request,policy):
    raw=json.dumps(request,sort_keys=True,separators=(',',':'))
    r=subprocess.run([sys.executable,'-I','-B',str(where/'worker.py'),policy],
                     input=raw,text=True,cwd=where,env={},
                     capture_output=True,check=True,timeout=6)
    if r.stderr:raise ValueError(r.stderr)
    return json.loads(r.stdout)

def main(run):
    w=jread(run/'wires.json')['wires'];p=jread(run/'first.json')['choices']
    b=jread(run/'broker.json')['delivered'];f=jread(run/'final.json')['answers']
    t=jread(run/'judge.json')['truth']
    selected={}
    for i,r in sorted(t.items()):
        selected.setdefault((r['source_sha256'],r['mode']),i)
    if len(selected)!=16:raise ValueError('smoke needs two masks across eight parents')
    cnt={'PRE':0,'FINAL':0}
    with TemporaryDirectory() as tmp:
        where=Path(tmp)
        for n in ('worker.py','players.py'):shutil.copy2(BASE/n,where/n)
        assert sorted(k.name for k in where.iterdir())==['players.py','worker.py']
        for i in selected.values():
            for k in POLICIES:
                for q in ROLES:
                    v=view(w[i],q)
                    q0=invoke(where,{'phase':'PRE','view':v},k)
                    if q0!=p[i][k][q]:raise ValueError('reference PRE view mismatch')
                    cnt['PRE']+=1
                    for a in (('-1','1') if q=='FUTURE' else (None,)):
                        delivery=None if a is None else b[i][k][a]
                        q1=invoke(where,{'phase':'FINAL','view':v,'committed':q0,'read':delivery},k)
                        truth=f[i][k][q] if a is None else f[i][k][q][a]
                        if q1!=truth:raise ValueError('reference FINAL view mismatch')
                        cnt['FINAL']+=1
    print(json.dumps({'isolated_reference_process_per_exchange':cnt,'parents':8,
                      'selected_old_variants':16,'no_external_host':True,
                      'scope':'fresh trusted process/cwd, no hostile-worker sandbox'},sort_keys=True))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('run',type=Path);main(p.parse_args().run)
