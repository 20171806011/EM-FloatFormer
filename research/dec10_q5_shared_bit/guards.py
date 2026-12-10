"""Receipt failures only; leave the actual scored run unmodified."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from source import digest

BASE=Path(__file__).resolve().parent
def reject(cmd,args,msg):
    p=subprocess.run([sys.executable,'-B',str(BASE/cmd),*map(str,args)],capture_output=True,text=True)
    if p.returncode==0 or msg not in p.stderr:
        raise AssertionError(p.stderr)

def rewrite(path,edit):
    obj=json.loads(path.read_text());edit(obj)
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')

def main(run):
    with TemporaryDirectory() as tmp:
        r=Path(tmp)
        for f in ('commit.json','truth.json','blind.npz'):
            shutil.copy(run/f,r/f)
        h=digest(r/'commit.json')
        reject('truth.py',[r,'--seal','0'*64],'commit identity failed')
        blind=r/'blind.npz'
        with blind.open('ab') as f:f.write(b'changed blind bytes')
        reject('truth.py',[r,'--seal',h],'blind input changed')
        shutil.copy(run/'blind.npz',blind)
        def rid(x):
            stale=next(iter(x['rows']))
            x['rows']['f'*64]=x['rows'].pop(stale)
        rewrite(r/'truth.json',rid)
        reject('score.py',[r,'--seal',h],'ID mismatch across commitment and truth')
        shutil.copy(run/'truth.json',r/'truth.json')
        rewrite(r/'commit.json',lambda d:d['bits_per_trial'].update(shared=2))
        new=digest(r/'commit.json')
        rewrite(r/'truth.json',lambda d:d.update(commit_sha256=new))
        reject('score.py',[r,'--seal',new],'retained bit width mismatch')
        print('PASS wrong commitment, edited blind waveform, mismatched physical truth ID, changed cache width')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('run',type=Path);main(p.parse_args().run)
