"""Adversarial receipt checks without modifying the frozen run or its output."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory

R=Path(__file__).resolve().parent
FILES=('blind.json','book.json','forecasts.json','candidates.json','truth.json')

def rewrite(path,fn):
    obj=json.loads(path.read_bytes()); fn(obj)
    path.write_text(json.dumps(obj))

def not_ok(step,run,error):
    r=subprocess.run([sys.executable,str(R/step[0]),*step[1],str(run),*step[2]],
                     capture_output=True,text=True)
    assert r.returncode!=0 and error in (r.stdout+r.stderr),r.stderr
    return error

def check(src):
    commit=sha256((src/'forecasts.json').read_bytes()).hexdigest()
    with TemporaryDirectory() as raw:
        path=Path(raw)
        for f in FILES: copy2(src/f,path/f)
        found=[]
        found.append(not_ok(('extract.py',['candidates'],['--commit','0'*64]),path,
                            'unseal requires existing committed forecast'))
        rewrite(path/'book.json',lambda b:b.update(fixed='D'))
        found.append(not_ok(('extract.py',['truth'],['--commit',commit]),path,
                            'book or original blind view no longer matches'))
        copy2(src/'book.json',path/'book.json')
        rewrite(path/'candidates.json',lambda b:b['episodes'][0]['id']['packet_sha256'].__setitem__(-1,'f'*64))
        found.append(not_ok(('score.py',[],['--commit',commit]),path,'exact forecast/receipt/truth join failed'))
        copy2(src/'candidates.json',path/'candidates.json')
        rewrite(path/'truth.json',lambda b:b['episodes'].append(b['episodes'][0]))
        found.append(not_ok(('score.py',[],['--commit',commit]),path,'duplicate receipt key'))
        copy2(src/'truth.json',path/'truth.json')
        rewrite(path/'blind.json',lambda b:next(r for r in b['episodes'] if
                             r['id']['parent']=='cf14').update(held_future_risk=0.))
        found.append(not_ok(('predict.py',[],[]),path,'unexpected held fields before decision'))
    print(json.dumps(found))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('run',type=Path)
    check(p.parse_args().run)
