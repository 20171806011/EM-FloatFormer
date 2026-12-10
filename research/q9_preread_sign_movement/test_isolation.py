"""Check only named prepare inputs and rejection of modified commitments."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

script=Path(__file__).resolve().with_name("experiment.py")
reg=json.loads(script.with_name("REGISTERED.json").read_text())
runtime=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
def call(*args, ok=True):
    p=subprocess.run([sys.executable,"-B",str(script),*map(str,args)],
                     env=runtime,capture_output=True,text=True)
    if ok: assert p.returncode==0, p.stderr
    else: assert p.returncode!=0 and p.stdout==""
    return p.stdout

with tempfile.TemporaryDirectory() as root:
    root=Path(root); end=root/"withheld"
    call("partition",Path(sys.argv[1]),root/"split")
    receipts=[]
    for x in reg:
        g=x["environment"]; held=root/"split"/f"held{g}"
        end.mkdir(exist_ok=True)
        shutil.move(held/"scorer",end/f"held{g}")
        assert not (held/"scorer").exists()
        p=call("prepare",held/"chooser",root/f"commit{g}")
        assert json.loads(p)==x
        receipts.append(x)
    assert receipts==reg
    for x in reg:
        g=x["environment"]
        ch=root/"split"/f"held{g}"/"chooser"
        s=end/f"held{g}"/"offered-hidden.json"
        lock=root/f"commit{g}"
        call("score",ch/"prefix.json",s,lock,"0"*64,ok=False)
        model=lock/"model.json"; before=model.read_text()
        model.write_text(before+"\n")
        call("score",ch/"prefix.json",s,lock,x["commit_sha256"],ok=False)
        model.write_text(before)
        prefix=ch/"prefix.json";before=prefix.read_text()
        prefix.write_text(before+"\n")
        call("score",prefix,s,lock,x["commit_sha256"],ok=False)
        prefix.write_text(before)
    print("PASS: 3 forecasts reproduced with all scorer directories removed; 9 altered digest/model/prefix cases rejected.")
