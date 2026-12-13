"""One fixed follow-up: same model/seed/cap, 16 pages only. Not a replacement for the stopped serial run."""
import ast
from pathlib import Path
import hashlib
import json
import gc
import time

script=Path(__file__).resolve()
s=script.with_name("fixture.py")
raw=s.read_bytes()
if hashlib.sha256(raw).hexdigest()!="270711bc17ae5d775c97c9da868a526e414bab348acc976d3d228d5e58f3857a":
    raise ValueError("wrong parent fixture")
tree=ast.parse(raw)
idx=next(i for i,x in enumerate(tree.body) if isinstance(x,ast.Assign) and
    len(x.targets)==1 and getattr(x.targets[0],"id",None)=="pages")
tree.body=tree.body[:idx]
ns={"__file__":str(s),"__name__":"fixture_setup"}
exec(compile(tree,str(s),"exec"),ns)
a=ns["a"]; receipt=ns["receipt"]; out=ns["out"]; need=ns["need"]
from audit import measured,frozen_hash
from packet import sha,signal
from resource import getrusage,RUSAGE_SELF
receipt["followup_sha256"]=hashlib.sha256(script.read_bytes()).hexdigest()
receipt["scope"]="16 only, isolated synthetic diagnostic; does not replace serial failure"
receipt["before"]=[frozen_hash(m) for m in (a.m,a.p)]
a.stage="encode"; before=a.p.calls
p,cost=measured(lambda:a.p(signal(16)),a.d)
need(p.requires_grad and p.shape==(1,1856,2560) and str(p.dtype)=="torch.bfloat16","shape")
h=sha(p)
t=time.monotonic()
branches=a.ebq(p.detach())
need(a.p.calls==before+1 and h==sha(p),"input changed")
receipt.update(pages=16,encode_cost=cost,forward_prefixes=1,packet_sha256=h,paired=branches,
               forwards_before_W=a.calls,ebq_s=time.monotonic()-t,
               after_EBQ=[frozen_hash(m) for m in (a.m,a.p)],status="EBQ_ONLY",
               maxrss_KiB=getrusage(RUSAGE_SELF).ru_maxrss)
need(receipt["before"]==receipt["after_EBQ"],"changed before W")
def save():
    tmp=out/"single.part"
    tmp.write_text(json.dumps(receipt,allow_nan=False,separators=(',',':'))+'\n')
    tmp.replace(out/"single.json")
    print(receipt["status"],receipt["maxrss_KiB"],flush=True)
save()
gc.collect()
a.stage="W"
try:
    grad,bwd=measured(lambda:a.backward(p),a.d)
except RuntimeError as err:
    if "DefaultCPUAllocator" not in str(err) or "Error code 12" not in str(err):
        raise
    receipt.update(status="W_ENOMEM_STOP",error=str(err).split("DefaultCPUAllocator:")[-1].strip(),
                   maxrss_KiB=getrusage(RUSAGE_SELF).ru_maxrss,gradient=None,after=None)
    save()
    raise SystemExit(12)
need(a.p.calls==before+1 and h==sha(p),"post-W prefix")
receipt.update(status="ISOLATED_W_ONLY",gradient=grad,backward=bwd,
               after=[frozen_hash(m) for m in (a.m,a.p)],maxrss_KiB=getrusage(RUSAGE_SELF).ru_maxrss)
need(receipt["before"]==receipt["after"],"changed after W")
save()

