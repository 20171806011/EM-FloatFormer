"""Generate two committed challenge channels before solving; never overwrite."""
from fractions import Fraction as F
from pathlib import Path
from datetime import datetime,timezone
import json, secrets, hashlib, time
root=Path(__file__).resolve().parents[1]
digest=lambda b:hashlib.sha256(b).hexdigest()
proto=(root/'protocol.json').read_bytes()
obj=json.loads(proto)
def make(h):
    l=secrets.choice(range(3,11))
    def row(t):
        t=F(t,100)
        d=F(secrets.choice([-3,-1,1,3]),2000)
        a=(1-t)/4
        return [(1+3*t)/4,a+d,a-d,a]
    u=[row(h),row(l)]
    return [[str(row[(k-j)%4]/2) for row in u for j in range(4)] for k in range(4)]
strata=[range(72,75),range(52,60)]
if secrets.randbelow(2): strata.reverse()
log={"utc":datetime.now(timezone.utc).isoformat(),"protocol":digest(proto),"challenge_sha256":{}}
for i,s in enumerate(strata,1):
    b=(json.dumps({"P_x_given_theta":make(secrets.choice(s))},indent=2)+'\n').encode()
    with (root/'holdout'/('B%d.json'%i)).open('xb') as f:f.write(b)
    log['challenge_sha256']['B%d'%i]=digest(b)
log["generation_process_cpu_seconds"]=time.process_time()
with (root/'records'/'freeze.json').open('x') as f:json.dump(log,f,indent=2)
print(json.dumps(log,indent=2))
