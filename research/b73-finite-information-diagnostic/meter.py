"""Measure only commands explicitly invoked via this script. Logs remain outside numeric outputs."""
from pathlib import Path
import sys,resource,time,subprocess,json,datetime,os
root=Path(__file__).resolve().parent
def cap():
    resource.setrlimit(resource.RLIMIT_CPU,(60,65))
x=time.monotonic()
p=subprocess.run(sys.argv[1:],cwd=root,preexec_fn=cap,env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1'})
r=resource.getrusage(resource.RUSAGE_CHILDREN)
row=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),cmd=sys.argv[1:],wall_s=round(time.monotonic()-x,6),
         user_s=r.ru_utime,system_s=r.ru_stime,maxrss_KiB=r.ru_maxrss,rc=p.returncode)
with (root/'resource.jsonl').open('a') as f:f.write(json.dumps(row)+'\n')
print(row)
raise SystemExit(p.returncode)
