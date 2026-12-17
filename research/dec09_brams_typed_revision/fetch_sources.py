from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from sources import sources

def fetch(x):
    d,s,u=x
    p=Path(f'wav/{d}-{s}.wav')
    tmp=p.with_suffix('.part')
    if p.exists(): return (x[:2], 'cached')
    r=run(['curl','-fsSL','--max-time','32','--max-filesize','5000000',u,'-o',str(tmp)])
    if r.returncode: return (x[:2],r.returncode)
    if tmp.stat().st_size<200000 or tmp.open('rb').read(4)!=b'RIFF': return (x[:2], 'not-full-riff')
    tmp.replace(p)
    return (x[:2],p.stat().st_size)
Path('wav').mkdir(exist_ok=True)
with ThreadPoolExecutor(6) as e:
    for v in e.map(fetch,sources()): print(v, flush=True)
