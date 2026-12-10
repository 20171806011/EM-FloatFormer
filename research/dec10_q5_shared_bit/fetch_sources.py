"""Read the published BRAMS source receipts and fetch only those 24 fixed parents."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess

BASE=Path(__file__).resolve().parent
WAV=BASE/'wav'
WAV.mkdir(exist_ok=True)
spec=json.loads((BASE/'SOURCE_MANIFEST.json').read_bytes())
def one(row):
    dst=WAV/f"{row['day']:02}-{row['station']}.wav"
    if not dst.exists():
        tmp=dst.with_suffix('.part')
        subprocess.run(['curl','-fsSL','--max-time','40','--max-filesize','5000000',
                        row['url'],'-o',str(tmp)],check=True)
        if sha256(tmp.read_bytes()).hexdigest()!=row['sha256']:
            raise ValueError(f'pinned upstream SHA mismatch: {dst.name}')
        tmp.replace(dst)
    if sha256(dst.read_bytes()).hexdigest()!=row['sha256']:
        raise ValueError(f'pinned SHA mismatch for cached file: {dst.name}')
    return dst.name
with ThreadPoolExecutor(6) as pool:
    for out in pool.map(one,spec['inputs']): print(out,flush=True)
