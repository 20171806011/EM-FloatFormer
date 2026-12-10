"""Fetch only locked byte ranges; reject changed objects and non-range replies."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parent
S=json.loads((ROOT/'source.json').read_bytes())
RAW=ROOT/'raw'; RAW.mkdir(exist_ok=True)
R=S['record_bytes']; W=S['window_records']; NW=S['windows']
def fetch(x):
    run,p,j=x
    assert p['point_count']*R==p['bytes']
    first=(2*j+1)*p['point_count']//(2*NW)
    lo=first*R; hi=(first+W)*R-1
    path=RAW/f'{run}-{j}.bin'
    def receipt(data):
        if len(data)!=W*R: raise ValueError('range length')
        if any(struct.unpack_from('<Q',data,i*R)[0]+16 != R for i in range(W)):
            raise ValueError('frame alignment')
        return {'parent':run,'window':j,'first_record':first,'byte_start':lo,
            'byte_end':hi,'sha256':sha256(data).hexdigest(),'etag':p['etag']}
    if path.exists() and (ROOT/'range_manifest.json').exists(): return receipt(path.read_bytes())
    with tempfile.TemporaryDirectory(dir=RAW) as tmp:
        tmp=Path(tmp); body=tmp/'payload'; hdr=tmp/'headers'
        for attempt in range(3):
            url=f"https://darus.uni-stuttgart.de/api/access/datafile/{p['file_id']}?q16cube={run}{j}&attempt={attempt}"
            args=['curl','-fLsS','--connect-timeout','15','--max-time','48','--max-filesize',str(hi-lo+1),
                '--range',f'{lo}-{hi}','-D',str(hdr),'-o',str(body),url]
            got=subprocess.run(args,capture_output=True)
            if got.returncode==0:
                h=hdr.read_text()
                if ('HTTP/2 206' in h or 'HTTP/1.1 206' in h) and \
                    f'content-range: bytes {lo}-{hi}/{p["bytes"]}' in h.lower() and \
                    p['etag'] in (re.findall(r'(?im)^etag:\s*"([^"]+)"',h)):
                    res=receipt(body.read_bytes())
                    body.replace(path)
                    return res
            time.sleep(1+attempt)
        raise RuntimeError(f'{run}/{j}: strict range unavailable; no full object fallback')
def main():
    allargs=[(run,p,j) for run,p in S['parents'].items() for j in range(NW)]
    with ThreadPoolExecutor(4) as pool: fetched=list(pool.map(fetch,allargs))
    path=ROOT/'range_manifest.json'
    if path.exists():
        if json.loads(path.read_bytes())!=fetched: raise RuntimeError('published manifest differs')
    else: path.write_text(json.dumps(fetched,indent=2,sort_keys=True)+'\n')
    offset=RAW/'publisher_offsets.json'
    if not offset.exists():
        subprocess.run(['curl','-fLsS','--max-time','20','--max-filesize','20000',S['publisher_offsets'],'-o',str(offset)],check=True)
    if sha256(offset.read_bytes()).hexdigest()!=S['offsets_sha256']: raise RuntimeError('offset JSON differs')
    print(f'{len(fetched)} strict ranges; {len(fetched)*W*R} payload bytes; offsets SHA-256 {sha256(offset.read_bytes()).hexdigest()}')
if __name__=='__main__':main()
