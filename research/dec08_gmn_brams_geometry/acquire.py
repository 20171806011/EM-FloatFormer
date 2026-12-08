"""Fetch public BRAMS metadata and only the bounded fixed-station block."""
import json
import sys
from pathlib import Path
from urllib.parse import urlencode, urlsplit
from urllib.request import Request, urlopen
from concurrent.futures import ThreadPoolExecutor


BASE='https://brams.aeronomie.be'
AUDIO='BEHUMA'

def get(url,headers=None,limit=None,data=None):
    assert urlsplit(url).netloc=='brams.aeronomie.be'
    r=Request(url,headers=headers or {},data=data)
    for k in range(3):
        try:
            with urlopen(r,timeout=35) as stream:
                return stream.read() if limit is None else stream.read(limit)
        except (OSError,TimeoutError):
            if k==2: raise

def audio(m,out):
    name=m['wav_name']
    assert name==Path(name).name and name.endswith('_BEHUMA_SYS001.wav')
    file=out/name
    if not file.is_file():
        raw=get(m['wav_url'],limit=5_000_000)
        assert raw[:4]==b'RIFF' and len(raw)==8+int.from_bytes(raw[4:8],'little')
        file.write_bytes(raw)
    return file

def main(out, cached=None):
    out.mkdir(parents=True,exist_ok=True)
    if cached:
        a=json.loads(cached.read_text())
    else:
        p=[('from','2026-08-12 01:00:00'),('to','2026-08-12 03:00:00')]
        p.append(('system_code[]',AUDIO+'_SYS001'))
        a=json.loads(get(BASE+'/v1/file.php',data=urlencode(p).encode()))
        if isinstance(a,dict): a=list(a.values())
        if a and isinstance(a[0],list): a=[m for rows in a for m in rows]
        assert all('wav_name' in m for m in a)
    a=sorted((m for m in a if m['location_code']==AUDIO),key=lambda m:m['precise_start'])
    assert len(a)==25 and all((m['year'],m['month'],m['day'])==(2026,8,12) for m in a)
    (out/'manifest.json').write_text(json.dumps(a,indent=2)+'\n')
    with ThreadPoolExecutor(6) as ex:
        for f in ex.map(lambda m:audio(m,out),a): print(f.name,flush=True)

if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else None)
