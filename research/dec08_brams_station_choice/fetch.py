"""Download exactly the files in the metadata-frozen selection."""
import concurrent.futures, json, subprocess
from pathlib import Path
from urllib.parse import urlsplit
root=Path('wav')
root.mkdir(exist_ok=True)
def get(m):
    url=m['wav_url']; parts=urlsplit(url)
    assert (parts.scheme,parts.netloc,parts.path)==('https','brams.aeronomie.be','/downloader.php')
    name=m['wav_name']
    assert Path(name).name==name and name.startswith('RAD_BEDOUR_202608') and name.endswith('.wav')
    p=root/name
    if not p.exists():
        tmp=p.with_suffix('.part')
        subprocess.run(['curl','-fSsL','--retry','2','--max-time','80','--max-filesize','5000000',url,'-o',str(tmp)],check=True)
        b=tmp.read_bytes()
        assert len(b)==int.from_bytes(b[4:8],'little')+8 and b[:4]==b'RIFF'
        tmp.replace(p)
    return p.name
with concurrent.futures.ThreadPoolExecutor(8) as pool:
    for name in pool.map(get,json.loads(Path('manifest.json').read_text())): print(name,flush=True)
