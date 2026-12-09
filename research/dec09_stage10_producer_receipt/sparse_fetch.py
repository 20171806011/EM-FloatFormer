"""Only allow-listed public text code and manifest artifacts; no row or observation payloads."""
import hashlib,re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import Request,urlopen

D=Path(__file__).resolve().parent
def fetch(row):
    name,commit,p=row.split('\t')
    assert re.fullmatch(r'[a-z0-9_]+',name) and re.fullmatch(r'[a-f0-9]{40}',commit)
    assert re.fullmatch(r'research/[a-zA-Z0-9_./-]+\.(md|json|py)',p)
    assert not (p.endswith('truth_isolated.json') or p.endswith('csi_emit_predictions.json') or
                '/gate1_emit/' in p or ('/blind_inputs/' in p and not p.endswith(('PROTOCOL_SPEC.md','PUBLIC_MANIFEST.json'))))
    f=D/'source'/(name+Path(p).suffix)
    u=f'https://raw.githubusercontent.com/20171806011/EM-FloatFormer/{commit}/{p}'
    q=Request(u,headers={'User-Agent':'bounded EM-FloatFormer public metadata audit','Accept-Encoding':'identity'})
    with urlopen(q,timeout=25) as r:
        assert r.status==200
        b=r.read(95_001)
    assert len(b)<=95_000
    f.write_bytes(b)
    return f'{hashlib.sha256(b).hexdigest()}  source/{f.name}'
if __name__=='__main__':
    (D/'source').mkdir(exist_ok=True)
    rows=(D/'selected.tsv').read_text().splitlines()
    with ThreadPoolExecutor(max_workers=5) as e:
        print('\n'.join(e.map(fetch,rows)))
