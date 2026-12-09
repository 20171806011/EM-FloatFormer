"""Retrieve only known public Stage 9A panel, protocol, and inspected text."""
import hashlib, re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import Request, urlopen

BASE=Path(__file__).resolve().parent
def fetch(line):
    label,c,p=line.split('\t')
    assert re.fullmatch(r'[A-Za-z0-9_]+',label) and re.fullmatch(r'[0-9a-f]{40}',c)
    assert re.fullmatch(r'research/[\w/-]+/[\w-]+\.(md|py|json)',p)
    assert ('blind_inputs' not in p and 'truth_isolated' not in p and '/gate' not in p)
    assert Path(p).suffix!='.json' or Path(p).name in {'routing_host.json','routing_truth.json','sdr_results.json'}
    name=label+Path(p).suffix
    u=f'https://raw.githubusercontent.com/20171806011/EM-FloatFormer/{c}/{p}'
    req=Request(u,headers={'User-Agent':'bounded public paired report audit','Accept-Encoding':'identity'})
    with urlopen(req,timeout=25) as f:
        assert f.status==200
        b=f.read(300_001)
    assert len(b)<=300_000
    (BASE/'source'/name).write_bytes(b)
    return hashlib.sha256(b).hexdigest()+'  source/'+name
if __name__=='__main__':
    (BASE/'source').mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=5) as e:
        print('\n'.join(e.map(fetch,(BASE/'sources.tsv').read_text().splitlines())))
