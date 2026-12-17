"""Fetch only pinned public reports and aggregate JSONs, never waveform/host payloads."""
import hashlib, re, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import Request, urlopen

BASE=Path(__file__).resolve().parent
OWNER="20171806011/EM-FloatFormer"
LIMIT=1_500_000
def get(spec):
  name,commit,p=spec
  assert re.fullmatch(r"[\w]+",name) and re.fullmatch(r"[0-9a-f]{40}",commit)
  assert re.fullmatch(r"research/[\w/-]+[/\w-]+\.(json|md)",p)
  assert 'raw' not in p and 'blind_inputs' not in p
  file=BASE/'source'/(name+Path(p).suffix)
  u=f"https://raw.githubusercontent.com/{OWNER}/{commit}/{p}"
  req=Request(u,headers={"User-Agent":"EM-FloatFormer bounded public aggregate archive audit","Accept-Encoding":"identity"})
  with urlopen(req,timeout=20) as res:
      assert res.status==200
      b=res.read(LIMIT+1)
  assert len(b)<=LIMIT
  file.write_bytes(b)
  return f"{hashlib.sha256(b).hexdigest()}  source/{file.name}"
if __name__=='__main__':
  p=BASE/'source'
  p.mkdir(exist_ok=True)
  specs=[line.split('\t') for line in (BASE/'pinned_sources.tsv').read_text().splitlines() if line]
  with ThreadPoolExecutor(max_workers=6) as pool:
    print("\n".join(pool.map(get,specs)))
