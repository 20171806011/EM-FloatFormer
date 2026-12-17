"""Fetch only public text/source artifacts pinned by this audit; verify bytes."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import urllib.request

ROOT = Path(__file__).resolve().parent
BASE = "https://raw.githubusercontent.com/20171806011/EM-FloatFormer"

def fetch(item):
    pin,digest,relative = item
    f = ROOT/"input"/relative
    if f.exists() and hashlib.sha256(f.read_bytes()).hexdigest()==digest:
        return
    with urllib.request.urlopen(f"{BASE}/{pin}/{relative}",timeout=60) as afile:
        data=afile.read()
    if hashlib.sha256(data).hexdigest()!=digest:
        raise ValueError("Hash mismatch for " + relative)
    f.parent.mkdir(parents=True,exist_ok=True)
    f.write_bytes(data)

if __name__=="__main__":
    items=[l.split("\t") for l in (ROOT/"public_inputs.tsv").read_text().splitlines() if l]
    with ThreadPoolExecutor(max_workers=6) as w:
        list(w.map(fetch,items))
    print(f"{len(items)} public pinned artifacts present and SHA-256 verified")
