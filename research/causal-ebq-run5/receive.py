"""Optional *future* payload receipt. Does not score, pick samples, or run on import.
Use only in a separate clean, disposable copy of the protocol. This first-fetch
lock is a local fingerprint, NOT a provider-signed digest of the ranges.
"""
from pathlib import Path
import json
import sys
from hashlib import sha256
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from subset import ROWS,META,L,filename,collect
from decode import extract,require


def receive(root,network):
    root=root.resolve()
    require(root!=HERE and HERE not in root.parents,'use a separate input directory')
    receipt=HERE/'pinned.json'
    require(not receipt.exists() and not receipt.is_symlink(),'do not overwrite a receipt')
    if network:
        collect(root,None)
    keys=set(META)|{filename(i) for i in ROWS}
    require({p.name for p in root.iterdir()}==keys,'incomplete or extra files')
    pins={}
    for name in sorted(keys):
        p=root/name
        require(not p.is_symlink() and p.is_file() and p.stat().st_size<=L,'regular files only')
        pins[name]=sha256(p.read_bytes()).hexdigest()
        if name in META:
            require(pins[name]==META[name],'wrong public setup')
    # CRC, exact row schema & clock parsing; no answer or location scoring.
    for i in ROWS:
        extract(root,i,'clock')
    with receipt.open('x',encoding='utf8') as f:
        f.write(json.dumps(pins,sort_keys=True,indent=2)+'\n')
    print('New 40-frame receipt in this copy only; check provenance before scoring.')
    print(sha256(receipt.read_bytes()).hexdigest(),'pinned.json')


if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('--offline','--fetch-once'):
        sys.exit('usage: receive.py (--offline|--fetch-once) separate-directory')
    receive(Path(sys.argv[2]),sys.argv[1]=='--fetch-once')

