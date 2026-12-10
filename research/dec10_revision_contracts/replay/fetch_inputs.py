"""Optional: recover each small unmodified public fixture; verify before writing."""
import hashlib
from pathlib import Path
from urllib.request import urlopen
ROOT=Path(__file__).resolve().parent
BASE='https://raw.githubusercontent.com/20171806011/EM-FloatFormer/'
SOURCES={'score':('b41d10d66e916ef27ea738e6067b14063635b5be','research/dec08_revision_scope'),
         'typed':('34cfb6f11b08920fceaf97eaf9bddfbc72f393dd','research/dec09_brams_typed_revision')}
for line in (ROOT/'INPUTS.sha256').read_text().splitlines():
    expect,rel=line.split(); path=ROOT/rel
    sha,folder=SOURCES[path.parent.name]
    if path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest()==expect:continue
    with urlopen(BASE+f'{sha}/{folder}/{path.name}',timeout=30) as fh: data=fh.read()
    if hashlib.sha256(data).hexdigest()!=expect: raise ValueError(rel)
    path.parent.mkdir(parents=True,exist_ok=True); path.write_bytes(data)
