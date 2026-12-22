"""Join per-shard PASS lines with the repository's exact certified row table.
Run after a replay with one log for each job, beside the repo (see README).
This validates completeness and the worst bound, not the map from graphs to local keys.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import sys,re,json,lzma
assert __debug__
src=Path(sys.argv[1])/'repro'/'s79'
logs='\n'.join(Path(name).read_text() for name in sys.argv[2:])
raw=lzma.decompress((src/'bounds.txt.xz').read_bytes())
table=raw.decode('ascii').splitlines(keepends=True)
cfg=json.loads((src/'master.json').read_bytes())
keys=[line.split()[0] for line in table]
expected=json.loads((src/'shards.json').read_bytes())
assert sorted(set(keys))==keys and len(keys)==17782
assert len(raw)==4022675 and sha256(raw).hexdigest()=='0cf8587609bb052ae2256595bafcc0d94982458153f96cbd99c13f40afe1dbb5'
print('Sorted distinct keys and expected table hash:',len(keys),sha256(raw).hexdigest())
found=set()
for i,c in enumerate(expected):
 rows=table[i::8]
 sig=sha256(''.join(rows).encode()).hexdigest()
 assert len(rows)==c['cases'] and sig==c['sha256']
 if f'PASS shard {i} {len(rows)} {sig}' in logs.splitlines():
  found.add(i)
 print('shard',i,'size',len(rows),'replay log matched:',i in found)
print('Independent aggregate check of signed bounds')
def unpack(line):
 a,b,c,d,e,f,g=line.split()
 return a,Q(b),Q(c),int(d),int(e),int(f),int(g)
parsed=list(map(unpack,table))
maxrow=max(parsed,key=lambda r:max(r[1],r[2]))
assert maxrow[0]=='2.8.3.3.0.0/1/0:1#0@8~TT'
assert max(maxrow[1:3]) < -Q(654725,10**12)
relax=((1+Q(1,10**11))**28-1)/(10**11+cfg['master'][1702])
upper=max(max(p,s)+relax*m for _,p,s,_,_,_,m in parsed)
assert upper <= -Q(65470794,10**14)
print('maximum',float(max(maxrow[1:3])),'perturbed upper',float(upper))
print('states, probabilities, multipliers',*[sum(r[i] for r in parsed) for i in (3,4,5)])
assert found==set(range(8)), 'missing PASS lines for '+str(sorted(set(range(8))-found))
print('PASS all 8 shard transcripts and aggregate bounds, 17,782 keys')
