"""Post-hoc sensitivity: remove only the exact requested-key prefix."""
import json,re,sys
from pathlib import Path
from collections import Counter
root=Path(sys.argv[1] if len(sys.argv)>1 else '.')
f=json.loads((root/'fixtures.json').read_text())
db={}
for l in (root/'outputs.jsonl').read_text().splitlines():
    row=json.loads(l)
    p=row['messages'][1]['content']
    db[p]=row['answer'].strip()
assert len(db)==78
keys=['First','Second']
rows={(r['id'],r['world']):r for r in f['states']}
pattern=re.compile(r'^[AB]@[0-9]{2}$')
def ask(r,i,patch=None,allow_prefix=False):
    p='Radio log:\n'+''.join(f'{a}: {b}\n' for a,b in zip(keys,r))
    if patch is not None: p+=f'Replacement: {keys[patch[0]]}: {patch[1]}\n'
    a=db[p+f'What is the current {keys[i]} record?']
    if allow_prefix: a=a.removeprefix(keys[i]+': ')
    return a if pattern.fullmatch(a) else None
stats={}
for allow in [False,True]:
    for style in ['snapshot','history']:
        for key in ['read','truth']:
            c=Counter()
            for e in f['edges']:
                o=rows[e['id'],e['old']]; n=rows[e['id'],e['new']]
                j=e['key']; patch=(j,e['patch']) if style=='history' else None
                b=[ask(o['read'],i,allow_prefix=allow) for i in range(2)]
                a=[ask(o['read'] if patch else n['read'],i,patch,allow) for i in range(2)]
                c['count']+=1
                c['valid_after_fields']+=sum(t is not None for t in a)
                c['updated_full']+=int(a[j]==n[key][j])
                c['untouched_full']+=int(a[1-j]==n[key][1-j])
                c['after_full']+=int(a==n[key])
                c['edge_full']+=int(a==n[key] and b==o[key])
            stats['/'.join(['matching-prefix' if allow else 'strict',style,key])]=dict(c)
print(json.dumps(stats,indent=2,sort_keys=True))
