"""Exploratory, explicitly post hoc: condition on whether the front-end patch changed."""
from pathlib import Path
import json
from collections import Counter
from score import parse
f=json.loads(Path('fixtures.json').read_text());s=json.loads(Path('scores.json').read_text())
ix={(x['id'],x['world']):x for x in f['states']}
d={}
for e in s['edge_responses']:
    old=ix[e['id'],e['old']];new=ix[e['id'],e['new']]; k=e['key']
    for cls,inc in [('read_changed',old['read'][k]!=new['read'][k]),('read_unchanged',old['read'][k]==new['read'][k]),
                    ('selector_correct_both_sides',old['read']==old['truth'] and new['read']==new['truth'])]:
        if not inc:continue
        for arm in ('snapshot','history'):
            c=d.setdefault(cls,{}).setdefault(arm,Counter());c['n']+=1
            out=e['after_'+arm]
            updated=parse(out[k]);untouched=parse(out[1-k]);oldkey=parse(old['read'][k]);newkey=parse(new['read'][k])
            c['edited_correct']+=updated==newkey;c['untouched_correct']+=untouched==parse(new['read'][1-k])
            c['all_after']+=all(parse(x)==parse(y) for x,y in zip(out,new['read']))
            if oldkey!=newkey:c['edited_still_old']+=updated==oldkey
            c['edited_malformed']+=updated==(None,None)
Path('breakdown.json').write_text(json.dumps(d,indent=2)+'\n')
