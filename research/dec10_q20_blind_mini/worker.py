"""Single-request stdio conformance adapter; no persistent state or data lookup."""
import json
from pathlib import Path
import sys

# Allow only the bundled trusted reference player script in isolated mode.
sys.path.insert(0,str(Path(__file__).resolve().parent))
from players import pre,close

def once(x,policy):
    if x.get('phase')=='PRE':
        if set(x)!= {'phase','view'}:raise ValueError('unexpected PRE inputs')
        return pre(x['view'],policy)
    if x.get('phase')=='FINAL':
        if set(x)!= {'phase','view','committed','read'}:raise ValueError('unexpected FINAL inputs')
        return close(x['view'],x['committed'],x['read'],policy)
    raise ValueError('unknown worker phase')

if __name__=='__main__':
    p=json.load(sys.stdin)
    print(json.dumps(once(p,sys.argv[1]),sort_keys=True,separators=(',',':')))
