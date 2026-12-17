"""Join only on UID after blind predictions are closed. No predictions accessible to generator."""
from pathlib import Path
import sys
import dataset42 as d
def join(base):
    lines=list(d.lines(base/'parent.jsonl'))
    q={z['uid']:z['parent_sha'] for z in lines}
    inp=list(d.lines(base/'evaluator/base.jsonl'))
    if not len(lines)==len(inp)==len(q)==len({z['uid'] for z in inp}): raise ValueError('join count')
    if set(q)!={z['uid'] for z in inp}:raise ValueError('different UIDs')
    for f in ('raw','compact','pre'):
        for which in ('primary','wrong'):
            if not (base/(f+'.'+which+'.jsonl')).exists():raise ValueError('finish witness first')
    with (base/'evaluator/truth.jsonl').open('x') as fp:
        for row in inp:fp.write(d.canon(dict(row,parent_sha=q[row['uid']]))+'\n')
if __name__=='__main__':join(Path(sys.argv[1]))

