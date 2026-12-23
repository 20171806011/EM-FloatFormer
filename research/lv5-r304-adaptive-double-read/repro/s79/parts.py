"""Check one or more of the eight shards of R304 Supplement 79.

Every requested shard is recomputed. No cached verdicts are used. For a
complete check, cover indices 0 through 7, in any order. If the command
is interrupted rerun just the missing indices. Stdlib Python 3.10+.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import lzma
import sys

import compare
import verify


if not __debug__:
    raise RuntimeError('enable assertions')

DIR = Path(__file__).resolve().parent
COUNT = 8


def summary(rows):
    record = ''.join(' '.join(map(str,row))+'\n' for row in sorted(rows))
    assert all(max(p,q)<-Q(1,10**8) for _,p,q,*_ in rows)
    item = {
        'cases':len(rows),
        'states':sum(row[3] for row in rows),
        'probabilities':sum(row[4] for row in rows),
        'multipliers':sum(row[5] for row in rows),
        'sha256':sha256(record.encode('ascii')).hexdigest(),
    }
    for j,s in ((1,'primary'),(2,'secondary')):
        value,key=max((row[j],row[0]) for row in rows)
        item[s] = [key,str(value)]
    return item


def check(source,parts):
    cfg=json.loads((source/'master.json').read_bytes())
    expected=json.loads((source/'shards.json').read_bytes())
    assert len(expected)==COUNT
    tasks=list(verify.jobs(set(cfg['groups']),set(cfg['layout'])))
    jobs={task[1]:task for task in tasks}
    assert len(tasks)==len(jobs)==17782
    assert len(cfg['master'])==2179 and all(type(x)==int for x in cfg['master'])
    keys=sorted(jobs)
    compare.setup(cfg)
    for i in parts:
        assert i in range(COUNT)
        raw=lzma.decompress((source/('proof-%02d.json.xz'%i)).read_bytes())
        chunk=json.loads(raw)
        del raw
        # Disjoint, exhaustive by construction over all eight calls.
        assert sorted(chunk)==keys[i::COUNT]
        rows=[]
        for name in sorted(chunk):
            task=list(jobs[name])
            task[4]=chunk[name]
            row=compare.one(task)
            assert row[0]==name and row[1]<0 and row[2]<0
            rows.append(row)
            if len(rows)%250==0:
                print('shard',i,len(rows),len(chunk),file=sys.stderr,flush=True)
        result=summary(rows)
        assert result==expected[i],(i,result)
        print('PASS shard',i,len(rows),result['sha256'],flush=True)
        del chunk
    if set(parts)==set(range(COUNT)):
        print('PASS all eight shards')
    else:
        print('partial check, omitted',sorted(set(range(COUNT))-set(parts)))


if __name__=='__main__':
    parts=list(map(int,sys.argv[1:])) if sys.argv[1:] else list(range(COUNT))
    check(DIR,parts)
