#!/usr/bin/env python3
"""A strongly perturbed suffix must not affect any locked code or old-label score."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import sys
import tempfile

from replay import decode, digest, fmt, prep, score


def main(base):
    old=base/'prefix/visible.json'
    original_commit=base/'precommit.json'
    original_tail=base/'scorer/sealed-suffix.json'
    rows,cod=[json.loads(p.read_text(encoding='utf-8')) for p in (original_tail,original_commit)]
    base_sha=digest(original_commit.read_bytes())
    expected_keys={'i','g','messages'}
    lens={'shared1':1,'privateLoc':1,'privateComp':1,'privateForeXOR':1,'persist1':1,'coordinates2':2,'noWave':0}
    for r in cod['policies']:
        assert set(r)==expected_keys and {k:len(v) for k,v in r['messages'].items()}==lens
        d0=decode(r['messages'])
        perturbed=dict(r['messages'])
        for flag,arm in (('privateForeXOR','private_1_focus_forecast_XOR'),
                         ('privateLoc','private_1_focus_loc'),
                         ('privateComp','private_1_focus_compare')):
            perturbed[flag]=[1-perturbed[flag][0]]
            d1=decode(perturbed)
            assert d1[arm]!=d0[arm]
            assert all(d1[k]==d0[k] for k in d0 if k!=arm)
            perturbed[flag]=r['messages'][flag]
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        clean=d/'only-visible'
        clean.mkdir()
        (clean/'visible.json').write_bytes(old.read_bytes())
        with redirect_stdout(StringIO()):
            prep(clean/'visible.json',clean/'precommit.json')
        assert (clean/'precommit.json').read_bytes()==original_commit.read_bytes()
        s1,s2=d/'s1.json',d/'s2.json'
        s1.write_bytes(fmt([dict(r,suffix=['100']*8) for r in rows]))
        s2.write_bytes(fmt([dict(r,suffix=['-100']*8) for r in rows]))
        x,y=d/'r1.json',d/'r2.json'
        score(old,original_commit,s1,x,base_sha)
        score(old,original_commit,s2,y,base_sha)
        a,b=[json.loads(p.read_text(encoding='utf-8'))['per_original_deployment'] for p in (x,y)]
        for k in a:
            g,h=a[k],b[k]
            assert g['marginal_ones'][2]==g['n'] and h['marginal_ones'][2]==0
            assert g['counterfactual_synthetic_only']==h['counterfactual_synthetic_only']
            assert all(g['scores'][arm]['hits'][:2]==h['scores'][arm]['hits'][:2] for arm in g['scores'])
        assert digest(original_commit.read_bytes())==base_sha
    print('prefix-only identical receipt; fixed field isolation; flipped suffix changes only true forecasting scores')


if __name__=='__main__':
    main(Path(sys.argv[1]))
