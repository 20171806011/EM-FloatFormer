#!/usr/bin/env python3
"""MovementAAL, no tuning. Partition -> seal prefix-only codes -> reveal and score."""
from collections import Counter
import csv
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

ZIP_SHA = 'c657ee8635275145b11c9e4ed3b4647b876f8acb638e61e7b1a6a18f27e0472a'
HERE = Path(__file__).resolve().parent


def digest(b):
    return sha256(b).hexdigest()


def json_read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def fmt(value):
    data = json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2)
    return (data+'\n').encode('utf-8')


def csv_rows(z, path):
    rows = list(csv.reader(StringIO(z.read(path).decode('utf-8-sig'))))
    return rows


def partition(src, base):
    assert digest(src.read_bytes()) == ZIP_SHA
    pre, post = [], []
    counts = Counter()
    with ZipFile(src) as zipf:
        ids = [tuple(map(int,row)) for row in csv_rows(zipf,'groups/MovementAAL_DatasetGroup.csv')[1:]]
        assert ids==sorted(set(ids)) and len(ids)==314
        for i,g in ids:
            r = csv_rows(zipf, f'dataset/MovementAAL_RSS_{i}.csv')
            assert g in (1,2,3) and len(r[0])==4 and r[0][0].lstrip().startswith('#')
            r = r[1:]
            counts['records'] += 1
            counts['rows'] += len(r)
            if len(r)<24:
                continue
            assert all(len(k)==4 for k in r[:24])
            pre.append({'i':i,'g':g,'prefix':[row[:2] for row in r[:16]]})
            post.append({'i':i,'g':g,'suffix':[row[1] for row in r[16:24]]})
    assert counts=={'records':314,'rows':13197} and len(pre)==len(post)==279
    (base/'prefix').mkdir(parents=True)
    (base/'scorer').mkdir()
    (base/'prefix/visible.json').write_bytes(fmt(pre))
    (base/'scorer/sealed-suffix.json').write_bytes(fmt(post))


def old_labels(block):
    assert len(block)==16 and all(len(row)==2 for row in block)
    a,b = block[:8], block[8:]
    c0,c1 = [sum(F(row[j]) for row in b) for j in (0,1)]
    d0,d1 = [sum(F(row[j]) for row in a) for j in (0,1)]
    return int(c0>d0),int(c1>d1),(c0==d0,c1==d1),c1


def encode(block):
    u,v,_,_ = old_labels(block)
    return {'shared1':[int(bool(u or v))],
            'privateLoc':[u], 'privateComp':[v], 'privateForeXOR':[u^v],
            'persist1':[v], 'coordinates2':[u,v], 'noWave':[]}


def prep(visible, output):
    rows = json_read(visible)
    assert all(set(row)=={'i','g','prefix'} for row in rows)
    reg = {'input_prefix_sha256':digest(visible.read_bytes()),
           'protocol_sha256':digest((HERE/'PROTOCOL.md').read_bytes()),
           'script_sha256':digest(Path(__file__).read_bytes()),
           'policies':[{'i': row['i'], 'g':row['g'], 'messages':encode(row['prefix'])} for row in rows]}
    output.write_bytes(fmt(reg))
    print(digest(output.read_bytes()))


def decode(messages):
    (s,) = messages['shared1']
    (u,) = messages['privateLoc']
    (v,) = messages['privateComp']
    (xor,) = messages['privateForeXOR']
    (pv,) = messages['persist1']
    (cu,cv) = messages['coordinates2']
    assert not messages['noWave']
    # None denotes a source-blind fair coin. The three private decoders cannot see the other fields.
    return {'shared_1_parity_orientation':(s,s,s),
            'private_1_focus_loc':(u,None,None),
            'private_1_focus_compare':(None,v,None),
            'private_1_focus_forecast_XOR':(None,None,xor),
            'shared_1_persistence_control':(None,pv,pv),
            'shared_2_XOR':(cu,cv,cu^cv),
            'shared_2_persistence':(cu,cv,cv),
            'no_wave_fair_coin':(None,None,None)}


def vec_count(h, truth):
    return tuple(F(1,2) if y is None else F(y==t) for y,t in zip(h,truth,strict=True))


def clear_row(group_size, hits):
    val = [v/group_size for v in hits]
    return {'hits':[str(x) for x in hits], 'accuracy_percent':[round(float(100*v),4) for v in val],
            'worst_task_accuracy_percent':round(float(100*min(val)),4)}


def score(visible, commit, suffix, output, locked_digest):
    assert digest(commit.read_bytes())==locked_digest
    env = json_read(commit)
    assert env['input_prefix_sha256']==digest(visible.read_bytes())
    assert env['protocol_sha256']==digest((HERE/'PROTOCOL.md').read_bytes())
    assert env['script_sha256']==digest(Path(__file__).read_bytes())
    a,b,c = json_read(visible),env['policies'],json_read(suffix)
    assert all(set(r)=={'i','g','suffix'} for r in c)
    matrices = {}
    for x,y,z in zip(a,b,c,strict=True):
        assert all(x[k]==y[k]==z[k] for k in ('i','g')) and len(z['suffix'])==8
        row = matrices.setdefault(x['g'],{'n':0,'joint':Counter(),'parity_disagree_u_v':Counter(),
                             'parity_disagree':0,'ties':[0,0,0],'scores':{},'counterfactual_synthetic_only':{},
                             'marginal_ones':[0,0,0]})
        u,v,ties,last = old_labels(x['prefix'])
        now = sum(F(j) for j in z['suffix'])
        w = int(now>last)
        truth = (u,v,w)
        row['n']+=1
        row['joint'][''.join(map(str,truth))]+=1
        row['parity_disagree'] += (w!=(u^v))
        if w!=(u^v):
            row['parity_disagree_u_v'][f'{u}{v}'] += 1
        for j,tie in enumerate((*ties,now==last)):
            row['ties'][j] += tie
            row['marginal_ones'][j] += truth[j]
        d = decode(y['messages'])
        for ds, ts in ((row['scores'],truth),(row['counterfactual_synthetic_only'],(u,v,u^v))):
            for arm,answer in d.items():
                c = vec_count(answer,ts)
                ds[arm] = [p+q for p,q in zip(ds.get(arm,[0]*3),c,strict=True)]
    for row in matrices.values():
        n = row['n']
        row['optimistic_best_fixed_constant_accuracy_percent_real'] = [round(100*max(k,n-k)/n,4) for k in row['marginal_ones']]
        for key in ('scores','counterfactual_synthetic_only'):
            arms = row[key]
            names = ('private_1_focus_loc','private_1_focus_compare','private_1_focus_forecast_XOR')
            arms['private_1_uniform_public_allocation'] = [sum(arms[k][i] for k in names)/3 for i in range(3)]
            row[key]={k:clear_row(n,v) for k,v in arms.items()}
    output.write_bytes(fmt({'policy_sha256':locked_digest, 'n_eligible':sum(g['n'] for g in matrices.values()),
                            'n_distinct_original_deployment_groups':len(matrices),
                            'outcome_column_order':['locate','compare','forecast'], 'per_original_deployment':matrices}))


def main(a):
    match a:
        case ['partition',src,base]:
            partition(Path(src),Path(base))
        case ['prepare',visible,commit]:
            prep(Path(visible),Path(commit))
        case ['score',visible,commit,suffix,result,locking_hash]:
            score(Path(visible),Path(commit),Path(suffix),Path(result),locking_hash)
        case _:
            raise ValueError('partition ARCHIVE BASE | prepare VISIBLE COMMIT | score VISIBLE COMMIT SUFFIX RESULTS LOCK_HASH')


if __name__ == '__main__':
    main(sys.argv[1:])
