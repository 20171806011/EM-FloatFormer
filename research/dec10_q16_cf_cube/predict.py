"""No raw input or target-side held arguments; consume only the visible receipt."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

def unit(x):
    return x/abs(x) if abs(x)>1e-12 else 1+0j
def serialize(z):
    return None if z is None else [z.real,z.imag]
def visible_mean(d):
    z=[d[k] for k in ('A','B','C')]
    return None if any(q is None for q in z) else unit(sum(complex(*q) for q in z))

def prepare(visible_file,output):
    raw=visible_file.read_bytes()
    r=json.loads(raw)
    ps=r['pairs']
    groups=defaultdict(list)
    oldfit=[]
    win=r['windows']
    oldest_test=min(x['first_time'] for x in win if x['parent'] in {'cf14','cf15'})
    latest_ref=max(x['last_time'] for x in win if x['parent']=='cf13')
    chronology=latest_ref<oldest_test
    for row in ps:
        i=row['id']; d=row['cubes']; host=visible_mean(d)
        if i['parent']=='cf13':
            if host is not None and d['D'] is not None: oldfit.append((host, complex(*d['D'])))
        else:
            assert i['parent'] in {'cf14','cf15'} and set(d)=={'A','B','C'}
            groups[(i['parent'],i['window'])].append((i,host))
    use_old=chronology and len(oldfit)>0
    old_mean=unit(sum(q for p,q in oldfit)) if use_old else None
    rotation=unit(sum(q*p.conjugate() for p,q in oldfit)) if use_old else None
    out=[]
    for g,rows in sorted(groups.items()):
        assert [row[0]['pair'] for row in rows]==list(range(6))
        for j,(i,base) in enumerate(rows):
            prev=rows[j-1][1]
            vals={'identity':1+0j,'zero_calibration':base,'visible_cyclic_previous':prev}
            if use_old:
                vals.update(old_constant=old_mean,
                            old_rotated_visible=None if base is None else rotation*base)
            out.append({'id':i,'pred':{k:serialize(p) for k,p in vals.items()}})
    result={'visible_sha256':sha256(raw).hexdigest(),'chronologically_past_for_excerpts':chronology,
            'latest_cf13_excerpt_time':latest_ref,'earliest_held_excerpt_time':oldest_test,
            'n_old_pairs_used':len(oldfit) if use_old else 0,
            'old_rotation':serialize(rotation),'old_target_mean':serialize(old_mean),'rows':out}
    output.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    print('prediction receipt SHA-256',sha256(output.read_bytes()).hexdigest())

def main():
    p=argparse.ArgumentParser()
    p.add_argument('visible',type=Path)
    p.add_argument('predictions',type=Path)
    a=p.parse_args()
    prepare(a.visible,a.predictions)
if __name__=='__main__':main()
