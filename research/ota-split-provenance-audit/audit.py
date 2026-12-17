"""Pinned archive-index overlap across two published studies; stdlib, no pickle loading."""
import csv
import hashlib
import json
import pickletools
import sys
import zipfile
from pathlib import Path

A_SHA = '4b429aad75a2c76a7ff95dbda005cdb152b2314ffb616326f90d086fddcf26fe'
B_SHA = '45d7bbfbda7ff246fa6d27ce43807ea91da78701467e0f5dbb8b386f592e741c'
DATA_SHA = 'e760079a888f37d8c33b21f327646930b4f2cb4511e8a309bcde22c6b1332058'
META_SHA = '2c1461a24c0e9eeecea876e2547b23313c819866196608d12322aac8abbfafbd'
N = 742
ROLES = ('train','dev','test','guard')
HERE = Path(__file__).resolve().parent
def sha(x): return hashlib.sha256(x).hexdigest()
def verified(path, digest):
    data = Path(path).read_bytes()
    assert sha(data)==digest, path
    return data

def invert(d):
    assert sum(len(v) for v in d.values())==N and set.union(*map(set,d.values())) == set(range(N))
    assert all(len(v)==len(set(v)) for v in d.values())
    return {i:k for k,v in d.items() for i in v}

def read_manifests():
    a=json.loads(verified(HERE/'manifest_a.json',A_SHA)); b=json.loads(verified(HERE/'manifest_b.json',B_SHA))
    assert a['dataset_sha256']==DATA_SHA and a['diagnostics']['n_tti']==b['n_total_ttis']==N
    aidx={k:a[k+'_indices'] for k in ROLES}
    bidx={k:b[k]['tti_indices'] for k in ('train','dev','test')}
    guards=('guard_train_dev','guard_dev_test')
    bidx['guard']=[i for k in guards for i in b[k]['tti_indices']]
    for k in ('train','dev','test',*guards):
        assert b[k]['tti_indices']==list(range(*b[k]['range']))
    for r in ('train','dev','test'):
        assert sorted(i for block in a['blocks'] if block['split']==r for i in block['indices'])==aidx[r]
        assert [i for block in b[r]['blocks'] for i in block['tti_indices']]==bidx[r]
    return invert(aidx),invert(bidx)

def raw_ids(path):
    verified(path,DATA_SHA)
    prefix='ofdm_testset_4_8_sdr/'
    with zipfile.ZipFile(path) as z:
        assert z.read(prefix+'byteorder')==b'little'
        meta=z.read(prefix+'data.pkl')
        assert sha(meta)==META_SHA
        # Static opcode disassembly ONLY. Never import or reconstruct any serialized class.
        op=[(o.name,v) for o,v,_ in pickletools.genops(meta)]
        string_keys=[v for o,v in op if o=='BINUNICODE' and not v.isdecimal()]
        assert string_keys==['pdsch_iq','storage','cpu','labels','sinr']
        nums=[(j,int(v)) for j,(o,v) in enumerate(op) if o=='BINUNICODE' and v.isdecimal()]
        assert [i for _,i in nums]==list(range(2*N))
        keys={v:j for j,(o,v) in enumerate(op) if o=='BINUNICODE' and v in ('pdsch_iq','labels','sinr')}
        for j,i in nums:
            assert keys['pdsch_iq']<j<keys['labels'] if i<N else keys['labels']<j<keys['sinr']
            q=j+next(k for k,(o,_) in enumerate(op[j:j+16]) if o=='BINPERSID')
            assert [v for o,v in op[q+1:q+10] if o.startswith('BININT')]==([0,14,128,128,1] if i<N else [0,1400,4,4,1])
        def get(i,size):
            v=z.read(prefix+'data/'+str(i)); assert len(v)==size; return sha(v)
        return [(get(i,14*128*8),get(i+N,1400*4*4)) for i in range(N)]

def main():
    if len(sys.argv)!=3: raise SystemExit('python3 audit.py /path/to/ofdm_valset_4_8_sdr.pth /path/to/out-dir')
    a,b=read_manifests(); ids=raw_ids(sys.argv[1])
    assert len({x for x,y in ids})==len({y for x,y in ids})==N
    out=Path(sys.argv[2]); out.mkdir(parents=True,exist_ok=True)
    table={k:{l:0 for l in ROLES} for k in ROLES}
    with (out/'records.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['zero_based_tti','study_A_ba39_role','study_B_5f88_role','iq_complex64_le_sha256','tx_bits_as_f32_le_sha256'])
        for i,(iq,tx) in enumerate(ids):
            table[a[i]][b[i]]+=1
            w.writerow([i,a[i],b[i],iq,tx])
    def gap(roles):
        p=[(i,r) for i,r in sorted(roles.items()) if r!='guard']
        return min(j-i for (i,r),(j,s) in zip(p,p[1:]) if r!=s)
    s={'source_sha256':DATA_SHA,'rows_A_columns_B':table,'distinct_rx_grids':len(set(x for x,_ in ids)),
       'distinct_tx_payloads':len(set(x for _,x in ids)),'min_between_retained_role_gap_A_B_in_indices':[gap(a),gap(b)],
       'shared_test_indices':[i for i in range(N) if a[i]==b[i]=='test'],
       'guards_in_both':[i for i in range(N) if a[i]==b[i]=='guard']}
    (out/'overlap.json').write_text(json.dumps(s,indent=2)+'\n')
    print('A \\ B',*ROLES)
    for k,row in table.items(): print(k,*(row[l] for l in ROLES))
    print('minimum cross-role distances',gap(a),gap(b))
if __name__=='__main__': main()
