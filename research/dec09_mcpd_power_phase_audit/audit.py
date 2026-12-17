"""Recorded amplifier/reference audit. Commands: prepare, predict, score."""
import argparse, collections, hashlib, json, math, pathlib, zipfile
import numpy as np

BASE=pathlib.Path(__file__).resolve().parent
PREFIX='dataset_MCPD_TWCFR/'
ARCHIVE_SHA='332dbb01d6e905717cd3c7bffb4f3b7dc09e21a121897358c6afedffd6bdd52d'
README_SHA='dd28ae423064f9911c34f4d106237c286c0735fd502a1fb68364ba9a6bc90ef3'
EXAMPLE_SHA='77ef560374f3961b61b3738f40ab90d33548a59186bd840dc5e5782f9199e2d6'
PLOT_SHA='c9e03f1beedc92ae1f658704849888d05e83a1a32eb289f20b8a860f1f8ca48b'
PROTOCOL_SHA='9f1b375e5f91e299d88e878502964a066202da6ce75d2b134b1391008e73a4f3'
ARMS=('correct_pair','wrong_conjugation','reverse_amplitude_only')
N=160
DF=500_000
C=299_792_458
BIAS=1.8
RANGES=np.arange(401)*.05
K=np.arange(N)
ALL_BASIS=np.exp(-4j*np.pi*DF/C*np.outer(K,RANGES+BIAS))
D=ALL_BASIS[::2].copy()
E=ALL_BASIS[1::2].copy()
DIST_TOL=.75


def dump(x,p):
    pathlib.Path(p).write_text(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n')


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read_setup_raw(archive, g):
    key=PREFIX+f'data/raw/setup_{g}.json'
    b=archive.read(key)
    root=json.loads(b)
    assert root['measurements_count']==len(root['measurements'])
    assert root['freq_step']==DF and root['bandwidth']==80_000_000
    assert 'noise_parameters' not in root
    return root, key, sha(b)


def prepare(archive,work):
    assert sha((BASE/'PROTOCOL.md').read_bytes())==PROTOCOL_SHA
    assert sha(archive.read_bytes())==ARCHIVE_SHA
    work.mkdir(parents=True,exist_ok=True)
    judge=work/'referee'
    judge.mkdir(exist_ok=True)
    manifest={'zip_sha256':ARCHIVE_SHA,'protocol_sha256':PROTOCOL_SHA,'archive_docs_and_examples_sha256':{},
              'ignored_interfered_members':[],'source_groups':{},
              'pair_key':'archive_zip_sha256, member_sha256, measurement_index, ordered tone ordinal; raw init/ref co-resident in same published measurement object'}
    referee={}
    with zipfile.ZipFile(archive) as arc:
        for f,digest in [('README.md',README_SHA),('examples/1_usage_example.py.py',EXAMPLE_SHA),('examples/3_plot_CIR.py',PLOT_SHA)]:
            assert sha(arc.read(PREFIX+f))==digest
            manifest['archive_docs_and_examples_sha256'][f]=digest
        manifest['ignored_interfered_members']=sorted(f for f in arc.namelist() if '/interfered/' in f and f.endswith('.json'))
        for g in [1,2,3]:
            root,key,h=read_setup_raw(arc,g)
            referee[str(g)]={'physical_setup_distance_m':root['true_distance'],'member_sha256':h}
            members=root['measurements']
            indices=[m['measurement_index'] for m in members]
            assert all(type(i) is int for i in indices)
            assert len(set(indices))==len(indices), 'duplicate exchange index: pairing contract not verified'
            assert sorted(indices)==list(range(len(members))), 'unexpected missing exchange index'
            accept,raw_dir,excluded=[],[],[]
            content_dups=set()
            seen=set()
            raw_published_checked=0
            max_ref_difference=0.0
            for m in sorted(members,key=lambda x:x['measurement_index']):
                idx=m['measurement_index']
                try:
                    i,r,z=(np.asarray([complex(v) for v in m[key0]],dtype='complex128') for key0 in ['init','ref','twcfr'])
                except (KeyError, ValueError, TypeError):
                    excluded.append([idx,'missing_role_or_invalid_IQ'])
                    continue
                if any(x.shape!=(N,) or not np.all(np.isfinite(x)) for x in [i,r,z]):
                    excluded.append([idx,'shape_or_nonfinite'])
                    continue
                u=i*np.conj(r)
                max_ref_difference=max(max_ref_difference,float(np.max(np.abs(u-z))))
                if not np.array_equal(u,z):
                    excluded.append([idx,'not_equal_to_publisher_paired_TWCFR'])
                    continue
                raw_published_checked+=1
                p=np.abs(u)
                if not (np.linalg.norm(p[::2])>0 and np.linalg.norm(p[1::2])>0 and np.dot(p[1:],p[:-1])>0):
                    excluded.append([idx,'zero_energy_or_adjacent_weight'])
                    continue
                content_hash=sha(np.stack([i,r]).astype('<c16').tobytes())
                if content_hash in seen:
                    content_dups.add(idx)
                seen.add(content_hash)
                accept.append(idx)
                raw_dir.append([i,r])
            mfile=work/f'directions-{g}.npz'
            np.savez(mfile,indices=np.asarray(accept,dtype=np.int64),raw_direction_arrays=np.asarray(raw_dir))
            manifest['source_groups'][str(g)]={'member':key,'member_sha256':h,
                  'group_role':'schema_development' if g==1 else 'held_entire_group',
                  'directions_file_sha256':sha(mfile.read_bytes()),'declared_number':len(members),'accepted_count':len(accept),
                  'index_range_inclusive':[min(indices),max(indices)],'published_twcfr_exact_pairs':raw_published_checked,
                  'publisher_product_max_absolute_difference':max_ref_difference,
                  'excluded':[dict(index=idx,reason=rsn) for idx,rsn in excluded],
                  'repeated_direction_content_later_indices':sorted(content_dups),'timestamps_or_unit_serials':None}
    dump(referee,judge/'held-physical-distance.json')
    dump(manifest,work/'source_manifest.json')


def phase_metrics(i,r):
    return (i*np.conj(r),i*r,i*np.abs(r))


def check_predictor():
    # Exact non-dataset unit impulse at known grid point; checks orientation and physical offset.
    known=53
    x=(2+3j)*ALL_BASIS[:,known]
    c1,c3,d1,d3,_=predict_sweep(x)
    assert abs(d1-RANGES[known])<1e-10 and abs(d3-RANGES[known])<1e-10 and c1<1e-27 and c3<1e-27
    # Equal magnitude controls should remain equal pointwise despite distinct complex phase.
    x1=np.array([complex(3,4)])
    x2=np.array([complex(5,-12)])
    mags=[float(np.abs(c)[0]) for c in phase_metrics(x1,x2)]
    assert max(mags)-min(mags)<1e-13


def predict_sweep(z):
    y=z[::2]
    held=z[1::2]
    residual=y.copy()
    candidates=np.ones(RANGES.size,dtype=bool)
    chosen=[]
    norm=np.vdot(held,held).real
    assert norm>0
    loss=[]
    for step in range(3):
        scores=np.abs(D.conj().T@residual)
        scores[~candidates]=-np.inf
        ix=int(np.argmax(scores))
        chosen.append(ix)
        candidates &= np.abs(np.arange(RANGES.size)-ix)>=18
        v,_,_,_=np.linalg.lstsq(D[:,chosen],y,rcond=None)
        residual=y-D[:,chosen]@v
        err=held-E[:,chosen]@v
        loss.append(float(np.vdot(err,err).real/norm))
    picked=np.abs(v)>=max(np.abs(v))/3
    return loss[0], loss[2], float(RANGES[chosen[0]]), float(np.min(RANGES[np.array(chosen)[picked]])), len(chosen)


def predict(work):
    check_predictor()
    man=json.loads((work/'source_manifest.json').read_bytes())
    assert man['protocol_sha256']==PROTOCOL_SHA
    assert sha((BASE/'PROTOCOL.md').read_bytes())==PROTOCOL_SHA
    summaries={}
    for g in ['1','2','3']:
        p=work/f'directions-{g}.npz'
        assert man['source_groups'][g]['directions_file_sha256']==sha(p.read_bytes())
        use=np.load(p,allow_pickle=False)
        mat=use['raw_direction_arrays']
        assert mat.shape[1:]==(2,N)
        iq=phase_metrics(mat[:,0],mat[:,1])
        all_records=[]
        for j,idx in enumerate(use['indices']):
            row={'measurement_index':int(idx),'arms':{}}
            refmag=np.abs(iq[0][j])
            row['pointwise_magnitude_mismatch_over_correct_max']=max(
                float(np.max(np.abs(np.abs(w[j])-refmag))/np.max(refmag)) for w in iq)
            for label,arm in zip(ARMS,iq):
                y=arm[j]
                a=y[1:]*np.conj(y[:-1])
                co=float(np.abs(np.sum(a))/np.sum(np.abs(a)))
                loss1,loss3,range1,range3,terms=predict_sweep(y)
                row['arms'][label]={'phase_coherence':co,'single_term_nrmse_sq':loss1,
                    'three_term_nrmse_sq':loss3,'one_range_m':range1,'earliest_of_rich_model_m':range3,'rich_term_count':terms}
            all_records.append(row)
        assert len(all_records)==man['source_groups'][g]['accepted_count']
        summaries[g]={'source_member_sha256':man['source_groups'][g]['member_sha256'],'rows':all_records}
    dump(summaries,work/'predictions-only.json')


def digest_stats(v):
    return {'median':float(np.median(v)),'mean':float(np.mean(v)),
            'q10':float(np.percentile(v,10)),'q90':float(np.percentile(v,90))}


def score(work,lock):
    p=work/'predictions-only.json'
    assert sha(p.read_bytes())==lock
    pred=json.loads(p.read_bytes())
    source=json.loads((work/'source_manifest.json').read_bytes())
    ref=json.loads((work/'referee'/'held-physical-distance.json').read_bytes())
    output={'phase_definition':'magnitude of amplitude-weighted first adjacent normalized lag; not absolute phase',
            'thresholds':{'phase_median_paired_delta_min_each_comparison':.2,'phase_strict_win_rate_min_each_comparison':.75,
                          'rich_model_median_odd_nmse_sq_relative_reduction_min_at_least_one_held':.2,'range_hit_tolerance_m':DIST_TOL},
            'public_calibration_bias_m':BIAS,'all_tone_alias_m':C/(2*DF),'even_tone_alias_m':C/(4*DF),
            'prediction_sha256_before_truth_join':lock,'held_setups':['2','3'],'by_group':{}}
    pass_phase=[]
    pass_rich=[]
    for g,r in pred.items():
        src=source['source_groups'][g]
        assert src['member_sha256']==r['source_member_sha256']==ref[g]['member_sha256']
        truth=ref[g]['physical_setup_distance_m']
        rows=r['rows']
        assert len({row['measurement_index'] for row in rows})==len(rows)==src['accepted_count']
        coverage=len(rows)/src['declared_number']
        b={'truth_line_of_sight_m':truth,'eligible_sweeps':len(rows),'source_declared_sweeps':src['declared_number'],
           'coverage':coverage,'coverage_pass': bool(len(rows)>=10 and coverage>=.8),
           'matched_power_check_max_pointwise_relative_amplitude_difference':max(row['pointwise_magnitude_mismatch_over_correct_max'] for row in rows),
           'arms':{},'paired_phase_delta_vs_controls':{}}
        def rv(arm,key):
            return np.asarray([row['arms'][arm][key] for row in rows])
        for arm in ARMS:
            r1=rv(arm,'one_range_m')-truth
            r3=rv(arm,'earliest_of_rich_model_m')-truth
            l1=rv(arm,'single_term_nrmse_sq')
            l3=rv(arm,'three_term_nrmse_sq')
            record={'adjacent_phase_coherence':digest_stats(rv(arm,'phase_coherence')),
                    'one_term_odd_nmse_sq':digest_stats(l1),'three_term_odd_nmse_sq':digest_stats(l3),
                    'median_odd_nmse_sq_relative_drop':float(1-np.median(l3)/np.median(l1)),
                    'three_term_paired_odd_nmse_strict_wins':int((l3<l1).sum()),
                    'one_term_range_signed_error_m':digest_stats(r1),'three_term_earliest_range_signed_error_m':digest_stats(r3),
                    'one_term_range_mae_m':float(np.mean(np.abs(r1))),
                    'three_term_earliest_range_mae_m':float(np.mean(np.abs(r3))),
                    'one_term_range_hits':int((np.abs(r1)<=DIST_TOL).sum()),
                    'three_term_earliest_range_hits':int((np.abs(r3)<=DIST_TOL).sum()),
                    'rich_number_of_terms': sorted(set(rv(arm,'rich_term_count').tolist()))}
            b['arms'][arm]=record
        for arm in ARMS[1:]:
            d=rv(ARMS[0],'phase_coherence')-rv(arm,'phase_coherence')
            b['paired_phase_delta_vs_controls'][arm]=dict(digest_stats(d),
                    positive_count=int((d>0).sum()), positive_rate=float(np.mean(d>0)))
        if g in ('2','3'):
            pass_phase.append(b['coverage_pass'] and all(d['median']>=.2 and d['positive_rate']>=.75 for d in b['paired_phase_delta_vs_controls'].values()))
            pass_rich.append(b['coverage_pass'] and b['arms'][ARMS[0]]['median_odd_nmse_sq_relative_drop']>=.2)
        output['by_group'][g]=b
    output['phase_repair_gate']=bool(all(pass_phase))
    output['residual_model_budget_gate']=bool(any(pass_rich))
    output['held_gate_by_group']={'phase':dict(zip(['2','3'],pass_phase)), 'residual':dict(zip(['2','3'],pass_rich))}
    print(json.dumps(output,allow_nan=False,indent=2,sort_keys=True))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cmd',choices=['prepare','predict','score'])
    p.add_argument('--archive',type=pathlib.Path,default=BASE/'raw'/'dataset_MCPD_TWCFR.zip')
    p.add_argument('--work',type=pathlib.Path,default=BASE/'private')
    p.add_argument('--prediction-lock')
    a=p.parse_args()
    if a.cmd=='prepare': prepare(a.archive,a.work)
    elif a.cmd=='predict': predict(a.work)
    else: score(a.work,a.prediction_lock)


if __name__=='__main__':
    main()
