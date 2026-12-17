"""Read public metadata and code as data. No underlying rows or model are opened."""
import ast
import hashlib
import json
from pathlib import Path
import re

BASE=Path(__file__).resolve().parent
STAGE='ea02fff70b1fe4009ba41ff39dd7fbd5619601ca'
H64=re.compile(r'[a-f0-9]{64}')
STATE='BLOCKED_NO_SOURCE_TO_NATIVE_WIRE_TRUTH_RECEIPT'

def sha(b): return hashlib.sha256(b).hexdigest()
def fieldvals(node_set,names):
    return sorted({n.slice.value for n in node_set if isinstance(n,ast.Subscript)
                   and isinstance(n.value,ast.Name) and n.value.id in names
                   and isinstance(n.slice,ast.Constant) and isinstance(n.slice.value,str)})
def locs(s,regex):
    t=s.splitlines()
    return [j for j,row in enumerate(t,1) if re.search(regex,row)]
def pack(x):
    return {'track':x['track'],'run_id':x['run_id'],'git_commit':x['git_commit'],
            'lockfile_sha256':x['lockfile_sha256'],'stage9a_tree_oid':x['stage9a_tree_oid'],
            'artifact_roles':sorted(a['role'] for a in x['artifacts'])}

def load():
    P={}
    D={}
    for line in (BASE/'selected.tsv').read_text().splitlines():
        n,c,p=line.split('\t')
        assert n not in P
        P[n]={'commit':c,'repo_path':p,
              'source':f'https://github.com/20171806011/EM-FloatFormer/blob/{c}/{p}'}
    for line in (BASE/'source.sha256').read_text().splitlines():
        expected,rel=line.split()
        relative=Path(rel)
        n=relative.stem
        assert n not in D and n in P and relative.parent==Path('source')
        bs=(BASE/relative).read_bytes()
        assert H64.fullmatch(expected) and expected==sha(bs), f'digest missing/lost: {n}'
        P[n]['sha256']=expected
        P[n]['bytes']=len(bs)
        D[n]=json.loads(bs) if relative.suffix=='.json' else bs.decode()
    assert set(P)==set(D)
    return D,P

def check():
    d,p=load()
    refs={ref:commit for commit,ref in
          [l.split('\t') for l in (BASE/'relevant-refs.tsv').read_text().splitlines()]}
    assert refs['refs/heads/research/stage10-obs-to-operator-v2']==STAGE
    for branch,name in [('dec09-q11-stage10-archive','archive_q11'),
                        ('dec09-stage10-archive-readiness','archive_shape'),
                        ('dec09-q11-typed-cpu','archive_typed'),
                        ('dec09-q11-binary-cpu','archive_binary'),
                        ('dec08-dot-task-a-phase2-encoder-csi-audit','stage15_csi_audit'),
                        ('dec07-receipt-binding','receipt_binding')]:
        assert refs['refs/heads/research/'+branch]==p[name]['commit']
    core=d['native_lock']
    pub=d['native_public_manifest']
    three=[d[n] for n in ('native_output_manifest','csi_manifest','sdr_manifest')]
    shared=p['native_lock']['sha256']
    tree_oid=core['stage9a_frozen_tree_oid']
    assert len(set(x['git_commit'] for x in three))==1
    assert len(set(x['run_id'] for x in three))==3
    assert {x['lockfile_sha256'] for x in three}=={shared} and pub['lockfile_sha256']==shared
    assert {x['stage9a_tree_oid'] for x in three}=={tree_oid} and pub['stage9a_tree_oid']==tree_oid
    assert pub['packet_contract']['packet_bytes']==core['packet_contract']['packet_bytes']==34
    assert pub['packet_contract']['num_complex_coords']==8
    assert pub['packet_contract']['anchor_idx']==0 and pub['packet_contract']['quant_scale']==32
    assert pub['pre_registered_filter_rules']['margin_amp_min']==.12
    filemaps=[{a['path'] for a in x['artifacts']} for x in three]
    overlaps={}
    for j,k in [(0,1),(0,2),(1,2)]:
        overlaps[three[j]['track']+'∩'+three[k]['track']]=sorted(filemaps[j]&filemaps[k])
    assert all(not v for v in overlaps.values())
    source_devs=[f for f in pub['files'] if f['path'].endswith('/dev_atomic.jsonl')]
    assert len(source_devs)==1 and source_devs[0]['rows']==256
    assert {tuple(sorted(x)) for x in pub['files']}=={('bytes','path','role','rows','sha256')}
    assert not any('producer' in a['role'] or 'crosswalk' in a['role'] for x in three for a in x['artifacts'])
    assert d['archive_shape']['pinned_sha256']['qwen/blind_inputs/dev_atomic.jsonl']==source_devs[0]['sha256']
    assert d['archive_shape']['readiness']['original_acquisition_contrast_ready'] is False
    assert d['archive_shape']['readiness']['controlled_synthetic_preimage_ready'] is True
    assert d['archive_shape']['matched_main_contrasts']==[[2],[2]]
    assert d['archive_shape']['nuisance_only_contrasts']==[[4,5],[4,5]]
    verdict=d['verdict']['three_independent_verdicts']['verdict_3_qwen4b_causal_dynamic_operator']
    assert verdict['gate1_status']=='FAIL_GATE1' and verdict['gate2_status']=='NOT_UNLOCKED_SEALED'

    ru=d['native_runner']
    parsed=ast.parse(ru)
    subscript_fields=fieldvals(ast.walk(parsed),{'r','row','rec','it','it0'})
    assert {'example_id','packet_hex','prompt'}<=set(subscript_fields)
    placement=locs(ru,r'read_jsonl\(data_dir /')
    assert len(placement)==4
    prep=locs(ru,r'"packet_hex": str\(row\["packet_hex"\]\)')
    assert len(prep)==1
    assert 'wrapper = mb.load_qwen35_4b_wrapper(mock_tiny=mock_tiny, seed=20261001)' in ru
    assert not any(s in ru for s in ('csi_emit_predictions.json','emit_controlled.jsonl',
                                    'truth_isolated.json','archive_typed_map'))
    assert 'def pack_record_packet(' in d['native_wire']

    view=ast.parse(d['sdr_visible_source'])
    views={}
    for node in view.body:
        if isinstance(node,ast.ClassDef) and node.name in {'OfdmTtiView','PlutoFramePairView','CttcPacketView'}:
            views[node.name]=[q.target.id for q in node.body if isinstance(q,ast.AnnAssign)]
    assert set(views)=={'OfdmTtiView','PlutoFramePairView','CttcPacketView'}
    assert all({'capture_id','decision_cutoff','operator_version'}<=set(v) for v in views.values())
    assert not any('packet_hex' in v for v in views.values())
    assert 'source_QPSK.dat' in d['sdr_visible_source'] and 'mother_record_id' in d['sdr_score_source']
    assert 'physically_separated_from_natural_arm' in d['sdr_controlled_manifest']
    assert d['sdr_controlled_manifest']['physically_separated_from_natural_arm']
    cmeta=d['csi_manifest']['metadata']
    assert cmeta['anchors_frozen_order']==[15,4,25,9] and cmeta['common_blind_domain_size']==26
    assert 'Intel 5300' in d['csi_report'] and 'no independent external' in d['csi_report']
    assert 'thresholds_from_first_packet_by_mode' in d['csi_evaluator_source']
    nm=d['archive_typed_map']
    fields={tuple(sorted(y.keys())) for y in nm.values()}
    assert len(nm)==8 and fields=={('N','P','Q','S','alpha')}
    assert all(k.startswith('q11_') for k in nm)
    assert 'synthetic' in d['archive_typed'] and 'typed text' in d['archive_typed']
    assert 'same eight complete inputs' in d['archive_binary']
    assert '64 raw / 24 spectral / 4 meta' in d['stage15_csi_audit']
    assert 'generated signed gain units' in d['receipt_binding']

    needs={
        'source_to_qwen_row':{
            'already_covered':'Qwen labelled example IDs and dataset file digests; separate SDR capture and packet/TTI/cutoff fields',
            'missing':'exact maps from Qwen record IDs and old/safe role to parent acquisition digest and sample/window/clock, with held split membership'},
        'source_to_frozen_shape_producer':{
            'already_covered':'8-complex wire codec, anchor conventions, legitimate synthetic producer execution; separate CSI and SDR pipeline source code',
            'missing':'actual original source-facing native 8-mode recipe, measured prequant old/safe and U5 gate inputs with hashes; per-case replay receipt or original authentic reproducible generator attestation'},
        'producer_to_wire_and_cases':{
            'already_covered':'public exact 34-byte codec, full flags contract, dev file commitment, checked synthetic constant safe bytes and two flags',
            'missing':'authentic matched acquired pair or declared acquired-source intervention, byte-exact old/safe+both flags, threshold margins and nuisance scope tied to committed manifest'},
        'reference_truth_to_same_query':{
            'already_covered':'Qwen packet rule; CSI held bins; separate SDR transmitted symbol scoring',
            'missing':'separately captured/calibrated old e1 normalized amplitude reference with clock/anchor/uncertainty and same acquisition/window/query identity; independent of wire, fallback and host'},
    }
    return {'status':STATE,'fixed_native_stage10_head':STAGE,'historical_gate':'GATE1_STOP',
      'source_pins':p,'source_artifact_count':len(p),'source_bytes_total':sum(x['bytes'] for x in p.values()),
      'read_modes':'public metadata, text code parsed but never run, no held row/prediction/model/raw source',
      'three_emit_manifests':[pack(x) for x in three],'cross_manifest_artifact_path_intersections':overlaps,
      'native_runner_input_assign_lines':placement,'native_runner_packet_passthrough_lines':prep,
      'native_runner_static_subscript_fields':subscript_fields,
      'seed_20261001_scope':'model wrapper initialization, not packet data producer seed',
      'native_public_manifest_entry_fields':list(next(iter({tuple(sorted(x)) for x in pub['files']}))),
      'native_public_dev_atomic_file_hash_bound_to_prior_dev_audit':source_devs[0]['sha256'],
      'newer_typed_map':{'entries':len(nm),'factor_fields':list(next(iter(fields))),
                         'source_acquisition_window_or_native_record_join':False},
      'sdr_visible_view_schema_fields':views,
      'csi_source_sha256_only_dataset_level':cmeta['source_sha256'],
      'statements_about_missing_fields_restricted_to_inspected_public_pins':True,
      'independently_joined_native_candidate_rows':0,'missing_receipt_edges':needs}

if __name__=='__main__':
    print(json.dumps(check(),sort_keys=True,indent=2,ensure_ascii=False,allow_nan=False))
